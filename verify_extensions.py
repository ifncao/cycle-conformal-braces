"""Finite, deterministic checks for the tight-cut, deleted-rectangle and vertex-deletion theorems.

Run with Python 3.14 and NetworkX. Use --smoke for a quick check of every fixture.
"""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, pairwise, permutations, product

import networkx as nx


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def bitmap(vertices):
    return sum(1 << v for v in vertices)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def adjacency(graph):
    return tuple(bitmap(graph[v]) for v in range(len(graph)))


def matching_number(neighbors):
    """Compute exact maximum matching sizes on induced vertex subsets by branching."""
    @cache
    def size(remaining):
        if not remaining:
            return 0
        first = remaining & -remaining
        rest = remaining ^ first
        best = size(rest)
        for partner in vertices(neighbors[first.bit_length() - 1] & rest):
            best = max(best, 1 + size(rest ^ (1 << partner)))
        return best

    return size


def perfect_matchings(graph):
    def extend(remaining):
        if not remaining:
            yield frozenset()
            return
        u = min(remaining)
        for v in graph[u]:
            if v in remaining:
                for matching in extend(remaining - {u, v}):
                    yield matching | {(u, v)}
    return list(extend(set(graph)))


def cycle_supports(neighbors):
    """Enumerate vertex sets of cycles by simple paths, deduplicating path states."""
    supports = set()
    for start in range(len(neighbors)):
        initial = 1 << start
        later_vertices = ~((initial << 1) - 1)
        stack = [(initial, start)]
        seen = {(initial, start)}
        while stack:
            used, last = stack.pop()
            if (neighbors[last] & initial) and used.bit_count() >= 3:
                supports.add(used)
            for nxt in vertices(neighbors[last] & later_vertices & ~used):
                state = used | (1 << nxt), nxt
                if state not in seen:
                    seen.add(state)
                    stack.append(state)
    return supports


def is_brace(graph):
    """Test extension of every matching of size at most two in a balanced bipartite input."""
    if len(graph) < 4 or not nx.is_connected(graph):
        return False
    size = matching_number(adjacency(graph))
    full = (1 << len(graph)) - 1
    edges = [bitmap(edge) for edge in graph.edges]
    if size(full) * 2 != len(graph):
        return False
    if any(size(full ^ edge) * 2 != len(graph) - 2 for edge in edges):
        return False
    return all(size(full ^ first ^ second) * 2 == len(graph) - 4
               for first, second in combinations(edges, 2) if not first & second)


def bigraph(rows):
    n = len(rows)
    graph = nx.empty_graph(2 * n)
    graph.add_edges_from((u, n + c) for u, row in enumerate(rows) for c in vertices(row))
    return graph


def bipartite_representatives(n, minimum_degree):
    """One graph per independent permutation of each named shore."""
    masks = [row for row in range(1 << n) if row.bit_count() >= minimum_degree]
    permutations_of_rows = [
        [bitmap(image[c] for c in vertices(row)) for row in range(1 << n)]
        for image in permutations(range(n))
    ]
    seen = set()
    for rows in combinations_with_replacement(masks, n):
        if rows in seen:
            continue
        if any(sum((row >> c) & 1 for row in rows) < minimum_degree for c in range(n)):
            continue
        seen.update(tuple(sorted(image[row] for row in rows)) for image in permutations_of_rows)
        yield bigraph(rows)


def contraction(graph, shore):
    kept = list(vertices(shore))
    label = {v: i for i, v in enumerate(kept)}
    marker = len(kept)
    factor = nx.empty_graph(marker + 1)
    for u, v in graph.edges:
        x, y = label.get(u, marker), label.get(v, marker)
        if x != y:
            factor.add_edge(x, y)
    return factor


def even_cycles(graph):
    size = matching_number(adjacency(graph))
    full = (1 << len(graph)) - 1
    for cycle in nx.simple_cycles(graph):
        if len(cycle) % 2 == 0:
            residual = full ^ bitmap(cycle)
            yield cycle, 2 * size(residual) == residual.bit_count()


def check_tight_cuts(graph, counts, chosen_shore=None):
    if not nx.is_connected(graph):
        return
    matchings = perfect_matchings(graph)
    if not matchings or len(set().union(*matchings)) != graph.number_of_edges():
        return
    counts["matching_covered_graphs"] += 1
    full = (1 << len(graph)) - 1
    if chosen_shore is None:
        shores = (bitmap((0, *others)) for k in range(3, len(graph) - 2, 2)
                  for others in combinations(range(1, len(graph)), k - 1))
    else:
        shores = [bitmap(chosen_shore)]

    cycles = list(even_cycles(graph))
    graph_conformal = all(conformal for _, conformal in cycles)
    for shore in shores:
        cut = {(u, v) if u < v else (v, u) for u, v in graph.edges
               if bool(shore & (1 << u)) != bool(shore & (1 << v))}
        tight = all(len(matching & cut) == 1 for matching in matchings)
        if chosen_shore is not None:
            require(tight, f"designated cut is not tight: {cut}")
        if not tight:
            continue
        counts["tight_cuts"] += 1
        factors_conformal = all(
            all(ok for _, ok in even_cycles(contraction(graph, side))) for side in (shore, full ^ shore)
        )
        compatible = True
        for cycle, conformal in cycles:
            crossing = [i for i, (u, v) in enumerate(pairwise(cycle + cycle[:1]))
                        if bool(shore & (1 << u)) != bool(shore & (1 << v))]
            if not crossing:
                counts["internal_cycle_incidences"] += 1
                good = True
            elif len(crossing) == 2:
                i, j = crossing
                good = (j - i) % 2 == 1
                if good:
                    counts["two_opposite_class_incidences"] += 1
                else:
                    counts["two_same_class_incidences"] += 1
                if j - i in (1, len(cycle) - 1):
                    counts["shared_endpoint_incidences"] += 1
            else:
                counts["four_or_more_incidences"] += 1
                good = False
            compatible &= good
            if (not good) or factors_conformal:
                require(conformal == good, f"cycle mismatch: shore={shore}, cycle={cycle}, edges={list(graph.edges)}")
        require(graph_conformal == (factors_conformal and compatible),
                f"gluing mismatch: shore={shore}, edges={list(graph.edges)}")
        if factors_conformal and not compatible:
            counts["good_factors_incompatible_cut"] += 1


def tight_cut_checks(smoke):
    counts = Counter()
    if not smoke:
        for graph in nx.graph_atlas_g():
            if len(graph) in (2, 4, 6):
                check_tight_cuts(graph, counts)
        for graph in bipartite_representatives(4, 2):
            check_tight_cuts(graph, counts)

    # Both tight-cut factors are K4. The four-cycle 0, 3, 5, 1 has same-class crossings.
    triangles = nx.disjoint_union(nx.complete_graph(3), nx.complete_graph(3))
    triangles.add_edges_from([(0, 3), (0, 4), (1, 5), (2, 5)])
    nonbipartite = Counter()
    check_tight_cuts(triangles, nonbipartite, range(3))
    require(nonbipartite["two_same_class_incidences"] and not nonbipartite["four_or_more_incidences"]
            and nonbipartite["good_factors_incompatible_cut"] == 1,
            "the nonbipartite fixture must require the alternating-edge-class restriction")

    # Two 4-by-3 shores with a four-edge matching between their larger color classes.
    splice = nx.disjoint_union(nx.complete_bipartite_graph(4, 3), nx.complete_bipartite_graph(3, 4))
    splice.add_edges_from((u, 10 + u) for u in range(4))
    bipartite = Counter()
    check_tight_cuts(splice, bipartite, range(7))
    require(bipartite["four_or_more_incidences"] and bipartite["good_factors_incompatible_cut"] == 1
            and not bipartite["two_same_class_incidences"], "four-edge bipartite splice lost its obstruction")

    # On the six-cycle, each contraction is C4 and every cycle crosses twice.
    cycle_cut = Counter()
    check_tight_cuts(nx.cycle_graph(6), cycle_cut, range(3))
    require(cycle_cut["two_opposite_class_incidences"] == 1
            and not cycle_cut["good_factors_incompatible_cut"], "six-cycle gluing failed")
    totals = counts + nonbipartite + bipartite + cycle_cut
    require(totals["internal_cycle_incidences"] and totals["shared_endpoint_incidences"],
            "fixtures did not exercise internal cycles and coincident crossing ends")
    return {"exhaustive": dict(counts), "fixed_examples": dict(nonbipartite + bipartite + cycle_cut)}


def regular_nonbrace_checks(smoke):
    counts = {}
    for degree in ((3,) if smoke else (2, 3, 4)):
        block = nx.complete_bipartite_graph(degree, degree)
        graph = nx.disjoint_union(block, block)
        a1, b1, a2, b2 = 0, degree, 2 * degree, 3 * degree
        graph.remove_edges_from([(a1, b1), (a2, b2)])
        graph.add_edges_from([(a1, b2), (a2, b1)])
        require(nx.is_connected(graph) and nx.is_bipartite(graph), "regular example disconnected")
        require(all(d == degree for _, d in graph.degree()), "regular example lost degree")
        matchings = perfect_matchings(graph)
        require(len(set().union(*matchings)) == graph.number_of_edges(), "uncovered edge")
        cycles = list(even_cycles(graph))
        require(all(conformal for _, conformal in cycles) and not is_brace(graph),
                f"regular nonbrace failed at degree {degree}")
        counts[degree] = {"perfect_matchings": len(matchings), "cycles": len(cycles)}
    require(counts[3] == {"perfect_matchings": 20, "cycles": 78}, "cubic counterexample changed")
    return counts


def rectangle_checks(smoke):
    cases = [(4, 1, 1)] if smoke else [
        (n, s, t) for n in range(4, 7) for s in range(1, n - 2) for t in range(1, n - 1 - s)
    ]
    cases.extend([(7, 2, 3), (8, 3, 3)] if not smoke else [(6, 2, 2)])
    counts = Counter()
    for n, s, t in cases:
        h = n - s - t
        left = (1 << n) - 1
        restricted_left = (1 << s) - 1
        restricted_right = ((1 << t) - 1) << n
        graph = bigraph([left ^ ((1 << t) - 1)] * s + [left] * (n - s))
        neighbors = adjacency(graph)
        size = matching_number(neighbors)
        require(is_brace(graph), f"rectangle is not a brace: {(n, s, t)}")
        counts["graphs"] += 1
        for k in range(n + 1):
            masks = [bitmap(c) for c in combinations(range(n), k)]
            for a, b in product(masks, repeat=2):
                residual = a | (b << n)
                x = (residual & restricted_left).bit_count()
                y = (residual & restricted_right).bit_count()
                require(size(residual) == k - max(0, x + y - k),
                        f"rectangle matching number: {(n, s, t, residual)}")
                counts["balanced_residuals"] += 1

        full = (1 << (2 * n)) - 1
        min_length = [2 * n + 1] * (min(s, t) + 1)
        isolated_length = 2 * n + 1
        for cycle in cycle_supports(neighbors):
            length = cycle.bit_count()
            remaining = full ^ cycle
            k = remaining.bit_count() // 2
            deficiency = k - size(remaining)
            counts["cycle_vertex_sets"] += 1
            if deficiency:
                counts["deficient_cycle_vertex_sets"] += 1
                for j in range(1, deficiency + 1):
                    min_length[j] = min(min_length[j], length)
                current_min_degree = min((neighbors[v] & remaining).bit_count() for v in vertices(remaining))
                if current_min_degree == 0:
                    isolated_length = min(isolated_length, length)
                if length == 2 * (h + 1):
                    require(remaining & restricted_left == restricted_left
                            and remaining & restricted_right == restricted_right
                            and current_min_degree == min(s, t) - 1, "shortest rectangle witness structure")
        require(min_length[1:] == [2 * (h + j) for j in range(1, min(s, t) + 1)],
                f"shortest deficits failed: {(n, s, t)}, observed {min_length}")
        require(isolated_length == 2 * (n - max(s, t)), f"shortest isolated vertex: {(n, s, t)}")
        counts["deficit_levels"] += min(s, t)
    return dict(counts)


def general_rectangle_bound_checks(smoke):
    counts = Counter()
    for n in ((2, 3) if smoke else (2, 3, 4)):
        for graph in bipartite_representatives(n, 0):
            if graph.number_of_edges() == n * n:
                continue
            counts["incomplete_graphs"] += 1
            neighbors = adjacency(graph)
            right_shore = (1 << n) - 1
            largest_hole = 0
            for rows in range(1, 1 << n):
                available = right_shore
                for row in vertices(rows):
                    available &= ~(neighbors[row] >> n)
                if available:
                    largest_hole = max(largest_hole, rows.bit_count() + available.bit_count())
            full = (1 << (2 * n)) - 1
            size = matching_number(neighbors)
            for cycle in cycle_supports(neighbors):
                half_length = cycle.bit_count() // 2
                deficiency = n - half_length - size(full ^ cycle)
                if deficiency:
                    lower_bound = n - largest_hole + deficiency
                    require(half_length >= lower_bound,
                            f"general rectangle bound: edges={list(graph.edges)}, support={cycle}")
                    counts["deficient_cycle_vertex_sets"] += 1
                    if half_length == lower_bound:
                        counts["sharp_bounds"] += 1
    require(counts["deficient_cycle_vertex_sets"], "general bound was never exercised")
    return dict(counts)


def rooted_obstruction(graph, neighbors, v, triple):
    """Recognize the two obstructions using vertex degrees and the residual components."""
    if any(u not in graph[v] or len(graph[u]) != 3 for u in triple):
        return None
    first, second, third = (neighbors[u] & ~(1 << v) for u in triple)
    if first & second & third:
        return "common_neighbor"
    if (first | second | third).bit_count() != 6:
        return None
    remaining = set(graph) - {v, *triple}
    pieces = list(nx.connected_components(graph.subgraph(remaining)))
    if len(pieces) == 2:
        shore = bitmap(pieces[0])
        if all((ends & shore).bit_count() == 1 for ends in (first, second, third)):
            return "two_components"
    return None


def check_deletions(graph, counts):
    if not is_brace(graph):
        return set()
    counts["braces"] += 1
    neighbors = adjacency(graph)
    supports = sorted(cycle_supports(neighbors), key=int.bit_count, reverse=True)
    exceptional = set()
    for v, neighborhood in enumerate(neighbors):
        degree_three = neighborhood.bit_count() == 3
        counts["vertices"] += 1
        counts["degree_three_vertices"] += int(degree_three)
        after_deletion = [support for support in supports if not support & (1 << v)]
        bad = set()
        for triple in combinations((u for u in graph if u != v), 3):
            mask = bitmap(triple)
            missed = not any(support & mask == mask for support in after_deletion)
            obstruction = rooted_obstruction(graph, neighbors, v, triple)
            require(missed == (obstruction is not None),
                    f"rooted triple: v={v}, triple={triple}, obstruction={obstruction}, edges={list(graph.edges)}")
            if missed:
                bad.add(mask)
                counts[obstruction] += 1
                require(obstruction != "two_components" or len(graph[v]) >= 5, "degree-five threshold")
            counts["terminal_triples"] += 1
            counts["triples_at_degree_three"] += int(degree_three)
        counts["noncyclable_triples"] += len(bad)
        if not degree_three:
            continue
        configuration = (all(neighbors[u].bit_count() == 3 for u in vertices(neighborhood))
                         and any(u != v and adj & neighborhood == neighborhood
                                 for u, adj in enumerate(neighbors)))
        require(bad == ({neighborhood} if configuration else set()),
                f"degree-three deletion: v={v}, neighbors={neighborhood}, bad={bad}, edges={list(graph.edges)}")
        if configuration:
            exceptional.add(v)
    counts["exceptional_vertices"] += len(exceptional)
    return exceptional


def deletion_checks(smoke):
    counts = Counter()
    if not smoke:
        # Every brace on at least six vertices has minimum degree at least three.
        for n in (4, 5):
            for graph in bipartite_representatives(n, 3):
                counts["candidate_graphs"] += 1
                check_deletions(graph, counts)
    # Left shore v,s,z1,z2,z3 and right shore y1,y2,y3,t1,t2.
    exceptional_graph = bigraph([0b00111, 0b11111, 0b11001, 0b11010, 0b11100])
    fixture = Counter()
    require(0 in check_deletions(exceptional_graph, fixture), "the irregular exceptional vertex v was missed")
    require(len(set(dict(exceptional_graph.degree()).values())) > 1, "exceptional fixture must be irregular")
    cube = nx.convert_node_labels_to_integers(nx.cubical_graph())
    require(not check_deletions(cube, fixture), "the cubic fixture has an exceptional vertex")
    require(fixture["braces"] == 2, "both designated deletion examples must be braces")
    # Two K_{3,2} blocks and a degree-five root. The right shore starts with q1,q2,q3.
    rows = [bitmap([0, 1, 2, 3, 5])]
    rows.extend(bitmap([i, 3, 4]) for i in range(3))
    rows.extend(bitmap([i, 5, 6]) for i in range(3))
    separated = bigraph(rows)
    require(is_brace(separated) and len(separated[0]) == 5, "two-component fixture must be a brace")
    require(rooted_obstruction(separated, adjacency(separated), 0, (7, 8, 9)) == "two_components",
            "the designated two-component obstruction is missing")
    check_deletions(separated, fixture)
    require(fixture["two_components"] > 0, "the degree-five crossing obstruction was never exercised")
    for graph in (exceptional_graph, cube):
        require(cycle_supports(adjacency(graph)) == {bitmap(c) for c in nx.simple_cycles(graph)},
                "cycle-support dynamic program differs from explicit cycle enumeration")
    return {"exhaustive": dict(counts), "fixed_examples": dict(fixture)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smoke", action="store_true", help="run all branches with smaller exhaustive ranges")
    args = parser.parse_args()
    for name, check in (("tight_cuts", tight_cut_checks), ("rectangles", rectangle_checks),
                        ("regular_nonbraces", regular_nonbrace_checks),
                        ("general_rectangle_bound", general_rectangle_bound_checks),
                        ("vertex_deletions", deletion_checks)):
        print(name, json.dumps(check(args.smoke), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
