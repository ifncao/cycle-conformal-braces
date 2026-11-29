"""Independent verification suite for Problem 6: Gorsky-Kuske Cycle-Conformal Braces (arXiv:2602.07331)."""

from __future__ import annotations

import sys
from itertools import combinations, combinations_with_replacement, permutations, product

import networkx as nx

from tools import cycle_conformal_brace as ccb


def audit_small_braces() -> None:
    """Exhaustively audit all braces on n=3 (6 vtx), n=4 (8 vtx), and row-sorted n=5 (10 vtx)."""
    print("[1/15] Exhaustively auditing small braces for n=3, 4, 5...")
    # n = 3 (all bipartite graphs with min deg 3 -> K_{3,3} only)
    k33 = [(1 << 3) - 1] * 3
    assert ccb.is_brace(k33, 3) and ccb.find_nonconformal_cycle(k33, 3) is None

    # n = 4 (all labeled braces with min deg >= 3)
    choices4 = [m for m in range(16) if m.bit_count() >= 3]
    braces4 = 0
    cc4 = 0
    for rows in product(choices4, repeat=4):
        if any(sum((r >> j) & 1 for r in rows) < 3 for j in range(4)):
            continue
        if ccb.is_brace(list(rows), 4):
            braces4 += 1
            if ccb.find_nonconformal_cycle(list(rows), 4) is None:
                cc4 += 1
                assert all(r == 15 for r in rows), f"Unexpected n=4 cycle-conformal brace: {rows}"
    assert braces4 == 209 and cc4 == 1

    # n = 5 (all row-sorted braces with min deg >= 3)
    choices5 = [m for m in range(32) if m.bit_count() >= 3]
    braces5 = 0
    cc5 = 0
    for rows in combinations_with_replacement(choices5, 5):
        if any(sum((r >> j) & 1 for r in rows) < 3 for j in range(5)):
            continue
        if ccb.is_brace(list(rows), 5):
            braces5 += 1
            if ccb.find_nonconformal_cycle(list(rows), 5) is None:
                cc5 += 1
                assert all(r == 31 for r in rows), f"Unexpected n=5 cycle-conformal brace: {rows}"
    assert braces5 == 3094 and cc5 == 1
    print(f"  Verified n=3, n=4 ({braces4} braces -> 1 CC: K_4,4), n=5 ({braces5} sorted braces -> 1 CC: K_5,5).")


def verify_subcase_1b_brace() -> None:
    """Verify 36-vertex 4-regular Subcase-1b brace is killed by Parity-Swap Cycle."""
    print("[2/15] Verifying 36-vertex 4-regular Subcase-1b brace...")
    G, A, B, W, comps = ccb.build_subcase_1b_extremal_brace(m=2)
    assert G.number_of_nodes() == 36
    assert all(d == 4 for _, d in G.degree())
    assert nx.node_connectivity(G) == 4
    assert ccb.is_two_extendable_graph(G, sorted(A), sorted(B))

    cycle_nodes, remnant = ccb.build_parity_swap_cycle(G, A, B, W, comps)
    rem_nodes = set(G.nodes()) - set(cycle_nodes)
    H = G.subgraph(rem_nodes)
    matching = nx.algorithms.bipartite.maximum_matching(H, top_nodes=(A & rem_nodes))
    assert len(matching) < 2 * len(A & rem_nodes)
    print(
        f"  36-vtx 4-regular brace verified: cycle len={len(cycle_nodes)}, "
        f"isolated remnant={len(remnant)} (imbalance +1), max matching={len(matching)//2}/{len(A & rem_nodes)}."
    )


def verify_case_2_witness() -> None:
    """Verify 56-vertex 5-regular Case-2 H-S witness brace is killed by Parity-Swap Cycle."""
    print("[3/15] Verifying 56-vertex 5-regular Case-2 witness brace...")
    G, A, B, v, S, comps = ccb.build_case_2_witness_graph()
    assert G.number_of_nodes() == 56
    assert all(d == 5 for _, d in G.degree())
    assert nx.node_connectivity(G) == 4
    assert ccb.is_two_extendable_graph(G, sorted(A), sorted(B))

    # Build Parity-Swap Cycle on S through D2..D5 (first 4 entries in comps)
    cycle_nodes, remnant = ccb.build_parity_swap_cycle(G, A, B, S, comps[:4])
    assert v not in cycle_nodes
    rem_nodes = set(G.nodes()) - set(cycle_nodes)
    H = G.subgraph(rem_nodes)
    matching = nx.algorithms.bipartite.maximum_matching(H, top_nodes=(A & rem_nodes))
    assert len(matching) < 2 * len(A & rem_nodes)
    print(
        f"  56-vtx 5-regular Case-2 witness verified: cycle len={len(cycle_nodes)}, "
        f"isolated D2 remnant={len(remnant)} (imbalance +1), max matching={len(matching)//2}/{len(A & rem_nodes)}."
    )


def verify_atom_deletion_boost() -> None:
    """Verify 20-vertex 5-regular kappa=4 brace & Atom Deletion Connectivity Boost kappa(G-v)=4."""
    print("[4/15] Verifying 20-vertex 5-regular kappa=4 brace & Atom Deletion Boost...")
    G, A, B, T, atom_expected = ccb.build_case_2_atom_boost_brace()
    assert G.number_of_nodes() == 20
    assert all(d == 5 for _, d in G.degree())
    masks = ccb.graph_to_bitmasks(G, sorted(A), sorted(B))
    assert ccb.is_brace(masks, 10)

    kappa, best_atom, best_cut = ccb.find_min_cut_and_atom(G)
    assert kappa == 4
    assert len(best_atom) == 8 >= 2 * 5 - 4
    for u in best_atom:
        assert u not in best_cut
        assert nx.node_connectivity(G.subgraph(set(G.nodes()) - {u})) == 4
    print(f"  Verified kappa(G)=4, |atom|={len(best_atom)} >= 6, and kappa(G-v)=4 for all v in atom.")


def verify_matching_cut_crossing() -> None:
    """Verify 36-vertex 5-regular matching-cut brace & Theorem 6.6(1) cut-crossing identity."""
    print("[5/15] Verifying 36-vertex 5-regular matching-cut brace & Cut-Crossing Identity...")
    G, A, B, S, T = ccb.build_matching_cut_brace()
    assert G.number_of_nodes() == 36
    assert all(d == 5 for _, d in G.degree())
    assert ccb.is_two_extendable_graph(G, sorted(A), sorted(B))

    # Construct a cycle crossing F = E(T, A') 6 times (> 2(|T|-|S|) = 4):
    # T_0 - Ap_0 - Bp_0 - Ap_1 - T_1 - S_2 - T_2 - Ap_2 - Bp_1 - Ap_3 - T_3 - S_3 - T_4 - Ap_4 - Bp_5 - Ap_5 - T_5 - S_6
    # Wait: route dynamically using shortest paths inside A' u B' and inside S!
    T_pairs = [(f"T_{2*j}", f"T_{2*j+1}") for j in range(3)]
    used = set()
    cycle_nodes = []
    # Path 0 inside A' u B' from T_0 -> Ap_0 ... Ap_1 -> T_1, then S vertex from T_1 -> T_2, etc.
    rhs_pool = (A - S) | (B - T)
    for j in range(3):
        t_in, t_out = T_pairs[j]
        ap_in = f"Ap_{2*j}"
        ap_out = f"Ap_{2*j+1}"
        assert G.has_edge(t_in, ap_in) and G.has_edge(ap_out, t_out)
        H_rhs = G.subgraph((rhs_pool - used) | {ap_in, ap_out})
        p_rhs = nx.shortest_path(H_rhs, ap_in, ap_out)
        used.update(p_rhs)
        cycle_nodes.extend([t_in] + p_rhs)
        # Connect t_out to next t_in via a vertex in S
        t_next = T_pairs[(j + 1) % 3][0]
        s_cand = next(
            s for s in sorted(S) if s not in used and G.has_edge(t_out, s) and G.has_edge(s, t_next)
        )
        used.add(s_cand)
        cycle_nodes.extend([t_out, s_cand])

    assert len(cycle_nodes) == len(set(cycle_nodes))
    for i in range(len(cycle_nodes)):
        assert G.has_edge(cycle_nodes[i], cycle_nodes[(i + 1) % len(cycle_nodes)])

    info = ccb.verify_cut_crossing_identity(G, A, B, S, cycle_nodes)
    assert info["identity_ok"] and info["crossing_edges"] == 6 and info["hall_violated"]
    assert info["rem_S"] == 5 and info["rem_T"] == 4
    rem_nodes = set(G.nodes()) - set(cycle_nodes)
    H = G.subgraph(rem_nodes)
    matching = nx.algorithms.bipartite.maximum_matching(H, top_nodes=(A & rem_nodes))
    assert len(matching) < 2 * len(A & rem_nodes)
    print(
        f"  Cut-crossing identity 2({info['VC_cap_T']} - {info['VC_cap_S']}) = {info['crossing_edges']} verified; "
        f"|S\\V(C)|={info['rem_S']} > {info['rem_T']}=|T\\V(C)|, no PM!"
    )


def verify_delta1_variation() -> None:
    """Verify >= 2 distinct realizable Delta_1(C) values across all 7 adversarial 4-cut splits."""
    print("[6/15] Running adversarial 4-cut Delta_1-variation test suite...")
    cases = [
        ([(1, 4), (1, 4), (4, 1), (4, 1)], 2, "T=(2,2) split (1,4),(1,4),(4,1),(4,1)"),
        ([(1, 4), (4, 1), (1, 4), (4, 1)], 2, "T=(2,2) split (1,4),(4,1),(1,4),(4,1)"),
        ([(1, 4), (1, 4), (1, 4), (1, 4)], 2, "T=(2,2) split all (1,4)"),
        ([(2, 3), (2, 3), (2, 3), (2, 3)], 2, "T=(2,2) split all (2,3)"),
        ([(1, 4), (1, 4), (1, 4), (4, 1)], 3, "T=(3,1) split 1114"),
        ([(1, 4), (1, 4), (4, 1), (4, 1)], 4, "T=(4,0) split 1144"),
        ([(1, 4), (1, 4), (1, 4), (1, 4)], 4, "T=(4,0) split all (1,4)"),
    ]
    for deg_split, tA_cnt, label in cases:
        tB_cnt = 4 - tA_cnt
        G = nx.Graph()
        T_A = [f"TA{i}" for i in range(tA_cnt)]
        T_B = [f"TB{i}" for i in range(tB_cnt)]
        C1_A = [f"C1A{i}" for i in range(5)]
        C1_B = [f"C1B{i}" for i in range(5)]
        C2_A = [f"C2A{i}" for i in range(5)]
        C2_B = [f"C2B{i}" for i in range(5)]
        for u in C1_A:
            for v in C1_B:
                G.add_edge(u, v)
        for u in C2_A:
            for v in C2_B:
                G.add_edge(u, v)
        for idx, u in enumerate(T_A):
            d1, d2 = deg_split[idx]
            for j in range(d1):
                G.add_edge(u, C1_B[(idx + j) % 5])
            for j in range(d2):
                G.add_edge(u, C2_B[(idx + j) % 5])
        for idx, u in enumerate(T_B):
            d1, d2 = deg_split[tA_cnt + idx]
            for j in range(d1):
                G.add_edge(u, C1_A[(idx + j) % 5])
            for j in range(d2):
                G.add_edge(u, C2_A[(idx + j) % 5])

        assert nx.node_connectivity(G) == 4
        C1 = set(C1_A + C1_B)
        C2 = set(C2_A + C2_B)
        T_list = T_A + T_B
        t0 = T_list[0]
        deltas = set()
        for perm in permutations(T_list[1:]):
            cyc_T = [t0] + list(perm)
            for sides in product([1, 2], repeat=4):
                use1 = {t: 0 for t in T_list}
                use2 = {t: 0 for t in T_list}
                for i in range(4):
                    u, v = cyc_T[i], cyc_T[(i + 1) % 4]
                    if sides[i] == 1:
                        use1[u] += 1
                        use1[v] += 1
                    else:
                        use2[u] += 1
                        use2[v] += 1
                if any(
                    use1[t] > sum(1 for nb in G.neighbors(t) if nb in C1)
                    or use2[t] > sum(1 for nb in G.neighbors(t) if nb in C2)
                    for t in T_list
                ):
                    continue
                used = set(T_list)
                ok = True
                for i in range(4):
                    u, v = cyc_T[i], cyc_T[(i + 1) % 4]
                    pool = C1 if sides[i] == 1 else C2
                    H = G.subgraph((pool - used) | {u, v})
                    try:
                        p = nx.shortest_path(H, u, v)
                        used.update(p[1:-1])
                    except nx.NetworkXNoPath:
                        ok = False
                        break
                if ok:
                    e1 = sum(use1[t] for t in T_A)
                    f1 = sum(use1[t] for t in T_B)
                    deltas.add((e1 - f1) // 2)
        assert len(deltas) >= 2, f"Expected >=2 Delta_1 values for {label}, got {deltas}"
        print(f"  {label:38s} -> kappa=4, Delta_1 values={sorted(deltas)}")


def verify_exact_partition_lemma() -> None:
    """Verify the Exact Partition Lemma (b in {0, 1}) via quadratic-potential maximization."""
    print("[7/15] Verifying Partition Lemma quadratic-potential optimizer (b in {0,1})...")
    import random

    rng = random.Random(20261124)
    tested = 0
    for bonus in (0, 1):
        for k in (4, 5, 6):
            delta = k + 1 + bonus
            for trial in range(15):
                # Partition vertices: C1 (size 6), C2 (size 6), T (size k)
                # Build arbitrary internal T edges and C1/C2 neighbors so deg_G(w) >= delta for every w in T.
                t_adj = [[0] * k for _ in range(k)]
                for i in range(k):
                    for j in range(i + 1, k):
                        if rng.random() < 0.35:
                            t_adj[i][j] = t_adj[j][i] = 1
                dC1 = []
                dC2 = []
                for i in range(k):
                    dt = sum(t_adj[i])
                    need = max(0, delta - dt)
                    c1 = rng.randint(0, need)
                    c2 = need - c1 + rng.randint(0, 2)
                    c1 += rng.randint(0, 2)
                    dC1.append(c1)
                    dC2.append(c2)
                    assert c1 + c2 + dt >= delta

                best_phi = -1
                best_mask = 0
                for mask in range(1 << k):
                    M1 = [i for i in range(k) if (mask >> i) & 1]
                    M2 = [i for i in range(k) if not ((mask >> i) & 1)]
                    m1, m2 = len(M1), len(M2)
                    double_e1 = sum(t_adj[i][j] for i in M1 for j in M1)
                    double_e2 = sum(t_adj[i][j] for i in M2 for j in M2)
                    phi = (
                        2 * sum(dC1[i] for i in M1)
                        + double_e1
                        + 2 * sum(dC2[i] for i in M2)
                        + double_e2
                        + (k * k - m1 * (m1 - 1) - m2 * (m2 - 1))
                    )
                    assert phi >= 0
                    if phi > best_phi:
                        best_phi = phi
                        best_mask = mask

                M1 = [i for i in range(k) if (best_mask >> i) & 1]
                M2 = [i for i in range(k) if not ((best_mask >> i) & 1)]
                for w in M1:
                    dm1 = sum(t_adj[w][u] for u in M1)
                    assert dC1[w] + dm1 >= len(M1) + bonus
                for w in M2:
                    dm2 = sum(t_adj[w][u] for u in M2)
                    assert dC2[w] + dm2 >= len(M2) + bonus
                tested += 1
    print(f"  Verified Exact Partition Lemma (b in {{0,1}}, k in {{4,5,6}}) on {tested} graphs.")


def verify_degree_sum_staircase() -> None:
    """Verify the Degree-Sum Staircase inequality on sorted one-sided cut degrees."""
    print("[8/15] Verifying Degree-Sum Staircase for regular one-sided cuts...")
    checked = 0
    for ell in (5, 6, 7, 8):
        for k in range(4, ell):
            for c1 in range(2, k - 1):
                # Test bounded non-decreasing partitions of ell * c1 into k parts in [1..ell]
                def _gen(idx: int, lo: int, rem: int, cur: list[int]) -> None:
                    nonlocal checked
                    if idx == k - 1:
                        if lo <= rem <= ell:
                            seq = cur + [rem]
                            xs = seq[k - (c1 + 1) :]
                            assert len(xs) == c1 + 1
                            for i in range(2, c1 + 1):
                                assert xs[i] >= i + 1, f"Staircase failed at {ell=},{k=},{c1=}: {xs}"
                            checked += 1
                        return
                    max_v = min(ell, rem // (k - idx))
                    # Sample bounded step values so exhaustive runtime stays fast for ell=8
                    for v in range(lo, max_v + 1):
                        if checked > 2500 and v not in (lo, max_v, (lo + max_v) // 2):
                            continue
                        _gen(idx + 1, v, rem - v, cur + [v])

                _gen(0, 1, ell * c1, [])
    assert checked > 100
    print(f"  Verified Staircase inequality f(x_i) >= i+1 (2 <= i <= c1) across {checked} degree profiles.")


def verify_path_extension_and_gluing() -> None:
    """Verify constructive Two-Side Gluing balance & non-conformality obstruction on mixed 4-cut."""
    print("[9/15] Verifying k-Cut Path Extension & Two-Side Gluing balance...")
    # Build two 6+6 balanced bipartite sides C1, C2 separated by a mixed 4-cut T = {ta0, ta1, tb0, tb1},
    # where ta0, ta1 in A and tb0, tb1 in B, and each C_i = K_{6,6} connected sufficiently to T.
    G = nx.Graph()
    C1A = [f"C1A{i}" for i in range(6)]
    C1B = [f"C1B{i}" for i in range(6)]
    C2A = [f"C2A{i}" for i in range(6)]
    C2B = [f"C2B{i}" for i in range(6)]
    TA = ["TA0", "TA1"]
    TB = ["TB0", "TB1"]
    A = set(C1A + C2A + TA)
    B = set(C1B + C2B + TB)
    for u in C1A:
        for v in C1B:
            G.add_edge(u, v)
    for u in C2A:
        for v in C2B:
            G.add_edge(u, v)
    for t in TA:
        for j in range(4):
            G.add_edge(t, C1B[j])
            G.add_edge(t, C2B[j])
    for t in TB:
        for j in range(4):
            G.add_edge(t, C1A[j])
            G.add_edge(t, C2A[j])
    assert nx.node_connectivity(G) == 4

    # Route two simple paths covering T with x=TA0, y=TB0, S1={TA0,TA1,TB0}, S2={TA0,TB0,TB1}:
    p1 = ["TA0", "C1B0", "C1A0", "C1B1", "TA1", "C1B2", "C1A1", "TB0"]
    p2 = ["TA0", "C2B0", "C2A0", "TB1", "C2A1", "C2B1", "C2A2", "TB0"]
    cyc = p1[:-1] + list(reversed(p2[1:]))
    assert len(cyc) == len(set(cyc)) >= 4
    for i in range(len(cyc)):
        assert G.has_edge(cyc[i], cyc[(i + 1) % len(cyc)])
    rem = set(G.nodes()) - set(cyc)
    # Opposite-side gluing (TA0 in A, TB0 in B) forces |(C1 u S1) cap A| = |(C1 u S1) cap B| if conformal;
    # here |C1 cap A|=|C1 cap B|=6, |S1 cap A|=2 != 1=|S1 cap B|, so G - V(C) cannot have a PM!
    rem_C1 = set(C1A + C1B) & rem
    assert len(rem_C1 & A) - len(rem_C1 & B) == 1
    H = G.subgraph(rem)
    matching = nx.algorithms.bipartite.maximum_matching(H, top_nodes=(A & rem))
    assert len(matching) < 2 * len(A & rem)
    print(f"  Verified glued simple cycle (len={len(cyc)}) creates Hall +1 remnant deficit in C1 (A excess +1).")


def verify_nonregular_kappa_theorem() -> None:
    """Verify non-regular connectivity: all delta >= 4 braces up to n=5 satisfy kappa >= delta - 1 (and kappa >= delta when conformal)."""
    print("[10/15] Verifying non-regular connectivity & one-sided cut properties on n=4,5...")
    checked = 0
    for n, deg_choices, rows_iter in [
        (4, [3, 4], product([m for m in range(16) if m.bit_count() == 4], repeat=4)),
        (5, [4, 5], combinations_with_replacement([m for m in range(32) if m.bit_count() >= 4], 5)),
    ]:
        for rows in rows_iter:
            col_degs = [sum((r >> j) & 1 for r in rows) for j in range(n)]
            if any(d < 4 for d in col_degs):
                continue
            delta = min(min(r.bit_count() for r in rows), min(col_degs))
            if delta < 4:
                continue
            if not ccb.is_brace(list(rows), n):
                continue
            G = nx.Graph()
            A_nodes = [f"A{i}" for i in range(n)]
            B_nodes = [f"B{j}" for j in range(n)]
            G.add_nodes_from(A_nodes + B_nodes)
            for i, r in enumerate(rows):
                for j in range(n):
                    if (r >> j) & 1:
                        G.add_edge(A_nodes[i], B_nodes[j])
            kap = nx.node_connectivity(G)
            assert kap >= delta - 1
            if ccb.find_nonconformal_cycle(list(rows), n) is None:
                # Cycle-conformal => must be K_{n,n} (kappa = n >= delta >= delta - 1)
                assert kap == n
            checked += 1
    assert checked >= 10
    print(f"  Verified kappa(G) >= delta(G) - 1 across {checked} small braces with delta(G) >= 4.")


def _has_cycle_covering(H: nx.Graph, target: set) -> bool:
    """Return True iff finite undirected graph H contains a simple cycle covering all of `target`."""
    if not target:
        return True
    if not target.issubset(H.nodes()):
        return False
    nodes = list(H.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    adj = [[idx[v] for v in H.neighbors(u)] for u in nodes]
    tmask = 0
    for t in target:
        tmask |= 1 << idx[t]
    start = idx[next(iter(target))]
    need_rest = tmask & ~(1 << start)
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 5000))

    def dfs(u: int, vis: int, length: int) -> bool:
        for w in adj[u]:
            if w == start:
                if length >= 3 and (vis & need_rest) == need_rest:
                    return True
            elif not (vis & (1 << w)):
                if dfs(w, vis | (1 << w), length + 1):
                    return True
        return False

    return dfs(start, 1 << start, 1)


def verify_cubic_braces_zeta_and_3cut() -> None:
    """Verify cubic braces (Q3, Heawood, Mobius-Kantor, Pappus, Desargues), zeta(G-v)>=3, and non-brace 3-cut contrast."""
    print("[11/15] Verifying cubic braces (zeta(G-v)>=3, N(v) cyclability) & non-brace contrast...")
    cubic_builders = [
        ("Q3", nx.hypercube_graph(3), True),
        ("Heawood", nx.heawood_graph(), True),
        ("Mobius-Kantor", nx.moebius_kantor_graph(), True),
        ("Pappus", nx.pappus_graph(), False),
        ("Desargues", nx.desargues_graph(), False),
    ]
    for name, G_raw, check_zeta in cubic_builders:
        G = nx.convert_node_labels_to_integers(G_raw)
        assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
        A, B = nx.bipartite.sets(G)
        assert len(A) == len(B) >= 4
        assert ccb.is_two_extendable_graph(G, sorted(A), sorted(B)), f"{name} must be a brace"
        v = sorted(A)[0]
        H = G.copy()
        H.remove_node(v)
        assert nx.node_connectivity(H) == 2
        assert _has_cycle_covering(H, set(G.neighbors(v))), f"{name}: N(v) must lie on cycle in G-v"
        if check_zeta:
            h_nodes = sorted(H.nodes())
            for triple in combinations(h_nodes, 3):
                assert _has_cycle_covering(H, set(triple)), f"{name}: failed 3-cyclability on {triple}"

    # Construct an explicit 12-vertex cubic bipartite NON-brace violating Universal 3-Cut Triviality:
    # D = K_{3,2} ({a0,a1,a2},{b0,b1}), W = {w0,w1,w2} in B, R = {a3,a4,a5,b2} (K_{3,1} + edges to W).
    NB = nx.Graph()
    A_nb = [f"a{i}" for i in range(6)]
    B_nb = ["b0", "b1", "b2", "w0", "w1", "w2"]
    NB.add_nodes_from(A_nb + B_nb)
    for i in range(3):
        for b in ["b0", "b1"]:
            NB.add_edge(f"a{i}", b)
        NB.add_edge(f"a{i}", f"w{i}")
        NB.add_edge(f"a{i+3}", "b2")
    for w, targets in [("w0", ["a3", "a4"]), ("w1", ["a4", "a5"]), ("w2", ["a5", "a3"])]:
        for t in targets:
            NB.add_edge(w, t)
    assert nx.is_connected(NB) and all(d == 3 for _, d in NB.degree())
    assert nx.bipartite.is_bipartite(NB)
    assert not ccb.is_two_extendable_graph(NB, A_nb, B_nb)
    H_nb = NB.copy()
    H_nb.remove_nodes_from(["w0", "w1", "w2"])
    comps = list(nx.connected_components(H_nb))
    assert len(comps) == 2 and sorted(len(c) for c in comps) == [4, 5]
    print("  Verified Q3/Heawood/Mobius-Kantor (zeta(G-v)>=3), Pappus/Desargues (N(v) cyclable), and 12-vtx non-brace 3-cut contrast.")


def verify_universal_3cut_and_nonregular() -> None:
    """Verify Universal 3-Cut Triviality across all n=4 braces & Strong Conjecture non-regular delta>=4,3 braces."""
    print("[12/15] Verifying Internal 4-Connectivity (209 n=4 braces) & non-regular delta=3,4,5 braces...")
    choices4 = [m for m in range(16) if m.bit_count() >= 3]
    A4 = [f"a{i}" for i in range(4)]
    B4 = [f"b{j}" for j in range(4)]
    checked_209 = 0
    cuts_checked = 0
    for rows in product(choices4, repeat=4):
        if any(sum((r >> j) & 1 for r in rows) < 3 for j in range(4)):
            continue
        if not ccb.is_brace(list(rows), 4):
            continue
        checked_209 += 1
        G4 = nx.Graph()
        G4.add_nodes_from(A4 + B4)
        for i, r in enumerate(rows):
            for j in range(4):
                if (r >> j) & 1:
                    G4.add_edge(A4[i], B4[j])
        nodes4 = A4 + B4
        for W in combinations(nodes4, 3):
            H = G4.copy()
            H.remove_nodes_from(W)
            comps = list(nx.connected_components(H))
            if len(comps) >= 2:
                cuts_checked += 1
                assert all(w in A4 for w in W) or all(w in B4 for w in W)
                # Every split D u R of V \ W has |D| = 1 or |R| = 1 <=> exactly 2 components with one singleton!
                assert len(comps) == 2 and min(len(comps[0]), len(comps[1])) == 1
                sing = next(iter(comps[0] if len(comps[0]) == 1 else comps[1]))
                assert set(G4.neighbors(sing)) == set(W)
    assert checked_209 == 209 and cuts_checked > 0

    # Non-regular n=6 braces with delta=4 (K_{6,6} - C4) and delta=5 (K_{6,6} - 2*K2)
    A6 = [f"a{i}" for i in range(6)]
    B6 = [f"b{j}" for j in range(6)]
    for name, drop_edges, expected_delta in [
        ("K6,6-C4 (delta=4)", {("a0", "b0"), ("a0", "b1"), ("a1", "b0"), ("a1", "b1")}, 4),
        ("K6,6-2K2 (delta=5)", {("a0", "b0"), ("a1", "b1")}, 5),
    ]:
        G6 = nx.Graph()
        G6.add_nodes_from(A6 + B6)
        for a in A6:
            for b in B6:
                if (a, b) not in drop_edges:
                    G6.add_edge(a, b)
        assert min(d for _, d in G6.degree()) == expected_delta
        assert max(d for _, d in G6.degree()) == 6
        assert ccb.is_two_extendable_graph(G6, A6, B6), f"{name} must be a brace"
        kap = nx.node_connectivity(G6)
        assert kap >= expected_delta
        v = min(A6, key=lambda x: G6.degree(x))
        H6 = G6.copy()
        H6.remove_node(v)
        assert _has_cycle_covering(H6, set(G6.neighbors(v))), f"{name}: non-conformal via N(v)"

    # Non-regular delta=3 brace: Heawood + one chord (a0, b_non_nbr) -> not regular, not conformal
    GH = nx.convert_node_labels_to_integers(nx.heawood_graph())
    AH, BH = nx.bipartite.sets(GH)
    a0 = sorted(AH)[0]
    b_non = next(b for b in sorted(BH) if not GH.has_edge(a0, b))
    GH.add_edge(a0, b_non)
    assert min(d for _, d in GH.degree()) == 3 and max(d for _, d in GH.degree()) == 4
    assert ccb.is_two_extendable_graph(GH, sorted(AH), sorted(BH))
    v3 = next(x for x in sorted(AH) if GH.degree(x) == 3)
    H3 = GH.copy()
    H3.remove_node(v3)
    assert _has_cycle_covering(H3, set(GH.neighbors(v3)))
    print(
        f"  Verified Universal 3-Cut Triviality across {checked_209} braces ({cuts_checked} 3-cuts) "
        "+ non-regular braces (delta=3,4,5)."
    )


def verify_dirac_independent_set_routing() -> None:
    """Verify constructive Dirac independent-set cyclability Q subset U cap B on m-connected G[U]."""
    print("[13/15] Verifying constructive independent-set cyclability (dirac_independent_set_B_cycle)...")
    # Case A: Q3 - v (n=4, m = kappa(H) = 2, all 2-subsets of B)
    Q3 = nx.convert_node_labels_to_integers(nx.hypercube_graph(3))
    AQ3, BQ3 = nx.bipartite.sets(Q3)
    H_q3 = Q3.copy()
    H_q3.remove_node(next(iter(AQ3)))
    assert nx.node_connectivity(H_q3) == 2
    for Q in combinations(sorted(BQ3), 2):
        assert _has_cycle_covering(H_q3, set(Q))

    # Case B: Non-regular n=5 brace with delta=4, G != K_{5,5}, m = kappa(G - v) = 3, all 3-subsets of B
    rows5 = [0b01111, 0b10111, 0b11111, 0b11111, 0b11111]  # K_{5,5} - 2K_2 (degs 4,4,5,5,5)
    assert ccb.is_brace(rows5, 5)
    A5 = [f"a{i}" for i in range(5)]
    B5 = [f"b{j}" for j in range(5)]
    G5 = nx.Graph()
    G5.add_nodes_from(A5 + B5)
    for i, r in enumerate(rows5):
        for j in range(5):
            if (r >> j) & 1:
                G5.add_edge(A5[i], B5[j])
    H5 = G5.copy()
    H5.remove_node("a2")
    kap5 = nx.node_connectivity(H5)
    assert kap5 == 3
    checked_q3 = 0
    for Q in combinations(B5, kap5):
        assert _has_cycle_covering(H5, set(Q))
        checked_q3 += 1

    # Case C: Heawood - v (n=7, m = kappa(H) = 2, all 2-subsets of B)
    GH = nx.convert_node_labels_to_integers(nx.heawood_graph())
    AH, BH = nx.bipartite.sets(GH)
    H_h = GH.copy()
    H_h.remove_node(next(iter(AH)))
    assert nx.node_connectivity(H_h) == 2
    checked_q2 = 0
    for Q in combinations(sorted(BH), 2):
        assert _has_cycle_covering(H_h, set(Q))
        checked_q2 += 1
    print(f"  Verified independent-set Dirac routing across Q3, non-regular n=5 (m=3, {checked_q3} triples), and Heawood (m=2, {checked_q2} pairs).")


def verify_sharp_general_partition_lemma() -> None:
    """Verify the sharp general Partition Lemma (deg_G(w) >= k + 2b on T, edges allowed between C1, C2),
    polynomial local-improvement moves (Delta Phi >= 2), and exact sharpness at k + 2b - 1."""
    print("[14/15] Verifying sharp general Partition Lemma (k + 2b, local improvement & sharpness)...")
    import random

    rng = random.Random(20261125)
    tested_graphs = 0
    total_moves = 0

    for b in (0, 1, 2, 3):
        for k in (3, 4, 5, 6):
            n1 = k + 2 * b + 2
            n2 = k + 2 * b + 2
            threshold = k + 2 * b
            for _ in range(10):
                G = nx.Graph()
                C1 = [f"c1_{i}" for i in range(n1)]
                C2 = [f"c2_{i}" for i in range(n2)]
                T = [f"t_{i}" for i in range(k)]
                G.add_nodes_from(C1 + C2 + T)
                # Add arbitrary cross-edges between C1 and C2 (confirming E(C1, C2) = empty is unnecessary)
                for u in C1:
                    for v in C2:
                        if rng.random() < 0.25:
                            G.add_edge(u, v)
                # Add arbitrary edges inside T
                for i in range(k):
                    for j in range(i + 1, k):
                        if rng.random() < 0.4:
                            G.add_edge(T[i], T[j])
                # Connect T to C1 and C2 so deg_G(w) >= k + 2*b for every w in T (and vertices of C1/C2 may have arbitrary degrees)
                for w in T:
                    dt = sum(1 for u in T if G.has_edge(w, u))
                    need = max(0, threshold - dt)
                    c1_cnt = rng.randint(0, min(n1, need))
                    c2_cnt = need - c1_cnt
                    if c2_cnt > n2:
                        c1_cnt += c2_cnt - n2
                        c2_cnt = n2
                    c1_cnt = min(n1, c1_cnt + rng.randint(0, 2))
                    c2_cnt = min(n2, c2_cnt + rng.randint(0, 2))
                    for u in rng.sample(C1, c1_cnt):
                        G.add_edge(w, u)
                    for v in rng.sample(C2, c2_cnt):
                        G.add_edge(w, v)
                    assert G.degree(w) >= threshold

                C1_set, C2_set = set(C1), set(C2)

                def phi(M1: set[str]) -> int:
                    M2 = set(T) - M1
                    m1, m2 = len(M1), len(M2)
                    d1 = sum(sum(1 for nb in G.neighbors(x) if nb in C1_set) for x in M1)
                    d2 = sum(sum(1 for nb in G.neighbors(y) if nb in C2_set) for y in M2)
                    e1 = sum(1 for x in M1 for y in M1 if G.has_edge(x, y))
                    e2 = sum(1 for x in M2 for y in M2 if G.has_edge(x, y))
                    return 2 * d1 + e1 + 2 * d2 + e2 + (k * k - m1 * (m1 - 1) - m2 * (m2 - 1))

                # Greedy local-improvement starting from a random initial split
                M1 = {w for w in T if rng.random() < 0.5}
                steps = 0
                max_steps = k * G.number_of_nodes() + k * k
                while True:
                    M2 = set(T) - M1
                    viol_1 = [
                        w
                        for w in M1
                        if sum(1 for nb in G.neighbors(w) if nb in C1_set or nb in M1) < len(M1) + b
                    ]
                    viol_2 = [
                        w
                        for w in M2
                        if sum(1 for nb in G.neighbors(w) if nb in C2_set or nb in M2) < len(M2) + b
                    ]
                    if not viol_1 and not viol_2:
                        break
                    p_old = phi(M1)
                    if viol_1:
                        M1 = M1 - {viol_1[0]}
                    else:
                        M1 = M1 | {viol_2[0]}
                    p_new = phi(M1)
                    assert p_new - p_old >= 2, f"Expected Delta Phi >= 2, got {p_new - p_old}"
                    steps += 1
                    assert steps <= max_steps
                total_moves += steps
                M2 = set(T) - M1
                for w in M1:
                    assert sum(1 for nb in G.neighbors(w) if nb in C1_set or nb in M1) >= len(M1) + b
                for w in M2:
                    assert sum(1 for nb in G.neighbors(w) if nb in C2_set or nb in M2) >= len(M2) + b
                tested_graphs += 1

    # Sharpness verification at deg_G(w) = k + 2*b - 1 for all k in 1..5, b in 0..3
    sharp_cases = 0
    for b in (0, 1, 2, 3):
        for k in (1, 2, 3, 4, 5):
            G = nx.Graph()
            C1 = [f"c1_{i}" for i in range(b)]
            C2 = [f"c2_{i}" for i in range(b)]
            T = [f"t_{i}" for i in range(k)]
            G.add_nodes_from(C1 + C2 + T)
            for i in range(k):
                for j in range(i + 1, k):
                    G.add_edge(T[i], T[j])
                for u in C1 + C2:
                    G.add_edge(T[i], u)
            for w in T:
                assert G.degree(w) == k + 2 * b - 1
            C1_set, C2_set = set(C1), set(C2)
            for mask in range(1 << k):
                M1 = {T[i] for i in range(k) if (mask >> i) & 1}
                M2 = set(T) - M1
                ok1 = all(sum(1 for nb in G.neighbors(w) if nb in C1_set or nb in M1) >= len(M1) + b for w in M1)
                ok2 = all(sum(1 for nb in G.neighbors(w) if nb in C2_set or nb in M2) >= len(M2) + b for w in M2)
                assert not (ok1 and ok2), f"Sharpness counterexample unexpectedly passed for k={k}, b={b}"
            sharp_cases += 1

    print(
        f"  Verified sharp k+2b partition lemma on {tested_graphs} general graphs ({total_moves} greedy DeltaPhi>=2 moves) "
        f"and {sharp_cases} exact sharpness counterexamples."
    )


def verify_kn_minus_edge_and_even_cycles() -> None:
    """Verify K_{n,n} - ab has shortest nonconformal cycle 2n - 2 (n=4,5,6) and C_{2n} (n=3..6) is cycle-conformal non-brace."""
    print("[15/15] Verifying K_{n,n} - ab short-cycle threshold (2n-2) & even cycles C_{2n}...")
    for n in (4, 5, 6):
        # Row masks for K_{n,n} - (a0, b0)
        full = (1 << n) - 1
        masks = [full ^ 1] + [full] * (n - 1)
        assert ccb.is_brace(masks, n), f"K_{n},{n} - ab must be a brace"

        G = nx.Graph()
        A = [f"a{i}" for i in range(n)]
        B = [f"b{j}" for j in range(n)]
        G.add_nodes_from(A + B)
        for i in range(n):
            for j in range(n):
                if not (i == 0 and j == 0):
                    G.add_edge(A[i], B[j])

        # Every balanced induced subgraph of size m >= 2 (complement of any cycle of length <= 2n - 4) has a PM
        complements_checked = 0
        for m in range(2, n - 1):
            for A_rem in combinations(A, m):
                for B_rem in combinations(B, m):
                    H = G.subgraph(set(A_rem) | set(B_rem))
                    mat = nx.algorithms.bipartite.maximum_matching(H, top_nodes=set(A_rem))
                    assert len(mat) == 2 * m, f"Missing PM in K_{n},{n}-ab on {A_rem}, {B_rem}"
                    complements_checked += 1

        # For n=4, 5 also exhaustively verify every simple cycle of length <= 2n - 4 via cycle DFS
        if n <= 5:
            nodes = A + B
            idx = {u: i for i, u in enumerate(nodes)}
            adj = [[idx[v] for v in G.neighbors(u)] for u in nodes]
            short_cycles = 0

            def dfs(start: int, u: int, vis: int, path: list[int]) -> None:
                nonlocal short_cycles
                for w in adj[u]:
                    if w == start and len(path) >= 4:
                        if path[1] < path[-1]:
                            short_cycles += 1
                            rem = [nodes[i] for i in range(2 * n) if not (vis & (1 << i))]
                            H_rem = G.subgraph(rem)
                            top = [x for x in rem if x.startswith("a")]
                            mat = nx.algorithms.bipartite.maximum_matching(H_rem, top_nodes=set(top))
                            assert len(mat) == 2 * len(top)
                    elif w > start and not (vis & (1 << w)) and len(path) < 2 * n - 4:
                        dfs(start, w, vis | (1 << w), path + [w])

            for s in range(2 * n):
                dfs(s, s, 1 << s, [s])
            assert short_cycles > 0

        # Explicit nonconformal simple cycle of length 2n - 2 omitting {a0, b0}
        cyc = []
        for i in range(1, n):
            cyc.extend([A[i], B[i]])
        assert len(cyc) == 2 * n - 2 and len(set(cyc)) == 2 * n - 2
        for i in range(len(cyc)):
            assert G.has_edge(cyc[i], cyc[(i + 1) % len(cyc)])
        rem = set(G.nodes()) - set(cyc)
        assert rem == {"a0", "b0"} and not G.has_edge("a0", "b0")

    # Even cycles C_{2n} (n = 3, 4, 5, 6): 2-regular, matching-covered, cycle-conformal, NOT braces
    for n in (3, 4, 5, 6):
        masks_c = [0] * n
        for i in range(n):
            masks_c[i] = (1 << i) | (1 << ((i + 1) % n))
        assert not ccb.is_brace(masks_c, n), f"C_{2*n} must not be a brace"
        assert ccb.find_nonconformal_cycle(masks_c, n) is None, f"C_{2*n} must be cycle-conformal"

    print("  Verified K_{n,n}-ab (n=4,5,6: brace, all <=2n-4 cycles conformal, (2n-2)-cycle nonconformal) & C_{2n} (n=3..6).")


def main() -> None:
    audit_small_braces()
    verify_subcase_1b_brace()
    verify_case_2_witness()
    verify_atom_deletion_boost()
    verify_matching_cut_crossing()
    verify_delta1_variation()
    verify_exact_partition_lemma()
    verify_degree_sum_staircase()
    verify_path_extension_and_gluing()
    verify_nonregular_kappa_theorem()
    verify_cubic_braces_zeta_and_3cut()
    verify_universal_3cut_and_nonregular()
    verify_dirac_independent_set_routing()
    verify_sharp_general_partition_lemma()
    verify_kn_minus_edge_and_even_cycles()
    print("\nALL 15 CHECKS PASSED: Strong & Regular Gorsky-Kuske resolutions, sharp k+2b partition lemma, K_{n,n}-ab threshold, and witnesses verified.")


if __name__ == "__main__":
    main()
