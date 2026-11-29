"""Tool #6: Cycle-Conformal Brace Analyzer, Connectivity Atom Booster & Parity-Swap Engine.

Provides exact bitmask perfect-matching and brace (2-extendability) checks,
exhaustive simple-cycle non-conformality search, constructive builders for
extremal regular braces and Case-1b / Case-2 / matching-cut obstructions,
constructive Parity-Swap Cycle extraction, exact cut-crossing verification,
and minimum-cut / atom-deletion connectivity-boost analysis.
"""

from __future__ import annotations

from itertools import combinations
from typing import Dict, Iterable, List, Optional, Set, Tuple

import networkx as nx


def has_perfect_matching(
    adj_masks: List[int], n: int, used_a: int = 0, used_b: int = 0
) -> bool:
    """Return True iff the balanced bipartite subgraph avoiding (used_a, used_b) has a PM."""
    rem_a = [a for a in range(n) if not (used_a & (1 << a))]
    rem_b_mask = ((1 << n) - 1) ^ used_b
    if len(rem_a) != rem_b_mask.bit_count():
        return False
    if not rem_a:
        return True

    match_b: Dict[int, int] = {}

    def _dfs(u: int, vis: Set[int]) -> bool:
        m = adj_masks[u] & rem_b_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            if v not in vis:
                vis.add(v)
                if v not in match_b or _dfs(match_b[v], vis):
                    match_b[v] = u
                    return True
        return False

    return all(_dfs(u, set()) for u in rem_a)


def is_brace(adj_masks: List[int], n: int) -> bool:
    """Verify Hall's +2 brace condition (1 <= |S| <= n-2 => |N(S)| >= |S| + 2; or K_{2,2})."""
    if n == 2:
        return adj_masks[0] == 3 and adj_masks[1] == 3
    if n < 2:
        return False
    for s_mask in range(1, 1 << n):
        sz = s_mask.bit_count()
        if sz > n - 2:
            continue
        nb = 0
        m = s_mask
        while m:
            lsb = m & -m
            nb |= adj_masks[lsb.bit_length() - 1]
            m ^= lsb
        if nb.bit_count() < sz + 2:
            return False
    return True


def graph_to_bitmasks(G: nx.Graph, A_nodes: List, B_nodes: List) -> List[int]:
    """Convert a bipartite NetworkX graph with ordered sides (A_nodes, B_nodes) to bitmasks."""
    b_idx = {b: j for j, b in enumerate(B_nodes)}
    masks = []
    for a in A_nodes:
        mask = 0
        for nb in G.neighbors(a):
            if nb in b_idx:
                mask |= 1 << b_idx[nb]
        masks.append(mask)
    return masks


def is_two_extendable_graph(G: nx.Graph, A_nodes: List, B_nodes: List) -> bool:
    """Verify exact 2-extendability (every matching of size 2 extends to a PM) via bitmasks."""
    n = len(A_nodes)
    assert len(B_nodes) == n
    if not nx.is_connected(G):
        return False
    masks = graph_to_bitmasks(G, A_nodes, B_nodes)
    if n == 2:
        return masks[0] == 3 and masks[1] == 3
    for a1 in range(n):
        m1 = masks[a1]
        while m1:
            lsb1 = m1 & -m1
            b1 = lsb1.bit_length() - 1
            m1 ^= lsb1
            for a2 in range(a1 + 1, n):
                m2 = masks[a2] & (~lsb1)
                while m2:
                    lsb2 = m2 & -m2
                    m2 ^= lsb2
                    if not has_perfect_matching(masks, n, (1 << a1) | (1 << a2), lsb1 | lsb2):
                        return False
    return True


def find_nonconformal_cycle(
    adj_masks: List[int], n: int
) -> Optional[List[Tuple[str, int]]]:
    """Return a non-conformal even cycle [(side, idx), ...] if one exists, else None."""
    for a0 in range(n):
        bad: List[Optional[List[Tuple[str, int]]]] = [None]

        def _dfs(curr_a: int, used_a: int, used_b: int, path: List[Tuple[str, int]]) -> None:
            if bad[0] is not None:
                return
            nb_b = adj_masks[curr_a] & (~used_b)
            while nb_b:
                lsb = nb_b & -nb_b
                b = lsb.bit_length() - 1
                nb_b ^= lsb
                new_b = used_b | lsb
                if len(path) >= 2 and (adj_masks[a0] & lsb):
                    if not has_perfect_matching(adj_masks, n, used_a, new_b):
                        bad[0] = path + [("b", b)]
                        return
                for next_a in range(a0 + 1, n):
                    if not (used_a & (1 << next_a)) and (adj_masks[next_a] & lsb):
                        _dfs(
                            next_a,
                            used_a | (1 << next_a),
                            new_b,
                            path + [("b", b), ("a", next_a)],
                        )
                        if bad[0] is not None:
                            return

        _dfs(a0, 1 << a0, 0, [("a", a0)])
        if bad[0] is not None:
            return bad[0]
    return None


def build_subcase_1b_extremal_brace(
    m: int = 2,
) -> Tuple[nx.Graph, Set, Set, Set, List[Set]]:
    """Construct an ell = 2m-regular brace with balanced ell-cut W and ell components D_1..D_ell."""
    if m < 2:
        raise ValueError("Require m >= 2 (degree >= 4).")
    ell = 2 * m
    G = nx.Graph()
    A: Set = set()
    B: Set = set()
    W_A = [f"WA_{j}" for j in range(m)]
    W_B = [f"WB_{j}" for j in range(m)]
    A.update(W_A)
    B.update(W_B)
    G.add_nodes_from(W_A + W_B)

    components: List[Set] = []
    for comp_idx in range(ell):
        a_comp = [f"D{comp_idx}_A{j}" for j in range(ell)]
        b_comp = [f"D{comp_idx}_B{j}" for j in range(ell)]
        A.update(a_comp)
        B.update(b_comp)
        comp_nodes = set(a_comp) | set(b_comp)
        components.append(comp_nodes)
        for i in range(ell):
            for j in range(ell):
                # Remove matching {(i, i) : 0 <= i < m} so attaching W leaves exact ell-regularity
                if i < m and i == j:
                    continue
                G.add_edge(a_comp[i], b_comp[j])
        for j in range(m):
            G.add_edge(W_B[j], a_comp[j])
            G.add_edge(W_A[j], b_comp[j])

    W = set(W_A) | set(W_B)
    return G, A, B, W, components


def build_case_2_atom_boost_brace() -> Tuple[nx.Graph, Set, Set, Set, Set]:
    """Construct a 20-vertex 5-regular brace with kappa = 4 and atom C_1 satisfying kappa(G-v) = 4."""
    G = nx.Graph()
    T = [f"T_{j}" for j in range(4)]
    A1 = [f"A1_{i}" for i in range(3)]
    B1 = [f"B1_{j}" for j in range(5)]
    A2 = [f"A2_{i}" for i in range(3)]
    B2 = [f"B2_{j}" for j in range(5)]
    A = set(T) | set(A1) | set(A2)
    B = set(B1) | set(B2)

    for a in A1:
        for b in B1:
            G.add_edge(a, b)
    for a in A2:
        for b in B2:
            G.add_edge(a, b)

    # E(T, B1): each B1_j gets deg 2 from T; T degrees (3, 3, 2, 2); any 2 of T cover >= 4 in B1
    edges_T_B1 = [
        ("T_0", "B1_0"), ("T_0", "B1_1"), ("T_0", "B1_4"),
        ("T_1", "B1_2"), ("T_1", "B1_3"), ("T_1", "B1_4"),
        ("T_2", "B1_0"), ("T_2", "B1_2"),
        ("T_3", "B1_1"), ("T_3", "B1_3"),
    ]
    # E(T, B2): complementary degrees (2, 2, 3, 3) on T and deg 2 on each B2_j
    edges_T_B2 = [
        ("T_0", "B2_0"), ("T_0", "B2_2"),
        ("T_1", "B2_1"), ("T_1", "B2_3"),
        ("T_2", "B2_0"), ("T_2", "B2_1"), ("T_2", "B2_4"),
        ("T_3", "B2_2"), ("T_3", "B2_3"), ("T_3", "B2_4"),
    ]
    G.add_edges_from(edges_T_B1 + edges_T_B2)
    C1 = set(A1) | set(B1)
    return G, A, B, set(T), C1


def build_case_2_witness_graph() -> Tuple[nx.Graph, Set, Set, str, Set, List[Set]]:
    """Construct a 5-regular bipartite graph G with v in A, 4-cut S of G-v, and 5 components D1..D5."""
    G = nx.Graph()
    v = "v_root"
    S_A = ["SA_0", "SA_1"]
    S_B = ["SB_0", "SB_1"]
    A: Set = {v} | set(S_A)
    B: Set = set(S_B)
    G.add_nodes_from(A | B)

    # D1: |D1_A| = 5, |D1_B| = 6; K_{5,6} minus 7 edges with row-dels (2,2,1,1,1), col-dels (2,1,1,1,1,1)
    D1_A = [f"D1_A{i}" for i in range(5)]
    D1_B = [f"D1_B{j}" for j in range(6)]
    A.update(D1_A)
    B.update(D1_B)
    deleted = {(0, 0), (0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 5)}
    for i in range(5):
        for j in range(6):
            if (i, j) not in deleted:
                G.add_edge(D1_A[i], D1_B[j])
    for j in range(5):
        G.add_edge(v, D1_B[j])
    # External edges from S into D1: SB_0->D1_A0, SB_1->D1_A1, SA_0->D1_B0, SA_1->D1_B5
    G.add_edge("SB_0", D1_A[0])
    G.add_edge("SB_1", D1_A[1])
    G.add_edge("SA_0", D1_B[0])
    G.add_edge("SA_1", D1_B[5])
    D1 = set(D1_A) | set(D1_B)

    # Components D2..D5: four balanced copies of K_{5,5} - 2e, each touched by all 4 of S
    balanced_comps: List[Set] = []
    for comp_idx in range(2, 6):
        da = [f"D{comp_idx}_A{i}" for i in range(5)]
        db = [f"D{comp_idx}_B{j}" for j in range(5)]
        A.update(da)
        B.update(db)
        for i in range(5):
            for j in range(5):
                if i < 2 and i == j:
                    continue
                G.add_edge(da[i], db[j])
        G.add_edge("SB_0", da[0])
        G.add_edge("SB_1", da[1])
        G.add_edge("SA_0", db[0])
        G.add_edge("SA_1", db[1])
        balanced_comps.append(set(da) | set(db))

    return G, A, B, v, set(S_A) | set(S_B), balanced_comps + [D1]


def build_matching_cut_brace() -> Tuple[nx.Graph, Set, Set, Set, Set]:
    """Construct a 36-vertex 5-regular brace with matching cut E(T, A') (|S|=8, |T|=10, |A'|=10, |B'|=8)."""
    G = nx.Graph()
    S = [f"S_{i}" for i in range(8)]
    T = [f"T_{i}" for i in range(10)]
    Ap = [f"Ap_{i}" for i in range(10)]
    Bp = [f"Bp_{i}" for i in range(8)]
    A = set(S) | set(Ap)
    B = set(T) | set(Bp)

    # Matching F = E(T, Ap)
    for i in range(10):
        G.add_edge(T[i], Ap[i])

    # E(S, T): 8 vertices in S of degree 5, 10 vertices in T of degree 4 (using 8 distinct 5-subsets)
    blocks_s_to_t = [
        [0, 1, 2, 3, 4],
        [5, 6, 7, 8, 9],
        [0, 1, 2, 5, 6],
        [3, 4, 7, 8, 9],
        [0, 3, 5, 7, 9],
        [1, 2, 4, 6, 8],
        [0, 4, 6, 7, 8],
        [1, 2, 3, 5, 9],
    ]
    for s_idx, t_list in enumerate(blocks_s_to_t):
        for t_idx in t_list:
            G.add_edge(S[s_idx], T[t_idx])

    # Symmetric E(Bp, Ap): 8 vertices in Bp of degree 5, 10 vertices in Ap of degree 4
    for bp_idx, ap_list in enumerate(blocks_s_to_t):
        for ap_idx in ap_list:
            G.add_edge(Bp[bp_idx], Ap[ap_idx])

    return G, A, B, set(S), set(T)


def build_parity_swap_cycle(
    G: nx.Graph, A: Set, B: Set, W: Set, balanced_components: List[Set]
) -> Tuple[List, Set]:
    """Construct Lemma 6.4's Parity-Swap Cycle C containing W across |W| balanced components.

    Orders W = [z_0, ..., z_{k-1}] so z_0, z_1 in W cap A, routes each chord (z_j, z_{j+1})
    as a shortest simple path inside D_j (D_0 = balanced_components[0]), and returns (C, remnant_D0).
    """
    W_A = sorted(W & A)
    W_B = sorted(W & B)
    if len(W_A) < 2 or len(W_B) < 2:
        raise ValueError("Require |W cap A| >= 2 and |W cap B| >= 2 for Parity-Swap Cycle.")

    k = len(W)
    if len(balanced_components) < k:
        raise ValueError(f"Need at least {k} balanced components, got {len(balanced_components)}.")

    # Place z_0, z_1 in W_A, remaining vertices in arbitrary cyclic order
    ordered_W = [W_A[0], W_A[1]] + W_A[2:] + W_B
    D_use = balanced_components[:k]

    cycle_nodes: List = []
    for idx in range(k):
        u = ordered_W[idx]
        w_next = ordered_W[(idx + 1) % k]
        comp = D_use[idx]
        H = G.subgraph(comp | {u, w_next})
        path = nx.shortest_path(H, u, w_next)
        # Verify internal path vertices lie strictly inside comp
        assert all(x in comp for x in path[1:-1])
        cycle_nodes.extend(path[:-1])

    # Check cycle validity and uniqueness of vertices
    assert len(cycle_nodes) == len(set(cycle_nodes)), "Cycle visited a vertex twice."
    for idx in range(len(cycle_nodes)):
        assert G.has_edge(cycle_nodes[idx], cycle_nodes[(idx + 1) % len(cycle_nodes)])

    C_set = set(cycle_nodes)
    assert W.issubset(C_set)
    remnant = D_use[0] - C_set

    # Verify remnant parity imbalance (+1 in A) and complete isolation in G - V(C)
    assert len(remnant & A) - len(remnant & B) == 1, (
        f"Expected remnant imbalance +1, got A={len(remnant & A)}, B={len(remnant & B)}"
    )
    outside_remnant = (set(G.nodes()) - C_set) - remnant
    for r_node in remnant:
        for nb in G.neighbors(r_node):
            assert nb not in outside_remnant, "Remnant is not separated by V(C)."

    return cycle_nodes, remnant


def verify_cut_crossing_identity(
    G: nx.Graph, A: Set, B: Set, S: Set, cycle_nodes: List
) -> Dict[str, object]:
    """Verify 2(|V(C) cap T| - |V(C) cap S|) == |E(C) cap E(T, A\\S)| and Hall violation."""
    assert S.issubset(A)
    T: Set = set()
    for s in S:
        T.update(G.neighbors(s))
    A_prime = A - S

    c_set = set(cycle_nodes)
    c_edges = [
        (cycle_nodes[i], cycle_nodes[(i + 1) % len(cycle_nodes)])
        for i in range(len(cycle_nodes))
    ]
    crossing = sum(
        1 for u, v in c_edges if (u in T and v in A_prime) or (v in T and u in A_prime)
    )
    vc_t = len(c_set & T)
    vc_s = len(c_set & S)
    lhs = 2 * (vc_t - vc_s)
    assert lhs == crossing, f"Cut-crossing identity failed: {lhs} != {crossing}"

    rem_s = len(S - c_set)
    rem_t = len(T - c_set)
    return {
        "T_size": len(T),
        "S_size": len(S),
        "VC_cap_T": vc_t,
        "VC_cap_S": vc_s,
        "crossing_edges": crossing,
        "identity_ok": lhs == crossing,
        "rem_S": rem_s,
        "rem_T": rem_t,
        "hall_violated": rem_s > rem_t,
    }


def find_min_cut_and_atom(G: nx.Graph) -> Tuple[int, Set, Set]:
    """Return (kappa, atom_C1, min_cut_T = N(C1)) minimizing |C1| among all minimum separating cuts."""
    kappa = nx.node_connectivity(G)
    nodes = list(G.nodes())
    best_atom: Optional[Set] = None
    best_cut: Optional[Set] = None

    for cut in combinations(nodes, kappa):
        cut_set = set(cut)
        rem = [v for v in nodes if v not in cut_set]
        comps = list(nx.connected_components(G.subgraph(rem)))
        if len(comps) >= 2:
            for comp in comps:
                if best_atom is None or len(comp) < len(best_atom):
                    best_atom = set(comp)
                    best_cut = cut_set
    assert best_atom is not None and best_cut is not None
    return kappa, best_atom, best_cut
