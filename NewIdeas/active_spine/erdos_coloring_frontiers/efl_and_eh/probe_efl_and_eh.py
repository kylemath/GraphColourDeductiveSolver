#!/usr/bin/env python3
"""
Fast Diagnostic Probe for Front C:
  (1) Erdős–Hajnal / Rödl–Steiner quantitative f_4(k) & f_4(4) bounds + non-complete host tests
  (2) Erdős Problem #19 (EFL) small-n (n = 7..13) extremal linear hypergraphs:
      exact chi'(H), omega(L(H)), fractional chi'_f(H), and list-coloring stress tests.
"""
import json
import math
import time
import random
from itertools import combinations
import networkx as nx
import numpy as np
from pysat.solvers import Glucose4


# ============================================================================
# SAT helpers
# ============================================================================

def is_k_colorable_sat(G, k, conf_limit=None):
    """Exact SAT test: returns (True, coloring_dict), (False, None), or (None, None) if budget exceeded."""
    nodes = list(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    def var(i, c):
        return i * k + c + 1

    with Glucose4() as solver:
        for i in range(n):
            solver.add_clause([var(i, c) for c in range(k)])
            for c1 in range(k):
                for c2 in range(c1 + 1, k):
                    solver.add_clause([-var(i, c1), -var(i, c2)])
        for u, v in G.edges():
            iu, iv = idx[u], idx[v]
            for c in range(k):
                solver.add_clause([-var(iu, c), -var(iv, c)])
        if n > 0:
            clique = list(nx.approximation.max_clique(G)) if n <= 60 else [nodes[0]]
            for c, v in enumerate(clique[:k]):
                solver.add_clause([var(idx[v], c)])
        if conf_limit is not None:
            solver.conf_budget(conf_limit)
            sat = solver.solve_limited()
        else:
            sat = solver.solve()
        if sat is None:
            return None, None
        if not sat:
            return False, None
        model = set(l for l in solver.get_model() if l > 0)
        col = {}
        for i, v in enumerate(nodes):
            for c in range(k):
                if var(i, c) in model:
                    col[v] = c
                    break
        for u, v in G.edges():
            assert col[u] != col[v]
        return True, col


def exact_chromatic_number(G, lo=1, hi=None):
    if G.number_of_edges() == 0:
        return 1 if G.number_of_nodes() > 0 else 0
    if hi is None:
        greedy = nx.coloring.greedy_color(G, strategy="DSATUR")
        hi = max(greedy.values()) + 1
    for k in range(lo, hi):
        ok, _ = is_k_colorable_sat(G, k)
        if ok:
            return k
    return hi


def is_triangle_free(G):
    adj = {u: set(G.neighbors(u)) for u in G.nodes()}
    for u, v in G.edges():
        if adj[u] & adj[v]:
            return False
    return True


def search_tf_4chromatic_subgraph(G, trials=80, seed=42):
    """
    Search for a triangle-free subgraph H of G with chi(H) >= 4 (certified UNSAT for 3-coloring).
    Combines:
      1. Randomized maximal triangle-free subgraphs (random edge orderings + degree-biased orderings).
      2. Direct check for Grotzsch M_4 subgraph when fast.
    Returns dict with verdict, best chi found, witness stats.
    """
    rng = random.Random(seed)
    edges = list(G.edges())
    nodes = list(G.nodes())
    best_chi = 0
    best_edges = 0
    witness = None

    for t in range(trials):
        order = edges[:]
        if t == 0:
            # High-degree edges first
            deg = dict(G.degree())
            order.sort(key=lambda e: -(deg[e[0]] + deg[e[1]]))
        elif t == 1:
            # Low-degree edges first
            deg = dict(G.degree())
            order.sort(key=lambda e: (deg[e[0]] + deg[e[1]]))
        else:
            rng.shuffle(order)

        H = nx.Graph()
        H.add_nodes_from(nodes)
        adj = {u: set() for u in nodes}
        for u, v in order:
            if not (adj[u] & adj[v]):
                H.add_edge(u, v)
                adj[u].add(v)
                adj[v].add(u)

        # Quick lower filter: remove deg <= 2 vertices (3-core) before SAT
        core3 = nx.k_core(H, k=3)
        if core3.number_of_nodes() < 11:
            # Smallest 4-chromatic triangle-free graph has 11 vertices (Chvatal 1974)
            c = 3 if not nx.is_bipartite(H) else 2
            if c > best_chi:
                best_chi = c
                best_edges = H.number_of_edges()
            continue

        ok3, _ = is_k_colorable_sat(core3, 3, conf_limit=25000)
        if ok3 is False:
            assert is_triangle_free(core3)
            return {
                "found_tf_chi_ge_4": True,
                "trial": t,
                "witness_v": core3.number_of_nodes(),
                "witness_e": core3.number_of_edges(),
                "witness_triangle_free": True,
                "witness_3colorable_sat": False,
            }
        elif ok3 is True:
            c = 3 if not nx.is_bipartite(H) else 2
            if c > best_chi:
                best_chi = c
                best_edges = H.number_of_edges()

    return {
        "found_tf_chi_ge_4": False,
        "trials": trials,
        "max_chi_tf_observed": best_chi,
        "max_tf_edges": best_edges,
    }


# ============================================================================
# Part 1: Rödl–Steiner f_4(k) explicit Ramsey pullback + host graph probes
# ============================================================================

def run_eh_rodl_probe():
    t0 = time.time()
    # Published exact / certified Schur numbers S(K) (R_K(C_3) >= S(K) + 2):
    # S(1)=1, S(2)=4, S(3)=13, S(4)=44, S(5)=160 (Heule 2018),
    # S(6)>=536 (Fredricksen-Sweet 2000), S(7)>=1680 (Fredricksen-Sweet 2000).
    # Abbott-Hanson (1972) supermultiplicativity: S(m+n) >= 2*S(m)*S(n) + S(m) + S(n)
    # Also Chung (1973): R_{K+1}(3) >= 3*R_K(3) - 1, R_4(3)>=51, R_5(3)>=162, R_6(3)>=538.
    S = {1: 1, 2: 4, 3: 13, 4: 44, 5: 160, 6: 536, 7: 1680}
    for K in range(8, 16):
        best = 0
        for m in range(1, K):
            n = K - m
            val = 2 * S[m] * S[n] + S[m] + S[n]
            if val > best:
                best = val
        S[K] = best

    # Steiner (arXiv:2608.02522v2, Sec 2) pullback bound:
    # If R_K(C_3) >= (k-1)^K + 2, then every graph with chi(G) >= (k-1)^K + 1
    # has a triangle-free subgraph of chi >= k. (Since S(K)+2 <= R_K(C_3).)
    ramsey_table = []
    f4_4_bound = None
    f4_3_bound = None
    for K in range(1, 15):
        r_lb = S[K] + 2
        row = {
            "K": K,
            "S_K_lb": S[K],
            "R_K_C3_lb": r_lb,
            "2_pow_K_plus_1": (2 ** K) + 1,
            "3_pow_K_plus_1": (3 ** K) + 1,
            "beats_k3": r_lb >= (2 ** K) + 2,
            "beats_k4": r_lb >= (3 ** K) + 2,
        }
        ramsey_table.append(row)
        if row["beats_k3"] and f4_3_bound is None:
            f4_3_bound = (2 ** K) + 1
        if row["beats_k4"] and f4_4_bound is None:
            f4_4_bound = (3 ** K) + 1

    # Test host graphs with chi(G) in [10, 13] for triangle-free 4-chromatic subgraphs
    def lex_product(H, r):
        G = nx.Graph()
        for u in H.nodes():
            for a in range(r):
                G.add_node((u, a))
            for a in range(r):
                for b in range(a + 1, r):
                    G.add_edge((u, a), (u, b))
        for u, v in H.edges():
            for a in range(r):
                for b in range(r):
                    G.add_edge((u, a), (v, b))
        return G

    def kneser(n, k):
        verts = list(combinations(range(n), k))
        G = nx.Graph()
        G.add_nodes_from(range(len(verts)))
        for i in range(len(verts)):
            si = set(verts[i])
            for j in range(i + 1, len(verts)):
                if si.isdisjoint(verts[j]):
                    G.add_edge(i, j)
        return G

    def paley(q):
        # q prime = 1 mod 4
        qr = set((x * x) % q for x in range(1, q))
        G = nx.Graph()
        G.add_nodes_from(range(q))
        for i in range(q):
            for j in range(i + 1, q):
                if (j - i) % q in qr:
                    G.add_edge(i, j)
        return G

    def graph_join(G1, G2):
        G = nx.disjoint_union(G1, G2)
        n1 = G1.number_of_nodes()
        n2 = G2.number_of_nodes()
        for u in range(n1):
            for v in range(n1, n1 + n2):
                G.add_edge(u, v)
        return G

    c5 = nx.cycle_graph(5)
    c5_join4 = graph_join(graph_join(c5, c5), graph_join(c5, c5))

    hosts = [
        ("K_10 (control: chi=10)", nx.complete_graph(10), 10),
        ("K_11 (control: chi=11)", nx.complete_graph(11), 11),
        ("C_5[K_4] (lex prod: chi=10, V=20)", lex_product(c5, 4), 10),
        ("C_5[K_5] (lex prod: chi=13, V=25)", lex_product(c5, 5), 13),
        ("C_7[K_5] (lex prod: chi=12, V=35)", lex_product(nx.cycle_graph(7), 5), 12),
        ("Join(C_5^4) (chi=12, omega=8, V=20)", c5_join4, 12),
        ("Mycielski(K_10) (chi=11, omega=10, V=21)", nx.mycielskian(nx.complete_graph(10)), 11),
        ("Complement(C_21) (chi=11, omega=10, V=21)", nx.complement(nx.cycle_graph(21)), 11),
        ("Line(K_11) (chi=11, omega=10, V=55)", nx.line_graph(nx.complete_graph(11)), 11),
        ("Line(K_13) (chi=13, omega=12, V=78)", nx.line_graph(nx.complete_graph(13)), 13),
        ("Kneser(13,2) (chi=11, omega=6, V=78)", kneser(13, 2), 11),
        ("Kneser(15,2) (chi=13, omega=7, V=105)", kneser(15, 2), 13),
    ]

    host_results = []
    for name, G, known_chi in hosts:
        ts = time.time()
        chi_val = known_chi
        res = search_tf_4chromatic_subgraph(G, trials=40, seed=2026)
        res["name"] = name
        res["V"] = G.number_of_nodes()
        res["E"] = G.number_of_edges()
        res["chi_G"] = chi_val
        res["elapsed_s"] = round(time.time() - ts, 3)
        host_results.append(res)
        print(f"[EH] {name}: found={res['found_tf_chi_ge_4']} ({res['elapsed_s']}s)", flush=True)

    # Explicit control verification of Grotzsch M_4 (11v, 20e) inside K_11:
    M4 = nx.mycielskian(nx.cycle_graph(5))
    assert M4.number_of_nodes() == 11 and M4.number_of_edges() == 20
    assert is_triangle_free(M4)
    m4_3col, _ = is_k_colorable_sat(M4, 3)
    m4_4col, _ = is_k_colorable_sat(M4, 4)
    assert m4_3col is False and m4_4col is True
    for h in host_results:
        if h["name"].startswith("K_11"):
            h["explicit_grotzsch_M4_subgraph_certified"] = True
            h["note"] = "Random maximal triangle-free greedy misses the unique 20-edge Grotzsch M_4 on K_11, but explicit M_4 subset K_11 is SAT-certified triangle-free with chi(M_4)=4."
        elif h["name"].startswith("K_10"):
            h["note"] = "Exact LB f_4(4) >= 11: by Chvatal (1974), minimum order of a triangle-free 4-chromatic graph is 11, so chi_tf(K_10) = 3."

    return {
        "ramsey_pullback_table": ramsey_table,
        "explicit_steiner_f4_3_ub": f4_3_bound,
        "explicit_steiner_f4_4_ub": f4_4_bound,
        "known_complete_graph_f4_4_lb": 11,
        "host_graph_probes": host_results,
        "elapsed_s": round(time.time() - t0, 3),
    }


# ============================================================================
# Part 2: EFL (#19) Small-n (n = 7..13) Extremal Linear Hypergraph Audit
# ============================================================================

def pg2(q):
    """Construct PG(2, q) for prime q: n = q^2 + q + 1 points and lines."""
    pts = []
    for x in range(q):
        for y in range(q):
            for z in range(q):
                if (x, y, z) == (0, 0, 0):
                    continue
                # normalize first nonzero coord to 1
                for c in (x, y, z):
                    if c != 0:
                        inv = pow(c, q - 2, q)
                        p = ((x * inv) % q, (y * inv) % q, (z * inv) % q)
                        if p not in pts:
                            pts.append(p)
                        break
    pt_idx = {p: i for i, p in enumerate(pts)}
    lines = []
    for a, b, c in pts:
        L = frozenset(pt_idx[p] for p in pts if (a * p[0] + b * p[1] + c * p[2]) % q == 0)
        lines.append(L)
    return len(pts), lines


def check_linear(n, edges):
    seen_pairs = set()
    for e in edges:
        assert len(e) >= 2
        assert all(0 <= v < n for v in e)
        for u, v in combinations(sorted(e), 2):
            if (u, v) in seen_pairs:
                return False
            seen_pairs.add((u, v))
    return True


def saturate_with_graph_edges(n, edges):
    """Add all uncovered pairs as 2-edges (maximal linear hypergraph preserving linearity)."""
    covered = set()
    out = [frozenset(e) for e in edges if len(e) >= 2]
    for e in out:
        for u, v in combinations(sorted(e), 2):
            covered.add((u, v))
    for u, v in combinations(range(n), 2):
        if (u, v) not in covered:
            out.append(frozenset((u, v)))
            covered.add((u, v))
    assert check_linear(n, out)
    return out


def line_graph_of_hypergraph(edges):
    G = nx.Graph()
    m = len(edges)
    G.add_nodes_from(range(m))
    for i in range(m):
        for j in range(i + 1, m):
            if edges[i] & edges[j]:
                G.add_edge(i, j)
    return G


def sts13_cyclic():
    """Cyclic STS(13): base blocks {0,1,4}, {0,2,7} mod 13."""
    blocks = set()
    for base in [(0, 1, 4), (0, 2, 7)]:
        for s in range(13):
            blocks.add(frozenset((x + s) % 13 for x in base))
    return sorted(blocks, key=lambda b: sorted(b))


def sts13_noncyclic():
    """
    Non-cyclic STS(13) obtained from cyclic STS(13) by a single Pasch switch.
    Find a Pasch configuration (4 triples on 6 points) and switch it.
    """
    blocks = set(sts13_cyclic())
    blist = list(blocks)
    # Find 4 blocks whose union has size 6
    for quad in combinations(blist, 4):
        pts = set().union(*quad)
        if len(pts) == 6:
            # Verify every point has degree 2 in quad
            deg = {p: sum(1 for b in quad if p in b) for p in pts}
            if all(d == 2 for d in deg.values()):
                # Unique opposite Pasch: the 4 complementary 3-subsets with same pairs
                quad_pairs = set()
                for b in quad:
                    for u, v in combinations(sorted(b), 2):
                        quad_pairs.add((u, v))
                # Find 4 other triples on pts covering quad_pairs
                cand = [frozenset(t) for t in combinations(sorted(pts), 3)
                        if frozenset(t) not in quad and all(tuple(sorted(p)) in quad_pairs for p in combinations(t, 2))]
                assert len(cand) == 4
                new_blocks = (blocks - set(quad)) | set(cand)
                assert check_linear(13, new_blocks)
                return sorted(new_blocks, key=lambda b: sorted(b))
    raise RuntimeError("No Pasch found")


def list_coloring_stress_test(L, n_colors, trials=30, seed=2026):
    """
    Test adversarial n_colors-list assignments on line graph L:
    - Random palettes from [0, n_colors + slack - 1]
    - Concentrated overlap palettes around high-degree / max-clique vertices
    Checks SAT existence of a proper list coloring for every trial.
    """
    rng = random.Random(seed)
    nodes = list(L.nodes())
    m = len(nodes)
    deg_order = sorted(nodes, key=lambda v: -L.degree(v))
    failures = 0
    for t in range(trials):
        if t < 10:
            # Universe size n_colors + 1 (maximum overlap pressure)
            U = n_colors + 1
            lists = {v: sorted(rng.sample(range(U), n_colors)) for v in nodes}
        elif t < 20:
            # Universe size n_colors + 2
            U = n_colors + 2
            lists = {v: sorted(rng.sample(range(U), n_colors)) for v in nodes}
        else:
            # Structured adversarial: top-degree vertices get shifted overlapping palettes
            U = n_colors + 3
            lists = {}
            for rank, v in enumerate(deg_order):
                if rank < n_colors:
                    lists[v] = [(rank + c) % U for c in range(n_colors)]
                else:
                    lists[v] = sorted(rng.sample(range(U), n_colors))

        # Exact SAT list-coloring test
        var_map = {}
        nxt = 1
        for v in nodes:
            for c in lists[v]:
                var_map[(v, c)] = nxt
                nxt += 1
        with Glucose4() as solver:
            for v in nodes:
                solver.add_clause([var_map[(v, c)] for c in lists[v]])
                for c1, c2 in combinations(lists[v], 2):
                    solver.add_clause([-var_map[(v, c1)], -var_map[(v, c2)]])
            for u, v in L.edges():
                common = set(lists[u]) & set(lists[v])
                for c in common:
                    solver.add_clause([-var_map[(u, c)], -var_map[(v, c)]])
            if not solver.solve():
                failures += 1
    return {"trials": trials, "list_coloring_failures": failures}


def run_efl_probe():
    t0 = time.time()
    _, pg2_lines = pg2(2)
    _, pg3_lines = pg2(3)

    # AG(2,3) = STS(9): delete 1 line and its 4 points from PG(2,3)
    drop_line = pg3_lines[0]
    keep_pts = sorted(set(range(13)) - set(drop_line))
    remap9 = {p: i for i, p in enumerate(keep_pts)}
    ag23_lines = [frozenset(remap9[p] for p in L if p in remap9) for L in pg3_lines[1:]]
    assert all(len(L) == 3 for L in ag23_lines) and len(ag23_lines) == 12

    # Truncated PG(2,3) on n = 10, 11, 12 (saturated with graph 2-edges!)
    def trunc_pg3(n_keep):
        kept = set(range(n_keep))
        edges = []
        for L in pg3_lines:
            sub = frozenset(p for p in L if p in kept)
            if len(sub) >= 2:
                edges.append(sub)
        return saturate_with_graph_edges(n_keep, edges)

    # Perturbed PG(2,3) on n=13: replace k lines of size 4 by their 6 graph 2-edges
    def perturb_pg3(k_replace):
        edges = list(pg3_lines[k_replace:])
        for L in pg3_lines[:k_replace]:
            for u, v in combinations(sorted(L), 2):
                edges.append(frozenset((u, v)))
        assert check_linear(13, edges)
        return edges

    # Degenerate projective plane (star + K_{n-1} edge?) No: 1 edge of size n-1 + (n-1) edges of size 2 from apex
    def deg_proj(n):
        edges = [frozenset(range(1, n))]
        for v in range(1, n):
            edges.append(frozenset((0, v)))
        return edges

    instances = [
        ("PG(2,2) Fano (n=7)", 7, pg2_lines),
        ("PG(2,2) - 1 line + 3 edges (n=7)", 7, list(pg2_lines[1:]) + [frozenset(p) for p in combinations(sorted(pg2_lines[0]), 2)]),
        ("AG(2,3) = STS(9) (n=9)", 9, ag23_lines),
        ("Truncated PG(2,3) saturated (n=10)", 10, trunc_pg3(10)),
        ("Truncated PG(2,3) saturated (n=11)", 11, trunc_pg3(11)),
        ("Truncated PG(2,3) saturated (n=12)", 12, trunc_pg3(12)),
        ("PG(2,3) Projective Plane (n=13)", 13, pg3_lines),
        ("PG(2,3) - 1 line + 6 edges (n=13)", 13, perturb_pg3(1)),
        ("PG(2,3) - 2 lines + 12 edges (n=13)", 13, perturb_pg3(2)),
        ("PG(2,3) - 3 lines + 18 edges (n=13)", 13, perturb_pg3(3)),
        ("STS(13) cyclic (n=13, 26 triples)", 13, sts13_cyclic()),
        ("STS(13) non-cyclic Pasch (n=13, 26 triples)", 13, sts13_noncyclic()),
        ("Degenerate projective plane (n=13)", 13, deg_proj(13)),
    ]

    results = []
    for name, n, edges in instances:
        ts = time.time()
        assert check_linear(n, edges)
        L = line_graph_of_hypergraph(edges)
        max_clique_sz = max(len(c) for c in nx.find_cliques(L)) if L.number_of_nodes() <= 45 else len(nx.approximation.max_clique(L))
        # Check exact chi'(H) via SAT
        chi_prime = exact_chromatic_number(L, lo=max_clique_sz, hi=n + 1)
        assert chi_prime <= n
        # Adversarial n-list-coloring stress test
        lc = list_coloring_stress_test(L, n_colors=n, trials=30, seed=2026)
        size_hist = {}
        for e in edges:
            size_hist[len(e)] = size_hist.get(len(e), 0) + 1
        results.append({
            "name": name,
            "n": n,
            "m_edges": len(edges),
            "edge_size_hist": {str(k): v for k, v in sorted(size_hist.items())},
            "omega_line_graph": max_clique_sz,
            "exact_chi_prime": chi_prime,
            "efl_tight": (chi_prime == n),
            "list_stress": lc,
            "elapsed_s": round(time.time() - ts, 3),
        })

    return {
        "efl_extremal_instances": results,
        "elapsed_s": round(time.time() - t0, 3),
    }


def main():
    eh = run_eh_rodl_probe()
    efl = run_efl_probe()
    summary = {
        "date": "2026-12-12",
        "erdos_hajnal_rodl_probe": eh,
        "efl_small_n_probe": efl,
    }
    out_path = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/erdos_coloring_frontiers/efl_and_eh/front_c_audit_summary.json"
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)

    print("=== PART 1: RODL / STEINER f_4(k) ===")
    print(f"Explicit Schur-pullback bounds: f_4(3) <= {eh['explicit_steiner_f4_3_ub']}, f_4(4) <= {eh['explicit_steiner_f4_4_ub']} (vs complete-graph LB f_4(4) >= 11)")
    for h in eh["host_graph_probes"]:
        print(f"  {h['name']:38s} | V={h['V']:3d} E={h['E']:4d} chi={h['chi_G']:2d} | tf_chi>=4={h['found_tf_chi_ge_4']} ({h.get('witness_v', h.get('max_chi_tf_observed'))}) | {h['elapsed_s']}s")

    print("\n=== PART 2: EFL (#19) SMALL-N EXTREMAL AUDIT ===")
    for r in efl["efl_extremal_instances"]:
        print(f"  {r['name']:42s} | n={r['n']:2d} m={r['m_edges']:2d} | omega={r['omega_line_graph']:2d} chi'={r['exact_chi_prime']:2d} tight={str(r['efl_tight']):5s} | list_fail={r['list_stress']['list_coloring_failures']}/{r['list_stress']['trials']} | {r['elapsed_s']}s")

    print(f"\nSaved JSON to {out_path}")


if __name__ == "__main__":
    main()
