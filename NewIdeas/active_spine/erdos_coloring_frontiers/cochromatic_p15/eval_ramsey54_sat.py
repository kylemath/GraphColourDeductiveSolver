#!/usr/bin/env python3
"""
Exact PySAT (CaDiCaL153 / Glucose4) evaluator for chi(G), theta(G), omega(G), alpha(G)
on all generated (5,4)-Ramsey graphs in ramsey54_graphs.txt!
"""
from pysat.solvers import Solver

def is_k_colorable_sat(n, adj, k):
    """Exact SAT test for k-colorability of graph (n, adj)."""
    # var(v, c) = v * k + c + 1
    with Solver(name="cadical153") as s:
        for v in range(n):
            # at least one color
            s.add_clause([v * k + c + 1 for c in range(k)])
            # at most one color (optional for soundness, good for propagation)
            for c1 in range(k):
                for c2 in range(c1 + 1, k):
                    s.add_clause([-(v * k + c1 + 1), -(v * k + c2 + 1)])
        for u in range(n):
            for v in range(u + 1, n):
                if (adj[u] >> v) & 1:
                    for c in range(k):
                        s.add_clause([-(u * k + c + 1), -(v * k + c + 1)])
        # Symmetry break: find a K_4 (or K_3) and fix its colors!
        # Find maximal clique greedily
        clq = []
        cand = (1 << n) - 1
        while cand:
            # pick vertex in cand with max degree in cand
            best_v = -1
            best_d = -1
            m = cand
            while m:
                b = m & -m
                v = b.bit_length() - 1
                m ^= b
                d = bin(adj[v] & cand).count("1")
                if d > best_d:
                    best_d = d
                    best_v = v
            clq.append(best_v)
            cand &= adj[best_v]
        if len(clq) > k:
            return False
        for i, v in enumerate(clq):
            s.add_clause([v * k + i + 1])
        return s.solve()

def exact_chi_sat(n, adj, start_k=4):
    k = start_k
    while True:
        if is_k_colorable_sat(n, adj, k):
            return k
        k += 1

def main():
    path = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/erdos_coloring_frontiers/cochromatic_p15/ramsey54_graphs.txt"
    with open(path) as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    print(f"Evaluating {len(lines)} true (5,4)-Ramsey graphs via CaDiCaL153...")
    by_n = {}
    for idx, ln in enumerate(lines):
        parts = list(map(int, ln.split()))
        n, locked = parts[0], parts[1]
        adj = parts[2:]
        full = (1 << n) - 1
        comp = [full ^ (1 << i) ^ adj[i] for i in range(n)]
        chi = exact_chi_sat(n, adj, start_k=(n + 2) // 3)
        theta = exact_chi_sat(n, comp, start_k=(n + 3) // 4)
        gap = chi - theta
        by_n.setdefault((n, locked), []).append((chi, theta, gap))
        if gap >= 3 or n == 24:
            print(f"  #{idx:2d} n={n:2d} locked={locked}: chi={chi}, theta={theta}, chi-theta={gap:+d}")
    print("\nSummary by (n, locked):")
    for key, vals in sorted(by_n.items()):
        chis = [v[0] for v in vals]
        thetas = [v[1] for v in vals]
        gaps = [v[2] for v in vals]
        print(f"  n={key[0]:2d} locked={key[1]} ({len(vals):2d} graphs): chi in [{min(chis)},{max(chis)}], theta in [{min(thetas)},{max(thetas)}], max(chi-theta)={max(gaps):+d}")

if __name__ == "__main__":
    main()
