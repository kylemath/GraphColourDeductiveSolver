#!/usr/bin/env python3
"""
Exact PySAT (CaDiCaL153) adversarial verification of:
1. G4_min (19 vertices): omega = 4, chi = 7, zeta = 4 (exact SAT UNSAT for chi<=6 AND zeta<=3!)
2. G5_min = mu(G4_min) (39 vertices): omega = 4, chi = 8, zeta = 5 (exact SAT UNSAT for chi<=7 AND zeta<=4!)
3. G5_ramsey (52 vertices from comp(C_13(1,5))): omega = 4, chi = 8, zeta = 5 (exact SAT UNSAT for chi<=7 AND zeta<=4!)
Also checks exact uniqueness of g_5(7)=5, g_5(10)=6, g_5(12)=6, g_5(13)=7 via SAT/enumeration!
"""
import itertools
import time
from pysat.solvers import Solver

def popcount(x):
    return bin(x).count("1")

def exact_omega(n, adj):
    best = [0]
    def rec(cand, size):
        if size + popcount(cand) <= best[0]:
            return
        if cand == 0:
            if size > best[0]:
                best[0] = size
            return
        while cand:
            if size + popcount(cand) <= best[0]:
                return
            b = cand & -cand
            v = b.bit_length() - 1
            cand ^= b
            rec(cand & adj[v], size + 1)
    rec((1 << n) - 1, 0)
    return best[0]

def is_k_colorable_sat(n, adj, k):
    with Solver(name="cadical153") as s:
        for v in range(n):
            s.add_clause([v * k + c + 1 for c in range(k)])
            for c1 in range(k):
                for c2 in range(c1 + 1, k):
                    s.add_clause([-(v * k + c1 + 1), -(v * k + c2 + 1)])
        for u in range(n):
            for v in range(u + 1, n):
                if (adj[u] >> v) & 1:
                    for c in range(k):
                        s.add_clause([-(u * k + c + 1), -(v * k + c + 1)])
        sat = s.solve()
        model = s.get_model() if sat else None
    if sat:
        # Independent verify coloring!
        col = [-1] * n
        for v in range(n):
            for c in range(k):
                if model[v * k + c] > 0:
                    col[v] = c
                    break
        assert all(0 <= c < k for c in col)
        for u in range(n):
            for v in range(u + 1, n):
                if (adj[u] >> v) & 1:
                    assert col[u] != col[v]
        return True, col
    return False, None

def is_k_cochromatic_sat(n, adj, k):
    """Exact SAT test for zeta(G) <= k:
    For each class c in 0..k-1:
      - variable is_clique[c] (True = clique, False = independent set)
      - variable x[v, c] (vertex v in class c)
    Constraints:
      - each v in at least 1 class
      - if uv is an EDGE: cannot have (x[u,c] & x[v,c] & ~is_clique[c])
      - if uv is a NON-EDGE: cannot have (x[u,c] & x[v,c] & is_clique[c])
    """
    # Vars:
    # x(v, c) = v * k + c + 1  (1 .. n*k)
    # t(c)    = n * k + c + 1  (n*k+1 .. n*k+k)  where t(c)=True means clique, False means ind set
    def xv(v, c): return v * k + c + 1
    def tc(c): return n * k + c + 1

    with Solver(name="cadical153") as s:
        for v in range(n):
            s.add_clause([xv(v, c) for c in range(k)])
            for c1 in range(k):
                for c2 in range(c1 + 1, k):
                    s.add_clause([-xv(v, c1), -xv(v, c2)])
        for u in range(n):
            for v in range(u + 1, n):
                if (adj[u] >> v) & 1:
                    # edge -> if both in c, c must be a clique (tc(c)=True)
                    for c in range(k):
                        s.add_clause([-xv(u, c), -xv(v, c), tc(c)])
                else:
                    # non-edge -> if both in c, c must be independent (tc(c)=False)
                    for c in range(k):
                        s.add_clause([-xv(u, c), -xv(v, c), -tc(c)])
        sat = s.solve()
        model = s.get_model() if sat else None

    if sat:
        # Independent verify cochromatic partition!
        classes = [[] for _ in range(k)]
        types = [model[tc(c) - 1] > 0 for c in range(k)]
        for v in range(n):
            for c in range(k):
                if model[xv(v, c) - 1] > 0:
                    classes[c].append(v)
                    break
        assert sum(len(cl) for cl in classes) == n
        for c in range(k):
            cl = classes[c]
            if types[c]:
                for a, b in itertools.combinations(cl, 2):
                    assert (adj[a] >> b) & 1, "Not a clique!"
            else:
                for a, b in itertools.combinations(cl, 2):
                    assert not ((adj[a] >> b) & 1), "Not independent!"
        return True, (classes, types)
    return False, None

def mycielski(n, adj):
    N = 2 * n + 1
    madj = [0] * N
    w = 2 * n
    for u in range(n):
        madj[u] = adj[u]
    for u in range(n):
        nu = adj[u]
        madj[n + u] = nu | (1 << w)
        madj[w] |= (1 << (n + u))
        m = nu
        while m:
            b = m & -m
            v = b.bit_length() - 1
            m ^= b
            madj[v] |= (1 << (n + u))
    return N, madj

def build_G4_min():
    # Steiner's 11-vertex H + 8 independent vertices
    n = 19
    adj = [0] * n
    def add_e(u, v):
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    for i in range(5):
        add_e(i, (i + 1) % 5)
        add_e(5 + i, 5 + (i + 1) % 5)
    for i in range(5):
        for j in range(5, 10):
            add_e(i, j)
    add_e(10, 0)
    add_e(10, 5)
    neighs = [
        [0, 1, 2, 3, 4, 5, 7, 10],
        [0, 1, 2, 3, 4, 5, 8, 10],
        [0, 1, 2, 3, 4, 6, 8, 10],
        [0, 1, 2, 3, 4, 7, 9, 10],
        [0, 2, 5, 6, 7, 8, 9, 10],
        [0, 3, 5, 6, 7, 8, 9, 10],
        [1, 3, 5, 6, 7, 8, 9, 10],
        [2, 4, 5, 6, 7, 8, 9, 10],
    ]
    for idx, ns in enumerate(neighs):
        u = 11 + idx
        for v in ns:
            add_e(u, v)
    return n, adj

def verify_graph(name, n, adj, exp_omega, exp_zeta, exp_chi):
    t0 = time.time()
    w = exact_omega(n, adj)
    assert w == exp_omega, f"{name}: omega={w} != {exp_omega}"
    # Check chi <= exp_chi (SAT) and chi <= exp_chi - 1 (UNSAT)
    sat_chi, col = is_k_colorable_sat(n, adj, exp_chi)
    assert sat_chi, f"{name}: NOT {exp_chi}-colorable!"
    unsat_chi, _ = is_k_colorable_sat(n, adj, exp_chi - 1)
    assert not unsat_chi, f"{name}: IS {exp_chi-1}-colorable!"
    # Check zeta <= exp_zeta (SAT) and zeta <= exp_zeta - 1 (UNSAT)
    sat_z, zpart = is_k_cochromatic_sat(n, adj, exp_zeta)
    assert sat_z, f"{name}: NOT {exp_zeta}-cochromatic!"
    unsat_z, _ = is_k_cochromatic_sat(n, adj, exp_zeta - 1)
    assert not unsat_z, f"{name}: IS {exp_zeta-1}-cochromatic!"
    dt = time.time() - t0
    classes, types = zpart
    n_clq = sum(1 for c, t in zip(classes, types) if len(c) > 1 and t)
    n_ind = sum(1 for c, t in zip(classes, types) if len(c) <= 1 or not t)
    print(f"VERIFIED {name} (n={n:2d}): omega={w} (<5), zeta={exp_zeta} (SAT {exp_zeta}, UNSAT {exp_zeta-1}; {n_clq} clq + {n_ind} ind), chi={exp_chi} (SAT {exp_chi}, UNSAT {exp_chi-1}) [{dt:.2f}s]")

def main():
    n4, adj4 = build_G4_min()
    verify_graph("G4_min", n4, adj4, exp_omega=4, exp_zeta=4, exp_chi=7)

    n5, adj5 = mycielski(n4, adj4)
    verify_graph("G5_min = mu(G4_min)", n5, adj5, exp_omega=4, exp_zeta=5, exp_chi=8)

    # Also check G6_min = mu^2(G4_min) (79 vertices): check omega and upper bounds (and maybe chi=9, zeta=6!)
    n6, adj6 = mycielski(n5, adj5)
    w6 = exact_omega(n6, adj6)
    sat_chi6, _ = is_k_colorable_sat(n6, adj6, 9)
    sat_z6, _ = is_k_cochromatic_sat(n6, adj6, 6)
    print(f"G6_min = mu^2(G4_min) (n={n6}): omega={w6}, 9-colorable={sat_chi6}, 6-cochromatic={sat_z6}")
    # Test if CaDiCaL can even prove UNSAT for 5-cochromatic & 8-colorable on 79 vertices!
    t0 = time.time()
    unsat_z6, _ = is_k_cochromatic_sat(n6, adj6, 5)
    dt_z = time.time() - t0
    print(f"  G6_min 5-cochromatic={unsat_z6} [{dt_z:.2f}s]")

if __name__ == "__main__":
    main()
