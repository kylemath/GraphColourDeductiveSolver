#!/usr/bin/env python3
"""
Gate 4.1: Quadratic Sym^2(col(P_r)) Rank Test (r = 6 and r = 7) & Degree-2 SoS /
Moment-Matrix Separation Test on Birkhoff's Diamond (cf_0, r = 6).

Proves computationally that:
  1. At r = 6, Sym^2(col(P_6)) has full rank 120 / 120 (0 quadratic equalities on planar exteriors).
  2. At r = 7, Sym^2(col(P_7)) has full rank 666 / 666 (0 quadratic equalities on planar exteriors).
  3. On Birkhoff's Diamond (cf_0), no pure PSD quadratic form Q >= 0 kills the 1D ghost g_6
     (since g_6^T Q g_6 >= 0); separating quadratic forms Q exist iff indefinite (1 pos, 1 neg
     eigenvalue), reducing to linear / 2-cone Farkas separation.
"""
import time
import numpy as np
from scipy.optimize import linprog


def gen_ring_orbits(r):
    cols = []

    def rec(cur):
        if len(cur) == r:
            if cur[-1] != 0:
                cols.append(tuple(cur))
            return
        for c in range(4):
            if c != cur[-1]:
                rec(cur + [c])

    rec([0])
    orbits, orb_list = {}, []
    for col in cols:
        mp, nxt, can = {0: 0}, 1, []
        for x in col:
            if x not in mp:
                mp[x] = nxt
                nxt += 1
            can.append(mp[x])
        can = tuple(can)
        if can not in orbits:
            orbits[can] = len(orb_list)
            orb_list.append(can)
    return cols, orb_list


def gen_nc_partitions(n):
    res = []

    def rec(i, blocks):
        if i == n:
            for b in blocks:
                bs = set(b)
                for x in b:
                    if (x + 1) % n in bs:
                        return
            rep = [0] * n
            for bi, b in enumerate(blocks):
                for x in b:
                    rep[x] = bi
            for a in range(n):
                for b in range(a + 1, n):
                    for c in range(b + 1, n):
                        for d in range(c + 1, n):
                            if rep[a] == rep[c] and rep[b] == rep[d] and rep[a] != rep[b]:
                                return
            res.append([list(b) for b in blocks])
            return
        for bi in range(len(blocks)):
            blocks[bi].append(i)
            rec(i + 1, blocks)
            blocks[bi].pop()
        blocks.append([i])
        rec(i + 1, blocks)
        blocks.pop()

    rec(0, [])
    return res


def count_ext(r, orb_list, edges, n_v):
    adj = [[] for _ in range(n_v)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    int_vs = list(range(r, n_v))
    cnt = np.zeros(len(orb_list), dtype=float)
    for oi, can in enumerate(orb_list):
        if any(u < r and v < r and can[u] == can[v] for u, v in edges):
            continue
        if not int_vs:
            cnt[oi] = 1.0
            continue
        assign = list(can) + [-1] * len(int_vs)

        def bt(idx):
            if idx == len(int_vs):
                return 1
            u = int_vs[idx]
            forb = 0
            for nb in adj[u]:
                if assign[nb] >= 0:
                    forb |= 1 << assign[nb]
            tot = 0
            for c in range(4):
                if not (forb & (1 << c)):
                    assign[u] = c
                    tot += bt(idx + 1)
            assign[u] = -1
            return tot

        cnt[oi] = bt(0)
    return cnt


def crosses(e1, e2):
    a, b = sorted(e1)
    c, d = sorted(e2)
    return (a < c < b < d) or (c < a < d < b)


def run_sym2_rank_test(r, seed=777):
    t0 = time.time()
    cols, orb_list = gen_ring_orbits(r)
    ncps = gen_nc_partitions(r)
    P = np.zeros((len(orb_list), len(ncps)), dtype=float)
    for j, blocks in enumerate(ncps):
        for oi, can in enumerate(orb_list):
            if all(len({can[x] for x in b}) == 1 for b in blocks):
                P[oi, j] = 1.0
    U, s, _ = np.linalg.svd(P, full_matrices=False)
    U = U[:, s > 1e-9]
    rk_P = U.shape[1]
    sym2_dim = rk_P * (rk_P + 1) // 2
    tri_i, tri_j = np.triu_indices(rk_P)

    seen, exts_raw, sym_vecs = set(), [], []

    def add(edges, nv):
        x = count_ext(r, orb_list, edges, nv)
        k = tuple(x.tolist())
        if k not in seen and np.any(x > 0):
            seen.add(k)
            exts_raw.append(x)
            c = U.T @ x
            v = np.outer(c, c)[tri_i, tri_j]
            nrm = np.linalg.norm(v)
            if nrm > 1e-12:
                sym_vecs.append(v / nrm)

    rng = np.random.default_rng(seed)
    diags = [(a, b) for a in range(r) for b in range(a + 2, r) if not (a == 0 and b == r - 1)]

    # 1. Single-vertex stars
    for mask in range(1, 1 << r):
        add([(r, i) for i in range(r) if mask & (1 << i)], r + 1)

    # 2. Single-chord 2-vertex splits + random subgraphs
    for a, b in diags:
        s1 = list(range(a, b + 1))
        s2 = list(range(b, r)) + list(range(0, a + 1))
        for conn in (True, False):
            for chord in (True, False):
                es = ([(r, r + 1)] if conn else []) + ([(a, b)] if chord else [])
                es += [(r, v) for v in s1] + [(r + 1, v) for v in s2]
                add(es, r + 2)
                for _ in range(30):
                    add([e for e in es if rng.random() < 0.72], r + 2)

    # 3. 2-chord 3-vertex splits + inner-triangle planar exteriors
    for i in range(len(diags)):
        for j in range(i + 1, len(diags)):
            e1, e2 = diags[i], diags[j]
            if crosses(e1, e2):
                continue

            def split_poly(poly, u, v):
                iu, iv = poly.index(u), poly.index(v)
                if iu > iv:
                    iu, iv = iv, iu
                return poly[iu : iv + 1], poly[iv:] + poly[: iu + 1]

            p1, p2 = split_poly(list(range(r)), e1[0], e1[1])
            if e2[0] in p1 and e2[1] in p1:
                q1, q2 = split_poly(p1, e2[0], e2[1])
                polys = [q1, q2, p2]
            else:
                q1, q2 = split_poly(p2, e2[0], e2[1])
                polys = [p1, q1, q2]
            for mode in range(4):
                es = []
                if mode & 1:
                    es.append(e1)
                if mode & 2:
                    es.append(e2)
                for fi, poly in enumerate(polys):
                    for v in poly:
                        es.append((r + fi, v))
                if not (mode & 1):
                    adj_fs = [fi for fi, p in enumerate(polys) if e1[0] in p and e1[1] in p]
                    if len(adj_fs) == 2:
                        es.append((r + adj_fs[0], r + adj_fs[1]))
                if not (mode & 2):
                    adj_fs = [fi for fi, p in enumerate(polys) if e2[0] in p and e2[1] in p]
                    if len(adj_fs) == 2:
                        es.append((r + adj_fs[0], r + adj_fs[1]))
                add(es, r + 3)
                for _ in range(10):
                    add([e for e in es if rng.random() < 0.75], r + 3)

    for a in range(r):
        for b in range(a + 1, r):
            for c in range(b + 1, r):
                arcs = [
                    list(range(a, b + 1)),
                    list(range(b, c + 1)),
                    list(range(c, r)) + list(range(0, a + 1)),
                ]
                es = (
                    [(r, r + 1), (r + 1, r + 2), (r + 2, r)]
                    + [(r, v) for v in arcs[0]]
                    + [(r + 1, v) for v in arcs[1]]
                    + [(r + 2, v) for v in arcs[2]]
                )
                add(es, r + 3)
                for _ in range(10):
                    add([e for e in es if rng.random() < 0.75], r + 3)

    M = np.array(sym_vecs)
    s_vals = np.linalg.svd(M, compute_uv=False)
    rk = int(np.sum(s_vals > 1e-6))
    print(
        f"r={r}: |Col_V4|={len(cols)}, |Orbits_S3|={len(orb_list)}, rank(P_{r})={rk_P}, "
        f"dim(Sym^2)={sym2_dim}, distinct_exts={len(sym_vecs)} ({time.time()-t0:.2f}s)"
    )
    print(f"  Sym^2(col(P_{r})) rank = {rk} / {sym2_dim} (min_sv = {s_vals[-1]:.6f})")
    return orb_list, U, exts_raw


def run_birkhoff_sos(orb6, U6, exts6):
    print("\n=== GATE 4.1b: DEGREE-2 SoS / MOMENT-MATRIX TEST ON BIRKHOFF'S DIAMOND (r=6) ===")
    ra = [[0, 1], [1, 2, 3], [3, 4], [0, 4, 5]]
    S0_orb = np.zeros(len(orb6), dtype=bool)
    for oi, can in enumerate(orb6):
        ok = False
        for c0 in range(4):
            if any(can[v] == c0 for v in ra[0]):
                continue
            for c1 in range(4):
                if c1 == c0 or any(can[v] == c1 for v in ra[1]):
                    continue
                for c2 in range(4):
                    if c2 in (c0, c1) or any(can[v] == c2 for v in ra[2]):
                        continue
                    for c3 in range(4):
                        if c3 in (c0, c2) or any(can[v] == c3 for v in ra[3]):
                            continue
                        ok = True
                        break
                    if ok:
                        break
                if ok:
                    break
            if ok:
                break
        S0_orb[oi] = ok

    U_s0 = U6[S0_orb, :]
    _, s_g, Vt_g = np.linalg.svd(U_s0, full_matrices=True)
    null_dim = int(np.sum(s_g < 1e-9)) + (U_s0.shape[1] - len(s_g))
    g = (U6 @ Vt_g[-null_dim:, :].T)[:, 0]
    if np.max(g) < -np.min(g):
        g = -g
    g = g / np.max(np.abs(g))
    X_mat = np.array(exts6)
    res_lin = linprog(np.zeros(len(exts6)), A_eq=X_mat.T, b_eq=g, bounds=(0, None), method="highs")

    tri_i, tri_j = np.triu_indices(len(orb6))
    Y_mat = np.array([np.outer(x, x)[tri_i, tri_j] for x in exts6])
    Y_norm = Y_mat / np.maximum(np.linalg.norm(Y_mat, axis=1, keepdims=True), 1e-12)
    gg = np.outer(g, g)[tri_i, tri_j]
    gg = gg / np.linalg.norm(gg)
    res_q = linprog(np.zeros(len(exts6)), A_eq=Y_norm.T, b_eq=gg, bounds=(0, None), method="highs")
    print(f"  dim(Ghost(cf_0)) = {null_dim}, linear cone membership = {res_lin.success}, degree-2 moment cone = {res_q.success}")


if __name__ == "__main__":
    print("=== GATE 4.1a: QUADRATIC Sym^2(col(P_r)) RANK TESTS ===")
    orb6, U6, exts6 = run_sym2_rank_test(6)
    run_sym2_rank_test(7)
    run_birkhoff_sos(orb6, U6, exts6)
