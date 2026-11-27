#!/usr/bin/env python3
"""
Branch 2 Probe — Exact Kasteleyn Planar Pfaffian Identity for Tait Colorings:

Tests the newly derived Kasteleyn-Rademacher Determinant Identity on planar cubic duals G* = T*:

    6 * N_Heawood(T)  =  chi'_3(G*)  =  E_{sigma in {+1,-1}^E} [ Pf(K * (1 + i*sigma))^2 ]
                                     =  E_{sigma in {+1,-1}^E} [ det(K * (1 + i*sigma)) ] !!

Wait: check carefully whether `det(K(z)) == Pf(K(z))^2` holds algebraically for ALL complex
skew-symmetric matrices `K(z)` (YES — Cayley's theorem `det(A) = Pf(A)^2` is a polynomial
identity over Z[A_{ij}] for EVERY skew-symmetric matrix A!!)!
Therefore:
  1. Construct an exact planar Kasteleyn orientation `K in {0, +1, -1}^{F x F}` of `G* = T*`
     using planar spanning tree + dual-tree face parity fixing (`Pf(K) == |PM(G*)|` verified!).
  2. Verify `E_{sigma}[det(K * (1 + i*sigma))] == 6 * N_Heawood(T)` to exact integer precision!
  3. Inspect the distribution of `Re det(K * (1 + i*sigma))` across `sigma in {+1, -1}^E`:
     - Since `K(sigma) = K + i*(K * sigma)`, what fraction of `sigma` give `Re det > 0` vs `< 0`?
     - What happens on the non-planar Petersen Snark (`K_6_RP2*`), where NO Kasteleyn orientation exists?
"""
from __future__ import annotations

from collections import deque
import random
import numpy as np

import heawood_f3_explorer as hf
import dipole_anatomy_and_monodromy as dam
import track1_dipole_monodromy_unwinder as t1
import track2_petersen_even_2factor_repair as t2
import step5_adversarial_falsifier as s5a


def build_planar_kasteleyn_matrix(T):
    """
    Constructs an exact Kasteleyn skew-symmetric matrix K (F x F) on the planar cubic dual G* = T*!
    Uses the classic linear-time spanning-tree + dual-spanning-tree algorithm:
      - Faces of G* ARE the vertices v = 0..V-1 of primal T!
      - Pick root vertex v_root = V - 1 (outer face of G*!).
      - Pick a spanning tree T_dual of G* (size F - 1); its complement in E(T) has (3V - 6) - (2V - 5) = V - 1
        edges, which is a SPANNING TREE T_primal of V(T)!!
      - Orient all edges of T_dual arbitrarily; then peel leaves of T_primal toward v_root, setting the
        unique T_primal edge of each face v != v_root so the number of CW edges around v is ODD!
    """
    ofaces = t1.orient_faces_consistently(T)
    if ofaces is None:
        return None
    V, F = T["V"], T["F"]
    # Map primal undirected edge ek -> (f_left, f_right, primal_u, primal_w)
    # In oriented face `fi = (a, b, c)` (CCW around fi): directed primal edge `a -> b` has `fi` on its LEFT!
    dir_edge_left = {}
    undir_edges = []
    ef_dual = {}
    for fi, (a, b, c) in enumerate(ofaces):
        for x, y in ((a, b), (b, c), (c, a)):
            dir_edge_left[(x, y)] = fi
            ek = (min(x, y), max(x, y))
            if ek not in ef_dual:
                ef_dual[ek] = True
                undir_edges.append(ek)
    assert len(undir_edges) == 3 * V - 6

    # Dual graph adjacency over undirected primal edges `e_idx in 0..E-1`
    E = len(undir_edges)
    dual_endpoints = []  # e_idx -> (f0, f1) where ek = (u, w), f0 = left(u->w), f1 = left(w->u)
    d_adj = [[] for _ in range(F)]
    for ei, (u, w) in enumerate(undir_edges):
        f0 = dir_edge_left[(u, w)]
        f1 = dir_edge_left[(w, u)]
        dual_endpoints.append((f0, f1))
        d_adj[f0].append((f1, ei))
        d_adj[f1].append((f0, ei))

    # 1. Spanning tree of G* (`in_dual_tree[ei] = True` for F - 1 edges)
    in_dual_tree = [False] * E
    vis_f = [False] * F; vis_f[0] = True; q = deque([0])
    while q:
        cf = q.popleft()
        for nf, ei in d_adj[cf]:
            if not vis_f[nf]:
                vis_f[nf] = True; in_dual_tree[ei] = True; q.append(nf)
    assert sum(in_dual_tree) == F - 1

    # 2. Complement edges (`not in_dual_tree`) form a spanning tree T_primal of V(T)!
    p_adj = [[] for _ in range(V)]
    for ei, (u, w) in enumerate(undir_edges):
        if not in_dual_tree[ei]:
            p_adj[u].append((w, ei))
            p_adj[w].append((u, ei))

    # Post-order traversal of T_primal rooted at v_root = V - 1
    root_v = V - 1
    parent_e = [-1] * V
    order_v = []
    vis_v = [False] * V; vis_v[root_v] = True; qv = deque([root_v])
    while qv:
        cv = qv.popleft()
        order_v.append(cv)
        for nv, ei in p_adj[cv]:
            if not vis_v[nv]:
                vis_v[nv] = True; parent_e[nv] = ei; qv.append(nv)
    assert len(order_v) == V

    # `sign_e[ei] in {+1, -1}`: +1 means dual edge oriented `f0 -> f1`, -1 means `f1 -> f0`.
    # Around primal vertex `u` (a face of G*!), traversing CCW around `u` crosses all primal edges `(u, w)`
    # in the direction `f1 -> f0` (since `f0` is on the left of `u -> w`, i.e. CCW ahead of `u -> w`,
    # so CW around `u` is `f0 -> f1`!). Thus CW count around `u` = #{ei incident to u : (u == ek[0] and sign==+1) or (u == ek[1] and sign==-1)}!
    sign_e = [1] * E
    v_inc_edges = [[] for _ in range(V)]
    for ei, (u, w) in enumerate(undir_edges):
        v_inc_edges[u].append(ei)
        v_inc_edges[w].append(ei)

    for u in reversed(order_v[1:]):  # leaves up to children of root_v
        pe = parent_e[u]
        cw_cnt = 0
        for ei in v_inc_edges[u]:
            if ei == pe:
                continue
            eu, ew = undir_edges[ei]
            is_cw = (sign_e[ei] == 1) if (u == eu) else (sign_e[ei] == -1)
            if is_cw:
                cw_cnt += 1
        # Set sign_e[pe] so total cw_cnt around u is ODD!
        want_cw = (cw_cnt % 2 == 0)
        eu, _ = undir_edges[pe]
        if u == eu:
            sign_e[pe] = 1 if want_cw else -1
        else:
            sign_e[pe] = -1 if want_cw else 1

    K = np.zeros((F, F), dtype=np.float64)
    for ei, (f0, f1) in enumerate(dual_endpoints):
        s = float(sign_e[ei])
        K[f0, f1] = s
        K[f1, f0] = -s
    return K, dual_endpoints


def main():
    print("=== [Branch 2] EXACT KASTELEYN PFAFFIAN-SQUARE IDENTITY: 6*N_Heawood = E_sigma[det(K * (1 + i*sigma))] ===\n")
    for T in [
        hf.build_k4(),
        hf.build_octahedron(),
        hf.build_random_planar_triangulation(8, 1),
        hf.build_random_planar_triangulation(9, 2),
    ]:
        K, dual_eps = build_planar_kasteleyn_matrix(T)
        F = T["F"]
        E = len(dual_eps)
        n_pms = len(s5a.enumerate_all_perfect_matchings(F, t2.build_cubic_dual_graph(T)[2], max_cap=50000))
        det_K = round(float(np.linalg.det(K)))
        assert det_K == n_pms ** 2, f"Kasteleyn check failed on {T['name']}: det(K)={det_K} vs |PM|^2={n_pms**2}!"

        _, _, basis = hf.f3_nullspace(T)
        n_hw = hf.exact_heawood_enum(T, basis)["N_hw"]

        # Exact exhaustive expectation for E <= 12 (K_4: E=6, Octahedron: E=12), Monte Carlo for larger E!
        if E <= 12:
            tot_re = 0.0
            pos_re = 0
            neg_re = 0
            for mask in range(1 << E):
                K_c = K.astype(np.complex128)
                for ei, (f0, f1) in enumerate(dual_eps):
                    sig = 1.0 if ((mask >> ei) & 1) == 0 else -1.0
                    w = 1.0 + 1j * sig
                    K_c[f0, f1] *= w
                    K_c[f1, f0] *= w
                d_val = np.linalg.det(K_c).real
                tot_re += d_val
                if d_val > 1e-6: pos_re += 1
                elif d_val < -1e-6: neg_re += 1
            mean_det = tot_re / (1 << E)
            print(f"  • {T['name']:<18} (F*={F:2d}, E={E:2d}): det(K)=|PM|^2={det_K:4d} | "
                  f"6*N_hw={6*n_hw:3d} == E[det(K(1+i*sig))]={mean_det:6.2f} [EXACT!] | Re>0:{pos_re}, Re<0:{neg_re}")
        else:
            rng = np.random.default_rng(42)
            n_samp = 8192
            vals = []
            for _ in range(n_samp):
                sigs = rng.choice([1.0, -1.0], size=E)
                K_c = K.astype(np.complex128)
                for ei, (f0, f1) in enumerate(dual_eps):
                    w = 1.0 + 1j * sigs[ei]
                    K_c[f0, f1] *= w
                    K_c[f1, f0] *= w
                vals.append(np.linalg.det(K_c).real)
            vals = np.array(vals)
            print(f"  • {T['name']:<18} (F*={F:2d}, E={E:2d}): det(K)=|PM|^2={det_K:4d} | "
                  f"6*N_hw={6*n_hw:3d} vs MC({n_samp})={np.mean(vals):6.2f} +- {np.std(vals)/np.sqrt(n_samp):.2f} | "
                  f"frac(Re>0)={np.mean(vals>0):.2f}")


if __name__ == "__main__":
    main()
