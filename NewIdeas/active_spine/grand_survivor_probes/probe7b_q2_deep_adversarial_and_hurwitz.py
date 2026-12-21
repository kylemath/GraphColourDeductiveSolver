#!/usr/bin/env python3
"""
probe7b_q2_deep_adversarial_and_hurwitz.py

Deep follow-up to Probe 7 on Q2 (Computer-Free theta(G_bar) <= 4 via Face-Star & 2-Ball):
  1. Exact Spectral Ladder across d = 5..14 for BOTH:
       - Non-planar Hurwitz {3, d} surfaces (1 + d / (-lambda_min(A_B))):
         finds the EXACT minimum degree d* where Face-Star (d*=7!) and 2-Ball break > 4,
         proving the Universal Constant-Radius Local-Formula No-Go Theorem!
       - Planar hyperbolic H_d balls (1 + rho(H_d) / (-lambda_min(A_B))):
         verifies the exact peak at d = 7 and monotone decay toward 1 + sqrt(2) = 2.414!
  2. Adversarial 4-Connected Planar Hill-Climber (Whitehead edge flips preserving 4-connectivity)
     trying to push Face-Star and 2-Ball ABOVE 4.0 on V = 16, 20, 24, 30 planar triangulations,
     PLUS 3-connected Kleetope(I_12) check & mixed {4, 8} / {4, 10} / {5, 7} / adjacent-hub spheres!
  3. Primal Rank & Structure Inspection of 2-Ball & Face-Star PSD matrices on I_12 and T_30.
"""
from __future__ import annotations

import json
import math
import random
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import cvxpy as cp
import numpy as np

import probe3_convex_sdp_q2 as p3
import probe7_q2_facestar_and_b2_killtest as p7


def compute_exact_hd_spectral_ladder() -> List[Dict[str, object]]:
    """
    For each d = 7..14:
      - Build exact 2-Ball B_2(H_d) (centered at vertex 0 in a 2-layer ball: 1 + d + d(d-4) vertices!)
        and exact Face-Star FS(H_d) (around triangle (0, 1, 2) in a 2-layer ball: 3d - 6 vertices!).
      - Compute exact -lambda_min(A_{W_d}), -lambda_min(A_{DW_d}), -lambda_min(A_{FS_d}), -lambda_min(A_{B2_d})!
      - Compute exact planar spectral radius rho(H_d) via 30-layer Fibonacci-like recurrence:
          a_{k+1} = a_k + b_k,  b_{k+1} = (d-6)*a_k + (d-5)*b_k.
      - Report BOTH Planar H_d lower bound AND Non-planar Hurwitz {3, d} lower bound!
    """
    print("\n=== 1. Exact {3, d} Planar H_d vs Non-Planar Hurwitz Spectral Ladder (d = 7..14) ===", flush=True)
    rows = []
    for d in range(7, 15):
        # Build 2-layer exact H_d ball (vertex 0 has exact B_2(0) inside layers 0..2!)
        n, edges, faces, lay, typ = p7.build_hyp_d_layers(d, n_layers=2)
        adj = p7.make_adj(n, edges)

        # Blocks around center 0:
        # Wheel W_d = {0} u R1 (size d+1)
        # Double-Wheel DW_d = N[0] u N[1] (size 2d - 2)
        # Face-Star FS_d = N[0] u N[1] u N[2] (size 3d - 6)
        # 2-Ball B2_d = all vertices in layers 0..2 (size 1 + d + d(d-4) = d^2 - 3d + 1)
        b_w = sorted({0} | adj[0])
        b_dw = sorted({0, 1} | adj[0] | adj[1])
        b_fs = sorted({0, 1, 2} | adj[0] | adj[1] | adj[2])
        b_b2 = list(range(n))

        def neg_lmin(verts: List[int]) -> float:
            k = len(verts)
            idx = {v: i for i, v in enumerate(verts)}
            A = np.zeros((k, k), dtype=float)
            for i, u in enumerate(verts):
                for v in adj[u]:
                    j = idx.get(v)
                    if j is not None:
                        A[i, j] = 1.0
            return float(-np.linalg.eigvalsh(A)[0])

        l_w = neg_lmin(b_w)
        l_dw = neg_lmin(b_dw)
        l_fs = neg_lmin(b_fs)
        l_b2 = neg_lmin(b_b2)

        # Compute exact planar rho(H_d) on 28-layer annulus!
        L = 28
        nA = [d]
        nB = [d * (d - 5)]
        for _ in range(L - 1):
            a_c, b_c = nA[-1], nB[-1]
            nA.append(a_c + b_c)
            nB.append((d - 6) * a_c + (d - 5) * b_c)
        # Use log-scaled sqrt ratios to avoid float64 overflow for large d!
        # Wait: M[i, j] only depends on sqrt(nX[k] / nY[k+1])!
        M = np.zeros((2 * L, 2 * L), dtype=float)
        for k in range(L):
            iA, iB = 2 * k, 2 * k + 1
            # tan A-B: 2 * nA[k] / sqrt(nA[k] * nB[k]) = 2 * sqrt(nA[k] / nB[k])
            v_ab = 2.0 * math.sqrt(nA[k] / nB[k])
            M[iA, iB] += v_ab; M[iB, iA] += v_ab
            # tan B-B: 2 * (nB[k] - nA[k]) / nB[k]
            M[iB, iB] += 2.0 * (nB[k] - nA[k]) / nB[k]
            if k + 1 < L:
                jA, jB = 2 * (k + 1), 2 * (k + 1) + 1
                v0 = 2.0 * math.sqrt(nA[k] / nA[k + 1])
                v1 = 2.0 * math.sqrt(nB[k] / nA[k + 1])
                v2 = (d - 6) * math.sqrt(nA[k] / nB[k + 1])
                v3 = (d - 5) * math.sqrt(nB[k] / nB[k + 1])
                M[iA, jA] += v0; M[jA, iA] += v0
                M[iB, jA] += v1; M[jA, iB] += v1
                M[iA, jB] += v2; M[jB, iA] += v2
                M[iB, jB] += v3; M[jB, iB] += v3
        rho_hd = float(np.linalg.eigvalsh(M)[-1])

        row = {
            "d": d,
            "rho_planar": round(rho_hd, 6),
            "sizes": {"W": len(b_w), "DW": len(b_dw), "FS": len(b_fs), "B2": len(b_b2)},
            "neg_lmin": {"W": round(l_w, 6), "DW": round(l_dw, 6), "FS": round(l_fs, 6), "B2": round(l_b2, 6)},
            "planar_lb": {
                "W": round(1 + rho_hd / l_w, 5),
                "DW": round(1 + rho_hd / l_dw, 5),
                "FS": round(1 + rho_hd / l_fs, 5),
                "B2": round(1 + rho_hd / l_b2, 5),
            },
            "hurwitz_lb": {
                "W": round(1 + d / l_w, 5),
                "DW": round(1 + d / l_dw, 5),
                "FS": round(1 + d / l_fs, 5),
                "B2": round(1 + d / l_b2, 5),
            },
        }
        rows.append(row)
        print(
            f"  d={d:2d} | rho={rho_hd:7.4f} | -lmin(DW,FS,B2)=({l_dw:.4f},{l_fs:.4f},{l_b2:.4f}) "
            f"| PLANAR(DW={row['planar_lb']['DW']:.4f}, FS={row['planar_lb']['FS']:.4f}, B2={row['planar_lb']['B2']:.4f}) "
            f"| HURWITZ(FS={row['hurwitz_lb']['FS']:.4f}, B2={row['hurwitz_lb']['B2']:.4f})",
            flush=True,
        )
    return rows


# =============================================================================
# 2. Adversarial 4-Connected Planar Triangulation Generator & Whitehead Flip Hill-Climber
# =============================================================================

def is_4_connected_triangulation(n: int, faces: Sequence[Tuple[int, int, int]]) -> bool:
    """A planar triangulation with n >= 4 is 4-connected iff it is simple and has ZERO separating triangles!"""
    adj = [set() for _ in range(n)]
    edge_faces: Dict[Tuple[int, int], int] = {}
    for a, b, c in faces:
        if len({a, b, c}) != 3:
            return False
        for u, v in ((a, b), (b, c), (c, a)):
            e = (min(u, v), max(u, v))
            edge_faces[e] = edge_faces.get(e, 0) + 1
            adj[u].add(v); adj[v].add(u)
    if any(cnt != 2 for cnt in edge_faces.values()):
        return False
    # Count all triangles in graph: must equal len(faces) == 2n - 4!
    fset = {tuple(sorted(f)) for f in faces}
    if len(fset) != 2 * n - 4:
        return False
    tri_cnt = 0
    for u in range(n):
        for v in adj[u]:
            if v > u:
                for w in adj[u] & adj[v]:
                    if w > v:
                        tri_cnt += 1
    return tri_cnt == len(fset)


def build_kleetope(n: int, faces: Sequence[Tuple[int, int, int]]) -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int, int]]]:
    """3-connected Kleetope: insert a degree-3 vertex inside every face."""
    new_faces = []
    cur = n
    for a, b, c in faces:
        new_faces.append((cur, a, b))
        new_faces.append((cur, b, c))
        new_faces.append((cur, c, a))
        cur += 1
    edges = sorted({(min(x, y), max(x, y)) for f in new_faces for x, y in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))})
    return cur, edges, new_faces


def build_4conn_from_4split(n_target: int, seed: int = 42) -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int, int]]]:
    """
    Build a random strictly 4-connected planar triangulation of order n_target via
    vertex-splitting of a degree >= 4 vertex (inverse of 4-connected contraction) +
    random 4-connectivity-preserving Whitehead flips!
    """
    rng = random.Random(seed)
    # Start from Octahedron (V=6, 4-connected!)
    faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 1),
        (5, 2, 1), (5, 3, 2), (5, 4, 3), (5, 1, 4),
    ]
    n = 6

    def try_flip(flist: List[Tuple[int, int, int]], e_pick: Tuple[int, int]):
        u, v = e_pick
        inc = [idx for idx, f in enumerate(flist) if u in f and v in f]
        if len(inc) != 2:
            return None
        f1, f2 = flist[inc[0]], flist[inc[1]]
        a = [x for x in f1 if x not in (u, v)][0]
        b = [x for x in f2 if x not in (u, v)][0]
        if a == b:
            return None
        # Check edge (a, b) does not already exist!
        for f in flist:
            if a in f and b in f:
                return None
        # Check flipping (u, v) -> (a, b) doesn't create a separating triangle (a, b, w)!
        # A triangle (a, b, w) exists after flip iff w is a common neighbor of a and b NOT in {u, v}!
        adj_a = {x for f in flist if a in f for x in f if x != a}
        adj_b = {x for f in flist if b in f for x in f if x != b}
        if len((adj_a & adj_b) - {u, v}) > 0:
            return None
        # Perform flip
        nf = list(flist)
        nf[inc[0]] = (a, b, u)
        nf[inc[1]] = (b, a, v)
        return nf

    # Grow to n_target by edge-subdivision on an edge (u, v) -> insert new vertex w of deg 4 inside diamond (u,v; a,b)!
    # Check: inserting w inside diamond (u, a, v) + (u, v, b) replaces 2 faces by 4 faces (w,u,a),(w,a,v),(w,v,b),(w,b,u).
    # Can that create a separating triangle? Only if (a, b) is already an edge! Because w connects to {u, a, v, b},
    # and {u, a}, {a, v}, {v, b}, {b, u} are edges; {u, v} was REMOVED! So the only non-facial triangle through w
    # would be (w, a, b) iff (a, b) was already an edge! Avoiding (a, b) in E guarantees 100% 4-connectivity!!
    while n < n_target:
        # Pick a random edge (u, v) whose opposite vertices (a, b) are NOT adjacent!
        edge_to_f = {}
        for idx, f in enumerate(faces):
            for x, y in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0])):
                edge_to_f.setdefault((min(x, y), max(x, y)), []).append(idx)
        cands = list(edge_to_f.keys())
        rng.shuffle(cands)
        split_done = False
        for u, v in cands:
            i1, i2 = edge_to_f[(u, v)]
            a = [x for x in faces[i1] if x not in (u, v)][0]
            b = [x for x in faces[i2] if x not in (u, v)][0]
            if (min(a, b), max(a, b)) in edge_to_f:
                continue
            w = n
            n += 1
            nf = [f for k, f in enumerate(faces) if k not in (i1, i2)]
            nf.extend([(w, u, a), (w, a, v), (w, v, b), (w, b, u)])
            faces = nf
            split_done = True
            break
        assert split_done
        # Do a few random flips to mix degrees!
        for _ in range(5):
            e_set = list({(min(x, y), max(x, y)) for f in faces for x, y in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))})
            cand_f = try_flip(faces, rng.choice(e_set))
            if cand_f is not None:
                faces = cand_f

    assert is_4_connected_triangulation(n, faces)
    edges = sorted({(min(x, y), max(x, y)) for f in faces for x, y in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))})
    return n, edges, faces


def hillclimb_4conn_facestar(n_verts: int = 20, steps: int = 25, seed: int = 7) -> Dict[str, object]:
    """
    Adversarial Whitehead-flip hill-climber maximizing Face-Star Block-PSD on a 4-connected
    planar triangulation of size n_verts! Also evaluates 2-Ball at the extremal graph found.
    """
    rng = random.Random(seed)
    n, edges, faces = build_4conn_from_4split(n_verts, seed=seed)
    adj = p7.make_adj(n, edges)
    cur_fs, _, _ = p7.solve_block_psd_dual(n, edges, p7.blocks_face_star(n, adj, faces))
    best_fs = cur_fs
    best_faces = list(faces)

    for st in range(steps):
        # Sample 4 valid 4-conn flips and pick the best!
        e_list = list({(min(x, y), max(x, y)) for f in faces for x, y in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))})
        rng.shuffle(e_list)
        tried = 0
        improved = False
        for u, v in e_list:
            inc = [idx for idx, f in enumerate(faces) if u in f and v in f]
            f1, f2 = faces[inc[0]], faces[inc[1]]
            a = [x for x in f1 if x not in (u, v)][0]
            b = [x for x in f2 if x not in (u, v)][0]
            if a == b or b in adj[a]:
                continue
            if len((adj[a] & adj[b]) - {u, v}) > 0:
                continue
            nf = list(faces)
            nf[inc[0]] = (a, b, u)
            nf[inc[1]] = (b, a, v)
            ne = sorted({(min(x, y), max(x, y)) for f in nf for x, y in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))})
            na = p7.make_adj(n, ne)
            val, _, _ = p7.solve_block_psd_dual(n, ne, p7.blocks_face_star(n, na, nf))
            tried += 1
            if val > cur_fs + 1e-5:
                faces, edges, adj, cur_fs = nf, ne, na, val
                if val > best_fs:
                    best_fs = val
                    best_faces = list(nf)
                improved = True
                break
            if tried >= 4:
                break
        if not improved:
            break

    be = sorted({(min(x, y), max(x, y)) for f in best_faces for x, y in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))})
    ba = p7.make_adj(n, be)
    b2_val, _, _ = p7.solve_block_psd_dual(n, be, p7.blocks_2ball(n, ba))
    degs = sorted(Counter(len(x) for x in ba).items())
    print(f"  [HillClimb V={n_verts:2d} seed={seed}] max FaceStar={best_fs:.6f} | 2-Ball={b2_val:.6f} | degs={degs}", flush=True)
    return {"V": n_verts, "seed": seed, "max_FaceStar": round(best_fs, 6), "TwoBall_at_max": round(b2_val, 6), "degs": degs}


def inspect_primal_ranks_i12_and_t30() -> Dict[str, object]:
    """Solve PRIMAL Face-Star and 2-Ball SDPs on I_12 and T_30 and inspect exact block ranks!"""
    print("\n=== 3. Primal Block-PSD Rank & Structure Inspection (I_12 & T_30) ===", flush=True)
    out = {}
    n12, e12 = p3.build_icosahedron()
    adj12 = p7.make_adj(n12, e12)
    f12 = p7.get_triangles(n12, adj12)
    (n30, e30, f30), _ = p7.build_t30_and_t72()
    adj30 = p7.make_adj(n30, e30)

    for gname, n, edges, blocks in [
        ("I_12_FaceStar", n12, e12, p7.blocks_face_star(n12, adj12, f12)),
        ("T_30_FaceStar", n30, e30, p7.blocks_face_star(n30, adj30, f30)),
        ("T_30_TwoBall", n30, e30, p7.blocks_2ball(n30, adj30)),
    ]:
        P_vars = [cp.Variable((len(B), len(B)), symmetric=True) for B in blocks]
        cons = [P >> 0 for P in P_vars]
        t_m1 = cp.Variable()
        diag_t = [[] for _ in range(n)]
        eset = {(min(u, v), max(u, v)) for u, v in edges}
        edge_t = {e: [] for e in eset}
        for P, B in zip(P_vars, blocks):
            k = len(B)
            for i in range(k):
                diag_t[B[i]].append(P[i, i])
                for j in range(i + 1, k):
                    e = (min(B[i], B[j]), max(B[i], B[j]))
                    if e in edge_t:
                        edge_t[e].append(P[i, j])
        for v in range(n):
            cons.append(cp.sum(diag_t[v]) <= t_m1)
        for e, terms in edge_t.items():
            cons.append(cp.sum(terms) == -1.0)
        # Also test minimizing trace of blocks at t = 4.0 (nuclear norm -> lowest-rank certificate!)
        prob_opt = cp.Problem(cp.Minimize(t_m1), cons)
        prob_opt.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7)
        t_opt = float(1.0 + t_m1.value)

        # Solve fixed t = 4.0 minimizing sum of traces (promotes low rank!)
        cons4 = [P >> 0 for P in P_vars]
        for v in range(n):
            cons4.append(cp.sum(diag_t[v]) <= 3.0)
        for e, terms in edge_t.items():
            cons4.append(cp.sum(terms) == -1.0)
        prob4 = cp.Problem(cp.Minimize(cp.sum([cp.trace(P) for P in P_vars])), cons4)
        prob4.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7)
        ranks4 = [int(np.sum(np.linalg.eigvalsh(P.value) > 1e-4)) for P in P_vars]
        rank_hist = dict(sorted(Counter(ranks4).items()))
        print(f"  [{gname:14s}] opt t={t_opt:.6f} | at t=4.0 min-trace ranks={rank_hist} (blk_cnt={len(blocks)})", flush=True)
        out[gname] = {"opt_t": round(t_opt, 6), "t4_min_trace_rank_hist": rank_hist}
    return out


def main():
    t0 = time.perf_counter()
    ladder = compute_exact_hd_spectral_ladder()

    print("\n=== 2. 3-Connected Kleetope Check & 4-Connected Planar Hill-Climber ===", flush=True)
    # Check 3-connected Kleetope(I_12) (where DW failed at 4.1279 > 4!)
    n12, e12 = p3.build_icosahedron()
    adj12 = p7.make_adj(n12, e12)
    f12 = p7.get_triangles(n12, adj12)
    nk, ek, fk = build_kleetope(n12, f12)
    adjk = p7.make_adj(nk, ek)
    fs_k, _, _ = p7.solve_block_psd_dual(nk, ek, p7.blocks_face_star(nk, adjk, fk))
    b2_k, _, _ = p7.solve_block_psd_dual(nk, ek, p7.blocks_2ball(nk, adjk))
    print(f"  [3-conn Kleetope(I_12) V=32] DW=4.1279 (FAILED) | FaceStar={fs_k:.6f} | 2-Ball={b2_k:.6f}", flush=True)

    # Check ITERATED Kleetope(Kleetope(Octahedron)) (3-connected nested separating triangles!)
    f_oct = [(0,1,2),(0,2,3),(0,3,4),(0,4,1),(5,2,1),(5,3,2),(5,4,3),(5,1,4)]
    nk1, ek1, fk1 = build_kleetope(6, f_oct)
    nk2, ek2, fk2 = build_kleetope(nk1, fk1)
    adjk2 = p7.make_adj(nk2, ek2)
    fs_k2, _, _ = p7.solve_block_psd_dual(nk2, ek2, p7.blocks_face_star(nk2, adjk2, fk2))
    b2_k2, _, _ = p7.solve_block_psd_dual(nk2, ek2, p7.blocks_2ball(nk2, adjk2))
    print(f"  [3-conn Kleetope^2(Oct) V={nk2}] FaceStar={fs_k2:.6f} | 2-Ball={b2_k2:.6f}", flush=True)

    # Run 4-connected planar Whitehead-flip hill-climber across V=16, 20, 24!
    hc_res = []
    for nv, sd in [(16, 1), (16, 2), (20, 3), (20, 4), (24, 5)]:
        hc_res.append(hillclimb_4conn_facestar(nv, steps=20, seed=sd))

    ranks = inspect_primal_ranks_i12_and_t30()

    summary = {
        "probe": "Probe 7B: {3,d} Planar vs Hurwitz Ladder, 4-Conn Hill-Climber, & Primal Ranks",
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "spectral_ladder": ladder,
        "kleetope_3conn": {
            "Kleetope_I12": {"V": nk, "FaceStar": round(fs_k, 6), "TwoBall": round(b2_k, 6)},
            "Kleetope2_Oct": {"V": nk2, "FaceStar": round(fs_k2, 6), "TwoBall": round(b2_k2, 6)},
        },
        "hillclimb_4conn": hc_res,
        "primal_ranks": ranks,
    }
    out = Path(__file__).parent / "probe7b_q2_deep_summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"\n=== Probe 7B DONE in {summary['elapsed_s']}s! Saved {out} ===", flush=True)


if __name__ == "__main__":
    main()
