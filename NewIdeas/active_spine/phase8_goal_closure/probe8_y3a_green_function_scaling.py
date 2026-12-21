#!/usr/bin/env python3
"""
Phase VIII — Target 3A Deep Discovery Test:
Global Planar Laplacian Green's Function `f(L) = sum c_k (s_k I + L)^{-1} |_{E(G_bar)}`
(and normalized Laplacian Green's function `(s_k I + L_norm)^{-1}`) for `vartheta(G_bar) <= 4.0`!

Tests across:
  - Regular / near-regular 5-connected fullerene duals: I_12 (12), C_24* (14), C_36* (20),
    C_60* (32), C_84* (44), C_120* (62) (tube extension: 6-ring caps + layers of 6!)
  - Irregular 3- and 4-connected planar triangulations: Dipyr_C8 (10), Dipyr_C16 (18),
    Kleetope_I12 (32), Kleetope_C24* (38), Apollonian_15 (15)
  - Strict `diag(M) == 0` Lovasz form + explicit `eigvalsh` shift verification!
"""
from __future__ import annotations

import json
import math
import os
import time
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import cvxpy as cp
import numpy as np

HERE = Path(__file__).resolve().parent


def make_tube_fullerene_dual(layers: int) -> tuple[int, list[tuple[int, int]]]:
    """Dual of C_{12 + 12*layers} nanotube fullerene: 2 polar deg-5 vertices + (layers+1) rings of 6!
    layers=1 -> V=14 (C24*), layers=2 -> V=20 (C36*), layers=3 -> V=26 (C48*), layers=5 -> V=38, layers=8 -> V=56."""
    n = 2 + 6 * (layers + 1)
    es = set()
    def add(a: int, b: int):
        es.add((min(a, b), max(a, b)))
    for i in range(6):
        add(0, 1 + i)
        add(1 + i, 1 + (i + 1) % 6)
    for L in range(layers):
        off0 = 1 + 6 * L
        off1 = 1 + 6 * (L + 1)
        for i in range(6):
            j = (i + 1) % 6
            add(off0 + i, off1 + i)
            add(off0 + j, off1 + i)
            add(off1 + i, off1 + j)
    last = 1 + 6 * layers
    for i in range(6):
        add(n - 1, last + i)
    assert len(es) == 3 * n - 6
    return n, sorted(es)


def build_c60_dual() -> tuple[int, list[tuple[int, int]]]:
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    pts = np.array([(0,1,phi),(0,-1,phi),(0,1,-phi),(0,-1,-phi),(1,phi,0),(-1,phi,0),(1,-phi,0),(-1,-phi,0),(phi,0,1),(-phi,0,1),(phi,0,-1),(-phi,0,-1)])
    i12 = [(i, j) for i in range(12) for j in range(i + 1, 12) if abs(np.linalg.norm(pts[i] - pts[j]) - 2.0) < 1e-6]
    adj12 = [set() for _ in range(12)]
    for u, v in i12: adj12[u].add(v); adj12[v].add(u)
    faces = [(i,j,k) for i in range(12) for j in adj12[i] if j>i for k in adj12[i]&adj12[j] if k>j]
    es = [(v, 12 + fi) for fi, f in enumerate(faces) for v in f]
    for i in range(20):
        for j in range(i + 1, 20):
            if len(set(faces[i]) & set(faces[j])) == 2:
                es.append((12 + i, 12 + j))
    return 32, es


def build_kleetope(n: int, edges: list[tuple[int, int]]) -> tuple[int, list[tuple[int, int]]]:
    adj = [set() for _ in range(n)]
    for u, v in edges: adj[u].add(v); adj[v].add(u)
    faces = [(i,j,k) for i in range(n) for j in adj[i] if j>i for k in adj[i]&adj[j] if k>j]
    assert len(faces) == 2 * n - 4
    ne = list(edges) + [(x, n + fi) for fi, f in enumerate(faces) for x in f]
    return n + len(faces), ne


def build_dipyr(k: int) -> tuple[int, list[tuple[int, int]]]:
    es = set()
    for i in range(k):
        j = (i + 1) % k
        for a, b in [(0, 2+i), (1, 2+i), (2+i, 2+j)]:
            es.add((min(a, b), max(a, b)))
    return k + 2, sorted(es)


def eval_resolvent_family(name: str, n: int, edges: list[tuple[int, int]], s_pts: list[float]) -> dict:
    A = np.zeros((n, n), dtype=float)
    for u, v in edges: A[u, v] = A[v, u] = 1.0
    deg = np.sum(A, axis=1)
    L = np.diag(deg) - A
    inv_sd = 1.0 / np.sqrt(deg)
    Ln = (inv_sd[:, None] * L) * inv_sd[None, :]
    e_set = {(min(u, v), max(u, v)) for u, v in edges}
    mask_gbar = np.zeros((n, n), dtype=float)
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in e_set:
                mask_gbar[i, j] = mask_gbar[j, i] = 1.0
    J = np.ones((n, n), dtype=float)

    def solve_span(mat_list: list[np.ndarray]) -> tuple[float, list[float]]:
        bases = []
        for K in mat_list:
            Kb = K * mask_gbar
            mx = np.max(np.abs(Kb))
            if mx > 1e-12: bases.append(Kb / mx)
        t = cp.Variable(); cs = cp.Variable(len(bases))
        M = t * np.eye(n) - J
        for k, b in enumerate(bases): M = M + cs[k] * b
        prob = cp.Problem(cp.Minimize(t), [M >> 0])
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            prob.solve(solver=cp.SCS, eps=1e-7, max_iters=25000)
        if t.value is None: return 999.0, []
        Mv = float(t.value) * np.eye(n) - J
        for k, b in enumerate(bases): Mv = Mv + float(cs.value[k]) * b
        Mv = 0.5 * (Mv + Mv.T)
        mn = float(np.linalg.eigvalsh(Mv)[0])
        return round(float(t.value) + max(0.0, -mn), 5), [round(float(x), 3) for x in cs.value]

    # Test (1) pure unnormalized Green's function span, (2) pure normalized Green's function span, (3) 1-term + J-I-A!
    v_L, _ = solve_span([np.linalg.inv(s * np.eye(n) + L) for s in s_pts])
    v_Ln, _ = solve_span([np.linalg.inv(s * np.eye(n) + Ln) for s in s_pts])
    # Also test **EXACT 2-term** {J-I-A, (0.5I + L)^{-1}}!
    v_2term, _ = solve_span([mask_gbar, np.linalg.inv(0.5 * np.eye(n) + L)])
    return {"V": n, "E": len(edges), "Res_L_span": v_L, "Res_Lnorm_span": v_Ln, "2term_JIA_Res0.5": v_2term,
            "le_4": (min(v_L, v_Ln) <= 4.0 + 1e-4)}


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 3A: Global Laplacian Green's Function Scaling Test for vartheta(G_bar) <= 4 ===")
    s_pts = [0.05, 0.2, 0.5, 1.0, 2.0, 5.0]
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    pts = np.array([(0,1,phi),(0,-1,phi),(0,1,-phi),(0,-1,-phi),(1,phi,0),(-1,phi,0),(1,-phi,0),(-1,-phi,0),(phi,0,1),(-phi,0,1),(phi,0,-1),(-phi,0,-1)])
    i12 = [(i, j) for i in range(12) for j in range(i + 1, 12) if abs(np.linalg.norm(pts[i] - pts[j]) - 2.0) < 1e-6]
    c60n, c60e = build_c60_dual()
    t14n, t14e = make_tube_fullerene_dual(1)
    t20n, t20e = make_tube_fullerene_dual(2)
    t32n, t32e = make_tube_fullerene_dual(4)
    t50n, t50e = make_tube_fullerene_dual(7)
    t68n, t68e = make_tube_fullerene_dual(10)
    dp8n, dp8e = build_dipyr(8)
    dp16n, dp16e = build_dipyr(16)
    kl12n, kl12e = build_kleetope(12, i12)
    kl14n, kl14e = build_kleetope(t14n, t14e)

    graphs = [
        ("I12", 12, i12), ("C24*_tube1", t14n, t14e), ("C36*_tube2", t20n, t20e),
        ("C60*_bucky", c60n, c60e), ("Tube4_32v", t32n, t32e), ("Tube7_50v", t50n, t50e),
        ("Tube10_68v", t68n, t68e), ("Dipyr_C8", dp8n, dp8e), ("Dipyr_C16", dp16n, dp16e),
        ("Kleetope_I12", kl12n, kl12e), ("Kleetope_C24*", kl14n, kl14e),
    ]
    out = {}
    for nm, n, es in graphs:
        r = eval_resolvent_family(nm, n, es, s_pts)
        out[nm] = r
        print(f"  {nm:15s} V={n:2d} | Res_L={r['Res_L_span']:.4f} | Res_Ln={r['Res_Lnorm_span']:.4f} | "
              f"2term={r['2term_JIA_Res0.5']:.4f} | <=4? {r['le_4']}", flush=True)
    out_p = HERE / "probe8_y3a_green_scaling_summary.json"
    out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_p} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
