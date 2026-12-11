#!/usr/bin/env python3
"""
Probe 6b:
  1. Fix complex gradient bug in M_C optimizer (verify M_C <= M_R always!) and re-test all
     bridged ears & snarks in BOTH M_R and M_C!
  2. HARD PINNED TEST on 3-dangling-edge gadgets (G - v):
     Pin d0 = (1,0,0), d1 = (cos t, sin t, 0) for t = 60 deg (NON-ORTHOGONAL!) and optimize ONLY
     internal edges + d2! Can Cube-v, Prism5-v, Dodecahedron-v, or V19_Dual-v realize t = 60 deg?!
  3. HARD PINNED TEST on 2-dangling-edge gadgets (G - e, deleting an edge!):
     In ANY Tait coloring, the 2 dangling edges of (G - e) MUST have the SAME color (|d0 . d1| = 1)!
     Can (Dodecahedron - e) have |d0 . d1| < 1 (NON-PARALLEL dangling edges)?!
     IF YES -> TWO COPIES OF (Dod - e) OR A SUBDIVIDED BRIDGE IMMEDIATELY GIVES A BRIDGED WEB
     OR SNARK WITH M_R != EMPTY!!
"""
from __future__ import annotations

import math
import numpy as np
from pathlib import Path
from scipy.optimize import minimize
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauntlet import build_gauntlet, count_tait_colorings
from probe_6a_quantum_snarks_and_gadgets import (
    build_bridge_ear,
    build_minus_vertex_gadget,
    build_blanusa2,
    isaacs_dot_product,
    inflate_vertex_with_gadget,
    graph_to_triples,
)


def opt_MC_fixed(n_edges: int, triples: list[tuple[int, int, int]], trials: int = 30,
                 seed: int = 0, pinned: dict[int, np.ndarray] | None = None):
    """Exact Wirtinger gradient for sum |v_a^* . v_b|^2 over (S^5)^m, with optional pinned edges."""
    ve = np.array(triples, dtype=int)
    a, b, c = ve[:, 0], ve[:, 1], ve[:, 2]
    free_idx = [i for i in range(n_edges) if pinned is None or i not in pinned]
    n_free = len(free_idx)
    rng = np.random.default_rng(seed)
    best_loss = 1e9
    best_V = None

    for _ in range(trials):
        x0 = rng.normal(size=6 * n_free)
        def fg_c(x):
            W = np.zeros((n_edges, 3), dtype=np.complex128)
            nrm_free = np.ones((n_free, 1))
            if n_free > 0:
                Z = x.reshape(n_free, 3, 2)
                Wf = Z[..., 0] + 1j * Z[..., 1]
                nrm_free = np.linalg.norm(Wf, axis=1, keepdims=True)
                W[free_idx] = Wf / nrm_free
            if pinned:
                for ei, vec in pinned.items():
                    W[ei] = vec
            # dab = conj(W[a]) . W[b]
            dab = np.sum(np.conj(W[a]) * W[b], axis=1)
            dbc = np.sum(np.conj(W[b]) * W[c], axis=1)
            dca = np.sum(np.conj(W[c]) * W[a], axis=1)
            loss = float(np.sum(np.abs(dab) ** 2 + np.abs(dbc) ** 2 + np.abs(dca) ** 2))
            # d(|conj(u).v|^2)/d(conj(u)) = (conj(v).u) * v = conj(dab) * v
            # d(|conj(u).v|^2)/d(conj(v)) = (conj(u).v) * u = dab * u
            # Real gradient in (Re, Im) is 2 * dL/d(conj(W))!
            G = np.zeros_like(W)
            np.add.at(G, a, 2.0 * (np.conj(dab)[:, None] * W[b] + dca[:, None] * W[c]))
            np.add.at(G, b, 2.0 * (dab[:, None] * W[a] + np.conj(dbc)[:, None] * W[c]))
            np.add.at(G, c, 2.0 * (dbc[:, None] * W[b] + np.conj(dca)[:, None] * W[a]))
            Gf = G[free_idx]
            Vf = W[free_idx]
            re_proj = np.real(np.sum(np.conj(Gf) * Vf, axis=1, keepdims=True))
            G_tan = (Gf - re_proj * Vf) / nrm_free
            return loss, np.stack([G_tan.real, G_tan.imag], axis=-1).ravel()

        r = minimize(fg_c, x0, jac=True, method="L-BFGS-B", options={"maxiter": 800, "ftol": 1e-16, "gtol": 1e-14})
        if r.fun < best_loss:
            W = np.zeros((n_edges, 3), dtype=np.complex128)
            Z = r.x.reshape(n_free, 3, 2)
            Wf = Z[..., 0] + 1j * Z[..., 1]
            W[free_idx] = Wf / np.linalg.norm(Wf, axis=1, keepdims=True)
            if pinned:
                for ei, vec in pinned.items():
                    W[ei] = vec
            best_V = W
            best_loss = float(r.fun)
            if best_loss < 1e-14:
                break
    return best_loss, best_V


def opt_MR_pinned(n_edges: int, triples: list[tuple[int, int, int]], trials: int = 40,
                  seed: int = 0, pinned: dict[int, np.ndarray] | None = None):
    ve = np.array(triples, dtype=int)
    a, b, c = ve[:, 0], ve[:, 1], ve[:, 2]
    free_idx = [i for i in range(n_edges) if pinned is None or i not in pinned]
    n_free = len(free_idx)
    rng = np.random.default_rng(seed)
    best_loss = 1e9
    best_V = None

    for _ in range(trials):
        x0 = rng.normal(size=3 * n_free)
        def fg(x):
            V = np.zeros((n_edges, 3), dtype=float)
            Uf = x.reshape(n_free, 3)
            nrm = np.linalg.norm(Uf, axis=1, keepdims=True)
            V[free_idx] = Uf / nrm
            if pinned:
                for ei, vec in pinned.items():
                    V[ei] = vec
            dab = np.sum(V[a] * V[b], axis=1)
            dbc = np.sum(V[b] * V[c], axis=1)
            dca = np.sum(V[c] * V[a], axis=1)
            loss = float(np.sum(dab * dab + dbc * dbc + dca * dca))
            G = np.zeros_like(V)
            np.add.at(G, a, 2.0 * (dab[:, None] * V[b] + dca[:, None] * V[c]))
            np.add.at(G, b, 2.0 * (dab[:, None] * V[a] + dbc[:, None] * V[c]))
            np.add.at(G, c, 2.0 * (dbc[:, None] * V[b] + dca[:, None] * V[a]))
            Gf = G[free_idx]
            Vf = V[free_idx]
            G_tan = (Gf - np.sum(Gf * Vf, axis=1, keepdims=True) * Vf) / nrm
            return loss, G_tan.ravel()

        r = minimize(fg, x0, jac=True, method="L-BFGS-B", options={"maxiter": 1000, "ftol": 1e-16, "gtol": 1e-14})
        if r.fun < best_loss:
            V = np.zeros((n_edges, 3), dtype=float)
            Uf = r.x.reshape(n_free, 3)
            V[free_idx] = Uf / np.linalg.norm(Uf, axis=1, keepdims=True)
            if pinned:
                for ei, vec in pinned.items():
                    V[ei] = vec
            best_V = V
            best_loss = float(r.fun)
            if best_loss < 1e-14:
                break
    return best_loss, best_V


def build_minus_edge_gadget(w, e_idx: int = 0):
    """Cut edge e_idx=(u0,v0) into TWO dangling half-edges d0 (at u0) and d1 (at v0)."""
    u0, v0 = w.edges[e_idx]
    inc = [[] for _ in range(w.n)]
    eid = 0
    for i, (u, v) in enumerate(w.edges):
        if i == e_idx:
            continue
        inc[u].append(eid); inc[v].append(eid)
        eid += 1
    d0 = eid; d1 = eid + 1
    inc[u0].append(d0)
    inc[v0].append(d1)
    return eid + 2, [tuple(inc[v]) for v in range(w.n)], (d0, d1)


def main() -> None:
    t0 = time.time()
    webs = {w.name: w for w in build_gauntlet()}

    print("=" * 84)
    print("CHECK 1: FIXED COMPLEX GRADIENT M_C vs M_R ON BRIDGED EARS & SNARKS (must have M_C <= M_R!)")
    print("=" * 84)
    for name in ("K4", "Prism3", "Cube", "Prism5", "Dodecahedron"):
        w = webs[name]
        m_ear, trips, _ = build_bridge_ear(w)
        lR, _ = opt_MR_pinned(m_ear, trips, trials=30, seed=11)
        lC, _ = opt_MC_fixed(m_ear, trips, trials=30, seed=22)
        print(f"  Ear_{name:13s} (V={w.n+1:2d}, BRIDGE):  M_R = {lR:.3e}   M_C = {lC:.3e}")

    pet = webs["Petersen_T2"]
    bl1 = webs["Blanusa1"]
    bl2_e = build_blanusa2()
    p_dod_e = inflate_vertex_with_gadget(10, pet.edges, 0, 20, webs["Dodecahedron"].edges, 0)
    for sname, sn, sedges in [
        ("Petersen_T2", 10, pet.edges),
        ("Blanusa1", 18, bl1.edges),
        ("Blanusa2", 18, bl2_e),
        ("Flower_J5", 20, webs["Flower_J5"].edges),
        ("Pet_x_Dod", 28, p_dod_e),
    ]:
        trips = graph_to_triples(sn, sedges)
        lR, _ = opt_MR_pinned(len(sedges), trips, trials=30, seed=33)
        lC, _ = opt_MC_fixed(len(sedges), trips, trials=30, seed=44)
        print(f"  {sname:14s} (V={sn:2d}, SNARK):   M_R = {lR:.3e}   M_C = {lC:.3e}")

    print("\n" + "=" * 84)
    print("CHECK 2: CAN (G - e) HAVE NON-PARALLEL DANGLING EDGES (d0 . d1 = 0, i.e., ORTHOGONAL)?!")
    print("         (If YES -> subdividing e with a bridge IMMEDIATELY gives a bridged graph in M_R!)")
    print("=" * 84)
    for name in ("K4", "Cube", "Prism5", "Dodecahedron", "V19_Dual"):
        w = webs[name]
        m_g, trips, (d0, d1) = build_minus_edge_gadget(w, e_idx=0)
        # Pin d0 = (1,0,0), d1 = (cos 30, sin 30, 0) -> angle 30 deg (non-parallel!)
        pin30 = {d0: np.array([1.0, 0.0, 0.0]), d1: np.array([math.cos(math.pi / 6), math.sin(math.pi / 6), 0.0])}
        lR30, _ = opt_MR_pinned(m_g, trips, trials=40, seed=55, pinned=pin30)
        # Pin d0 = (1,0,0), d1 = (0,1,0) -> angle 90 deg (orthogonal = BRIDGE!)
        pin90 = {d0: np.array([1.0, 0.0, 0.0]), d1: np.array([0.0, 1.0, 0.0])}
        lR90, _ = opt_MR_pinned(m_g, trips, trials=40, seed=66, pinned=pin90)
        print(f"  {name:12s} - e (V={w.n:2d}):  M_R(angle=30 deg) = {lR30:.3e}   M_R(angle=90 deg = BRIDGE) = {lR90:.3e}")

    print("\n" + "=" * 84)
    print("CHECK 3: CAN (G - v) HAVE NON-ORTHOGONAL DANGLING EDGES (d0 . d1 = 0.5, angle 60 deg)?!")
    print("=" * 84)
    for name in ("K4", "Cube", "Prism5", "Dodecahedron", "V19_Dual"):
        w = webs[name]
        m_g, trips, (d0, d1, d2) = build_minus_vertex_gadget(w, v_del=0)
        pin60 = {d0: np.array([1.0, 0.0, 0.0]), d1: np.array([0.5, math.sqrt(3) / 2, 0.0])}
        lR60, V60 = opt_MR_pinned(m_g, trips, trials=50, seed=77, pinned=pin60)
        pin60c = {d0: np.array([1.0, 0.0, 0.0], dtype=np.complex128),
                  d1: np.array([0.5, math.sqrt(3) / 2, 0.0], dtype=np.complex128)}
        lC60, _ = opt_MC_fixed(m_g, trips, trials=25, seed=88, pinned=pin60c)
        print(f"  {name:12s} - v (V={w.n-1:2d}):  M_R(d0.d1=0.5) = {lR60:.3e}   M_C(d0.d1=0.5) = {lC60:.3e}")
        if lR60 < 1e-10 or lC60 < 1e-10:
            print(f"    *** BOOM!! {name} - v REALIZES NON-ORTHOGONAL DANGLING EDGES!! ***")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
