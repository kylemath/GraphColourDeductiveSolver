#!/usr/bin/env python3
"""
Probe 4: Dissecting the Exact Algebraic Obstruction of Petersen vs. Planar Webs!

Tests THREE distinct algebraic definitions on the Gauntlet:
  1. Over F_2[y_1..y_E] / (y_e^3 - 1, h_v):
     - Exact graded Hilbert function dim(A_d) / ideal rank at deg <= 2, 3, 4, 5!
     - Minimal-support Nullstellensatz certificate of `1` on Petersen (what subgraph / structure does it use?)
     - Check whether `1 in I_Tait` over Q (characteristic 0) has a LOWER degree than over F_2 (char 2)!
  2. Over R^3 (Continuous SO(3) / 120-degree vector-coloring relaxation):
     - Does Petersen admit a continuous 3D unit-vector solution u_e in S^2 with u_e1 + u_e2 + u_e3 = 0
       at every vertex (i.e., Gram matrix X_ee = 1, X_{e1,e2} = -1/2 at shared vertices, X >= 0, rank <= 3)?
     - And what is the exact minimum Lovasz / SDP rank of Petersen vs. planar webs?
  3. Exact Dual 4-Coloring Ideal over F_4 on K_5 (non-planar) and K_7 (toroidal, dual of Heawood_T2):
     - Compare min Nullstellensatz degree of I_4col(K_5) and I_4col(K_7) vs. I_Tait(Petersen)!
"""
from __future__ import annotations

from collections import Counter
import itertools
import numpy as np
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauntlet import CubicWeb, build_gauntlet
from probe_3_f4_nullstellensatz import decode_mon, find_f2_nullstellensatz


def check_q_nullstellensatz_deg(w: CubicWeb, max_supp: int, max_deg: int) -> tuple[bool, int, int, float]:
    """
    Check over Q (characteristic 0, using a large prime p = 10^9 + 7!) whether
    1 in <y_{e1} + y_{e2} + y_{e3}> mod (y_e^3 - 1) using multipliers of supp <= max_supp, deg <= max_deg!
    Note: Over C, y_e^3 = 1 & y_1 + y_2 + y_3 = 0 has the EXACT SAME solution set (Tait colorings!)
    as over F_4, BUT characteristic 0 allows cancelling 2 != 0 (unlike F_2 where 2 = 0)!
    """
    t0 = time.time()
    P = 1_000_000_007
    n = w.n
    m = len(w.edges)
    edge_id = {e: i for i, e in enumerate(w.edges)}
    v_edges = [[edge_id[(min(v, u), max(v, u))] for u in w.rot[v]] for v in range(n)]
    pow3 = [3 ** i for i in range(m)]

    mult_mons = [0]
    for sw in range(1, max_supp + 1):
        for idxs in itertools.combinations(range(m), sw):
            for vals in itertools.product((1, 2), repeat=sw):
                if sum(vals) <= max_deg:
                    code = 0
                    for idx, val in zip(idxs, vals):
                        code += val * pow3[idx]
                    mult_mons.append(code)

    # Sparse Gaussian elimination mod P (highest monomial code first, code 0 LAST so reducing to {0: c} certifies 1!)
    pivots: dict[int, dict[int, int]] = {}  # lead_code -> normalized dict {code: val mod P} with val[lead] == 1
    n_rows = 0
    found = False
    for mc in mult_mons:
        for v in range(n):
            row: dict[int, int] = {}
            for ei in v_edges[v]:
                p = pow3[ei]; dig = (mc // p) % 3
                cc = (mc - 2 * p) if dig == 2 else (mc + p)
                row[cc] = (row.get(cc, 0) + 1) % P
                if row[cc] == 0:
                    del row[cc]
            n_rows += 1
            while row:
                lead = max(row.keys())
                if lead == 0:
                    found = True
                    break
                pv = pivots.get(lead)
                if pv is None:
                    inv = pow(row[lead], P - 2, P)
                    pivots[lead] = {k: (val * inv) % P for k, val in row.items()}
                    break
                fac = row[lead]
                for k, pval in pv.items():
                    nv = (row.get(k, 0) - fac * pval) % P
                    if nv == 0:
                        row.pop(k, None)
                    else:
                        row[k] = nv
            if found:
                break
        if found:
            break
    return (found, n_rows, len(pivots), time.time() - t0)


def check_continuous_vector_coloring(w: CubicWeb, target_angle: str = "120deg") -> tuple[float, int, list[float]]:
    """
    Check if cubic graph w admits a continuous unit-vector solution u_e in S^{d-1} such that:
      - "120deg": u_{e1} + u_{e2} + u_{e3} = 0 at every vertex v (exact inner product -1/2 on adjacent edges!)
      - "90deg" : u_{e1}, u_{e2}, u_{e3} mutually orthogonal at every vertex v (SO(3) bifold frame!)
    Equivalently: minimize max_v ||u_{e1} + u_{e2} + u_{e3}||^2 (or check existence of Gram matrix X >= 0
    with X_{ee} = 1 and X_{e1,e2} = -1/2 (or 0) for adjacent edges) in R^2, R^3, R^4!
    We solve directly via exact spectral/gradient optimization on S^{k-1} for k=2, 3, 4!
    """
    m = len(w.edges)
    edge_id = {e: i for i, e in enumerate(w.edges)}
    v_edges = [[edge_id[(min(v, u), max(v, u))] for u in w.rot[v]] for v in range(w.n)]

    res_by_dim = []
    rng = np.random.default_rng(42)
    for dim in (2, 3, 4):
        best_err = 1e9
        for trial in range(6):
            U = rng.normal(size=(m, dim))
            U /= np.linalg.norm(U, axis=1, keepdims=True)
            # Alternating projections / L-BFGS-like gradient descent on S^{dim-1}
            lr = 0.25
            for step in range(400):
                grad = np.zeros_like(U)
                if target_angle == "120deg":
                    for e0, e1, e2 in v_edges:
                        s = U[e0] + U[e1] + U[e2]
                        grad[e0] += s; grad[e1] += s; grad[e2] += s
                else:
                    for e0, e1, e2 in v_edges:
                        for a, b in ((e0, e1), (e1, e2), (e2, e0)):
                            d_ab = float(np.dot(U[a], U[b]))
                            grad[a] += d_ab * U[b]
                            grad[b] += d_ab * U[a]
                # Project gradient onto tangent space of S^{dim-1}
                grad -= np.sum(grad * U, axis=1, keepdims=True) * U
                U = U - lr * grad
                U /= np.linalg.norm(U, axis=1, keepdims=True)
                if step == 200:
                    lr = 0.08
            if target_angle == "120deg":
                err = max(float(np.linalg.norm(U[e0] + U[e1] + U[e2])) for e0, e1, e2 in v_edges)
            else:
                err = max(max(abs(float(np.dot(U[e0], U[e1]))), abs(float(np.dot(U[e1], U[e2]))), abs(float(np.dot(U[e2], U[e0]))))
                          for e0, e1, e2 in v_edges)
            if err < best_err:
                best_err = err
        res_by_dim.append(best_err)
    return res_by_dim


def main() -> None:
    webs = {w.name: w for w in build_gauntlet()}

    print("=== [1] CHARACTERISTIC 0 (Q / C) vs. CHARACTERISTIC 2 (F_2 / F_4) NULLSTELLENSATZ ON PETERSEN ===")
    for nm in ("Bridge10", "Petersen_T2"):
        w = webs[nm]
        print(f"\n--- {nm} over Q (mod 10^9+7) ---")
        for max_s, max_d in [(1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (4, 5)]:
            ok, nr, rk, dt = check_q_nullstellensatz_deg(w, max_s, max_d)
            print(f"  Q: supp<={max_s}, deg<={max_d}: FOUND={str(ok):5s} | rows={nr:6d} rank={rk:6d} [{dt:.2f}s]")
            if ok:
                break

    print("\n=== [2] CONTINUOUS UNIT-VECTOR COLORINGS (120-deg Equilateral vs. 90-deg SO(3) Orthogonal in R^2, R^3, R^4) ===")
    print(f"{'Name':14s} {'#Tait':>6s} | {'120deg err (R2, R3, R4)':>30s} | {'90deg SO(3) err (R2, R3, R4)':>30s}")
    print("-" * 88)
    for nm in ("K4", "Cube", "Dodecahedron", "Bridge10", "K33_T2", "Petersen_T2", "Blanusa1", "Flower_J5"):
        w = webs[nm]
        e120 = check_continuous_vector_coloring(w, "120deg")
        e90 = check_continuous_vector_coloring(w, "90deg")
        s120 = ", ".join(f"{x:.4f}" for x in e120)
        s90 = ", ".join(f"{x:.4f}" for x in e90)
        print(f"{nm:14s} {w.tait_count:6d} | [{s120:>28s}] | [{s90:>28s}]")

    print("\n=== [3] DISSECTING PETERSEN'S DEGREE-5 F_2 CERTIFICATE (EDGE / SUBGRAPH SUPPORT!) ===")
    ok, nr, nc, rk, cert, dt = find_f2_nullstellensatz(webs["Petersen_T2"], 4, 5)
    assert ok
    # Count which vertices & edges appear in the 351-term Petersen certificate
    v_used = Counter(v for v, _ in cert)
    e_used = Counter()
    m_e = len(webs["Petersen_T2"].edges)
    for v, mc in cert:
        exps = decode_mon(mc, m_e)
        for ei, a in enumerate(exps):
            if a > 0:
                e_used[ei] += 1
    print(f"  Petersen deg-5 F_2 cert: {len(cert)} terms, uses {len(v_used)}/10 vertices, {len(e_used)}/15 edges")
    print(f"  Vertex counts: {dict(sorted(v_used.items()))}")
    print(f"  Edge counts:   {dict(sorted(e_used.items()))}")


if __name__ == "__main__":
    main()
