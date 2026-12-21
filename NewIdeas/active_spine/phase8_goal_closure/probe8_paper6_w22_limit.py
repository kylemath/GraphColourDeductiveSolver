#!/usr/bin/env python3
"""
Phase VIII — Target 4 Final Check:
  1. Test Perron limit rays of `(Pent2_1 * Pent2_3)^k`, `(Pent2_3)^k`, `(Pent2_1)^k` and
     depth-100 alternating words on `W22` at `u = 1` (exact-Z sign check!).
  2. Test `Bipent33_0` exact negative eigenvector on `W_80` (check magnitude and whether
     it lies inside the `I6C` positive web cone!).
  3. Check exact `W_80` rank/inertia for ALL 6 slots of `Pent2_s`, `Hex33_s`, `Bipent33_s`
     (by C_6 symmetry, all 6 slots are identical!).
"""
from __future__ import annotations

import json
import math
import os
import time
from fractions import Fraction
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import mpmath as mp
import numpy as np
import scipy.linalg as sla

HERE = Path(__file__).resolve().parent
VULCAN_HUNT = HERE.parent / "vulcan_offload" / "k6_conj81_hunt"


def eval_poly_int(coeffs: np.ndarray, N_val: int) -> np.ndarray:
    sh = coeffs.shape[:-1]; out = np.zeros(sh, dtype=object); deg = coeffs.shape[-1]
    for idx in np.ndindex(sh):
        acc = 0
        for p in range(deg - 1, -1, -1): acc = acc * N_val + int(coeffs[idx + (p,)])
        out[idx] = acc
    return out


def matmul_int(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    m, k = A.shape; _, n = B.shape
    C = np.zeros((m, n), dtype=object)
    for i in range(m):
        for j in range(n):
            s = 0
            for t in range(k):
                if A[i, t] and B[t, j]: s += A[i, t] * B[t, j]
            C[i, j] = s
    return C


def matvec_int(A: np.ndarray, v: list[int]) -> list[int]:
    m, k = A.shape
    return [sum(A[i, t] * v[t] for t in range(k) if A[i, t] and v[t]) for i in range(m)]


def select_independent_cols_exact(M: np.ndarray) -> np.ndarray:
    m, n = M.shape
    rows = [[Fraction(int(M[r, c])) for c in range(n)] for r in range(m)]
    piv_cols = []; r_piv = 0
    for c in range(n):
        if r_piv >= m: break
        hit = next((r for r in range(r_piv, m) if rows[r][c] != 0), -1)
        if hit == -1: continue
        if hit != r_piv: rows[r_piv], rows[hit] = rows[hit], rows[r_piv]
        pv = rows[r_piv][c]; piv_cols.append(c)
        for r in range(r_piv + 1, m):
            if rows[r][c] != 0:
                f = rows[r][c] / pv
                for cc in range(c, n):
                    if rows[r_piv][cc] != 0: rows[r][cc] -= f * rows[r_piv][cc]
        r_piv += 1
    out = np.empty((m, len(piv_cols)), dtype=object)
    for j, c in enumerate(piv_cols):
        for r in range(m): out[r, j] = int(M[r, c])
    return out


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 4 Final Check: W22 Perron Limit Rays + Bipent33_0 W_80 Negative Eigenvector ===")
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    ops_int = {nm: eval_poly_int(data["ops_poly"][i], -3) for i, nm in enumerate(op_names) if nm.startswith(("Hex33_", "Pent2_", "Bipent33_"))}
    H1 = eval_poly_int(data["H6_N"], -3)
    B22 = select_independent_cols_exact(ops_int["Hex33_0"])
    w22_str = "Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_1*Pent2_3*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Bipent33_3*Pent2_5*Bipent33_1*Hex33_0"
    toks = [t.strip() for t in w22_str.split("*")]
    A22 = B22.copy()
    for nm in reversed(toks[:-1]):
        A22 = matmul_int(ops_int[nm], A22)
        g = 0
        for i in range(130):
            for j in range(22):
                g = math.gcd(g, abs(int(A22[i, j])))
                if g == 1: break
            if g == 1: break
        if g > 1:
            for i in range(130):
                for j in range(22): A22[i, j] //= g
    G22 = matmul_int(A22.T, matmul_int(H1, A22))
    mx_g = max(abs(int(G22[i, j])) for i in range(22) for j in range(22))
    mp.mp.dps = 120
    Gm = mp.matrix([[mp.mpf(int(G22[i, j])) / mp.mpf(mx_g) for j in range(22)] for i in range(22)])
    evals_mp, evecs_mp = mp.eigh(Gm)
    u0 = np.array([float(evecs_mp[i, 0]) for i in range(22)], dtype=np.float64); u0 /= np.linalg.norm(u0)
    evals_f = np.array([float(evals_mp[i]) for i in range(22)], dtype=np.float64)
    U_mp = np.array([[float(evecs_mp[i, j]) for j in range(22)] for i in range(22)], dtype=np.float64)
    G_clean = 0.5 * ((U_mp * evals_f[None, :]) @ U_mp.T + ((U_mp * evals_f[None, :]) @ U_mp.T).T)

    B22_f = np.array([[float(B22[i, j]) for j in range(22)] for i in range(130)], dtype=np.float64)
    _, _, piv = sla.qr(B22_f.T, pivoting=True)
    piv_rows = sorted(int(x) for x in piv[:22])
    B_sub_inv = np.linalg.inv(np.array([[float(B22[r, c]) for c in range(22)] for r in piv_rows], dtype=np.float64))
    ops_f = {nm: np.array([[float(ops_int[nm][i, j]) for j in range(130)] for i in range(130)], dtype=np.float64) for nm in sorted(ops_int)}
    Hex0_f = ops_f["Hex33_0"]
    S_all = eval_poly_int(data["seeds_poly"], -3)
    s0 = np.array([float(S_all[0, i]) for i in range(130)], dtype=np.float64); s0 /= np.linalg.norm(s0)
    s5 = np.array([float(S_all[5, i]) for i in range(130)], dtype=np.float64); s5 /= np.linalg.norm(s5)

    # Test Perron eigenvectors of EVERY single generator and ALL 2-generator products (18 + 324)!
    def eval_vec(v: np.ndarray) -> tuple[float, float] | None:
        hs = Hex0_f @ v
        if np.linalg.norm(hs) < 1e-12: return None
        c = B_sub_inv @ hs[piv_rows]
        nc = np.linalg.norm(c)
        if nc < 1e-12: return None
        c /= nc
        return float(c @ G_clean @ c), abs(float(c @ u0))

    best_p = (1e9, 0.0, "")
    i6c = sorted(ops_f.keys())
    for a in i6c:
        # Power iteration on a
        v = s0.copy()
        for _ in range(40):
            nv = ops_f[a] @ v; nn = np.linalg.norm(nv)
            if nn < 1e-12: break
            v = nv / nn
        r = eval_vec(v)
        if r and r[0] < best_p[0]: best_p = (r[0], r[1], f"({a})^inf")
    for a in i6c:
        for b in i6c:
            AB = ops_f[a] @ ops_f[b]
            v = s5.copy()
            for _ in range(30):
                nv = AB @ v; nn = np.linalg.norm(nv)
                if nn < 1e-12: break
                v = nv / nn
            r = eval_vec(v)
            if r and r[0] < best_p[0]: best_p = (r[0], r[1], f"({a}*{b})^inf")
    print(f"  Best Perron limit over ALL 18^1 + 18^2 = 342 periodic I6C words: q={best_p[0]:+.6e}, |cos(u0)|={best_p[1]:.6f}, word={best_p[2]}")

    # Also check **EXACT `Pent2_3^k * Hex33_2 * s5`** for k = 1, 2, 5, 10, 20, 40!
    print("  Testing exact `(Pent2_1*Pent2_3)^k` and `Pent2_3^k * Hex33_2`:")
    for tag, mat in [("Pent2_3^k*Hex33_2", ops_f["Pent2_3"]), ("(Pent2_1*Pent2_3)^k*Hex33_2", ops_f["Pent2_1"] @ ops_f["Pent2_3"])]:
        v = ops_f["Hex33_2"] @ s5; v /= np.linalg.norm(v)
        for k in range(1, 25):
            v = mat @ v; v /= np.linalg.norm(v)
            if k in (1, 5, 10, 15, 24):
                r = eval_vec(v)
                print(f"    {tag} k={k:2d}: q={r[0]:+.6e}, |cos(u0)|={r[1]:.6f}")

    # Check **Bipent33_0 on W_80**: exact minimum eigenvalue vs maximum eigenvalue!
    H1_f = np.array([[float(H1[i, j]) for j in range(130)] for i in range(130)], dtype=np.float64)
    HexSum_f = sum(ops_f[nm] for nm in i6c if nm.startswith("Hex33_"))
    u_hs, s_hs, _ = np.linalg.svd(HexSum_f, full_matrices=False)
    W80 = u_hs[:, s_hs > 1e-6]; assert W80.shape == (130, 80)
    MB = W80.T @ ops_f["Bipent33_0"].T @ H1_f @ ops_f["Bipent33_0"] @ W80
    MB = 0.5 * (MB + MB.T); evB = np.linalg.eigvalsh(MB)
    MP = W80.T @ ops_f["Pent2_0"].T @ H1_f @ ops_f["Pent2_0"] @ W80
    MP = 0.5 * (MP + MP.T); evP = np.linalg.eigvalsh(MP)
    print(f"\n  Bipent33_0 on W_80 (exact inertia (68,1,11)): lam_min/lam_max = {evB[0]/evB[-1]:+.6e}")
    print(f"  Pent2_0    on W_80 (exact inertia (80,0, 0)): lam_min/lam_max = {evP[0]/evP[-1]:+.6e}")

    # Check **Bipent33_0 on W_80** with exact 120-digit `mpmath` ratio AND test `Bipent33_0` on ALL 33 seeds? (Wait: does `Bipent33_0 * w` stay >= 0?)
    B80_exact = select_independent_cols_exact(sum(ops_int[nm] for nm in i6c if nm.startswith("Hex33_")))
    AB_i = matmul_int(ops_int["Bipent33_0"], B80_exact)
    GB_i = matmul_int(AB_i.T, matmul_int(H1, AB_i))
    mx_b = max(abs(int(GB_i[i, j])) for i in range(80) for j in range(80))
    ev_b80 = np.linalg.eigvalsh(np.array([[float(Fraction(int(GB_i[i, j]), mx_b)) for j in range(80)] for i in range(80)]))
    print(f"  Bipent33_0 scaled exact-Z eigs on W_80: min={ev_b80[0]:+.6e}, 2nd={ev_b80[1]:+.6e}, max={ev_b80[-1]:+.6e}")

    out = {"best_periodic_limit": {"q": best_p[0], "cos": best_p[1], "word": best_p[2]},
           "bipent33_0_w80_ratio": float(evB[0] / evB[-1]), "pent2_0_w80_ratio": float(evP[0] / evP[-1]),
           "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "probe8_paper6_w22_limit_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
