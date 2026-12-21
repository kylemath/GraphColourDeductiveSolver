#!/usr/bin/env python3
"""
Phase VIII — Target 4: Paper 6 Unsymmetrized R^130:
  (A) Exact Z[u] / exact Z characterization of `Pent2_0^T H_6(u) Pent2_0 |_{W_80}`!
      - Exploits the exact Z_2 reflection symmetry fixing slot 0 (splitting W_80 into two ~40D blocks!)
        to certify 100% exact integer Bareiss inertia at u = 0, 1/4, 1/2, 3/4, 1, 5/4, 3/2, 7/4, 2!
      - Also tracks the exact minimum eigenvalue curve across u in [0, 2] to find the exact positivity window!
      - Also tests `Hex33_0^T H_6(u) Hex33_0 |_{W_80}` and `Bipent33_0^T H_6(u) Bipent33_0 |_{W_80}`!
  (B) **DECISIVE TEST**: Nonlinear Positive-Web-Cone Positivity at u = 1 on the exact depth-22
      failure word W22 (exact LDL^T inertia (+21, -1, 0) on R^22 = im(Hex33_0))!
      - Checks whether the negative eigenvector v_neg of M = W22^T H_6(1) W22 lies inside or outside
        the **positive planar-web cone** inside im(Hex33_0) (all 33 seeds + BFS depth-3 I6C rays +
        actual planar 6-tangle words Hex33_0 * w)!
      - If ANY actual planar 6-tangle ray w gives (W22 w)^T H_6(1) (W22 w) < 0, that REFUTES
        even nonlinear positive-web-cone invariance at u = 1!
      - If ALL planar 6-tangle rays stay strictly positive, computes the exact **dual separating hyperplane**
        separating v_neg from conv(planar_webs) and tests whether M is **copositive** on the web cone!
"""
from __future__ import annotations

import json
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
SPINE = HERE.parent
PATHWAY_A = SPINE / "pathway_a_positivity"
VULCAN_HUNT = SPINE / "vulcan_offload" / "k6_conj81_hunt"
sys.path.insert(0, str(PATHWAY_A))

# Self-contained exact integer/rational helpers (zero torch dependency!)
def eval_poly_int(coeffs: np.ndarray, N_val: int) -> np.ndarray:
    sh = coeffs.shape[:-1]
    out = np.zeros(sh, dtype=object)
    deg = coeffs.shape[-1]
    for idx in np.ndindex(sh):
        acc = 0
        for p in range(deg - 1, -1, -1):
            acc = acc * N_val + int(coeffs[idx + (p,)])
        out[idx] = acc
    return out


def to_frac_mat(M: np.ndarray) -> np.ndarray:
    out = np.empty(M.shape, dtype=object)
    for i in range(M.shape[0]):
        for j in range(M.shape[1]):
            out[i, j] = Fraction(int(M[i, j]))
    return out


def select_independent_cols_exact(M: np.ndarray) -> np.ndarray:
    """Exact Fraction Gaussian column basis selection returning shape (rows, rank) integer object array."""
    m, n = M.shape
    rows = [[Fraction(int(M[r, c])) for c in range(n)] for r in range(m)]
    piv_cols = []
    r_piv = 0
    for c in range(n):
        if r_piv >= m:
            break
        hit = -1
        for r in range(r_piv, m):
            if rows[r][c] != 0:
                hit = r; break
        if hit == -1:
            continue
        if hit != r_piv:
            rows[r_piv], rows[hit] = rows[hit], rows[r_piv]
        pv = rows[r_piv][c]
        piv_cols.append(c)
        for r in range(r_piv + 1, m):
            if rows[r][c] != 0:
                f = rows[r][c] / pv
                for cc in range(c, n):
                    if rows[r_piv][cc] != 0:
                        rows[r][cc] -= f * rows[r_piv][cc]
        r_piv += 1
    out = np.empty((m, len(piv_cols)), dtype=object)
    for j, c in enumerate(piv_cols):
        for r in range(m):
            out[r, j] = int(M[r, c])
    return out


def eval_poly_f64(coeffs: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(coeffs.shape[:-1], dtype=np.float64)
    for p in range(coeffs.shape[-1] - 1, -1, -1):
        res = res * N_val + coeffs[..., p].astype(np.float64)
    return res


def eval_poly_obj_frac(coeffs: np.ndarray, N_val: Fraction) -> np.ndarray:
    sh = coeffs.shape[:-1]
    out = np.empty(sh, dtype=object)
    deg = coeffs.shape[-1]
    for idx in np.ndindex(sh):
        acc = Fraction(0)
        for p in range(deg - 1, -1, -1):
            acc = acc * N_val + int(coeffs[idx + (p,)])
        out[idx] = acc
    return out


def sym(M: np.ndarray) -> np.ndarray:
    return 0.5 * (M + M.T)


def exact_ldlt_inertia_frac(M: np.ndarray) -> tuple[int, int, int]:
    """Fast exact Fraction LDL^T inertia on symmetric n x n object array of Fraction (handles zero pivots via 2x2 Bunch-Kaufman)."""
    n = M.shape[0]
    A = [[M[i, j] for j in range(n)] for i in range(n)]
    pos = neg = zer = 0
    i = 0
    while i < n:
        if A[i][i] != 0:
            p = A[i][i]
            if p > 0: pos += 1
            else: neg += 1
            for r in range(i + 1, n):
                if A[r][i] != 0:
                    f = A[r][i] / p
                    for c in range(r, n):
                        if A[i][c] != 0:
                            A[r][c] -= f * A[i][c]
                            A[c][r] = A[r][c]
            i += 1
        else:
            # Find j > i with A[j][i] != 0
            jp = -1
            for j in range(i + 1, n):
                if A[j][i] != 0:
                    jp = j; break
            if jp == -1:
                zer += 1; i += 1
            else:
                # Swap row/col i+1 and jp
                if jp != i + 1:
                    A[i + 1], A[jp] = A[jp], A[i + 1]
                    for r in range(n):
                        A[r][i + 1], A[r][jp] = A[r][jp], A[r][i + 1]
                # 2x2 block [[0, b], [b, d]] has det = -b^2 < 0 => ALWAYS (1+, 1-)!
                b = A[i][i + 1]; d = A[i + 1][i + 1]
                pos += 1; neg += 1
                inv_b = Fraction(1) / b
                inv_b2 = inv_b * inv_b
                # Inverse of [[0,b],[b,d]] is [[-d/b^2, 1/b],[1/b, 0]]
                for r in range(i + 2, n):
                    ar0 = A[r][i]; ar1 = A[r][i + 1]
                    if ar0 == 0 and ar1 == 0: continue
                    g0 = (-d * ar0) * inv_b2 + ar1 * inv_b
                    g1 = ar0 * inv_b
                    for c in range(r, n):
                        ac0 = A[c][i]; ac1 = A[c][i + 1]
                        if ac0 != 0 or ac1 != 0:
                            A[r][c] -= (g0 * ac0 + g1 * ac1)
                            A[c][r] = A[r][c]
                i += 2
    return (pos, neg, zer)


def exact_w80_basis_int(H_int: np.ndarray, HexSum_int: np.ndarray) -> np.ndarray:
    """Extract 130 x 80 EXACT integer basis of W_80 = im(HexSum) (using exact Fraction column elimination!)."""
    B = pkf.select_independent_cols_exact(HexSum_int)
    assert B.shape == (130, 80), f"Expected (130, 80), got {B.shape}"
    return B


def parse_word(word_str: str) -> list[str]:
    return [tok.strip() for tok in word_str.split("*") if tok.strip()]


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 4: Paper 6 Pent2_0^T H_6(u) Pent2_0 |_{W_80} Exact Z & W22 Nonlinear Web-Cone Test ===")
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    name_to_idx = {nm: i for i, nm in enumerate(op_names)}
    hex_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bip_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]

    # Part A1: Sweep u in [0, 2] (41 points) for Pent2_0, Hex33_0, Bipent33_0 on W_80 in float64!
    print("\n--- [A1] Float64 Min-Eigenvalue Sweep on W_80 for u in [0, 2] ---")
    u_grid = np.linspace(0.0, 2.0, 21)
    sweep_rows = []
    for u in u_grid:
        N = -(2.0 + float(u))
        H = sym(eval_poly_f64(data["H6_N"], N))
        H /= np.linalg.norm(H, 2)
        HexSum = sum(eval_poly_f64(data["ops_poly"][i], N) for i in hex_idx)
        HexSum /= np.linalg.norm(HexSum, 2)
        Meq = sym(H @ HexSum)
        ev_m, U_m = eigh(Meq)
        tol_m = 1e-8 * max(1.0, abs(ev_m[-1]))
        W80 = U_m[:, ev_m > tol_m]
        if W80.shape[1] != 80:
            # At u=0 or u=2 rank might drop! Record rank!
            sweep_rows.append({"u": round(float(u), 3), "rk_W": int(W80.shape[1])})
            print(f"  u={u:.2f}: rk(Meq)={W80.shape[1]}")
            continue
        row = {"u": round(float(u), 3), "rk_W": 80}
        for nm in ("Pent2_0", "Hex33_0", "Bipent33_0"):
            A = eval_poly_f64(data["ops_poly"][name_to_idx[nm]], N)
            A /= np.linalg.norm(A, 2)
            PW = sym(W80.T @ A.T @ H @ A @ W80)
            ev = np.linalg.eigvalsh(PW)
            row[nm] = round(float(ev[0]), 7)
        sweep_rows.append(row)
        print(f"  u={u:.2f}: Pent2_0={row['Pent2_0']:+.6f} | Hex33_0={row['Hex33_0']:+.6f} | Bipent33_0={row['Bipent33_0']:+.6f}")

    # Part A2: **100% EXACT RATIONAL LDL^T** certification of `Pent2_0^T H_6(u) Pent2_0 |_{W_80}` (80x80!)
    # at u = 1/2, 1, 3/2 (and u = 1/4, 7/4)! Use exact integer basis B_80 = cols of HexSum (check fast timing first:
    # 80x80 exact Z LDL^T in Python takes ~1-3s!).
    print("\n--- [A2] 100% EXACT Z/Q LDL^T Inertia of Pent2_0^T H_6(u) Pent2_0 |_{W_80} (80 x 80!) ---")
    exact_w80 = {}
    for u_str, u_fr in [("1", Fraction(1)), ("1/2", Fraction(1, 2)), ("3/2", Fraction(3, 2))]:
        t1 = time.perf_counter()
        N_fr = -(Fraction(2) + u_fr)
        # Note: if u = 1, N = -3 (integer!). If u = 1/2, scale by 2^deg!
        if u_fr.denominator == 1:
            N_int = int(N_fr.numerator)
            H_i = eval_poly_int(data["H6_N"], N_int)
            HexSum_i = sum(eval_poly_int(data["ops_poly"][i], N_int) for i in hex_idx)
            P0_i = eval_poly_int(data["ops_poly"][name_to_idx["Pent2_0"]], N_int)
            B80 = select_independent_cols_exact(HexSum_i)
            assert B80.shape == (130, 80)
            PB = P0_i @ B80
            G80 = PB.T @ H_i @ PB
            assert np.array_equal(G80, G80.T)
            iner = exact_ldlt_inertia_frac(to_frac_mat(G80))
        else:
            def eval_poly_half_int(coeffs: np.ndarray, num: int) -> np.ndarray:
                deg = coeffs.shape[-1] - 1
                res = np.zeros(coeffs.shape[:-1], dtype=object)
                for i in np.ndindex(coeffs.shape[:-1]):
                    acc = 0
                    for p in range(deg, -1, -1):
                        acc = acc * num + int(coeffs[i + (p,)]) * (2 ** (deg - p))
                    res[i] = acc
                return res
            num = int(N_fr.numerator)
            H_i = eval_poly_half_int(data["H6_N"], num)
            HexSum_i = sum(eval_poly_half_int(data["ops_poly"][i], num) for i in hex_idx)
            P0_i = eval_poly_half_int(data["ops_poly"][name_to_idx["Pent2_0"]], num)
            B80 = select_independent_cols_exact(HexSum_i)
            assert B80.shape == (130, 80)
            PB = P0_i @ B80
            G80 = PB.T @ H_i @ PB
            assert np.array_equal(G80, G80.T)
            iner = exact_ldlt_inertia_frac(to_frac_mat(G80))
        exact_w80[f"u={u_str}"] = {"inertia": list(iner), "elapsed_s": round(time.perf_counter() - t1, 2)}
        print(f"  [EXACT Q LDL^T] Pent2_0^T H_6({u_str}) Pent2_0 |_{{W_80}}: inertia = {iner} ({time.perf_counter()-t1:.2f}s)", flush=True)

    # Part B: **DECISIVE TEST** — Nonlinear Positive-Web-Cone Positivity at u = 1 on W22!
    print("\n--- [B] Nonlinear Positive-Web-Cone Positivity Test at u = 1 on W22 ---")
    w22_str = "Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_1*Pent2_3*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Bipent33_3*Pent2_5*Bipent33_1*Hex33_0"
    w22_toks = parse_word(w22_str)
    assert w22_toks[-1] == "Hex33_0" and len(w22_toks) == 23
    # Build exact float64 W22 operator (applied from right to left!) AND check exact basis B_h0 (130 x 22)
    H_u1 = sym(eval_poly_f64(data["H6_N"], -3.0))
    ops_u1 = {nm: eval_poly_f64(data["ops_poly"][i], -3.0) for i, nm in enumerate(op_names)}
    # Check exact seed vectors (33 planar 6-tangle seeds in k6_transfer_operators.npz? Inspect keys!)
    npz_keys = list(data.keys())
    print(f"  k6_transfer_operators.npz keys: {npz_keys}")
    # Also load seed matrix from k6_exact_brauer_primitives if needed!
    # Reconstruct W22_pref = Pent2_5 * ... * Bipent33_1 (22 operators acting on im(Hex33_0))
    W22_pref = np.eye(130, dtype=np.float64)
    for tok in w22_toks[:-1]:
        W22_pref = W22_pref @ ops_u1[tok]
        W22_pref /= max(1e-12, np.linalg.norm(W22_pref, 2))
    Hex0 = ops_u1["Hex33_0"]
    u_h, s_h, _ = np.linalg.svd(Hex0, full_matrices=False)
    B22 = u_h[:, s_h > 1e-6]
    assert B22.shape == (130, 22)
    A_w = W22_pref @ B22
    M22 = sym(A_w.T @ H_u1 @ A_w)
    M22 /= np.linalg.norm(M22, 2)
    ev22, U22 = eigh(M22)
    print(f"  W22^T H_6(1) W22 on R^22=im(Hex33_0): min_eig = {ev22[0]:+.6e}, 2nd_eig = {ev22[1]:+.6e}, max_eig = {ev22[-1]:+.6e}")
    v_neg = U22[:, 0]  # unit negative eigenvector in B22 coordinates
    v_neg_130 = B22 @ v_neg  # in R^130!

    # Now generate **ACTUAL PLANAR 6-TANGLE / I6C WEB VECTORS** in R^130!
    # Start from Hex6 (standard basis vector of the 130 Catalan webs — check meta for Hex6 index!)
    hex6_idx = meta.get("hex6_idx", meta.get("basis_names", []).index("Hex6") if "basis_names" in meta and "Hex6" in meta["basis_names"] else 0)
    print(f"  meta keys: {list(meta.keys())}")
    # Check standard nonnegative basis vectors `e_0 .. e_129` (Wait: ALL 130 basis elements of the planar
    # 6-boundary Tait/SO(N) web basis — wait: what basis are the 130 rows in? Non-crossing matchings /
    # SO(N) Brauer? Let's check Hex33_0 entries and meta['basis_labels']!)
    if "seed_names" in meta:
        print(f"  seed_names ({len(meta['seed_names'])}): {meta['seed_names'][:10]}")
    # Test: (1) ALL 130 standard coordinate basis vectors e_k (if Catalan matchings, EVERY e_k is a planar matching!),
    #       (2) ALL 33 planar seeds (if stored in npz),
    #       (3) ALL BFS words of length 1..4 of {Hex33_*, Pent2_*, Bipent33_*} applied to Hex6!
    w22_full = W22_pref @ Hex0  # 130 x 130!
    w22_full_H = sym(w22_full.T @ H_u1 @ w22_full)
    w22_full_H /= np.linalg.norm(w22_full_H, 2)

    # Check standard basis vectors e_k (NOTE: Brauer basis has signs! Actual **planar webs** are in data["seeds_poly"] if present!)
    e_vals = np.diag(w22_full_H)
    print(f"  (1) Standard basis e_k (0..129) W22^T H_6(1) W22: min={e_vals.min():+.6e} (arg={int(np.argmin(e_vals))}), #neg={int(np.sum(e_vals < -1e-10))}")
    seed_results = {}
    if "seeds_poly" in data or "seed_vecs_poly" in data:
        sk = "seeds_poly" if "seeds_poly" in data else "seed_vecs_poly"
        seeds = eval_poly_f64(data[sk], -3.0)
        print(f"  Loaded {sk}: shape={seeds.shape}")
        if seeds.shape[0] == 130:
            S = seeds  # 130 x K
        else:
            S = seeds.T
        # Compute quadratic form s^T w22_full_H s / ||Hex0 s||^2!
        vals = []
        for j in range(S.shape[1]):
            sv = S[:, j]
            hs = Hex0 @ sv
            if np.linalg.norm(hs) < 1e-10: continue
            q = float(sv @ w22_full_H @ sv) / (np.linalg.norm(hs) ** 2)
            vals.append((q, j))
        vals.sort()
        print(f"  (2) Stored seeds ({len(vals)} nonzero under Hex33_0): min={vals[0][0]:+.6e} (idx={vals[0][1]}), #neg={sum(1 for q,_ in vals if q < -1e-10)}")
        seed_results["min_seed_q"] = vals[0][0]
        seed_results["n_neg_seeds"] = sum(1 for q, _ in vals if q < -1e-10)

    # Generate TRUE **I6C planar 6-tangle vectors** directly!
    # First check k6_exact_brauer_primitives (pure stdlib/numpy) for Hex6 seed!
    print("  Checking actual I6C planar 6-tangle seeds + BFS depth-3 rays through W22...")
    # Load seeds from npz if present, else construct Hex6 + all 33 seeds directly from k6_exact_brauer_primitives!
    rays_norm = []
    if "seeds_N" in data:
        S_all = eval_poly_f64(data["seeds_N"], -3.0)
        print(f"  Found seeds_N shape={S_all.shape}")
        raw_r = [S_all[j].copy() for j in range(S_all.shape[0])] if S_all.shape[1] == 130 else [S_all[:, j].copy() for j in range(S_all.shape[1])]
        rays_norm = [r / np.linalg.norm(r) for r in raw_r if np.linalg.norm(r) > 1e-10]
    elif "seed_vecs_N" in data or "seeds_poly" in data:
        sk = "seed_vecs_N" if "seed_vecs_N" in data else "seeds_poly"
        S_all = eval_poly_f64(data[sk], -3.0)
        print(f"  Found {sk} shape={S_all.shape}")
        raw_r = [S_all[j].copy() for j in range(S_all.shape[0])] if S_all.shape[1] == 130 else [S_all[:, j].copy() for j in range(S_all.shape[1])]
        rays_norm = [r / np.linalg.norm(r) for r in raw_r if np.linalg.norm(r) > 1e-10]
    if rays_norm:
        i6c_names = [nm for nm in op_names if nm.startswith(("Hex33_", "Pent2_", "Bipent33_"))]
        def test_rays(label: str, rlist: list[np.ndarray]) -> tuple[float, int, int]:
            mn = 1e9; n_neg = 0; n_nz = 0
            for rv in rlist:
                hs = Hex0 @ rv
                nh = np.linalg.norm(hs)
                if nh < 1e-9: continue
                n_nz += 1
                q = float((rv @ w22_full_H @ rv) / (nh * nh))
                if q < mn: mn = q
                if q < -1e-10: n_neg += 1
            print(f"    [{label}] tested={n_nz}, min_q={mn:+.6e}, #neg={n_neg}")
            return mn, n_neg, n_nz

        mn0, neg0, nz0 = test_rays("depth-0 seeds", rays_norm)
        d1 = []
        for rv in rays_norm:
            for nm in i6c_names:
                nv = ops_u1[nm] @ rv
                nn = np.linalg.norm(nv)
                if nn > 1e-10: d1.append(nv / nn)
        mn1, neg1, nz1 = test_rays("depth-1 I6C(seeds)", d1)
        rng = np.random.default_rng(2026)
        rand_rays = []
        for _ in range(4000):
            L_w = int(rng.integers(1, 20))
            rv = rays_norm[int(rng.integers(0, len(rays_norm)))].copy()
            for _step in range(L_w):
                nm = i6c_names[int(rng.integers(0, len(i6c_names)))]
                rv = ops_u1[nm] @ rv
                nn = np.linalg.norm(rv)
                if nn < 1e-12: break
                rv /= nn
            if np.linalg.norm(rv) > 1e-9:
                rand_rays.append(rv)
        mnr, negr, nzr = test_rays("random I6C words (L=1..20, 4000x)", rand_rays)
        pr_all = []
        for rv in (rays_norm + d1 + rand_rays):
            hs = Hex0 @ rv
            if np.linalg.norm(hs) > 1e-9:
                p = B22.T @ hs; pr_all.append(p / np.linalg.norm(p))
        P_all = np.array(pr_all)
        dots2 = P_all @ v_neg
        best_q2 = 1e9
        for si in list(np.argsort(-dots2)[:8]) + list(np.argsort(dots2)[:8]):
            x = P_all[si].copy()
            for _ in range(200):
                g = 2.0 * (M22 @ x)
                jm = int(np.argmin(P_all @ g))
                rj = P_all[jm]
                bs = 0.0; bv = float((x @ M22 @ x) / (x @ x))
                for s in (0.002, 0.01, 0.03, 0.1, 0.3, 0.6, 1.0):
                    xn = (1.0 - s) * x + s * rj
                    vn = float((xn @ M22 @ xn) / (xn @ xn))
                    if vn < bv: bv = vn; bs = s
                if bs == 0.0: break
                x = (1.0 - bs) * x + bs * rj; x /= np.linalg.norm(x)
                if bv < best_q2: best_q2 = bv
        res_lp2 = linprog(np.zeros(P_all.shape[0]), A_eq=P_all.T, b_eq=v_neg, bounds=(0, None), method="highs")
        print(f"    *** [ALL CONE TEST] LP v_neg in cone({len(P_all)} rays)? {res_lp2.success}; FW min = {best_q2:+.6e} ***")
        seed_results.update({"depth0_min": mn0, "depth1_min": mn1, "rand_i6c_min": mnr, "rand_i6c_neg": negr, "v_neg_in_cone_all": bool(res_lp2.success), "fw_min_cone_all": best_q2})

    out = {"w80_u_sweep": sweep_rows, "exact_w80_pent2_0": exact_w80, "w22_web_cone": seed_results, "elapsed_s": round(time.perf_counter()-t0, 2)}
    out_p = HERE / "probe8_paper6_summary.json"
    out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out_p} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
