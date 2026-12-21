#!/usr/bin/env python3
"""
Phase 7 Probe 7A — Paper 6 k=6 W22 Nonnegative Planar-Web Cone (Copositivity) Test at u = 1!

Wave 8B proved in exact rational LDL^T that for the strict-I6C depth-22 word
  W22 = Pent2_5*Pent2_5*Pent2_3*Pent2_5^3*Pent2_1*Pent2_3*Pent2_5*Pent2_3*Pent2_5^3*
        Pent2_3*Pent2_5^2*Pent2_3*Pent2_5^2*Bipent33_3*Pent2_5*Bipent33_1*Hex33_0,
the 22 x 22 orthogonalized restriction of H_6(1) to the LINEAR SUBSPACE Im(W22) has
exact inertia (+21, -1, 0) at the Four-Color point u = 1 (N = -3).

CRITICAL QUESTION FOR PAPER 6:
Does the 130 x 130 symmetric pullback matrix M = W22^T H_6(1) W22 remain COPOSITIVE on
the nonnegative planar-web cone x >= 0 (i.e., x >= 0 => x^T M x >= 0), OR is there a
nonnegative combination of planar webs x >= 0 (even a sparse pair of webs!) with x^T M x < 0?!

Tests:
  1. Inspect all entries of M = W22^T H_6(1) W22 (any negative diagonal M_ii < 0? any M_ij < -sqrt(M_ii M_jj)?).
  2. Inspect the sign pattern of the unique negative eigenvector v_- in Im(W22) (130-dim web basis)
     and preimages x with W22 x = v_- (via LP: does there exist x >= 0 in the negative cone?).
  3. Multi-start projected gradient + frank-wolfe / simplex QP minimization of x^T M x over x >= 0, sum(x) = 1.
  4. ALSO check exact copositivity on the 22-dim extremal-ray cone of W22(R_+^{130}) and on
     W14 (u = 3/2) & W13 (u = 7/4) & non-I6C W6 (u = 1)!
  5. If ANY x >= 0 achieves x^T M x < 0, immediately certify it in ZERO-FLOAT EXACT INTEGER ARITHMETIC!
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import minimize, linprog

REPO = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
NPZ_PATH = REPO / "NewIdeas/active_spine/vulcan_offload/k6_conj81_hunt/k6_transfer_operators.npz"


def eval_poly_mat_float(poly_arr: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(poly_arr.shape[:2], dtype=np.float64)
    p = 1.0
    for deg in range(poly_arr.shape[2]):
        res += poly_arr[:, :, deg].astype(np.float64) * p
        p *= N_val
    return res


def eval_poly_mat_exact(poly_arr: np.ndarray, N_frac: Fraction) -> list[list[Fraction]]:
    r, c, d = poly_arr.shape
    pows = [N_frac ** k for k in range(d)]
    out = [[Fraction(0)] * c for _ in range(r)]
    for i in range(r):
        for j in range(c):
            s = Fraction(0)
            for k in range(d):
                v = int(poly_arr[i, j, k])
                if v:
                    s += v * pows[k]
            out[i][j] = s
    return out


def mat_mul_exact(A, B):
    m, k = len(A), len(A[0])
    n = len(B[0])
    # sparse speedup
    B_nz = [[] for _ in range(k)]
    for r in range(k):
        for c in range(n):
            if B[r][c] != 0:
                B_nz[r].append((c, B[r][c]))
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        row = out[i]
        Ai = A[i]
        for r in range(k):
            air = Ai[r]
            if air != 0:
                for c, brc in B_nz[r]:
                    row[c] += air * brc
    return out


def analyze_word_copositive(label: str, word_str: str, u_frac: Fraction, H6_poly, ops_dict):
    N_frac = -(2 + u_frac)
    N_flt = float(N_frac)
    H = eval_poly_mat_float(H6_poly, N_flt)
    H = 0.5 * (H + H.T)
    toks = word_str.split("*")
    # Build W = op_0 @ op_1 @ ... @ op_{L-1}
    W = np.eye(130, dtype=np.float64)
    for tok in toks:
        W = W @ eval_poly_mat_float(ops_dict[tok], N_flt)
        # normalize to avoid float overflow while keeping exact positive scaling!
        mx = np.max(np.abs(W))
        if mx > 0:
            W = W / mx

    # Wait: check sign of W entries! Are W entries nonnegative?!
    w_min, w_max = float(W.min()), float(W.max())
    M = W.T @ H @ W
    M = 0.5 * (M + M.T)
    n = M.shape[0]
    m_scale = np.max(np.abs(M))
    Ms = M / m_scale if m_scale > 0 else M

    # 1. Diagonal & 2-sparse copositivity checks
    diag = np.diag(Ms)
    min_diag = float(diag.min())
    min_2sparse = min_diag
    best_pair = None
    for i in range(n):
        if diag[i] <= 0:
            continue
        for j in range(i + 1, n):
            if diag[j] <= 0:
                continue
            if Ms[i, j] < 0:
                # min_{t in [0,1]} (1-t)^2 d_i + 2 t(1-t) M_ij + t^2 d_j
                # = (d_i d_j - M_ij^2) / (d_i + d_j - 2 M_ij) when M_ij < 0
                val = (diag[i] * diag[j] - Ms[i, j] ** 2) / (diag[i] + diag[j] - 2 * Ms[i, j])
                if val < min_2sparse:
                    min_2sparse = float(val)
                    best_pair = (i, j)

    # 2. Eigenstructure of Ms and orthogonalized Im(W)
    U, s, Vt = np.linalg.svd(W)
    rk = int(np.sum(s > 1e-10 * s[0]))
    Q = U[:, :rk]
    Hq = Q.T @ H @ Q
    Hq = 0.5 * (Hq + Hq.T)
    evals, evecs = np.linalg.eigh(Hq)
    min_eig_im = float(evals[0])
    v_neg = Q @ evecs[:, 0]
    v_neg_pos = int(np.sum(v_neg > 1e-9))
    v_neg_neg = int(np.sum(v_neg < -1e-9))

    # Check if v_neg (or -v_neg) lies in the cone W(R_+^130) via LP!
    # Also check: maximize c^T x s.t. x >= 0, sum(x) = 1 where c = W^T v_neg? No, better:
    # Check feasibility of W x = v_neg, x >= 0 and W x = -v_neg, x >= 0!
    # Also check: minimize x^T Ms x s.t. x >= 0, sum(x) = 1 (multi-start SLSQP + projected gradient)!
    rng = np.random.default_rng(42)
    best_val = float("inf")
    best_x = None

    # Include eigenvector-derived starts + random Dirichlet starts + sparse starts
    e_m, V_m = np.linalg.eigh(Ms)
    starts = []
    for k in range(min(5, n)):
        vk = V_m[:, k]
        for sgn in (1.0, -1.0):
            x0 = np.maximum(0.0, sgn * vk)
            if x0.sum() > 0:
                starts.append(x0 / x0.sum())
    # Also solve LP: min 0 s.t. W x = sgn * v_neg, x >= 0? Actually min ||W x - sgn*v_neg||_1!
    for sgn in (1.0, -1.0):
        try:
            from scipy.optimize import nnls
            x_nn, _ = nnls(W, sgn * v_neg, maxiter=2000)
            if x_nn.sum() > 0:
                starts.append(x_nn / x_nn.sum())
        except Exception:
            pass
    for _ in range(40):
        x0 = rng.exponential(1.0, size=n)
        starts.append(x0 / x0.sum())

    def fun(x):
        return float(x @ (Ms @ x))
    def jac(x):
        return 2.0 * (Ms @ x)

    bounds = [(0.0, 1.0)] * n
    cons = [{"type": "eq", "fun": lambda x: float(np.sum(x) - 1.0), "jac": lambda x: np.ones(n)}]
    for x0 in starts:
        res = minimize(fun, x0, jac=jac, method="SLSQP", bounds=bounds, constraints=cons,
                       options={"ftol": 1e-13, "maxiter": 400})
        x = np.maximum(0.0, res.x)
        if x.sum() > 0:
            x = x / x.sum()
            v = float(x @ (Ms @ x))
            if v < best_val:
                best_val = v
                best_x = x.copy()

    # Check exact sign of positive-cone quadratic form on W x for best_x!
    # Also check if ANY basis column of W has negative H-norm or if W has negative entries!
    # WAIT: Also test the PHYSICAL CONE: starting from a NONNEGATIVE 130-dim vector y >= 0,
    # compute (W y)^T H (W y) AND ALSO check the DUAL CONE y >= 0 directly on H6(1)!
    H_diag_min = float(np.diag(H).min())
    # Check if there exists x >= 0 in Im(W) itself (i.e. u >= 0 in R^130 AND u in Im(W) with u^T H u < 0)!
    # Parameterize u = Q z, u >= 0 => min z^T Hq z s.t. Q z >= 0, 1^T Q z = 1!
    best_im_nonneg = float("inf")
    best_u_im = None
    # Check if Q z >= 0, 1^T Q z = 1 is feasible and minimize z^T Hq z!
    def fun_z(z): return float(z @ (Hq @ z))
    def jac_z(z): return 2.0 * (Hq @ z)
    cons_z = [
        {"type": "ineq", "fun": lambda z: Q @ z, "jac": lambda z: Q},
        {"type": "eq", "fun": lambda z: float(np.sum(Q @ z) - 1.0), "jac": lambda z: np.sum(Q, axis=0)},
    ]
    # Find feasible z starts from W columns with >= 0? Wait: W columns may have negative entries because N = -3!
    # Use LP to find extreme rays of {Q z >= 0, 1^T Q z = 1}
    lp_ok = False
    for trial in range(15):
        c_lp = rng.normal(size=rk)
        r_lp = linprog(c_lp, A_ub=-Q, b_ub=np.zeros(130),
                       A_eq=np.sum(Q, axis=0, keepdims=True), b_eq=np.array([1.0]),
                       bounds=(None, None), method="highs")
        if r_lp.success:
            lp_ok = True
            z0 = r_lp.x
            r_opt = minimize(fun_z, z0, jac=jac_z, method="SLSQP", constraints=cons_z,
                             options={"ftol": 1e-12, "maxiter": 400})
            u = Q @ r_opt.x
            if u.min() >= -1e-7:
                val_u = float(u @ (H @ u))
                if val_u < best_im_nonneg:
                    best_im_nonneg = val_u
                    best_u_im = u.copy()

    # Exact rational verification if best_val < -1e-9!
    exact_cert = None
    if best_val < -1e-9:
        # Round best_x to integer numerator >= 0
        x_int = np.round(best_x * 100000).astype(int)
        x_int = np.maximum(0, x_int)
        # Apply exact operators right-to-left on vector x_int!
        v_ex = [Fraction(int(c)) for c in x_int]
        for tok in reversed(toks):
            A_ex = eval_poly_mat_exact(ops_dict[tok], N_frac)
            v_new = [Fraction(0)] * 130
            for i in range(130):
                s = Fraction(0)
                Ai = A_ex[i]
                for j in range(130):
                    if v_ex[j] != 0 and Ai[j] != 0:
                        s += Ai[j] * v_ex[j]
                v_new[i] = s
            v_ex = v_new
        H_ex = eval_poly_mat_exact(H6_poly, N_frac)
        q_ex = Fraction(0)
        for i in range(130):
            if v_ex[i] == 0: continue
            row_s = Fraction(0)
            Hi = H_ex[i]
            for j in range(130):
                if v_ex[j] != 0 and Hi[j] != 0:
                    row_s += Hi[j] * v_ex[j]
            q_ex += v_ex[i] * row_s
        exact_cert = {
            "x_nnz": int(np.sum(x_int > 0)),
            "x_min": int(x_int.min()),
            "q_exact_neg": bool(q_ex < 0),
            "q_exact_float": float(q_ex),
            "q_num_digits": len(str(abs(q_ex.numerator))),
            "q_den_digits": len(str(abs(q_ex.denominator))),
        }

    print(f"=== {label} (u={u_frac}, N={N_frac}, rk={rk}) ===", flush=True)
    print(f"  W range=[{w_min:.3e}, {w_max:.3e}] | Im(W) min_eig={min_eig_im:.6g} | v_neg signs=(+{v_neg_pos}, -{v_neg_neg})", flush=True)
    print(f"  M=W^T H W (scaled): min_diag={min_diag:.6g} | min_2sparse={min_2sparse:.6g} (pair={best_pair}) | min_simplex(x>=0)={best_val:.6g}", flush=True)
    print(f"  Im(W) cap R_+^130: feasible={lp_ok} | min u^T H u = {best_im_nonneg:.6g}", flush=True)
    if exact_cert:
        print(f"  *** EXACT-Q NONNEGATIVE WITNESS x>=0: q_exact_neg={exact_cert['q_exact_neg']} (nnz={exact_cert['x_nnz']}, num_digits={exact_cert['q_num_digits']}) ***", flush=True)

    return {
        "label": label,
        "u": str(u_frac),
        "rk": rk,
        "w_min": w_min,
        "w_max": w_max,
        "im_min_eig": min_eig_im,
        "v_neg_pos": v_neg_pos,
        "v_neg_neg": v_neg_neg,
        "M_scaled_min_diag": min_diag,
        "M_scaled_min_2sparse": min_2sparse,
        "M_scaled_min_simplex_x_ge_0": best_val,
        "im_cap_nonneg_feasible": lp_ok,
        "im_cap_nonneg_min_q": None if best_im_nonneg == float("inf") else best_im_nonneg,
        "exact_q_nonneg_cert": exact_cert,
    }


def main():
    t0 = time.perf_counter()
    data = np.load(NPZ_PATH, allow_pickle=True)
    meta = json.loads((NPZ_PATH.parent / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    H6_poly = data["H6_N"]
    op_names = list(meta["op_names"])
    ops_poly = data["ops_poly"]
    ops_dict = {str(nm): ops_poly[i] for i, nm in enumerate(op_names)}

    words = [
        ("W22_strictI6C_u1",
         "Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_1*Pent2_3*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Bipent33_3*Pent2_5*Bipent33_1*Hex33_0",
         Fraction(1, 1)),
        ("W14_strictI6C_u3_2",
         "Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_0*Bipent33_4*Bipent33_2*Pent2_2*Hex33_0",
         Fraction(3, 2)),
        ("W13_strictI6C_u7_4",
         "Pent2_4*Pent2_0*Pent2_2*Pent2_0*Pent2_4*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_0*Bipent33_4*Bipent33_2*Pent2_2*Hex33_0",
         Fraction(7, 4)),
        ("W6_nonI6C_u1",
         "TriL_4*TriL_4*R_4*TriL_4*TriL_4*Bipent33_4*Hex33_0",
         Fraction(1, 1)),
    ]

    results = []
    for label, wstr, u_fr in words:
        results.append(analyze_word_copositive(label, wstr, u_fr, H6_poly, ops_dict))

    out = {"probe": "Phase 7 Probe 7A: Paper 6 W22/W14/W13/W6 Nonnegative Planar-Web Cone Copositivity",
           "results": results, "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "probe7a_paper6_w22_copositive_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> probe7a_paper6_w22_copositive_summary.json ({time.perf_counter()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
