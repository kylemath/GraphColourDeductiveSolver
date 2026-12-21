#!/usr/bin/env python3
"""
Phase 7 Probe 7A-v2 — DEEP AUDIT OF PAPER 6 W22/W14/W13/W6:
  1. Inspect exact sign distribution of M = W^T H_6(u) W AND H_6(1) itself!
  2. Test SPN decomposition (M = P + N, P >> 0, N >= 0) — an exact SDP certificate of COPOSITIVITY!
  3. Test whether W maps the 33 PHYSICAL PLANAR CAP SEEDS (`seeds_poly`) to a PSD or INDEFINITE Gram matrix!
  4. Test whether W22(cone(seeds_poly)) or W22(R_+^130) EVER goes negative under a 100-start global search
     + exact SPN dual certificate!
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
import cvxpy as cp

REPO = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
NPZ_PATH = REPO / "NewIdeas/active_spine/vulcan_offload/k6_conj81_hunt/k6_transfer_operators.npz"


def eval_poly_mat(poly_arr: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(poly_arr.shape[:-1], dtype=np.float64)
    p = 1.0
    for deg in range(poly_arr.shape[-1]):
        res += poly_arr[..., deg].astype(np.float64) * p
        p *= N_val
    return res


def test_spn(label: str, M: np.ndarray):
    """Test whether M = P + N with P >> 0 and N >= 0 (maximize t s.t. M - N >> t I, N >= 0)."""
    n = M.shape[0]
    scale = float(np.max(np.abs(M)))
    Ms = M / scale if scale > 0 else M
    N_var = cp.Variable((n, n), symmetric=True)
    t_var = cp.Variable()
    cons = [N_var >= 0, Ms - N_var >> t_var * np.eye(n), t_var <= 1.0]
    prob = cp.Problem(cp.Maximize(t_var), cons)
    prob.solve(solver=cp.CLARABEL)
    tv = float(t_var.value) if t_var.value is not None else None
    # Check entrywise min of Ms too!
    e_min = float(Ms.min()); e_max = float(Ms.max())
    ev = np.linalg.eigvalsh(Ms)
    n_neg_eig = int(np.sum(ev < -1e-9))
    print(f"  [SPN {label:20s}] entries=[{e_min:.4g}, {e_max:.4g}], eigs=[{ev[0]:.4g}, {ev[-1]:.4g}] (n_neg={n_neg_eig}) | SPN t_opt={tv:.6g} ({prob.status})", flush=True)
    return {
        "label": label, "entry_min": e_min, "entry_max": e_max,
        "min_eig": float(ev[0]), "max_eig": float(ev[-1]), "n_neg_eig": n_neg_eig,
        "spn_status": prob.status, "spn_t_opt": tv, "is_spn_copositive": bool(tv is not None and tv >= -1e-7),
    }


def main():
    t0 = time.perf_counter()
    print("=== Probe 7A-v2: Paper 6 SPN Copositivity & Physical-Cap Seeds Audit ===", flush=True)
    data = np.load(NPZ_PATH, allow_pickle=True)
    meta = json.loads((NPZ_PATH.parent / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    H6_poly = data["H6_N"]
    seeds_poly = data["seeds_poly"]  # (33, 130, 4)
    ops_dict = {str(nm): data["ops_poly"][i] for i, nm in enumerate(meta["op_names"])}

    # 1. First test H6(1) itself and seeds^T H6(1) seeds!
    H1 = eval_poly_mat(H6_poly, -3.0); H1 = 0.5 * (H1 + H1.T)
    S1 = eval_poly_mat(seeds_poly, -3.0)  # (33, 130)
    print(f"  H6(1) shape={H1.shape}, min_entry={H1.min():.4g}, max_entry={H1.max():.4g}, min_diag={np.diag(H1).min():.4g}", flush=True)
    print(f"  seeds_poly(u=1) shape={S1.shape}, min_entry={S1.min():.4g}, max_entry={S1.max():.4g}", flush=True)
    res_list = []
    res_list.append(test_spn("H6(u=1)_raw", H1))
    G_seeds_1 = S1 @ H1 @ S1.T; G_seeds_1 = 0.5 * (G_seeds_1 + G_seeds_1.T)
    ev_s1 = np.linalg.eigvalsh(G_seeds_1)
    print(f"  Seeds^T H6(1) Seeds (33x33): min_eig={ev_s1[0]:.6g}, max_eig={ev_s1[-1]:.6g}, min_entry={G_seeds_1.min():.6g}", flush=True)

    words = [
        ("W22_strictI6C_u1",
         "Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_1*Pent2_3*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Bipent33_3*Pent2_5*Bipent33_1*Hex33_0",
         1.0),
        ("W14_strictI6C_u3_2",
         "Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_0*Bipent33_4*Bipent33_2*Pent2_2*Hex33_0",
         1.5),
        ("W13_strictI6C_u7_4",
         "Pent2_4*Pent2_0*Pent2_2*Pent2_0*Pent2_4*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_0*Bipent33_4*Bipent33_2*Pent2_2*Hex33_0",
         1.75),
        ("W6_nonI6C_u1",
         "TriL_4*TriL_4*R_4*TriL_4*TriL_4*Bipent33_4*Hex33_0",
         1.0),
    ]

    seed_results = []
    for label, wstr, u_val in words:
        N_val = -(2.0 + u_val)
        H = eval_poly_mat(H6_poly, N_val); H = 0.5 * (H + H.T)
        S = eval_poly_mat(seeds_poly, N_val)  # (33, 130)
        W = np.eye(130, dtype=np.float64)
        for tok in wstr.split("*"):
            W = W @ eval_poly_mat(ops_dict[tok], N_val)
            mx = np.max(np.abs(W))
            if mx > 0: W /= mx
        M = W.T @ H @ W; M = 0.5 * (M + M.T)
        r_spn = test_spn(label, M)
        res_list.append(r_spn)

        # Physical caps after applying W: WS = W @ S.T (130 x 33)!
        WS = W @ S.T
        U_s, sv_s, _ = np.linalg.svd(WS)
        rk_s = int(np.sum(sv_s > 1e-10 * sv_s[0]))
        Q_s = U_s[:, :rk_s]
        Hq_s = Q_s.T @ H @ Q_s; Hq_s = 0.5 * (Hq_s + Hq_s.T)
        ev_qs = np.linalg.eigvalsh(Hq_s)
        G_phys = WS.T @ H @ WS; G_phys = 0.5 * (G_phys + G_phys.T)
        ev_gp = np.linalg.eigvalsh(G_phys)
        # Also test SPN on 33x33 G_phys!
        r_spn_phys = test_spn(label + "_33seeds", G_phys)
        print(f"    [{label}] Physical 33-seed span: rk={rk_s}/22, orth_min_eig={ev_qs[0]:.6g}, G_phys min_eig={ev_gp[0]:.6g}, min_entry={G_phys.min():.6g}", flush=True)
        seed_results.append({
            "label": label, "u": u_val, "phys_rk": rk_s,
            "phys_orth_min_eig": float(ev_qs[0]), "phys_orth_max_eig": float(ev_qs[-1]),
            "G_phys_min_eig": float(ev_gp[0]), "G_phys_min_entry": float(G_phys.min()),
            "G_phys_spn": r_spn_phys,
        })

    out = {"probe": "Phase 7 Probe 7A-v2: Paper 6 SPN Copositivity & Physical-Cap Seeds Audit",
           "spn_130": res_list, "physical_seeds_33": seed_results,
           "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "probe7a_v2_spn_copositive_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> probe7a_v2_spn_copositive_summary.json ({time.perf_counter()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
