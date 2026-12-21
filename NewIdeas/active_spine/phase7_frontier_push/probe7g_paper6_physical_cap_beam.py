#!/usr/bin/env python3
"""
Phase 7 Probe 7G — ZERO-TRUST AUDIT OF THE `11 / 22` PHYSICAL-SEED PHENOMENON IN PAPER 6!

Probe 7A-v2 discovered an extraordinary surprise:
  On ALL FOUR negative-subspace counterexamples (W22 u=1, W14 u=3/2, W13 u=7/4, W6 u=1),
  applying W to the 33 physical planar-cap seeds (`seeds_poly`) spanned ONLY rk = 11 / 22
  dimensions and had MASSIVELY POSITIVE orth_min_eig (+5,324 to +42,992 instead of -31 to -433)!

CRITICAL ZERO-TRUST QUESTION:
  1. WHY did W @ seeds_poly have rank 11 / 22 instead of 22?
     (Check: what is the rank of seeds_poly itself? Is seeds_poly invariant under C_rot, reflection,
      and the 18 I6C operators? Or did Hex33_0 @ seeds_poly ALREADY have rank 11 because all 33
      seeds are symmetric / live in the planar-realizable subspace?)
  2. What happens when we generate ASYMMETRIC physical planar caps (e.g. applying ALL 18 I6C ops
     or ALL 36 ops to seeds_poly FIRST: S_gen = {op * s}, {op1 * op2 * s}) and THEN apply W22 / W14 / W6?!
     Does W22 @ (real asymmetric planar caps) STILL stay strictly positive definite, OR does it hit the
     negative eigenvalue -41.33 once asymmetric planar caps enter the right-hand side?!
  3. Direct adversarial depth-20 beam search on REAL PHYSICAL CAPS (starting from `seeds_poly` and
     repeatedly applying I6C ops on the left: `op_L ... op_1 * seeds_poly`)!
"""
from __future__ import annotations

import json
import time
from pathlib import Path
import numpy as np

REPO = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
NPZ_PATH = REPO / "NewIdeas/active_spine/vulcan_offload/k6_conj81_hunt/k6_transfer_operators.npz"


def eval_poly(arr: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(arr.shape[:-1], dtype=np.float64)
    p = 1.0
    for d in range(arr.shape[-1]):
        res += arr[..., d].astype(np.float64) * p
        p *= N_val
    return res


def orth_min_eig(V_mat: np.ndarray, H: np.ndarray) -> tuple[int, float, float]:
    U, s, _ = np.linalg.svd(V_mat, full_matrices=False)
    if len(s) == 0 or s[0] < 1e-14:
        return 0, 0.0, 0.0
    rk = int(np.sum(s > 1e-10 * s[0]))
    Q = U[:, :rk]
    Hq = 0.5 * (Q.T @ H @ Q + (Q.T @ H @ Q).T)
    ev = np.linalg.eigvalsh(Hq)
    return rk, float(ev[0]), float(ev[-1])


def main():
    t0 = time.perf_counter()
    print("=== Probe 7G: Zero-Trust Audit of Paper 6 `11/22` Physical-Cap Subspace ===", flush=True)
    data = np.load(NPZ_PATH, allow_pickle=True)
    meta = json.loads((NPZ_PATH.parent / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    H6_poly = data["H6_N"]
    seeds_poly = data["seeds_poly"]  # (33, 130, 4)
    names = list(meta["op_names"])
    ops_poly = data["ops_poly"]
    ops_dict = {nm: ops_poly[i] for i, nm in enumerate(names)}
    i6c_names = [nm for nm in names if nm.startswith(("Pent2_", "Bipent33_", "Hex33_"))]

    N_val = -3.0  # u = 1
    H1 = eval_poly(H6_poly, N_val); H1 = 0.5 * (H1 + H1.T)
    S0 = eval_poly(seeds_poly, N_val).T  # (130, 33)
    ops_1 = {nm: eval_poly(ops_dict[nm], N_val) for nm in names}

    # 1. Inspect S0, Hex33_0 @ S0, and orbit closure of S0 under I6C & ALL36!
    rk_s0, emin_s0, emax_s0 = orth_min_eig(S0, H1)
    print(f"  S0 (33 seeds): rk={rk_s0}/130, H1 orth_eigs=[{emin_s0:.4g}, {emax_s0:.4g}]", flush=True)
    rk_h0s0, emin_h0s0, emax_h0s0 = orth_min_eig(ops_1["Hex33_0"] @ S0, H1)
    print(f"  Hex33_0 @ S0:  rk={rk_h0s0}/22, H1 orth_eigs=[{emin_h0s0:.4g}, {emax_h0s0:.4g}]", flush=True)

    # Check if S0 is closed under C_rot!
    C_rot = data["C_rot"].astype(np.float64)
    S0_rot = np.hstack([np.linalg.matrix_power(C_rot, k) @ S0 for k in range(6)])
    rk_rot, emin_rot, _ = orth_min_eig(S0_rot, H1)
    print(f"  C_rot^* @ S0:  rk={rk_rot}/130, H1 orth_min_eig={emin_rot:.4g}", flush=True)

    # Expand physical cap span by applying 1, 2, 3 layers of I6C ops (and ALL36 ops!) to S0!
    def expand_span(init_V: np.ndarray, op_list: list[str], steps: int = 3):
        U, s, _ = np.linalg.svd(init_V, full_matrices=False)
        Q = U[:, :int(np.sum(s > 1e-10 * s[0]))]
        for st in range(1, steps + 1):
            cols = [Q]
            for nm in op_list:
                cols.append(ops_1[nm] @ Q)
            M_all = np.hstack(cols)
            U, s, _ = np.linalg.svd(M_all, full_matrices=False)
            Q_new = U[:, :int(np.sum(s > 1e-10 * s[0]))]
            rk_n, em_n, ex_n = orth_min_eig(Q_new, H1)
            print(f"    Expand step {st} ({len(op_list)} ops): dim={rk_n}/130, H1 orth_min_eig={em_n:.4g}", flush=True)
            if rk_n == Q.shape[1]:
                Q = Q_new; break
            Q = Q_new
        return Q

    print("  --- Orbit closure of 33 physical seeds under 18 I6C ops ---", flush=True)
    Q_i6c_phys = expand_span(S0, i6c_names, steps=5)
    print("  --- Orbit closure of 33 physical seeds under ALL 36 ops ---", flush=True)
    Q_all_phys = expand_span(S0, names, steps=5)

    # 2. NOW TEST W22 (u=1) AND W6 (u=1) APPLIED TO Q_i6c_phys AND Q_all_phys!!
    words = [
        ("W22_strictI6C_u1",
         "Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_1*Pent2_3*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Bipent33_3*Pent2_5*Bipent33_1*Hex33_0"),
        ("W6_nonI6C_u1",
         "TriL_4*TriL_4*R_4*TriL_4*TriL_4*Bipent33_4*Hex33_0"),
    ]
    w_res = {}
    for lbl, wstr in words:
        W = np.eye(130, dtype=np.float64)
        for tok in wstr.split("*"):
            W = W @ ops_1[tok]
            W /= np.max(np.abs(W))
        r_full = orth_min_eig(W, H1)
        r_s0 = orth_min_eig(W @ S0, H1)
        r_i6c = orth_min_eig(W @ Q_i6c_phys, H1)
        r_all = orth_min_eig(W @ Q_all_phys, H1)
        print(f"  [{lbl}]", flush=True)
        print(f"    Full Im(W):       rk={r_full[0]:2d}, min_eig={r_full[1]:+12.4f}", flush=True)
        print(f"    W @ S0 (33):      rk={r_s0[0]:2d}, min_eig={r_s0[1]:+12.4f}", flush=True)
        print(f"    W @ I6C*(S0):     rk={r_i6c[0]:2d}, min_eig={r_i6c[1]:+12.4f}", flush=True)
        print(f"    W @ ALL36*(S0):   rk={r_all[0]:2d}, min_eig={r_all[1]:+12.4f}", flush=True)
        w_res[lbl] = {"full": r_full, "S0": r_s0, "I6C_closure": r_i6c, "ALL36_closure": r_all}

    # 3. Check what subspace Q_all_phys (dim=?) ACTUALLY IS! (Check overlap with Pi6, Pi42, Pi222, PiPD!)
    print("  --- Irrep / Projector Anatomy of Q_all_phys & Q_i6c_phys ---", flush=True)
    for pk in ("Pi6_720", "Pi42_720", "Pi222_720", "PiPD_720"):
        P = data[pk].astype(np.float64) / 720.0
        tr_all = float(np.trace(Q_all_phys.T @ P @ Q_all_phys))
        tr_i6c = float(np.trace(Q_i6c_phys.T @ P @ Q_i6c_phys))
        tr_tot = float(np.trace(P))
        print(f"    {pk:10s}: total_dim={tr_tot:5.1f} | in I6C*(S0)={tr_i6c:5.1f} | in ALL36*(S0)={tr_all:5.1f}", flush=True)

    # 4. ALSO check exact rank of H1 on Q_all_phys AND if ANY vector in Im(Hex33_0) cap Q_all_phys has < 0!
    out = {
        "probe": "Phase 7 Probe 7G: Paper 6 Physical-Cap Subspace Closure Audit",
        "rk_S0": rk_s0, "rk_Hex33_0_S0": rk_h0s0,
        "dim_I6C_closure": int(Q_i6c_phys.shape[1]),
        "dim_ALL36_closure": int(Q_all_phys.shape[1]),
        "words": w_res,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "probe7g_paper6_physical_cap_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> probe7g_paper6_physical_cap_summary.json ({time.perf_counter()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
