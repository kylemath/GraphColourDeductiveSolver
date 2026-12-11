#!/usr/bin/env python3
"""
Exact Pair-Matrix `(H U B) <-> I` Seam Capacity Probe on all 15,141 cached `dist = 0, 1` shells!
Uses the exact per-pair edge tolerances `(u_B <- v_I)` revealed by `task-2479`:
  - `5 <- 5`: 0.02, `5 <- 6`: 0.07, `5 <- 7`: 0.01
  - `6 <- 5`: 0.03, `6 <- 6`: 0.07, `6 <- 7`: 0.03
  - `7 <- 7`: 0.11
AND sweeps `(BF56, BF7_a7)` with `tau = [0.10, 0.05, 0.05]`, measuring the MAXIMUM combined
`(5 -> 7)` and `(6 -> 7)` transfer capacity `T57 = d57 + B_E(7<-5)`, `T67 = d67 + B_E(7<-6)`
that `H U B` absorbs at exact `z_hard = 0.000000`!
"""
from __future__ import annotations

from collections import defaultdict
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br

SHELL_CACHE = EXP / "step2o_shell_cache.json"


def main():
    t0 = time.time()
    f1_res = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json", encoding="utf-8"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1_res["final_schemas"]]
    shells = json.loads(SHELL_CACHE.read_text(encoding="utf-8"))

    rsst8_rls = ev.expand_signed_schemas(br.build_phi_rsst8_schemas())
    rsst8_by_du = defaultdict(list)
    for rl in rsst8_rls: rsst8_by_du[rl[0]].append(rl)

    basis, w0_vec, n_H, _ = br.build_clean_HB_basis(base_sc, pump["open_lmax8"], allow_free_phi_BI=False)
    # Add 2 clean shared shifts (d57 on 5->7, d67 on 6->7) PLUS 2 clean (5->6) / (6->6) non-flankH 3-grams?
    # Start with ONLY the 2 exact clamping-invariant shifts d57, d67 AND also test 3-gram (5->7; p,x) & (6->7; p,x)!
    shift_sc = [
        (True, 5, 1, [(".sp", [2, 7, 7])]),
        (True, 6, 1, [(".sp", [2, 7, 7])]),
        (True, 5, 1, [(".sp", [2, 6, 6])]),
    ]
    basis_ext = basis + shift_sc
    w0_ext = np.concatenate([w0_vec, [0.0, 0.0, 0.0]])
    K = len(basis_ext)
    unit_rules = lp.expand_basis_unit_rules(basis_ext)
    is_to_9plus = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[2] >= 9]) for s in basis_ext]
    print(f"Loaded {len(shells):,} shells | K={K} (H={n_H} + 3 shift scalars d57, d67, d56) [{time.time()-t0:.1f}s]", flush=True)

    rows_sp, b0_l, hard_l, seams_a56, meta_l = [], [], [], [], []
    for w in shells:
        d, lk = int(w["d"]), [int(x) for x in w["link"]]
        sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
        fit = gfp._make_sym_fitter(d, lk)
        tot = 0.0
        if d <= 7:
            for i in range(d):
                for rl in rsst8_by_du.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot -= f[0] / 10.0
        for i in range(d):
            L = lk[i]
            if L <= 7:
                for rl in rsst8_by_du.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot += f[0] / 10.0
        vec = lp.eval_basis_on_shell(unit_rules, d, lk, sh_i)
        rows_sp.append({int(k): float(vec[k]) for k in np.nonzero(vec)[0]})
        b0_l.append(float(6 - d) + tot)
        hard_l.append(0.0 if d <= 9 else -0.05)
        meta_l.append((d, lk))
        seams_a56.append(br.worst_seam_coeffs(d, lk, "a56_7"))
    print(f"Vectorized {len(shells):,} shells [{time.time()-t0:.1f}s]", flush=True)

    # Exact pair matrix from task-2479 (for the 7 already-tiny pairs!)
    BE_FIX = {
        (5, 5): 0.02, (5, 6): 0.07, (5, 7): 0.01,
        (6, 5): 0.03, (6, 6): 0.07, (6, 7): 0.03,
        (7, 7): 0.11,
    }

    def solve_case(lbl, bf56, bf7_a7, tau, d57_fix, d67_fix, be75_fix=None, be76_fix=None, allow_d56=False):
        """If be75_fix is None: maximize uniform extra `be_756 = B_E(7<-5) = B_E(7<-6)`!
           Else: minimize z_hard (0.000000 = FEASIBLE!)."""
        opt_be = (be75_fix is None)
        ri, cj, vl, rb = [], [], [], []
        r = 0; rmeta = []
        for s_idx, rdict in enumerate(rows_sp):
            dd, lk = meta_l[s_idx]
            for n5, n6, n7, c56, c7, ct5, ct6, ct7 in seams_a56[s_idx]:
                lk_f = bf56 * c56 + bf7_a7 * c7 + tau[0] * ct5 + tau[1] * ct6 + tau[2] * ct7
                lk_e = 0.0; c_opt = 0.0
                if dd == 5:
                    lk_e = BE_FIX[(5, 5)] * n5 + BE_FIX[(5, 6)] * n6 + BE_FIX[(5, 7)] * n7
                elif dd == 6:
                    lk_e = BE_FIX[(6, 5)] * n5 + BE_FIX[(6, 6)] * n6 + BE_FIX[(6, 7)] * n7
                elif dd == 7:
                    lk_e = BE_FIX[(7, 7)] * n7
                    if opt_be:
                        c_opt = float(n5 + n6)
                    else:
                        lk_e += be75_fix * n5 + be76_fix * n6
                for k, v in rdict.items():
                    ri.append(r); cj.append(k); vl.append(v)
                if opt_be:
                    if c_opt > 0: ri.append(r); cj.append(K); vl.append(c_opt)
                else:
                    ri.append(r); cj.append(K); vl.append(-1.0)
                rb.append(hard_l[s_idx] - b0_l[s_idx] - lk_f - lk_e)
                rmeta.append((dd, lk, n5, n6, n7, c56, c7))
                r += 1
        A = csc_matrix((vl, (ri, cj)), shape=(r, K + 1))
        bnds = []
        for k in range(n_H):
            nu = basis_ext[k][1]
            rhi = (0.25 if nu == 8 else 0.07) if is_to_9plus[k] else 0.50
            bnds.append((float(w0_ext[k]) - 0.50, float(w0_ext[k]) + rhi))
        bnds.append((d57_fix, d57_fix) if d57_fix is not None else (0.0, 0.35))
        bnds.append((d67_fix, d67_fix) if d67_fix is not None else (0.0, 0.35))
        bnds.append((-0.15, 0.15) if allow_d56 else (0.0, 0.0))
        bnds.append((0.0, None))
        c = np.zeros(K + 1)
        c[K] = -1.0 if opt_be else 1.0
        res = linprog(c, A_ub=A, b_ub=np.array(rb), bounds=bnds, method="highs-ds")
        if res.success:
            d57_v, d67_v, d56_v = float(res.x[n_H]), float(res.x[n_H + 1]), float(res.x[n_H + 2])
            tag = "be756*" if opt_be else "z_hard*"
            print(f"  [{lbl:56s}] {tag}={res.x[K]:+.5f} (d57={d57_v:+.3f}, d67={d67_v:+.3f}, d56={d56_v:+.3f}) | tot57={d57_v+(res.x[K] if opt_be else be75_fix):+.3f}, tot67={d67_v+(res.x[K] if opt_be else be76_fix):+.3f}", flush=True)
            if not opt_be and res.x[K] > 1e-5:
                marg = res.ineqlin.marginals
                tight = sorted([(abs(marg[i]), rmeta[i]) for i in range(len(rmeta)) if abs(marg[i]) > 1e-3], reverse=True)
                print("      tight: " + ", ".join(f"d={m[0]} {m[1]} (n={m[2]},{m[3]},{m[4]} f56={m[5]} f7={m[6]})" for _, m in tight[:3]), flush=True)
        else:
            print(f"  [{lbl:56s}] INFEAS -> checking z_hard:", flush=True)
            solve_case(lbl + " [z]", bf56, bf7_a7, tau, d57_fix, d67_fix, 0.0, 0.0, allow_d56)

    tau_full = (0.10, 0.05, 0.05)
    print("\n=== SWEEP 1: ZERO-OVERCHARGE PAIR MATRIX + FIXED (d57, d67) ===", flush=True)
    for bf56, bf7a in [(0.05, 0.00), (0.05, 0.05), (0.05, 0.10), (0.06, 0.08), (0.07, 0.10), (0.08, 0.10), (0.10, 0.10)]:
        solve_case(f"d57=0.00 d67=0.00 BF56={bf56:.2f} BF7a7={bf7a:.2f}", bf56, bf7a, tau_full, 0.0, 0.0)
    print("\n=== SWEEP 2: FREE SHARED SHIFTS (d57, d67) — MAX TOTAL (5->7, 6->7) CAPACITY! ===", flush=True)
    for bf56, bf7a in [(0.05, 0.00), (0.05, 0.05), (0.05, 0.10), (0.06, 0.08), (0.07, 0.10), (0.08, 0.10), (0.10, 0.10)]:
        solve_case(f"FREE(57,67) BF56={bf56:.2f} BF7a7={bf7a:.2f}", bf56, bf7a, tau_full, None, None)
    print("\n=== SWEEP 2B: share_56 = 0.0 (6 takes 100% of (5B,6B,I)!) + FREE(57,67) ===", flush=True)
    seams_a56[:] = [br.worst_seam_coeffs(d, lk, "a56_7", share_56=0.0) for d, lk in meta_l]
    for bf56, bf7a in [(0.05, 0.10), (0.06, 0.08), (0.07, 0.10), (0.08, 0.10), (0.10, 0.10)]:
        solve_case(f"S56=0 FREE(57,67) BF56={bf56:.2f} BF7a7={bf7a:.2f}", bf56, bf7a, tau_full, None, None)
    print("\n=== SWEEP 3: SPECIFIC TARGET (d57, d67, be75, be76) CHECKS (share_56=0.0) ===", flush=True)
    for bf56, bf7a, d57, d67, b75, b76 in [
        (0.06, 0.08, 0.10, 0.15, 0.10, 0.10),
        (0.06, 0.08, 0.15, 0.15, 0.10, 0.10),
        (0.07, 0.10, 0.15, 0.20, 0.10, 0.05),
        (0.08, 0.10, 0.15, 0.20, 0.10, 0.05),
        (0.10, 0.10, 0.15, 0.20, 0.10, 0.05),
        (0.10, 0.10, 0.15, 0.20, 0.10, 0.05),
    ]:
        solve_case(f"CHK BF56={bf56} BF7a={bf7a} d=({d57},{d67}) b=({b75},{b76})", bf56, bf7a, tau_full, d57, d67, b75, b76, allow_d56=(bf56 >= 0.08))


if __name__ == "__main__":
    main()
