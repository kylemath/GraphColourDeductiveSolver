#!/usr/bin/env python3
"""
Fast Asymmetric `(H U B) <-> I` Seam Capacity Probe on all 15,141 cached `dist = 0, 1` shells!
Directly tests the `task-2479` breakthrough discovery:
  - `task-2479` showed `v -> 5` and `v -> 6` ALREADY match `phi_rsst8` within `<= 0.07`, while
    91% of violations are `5 -> 7` and `6 -> 7` (where `5, 6 in I` want to send MORE charge into `7 in B`!).
  - Measures exact `H U B` capacity for:
    (1) `B_E7` (extra charge `7 in B` can absorb from `5, 6 in I`!) when `B_E5 = 0.04..0.07`, `B_E6 = 0.04..0.07`!
    (2) Exact effect of `tau_55q8 = [0.10, 0.05, 0.05]` vs `[0.04, 0, 0.004]` and `B_F56 = 0.05` vs `0.10`!
    (3) Shifting the shared `(5 -> 7)` and `(6 -> 7)` baseline `phi_BI` (e.g. `5 -> 7` += `d57`, `6 -> 7` += `d67`)
        so `5, 6 in B` get EXTRA relief while `7 in B` drains into `d >= 8`!
    (4) Also prints the EXACT bottleneck `d=5,6,7,8,9` shells (Farkas duals!) at the capacity boundary!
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

    # Build clean H-touching basis PLUS 2 simple uniform-shift scalars on (5->7) and (6->7) non-flanking-H edges!
    basis, w0_vec, n_H, _ = br.build_clean_HB_basis(base_sc, pump["open_lmax8"], allow_free_phi_BI=False)
    # Add 2 clean global shift schemas on {5->7} and {6->7} (non-flanking-H? Wait: all {5->7} and {6->7} are 100% spoke10 & clamping-invariant!):
    #   idx K_H + 0: (True, 5, 1, [('.sp', [2, 7, 7])])   -> shifts phi_BI(5 -> 7) by -d57 (5 sends +d57 more to 7!)
    #   idx K_H + 1: (True, 6, 1, [('.sp', [2, 7, 7])])   -> shifts phi_BI(6 -> 7) by -d67 (6 sends +d67 more to 7!)
    shift_sc = [
        (True, 5, 1, [(".sp", [2, 7, 7])]),
        (True, 6, 1, [(".sp", [2, 7, 7])]),
    ]
    basis_ext = basis + shift_sc
    w0_ext = np.concatenate([w0_vec, [0.0, 0.0]])
    K = len(basis_ext)
    unit_rules = lp.expand_basis_unit_rules(basis_ext)
    is_to_9plus = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[2] >= 9]) for s in basis_ext]
    print(f"Loaded {len(shells):,} shells | K={K} (H={n_H} + 2 shift scalars d57, d67) [{time.time()-t0:.1f}s]", flush=True)

    rows_sp, b0_l, hard_l, seams_a56, seams_s7, meta_l = [], [], [], [], [], []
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
        seams_s7.append(br.worst_seam_coeffs(d, lk, "strict7"))
    print(f"Vectorized {len(shells):,} shells [{time.time()-t0:.1f}s]", flush=True)

    def probe(label, mode_bf, bf56, bf7_a7, tau, be5_fix, be6_fix, allow_d57_d67=False, max_var="be7"):
        """Maximize `be7` (or `be7_56` = edge leak on 7<-{5,6} with be7_7=0.12) or `d57+d67`!"""
        seams = seams_s7 if mode_bf == "strict7" else seams_a56
        ri, cj, vl, rb = [], [], [], []
        r = 0
        row_meta = []
        for s_idx, rdict in enumerate(rows_sp):
            dd, lk = meta_l[s_idx]
            for n5, n6, n7, c56, c7, ct5, ct6, ct7 in seams[s_idx]:
                lk_f = bf56 * c56 + bf7_a7 * c7 + tau[0] * ct5 + tau[1] * ct6 + tau[2] * ct7
                lk_e = 0.0
                coef_opt = 0.0
                if dd == 5:
                    lk_e = be5_fix * (n5 + n6 + n7)
                elif dd == 6:
                    lk_e = be6_fix * (n5 + n6 + n7)
                elif dd == 7:
                    if max_var == "be7":
                        coef_opt = float(n5 + n6 + n7)
                    elif max_var == "be7_56":
                        lk_e = 0.12 * n7
                        coef_opt = float(n5 + n6)
                    elif max_var == "z_hard":
                        lk_e = 0.0
                for k, v in rdict.items():
                    ri.append(r); cj.append(k); vl.append(v)
                if max_var == "z_hard":
                    ri.append(r); cj.append(K); vl.append(-1.0)
                elif coef_opt > 0.0:
                    ri.append(r); cj.append(K); vl.append(coef_opt)
                rb.append(hard_l[s_idx] - b0_l[s_idx] - lk_f - lk_e)
                row_meta.append((dd, lk, n5, n6, n7, c56, c7, ct5))
                r += 1
        A = csc_matrix((vl, (ri, cj)), shape=(r, K + 1))
        bnds = []
        for k in range(n_H):
            nu = basis_ext[k][1]
            rhi = (0.25 if nu == 8 else 0.07) if is_to_9plus[k] else 0.50
            bnds.append((float(w0_ext[k]) - 0.50, float(w0_ext[k]) + rhi))
        if allow_d57_d67:
            bnds += [(0.0, 0.40), (0.0, 0.30)]  # d57 >= 0, d67 >= 0 (5 and 6 send MORE to 7!)
        else:
            bnds += [(0.0, 0.0), (0.0, 0.0)]
        bnds.append((0.0, None))
        c = np.zeros(K + 1)
        c[K] = 1.0 if max_var == "z_hard" else -1.0
        res = linprog(c, A_ub=A, b_ub=np.array(rb), bounds=bnds, method="highs-ds")
        if res.success:
            d57_v, d67_v = float(res.x[n_H]), float(res.x[n_H + 1])
            print(f"  [{label:58s}] {max_var}* = {res.x[K]:+.5f} (d57={d57_v:+.4f}, d67={d67_v:+.4f}) [{time.time()-t0:.1f}s]", flush=True)
            if max_var != "z_hard":
                marg = res.ineqlin.marginals
                tight = sorted([(abs(marg[i]), row_meta[i]) for i in range(len(row_meta)) if abs(marg[i]) > 1e-3], reverse=True)
                top3 = ", ".join(f"d={m[0]} {m[1]} (n567={m[2]},{m[3]},{m[4]})" for _, m in tight[:3])
                print(f"      tight: {top3}", flush=True)
        else:
            # Find min z_hard instead
            r2 = probe(label + " [INFEAS->z]", mode_bf, bf56, bf7_a7, tau, be5_fix, be6_fix, allow_d57_d67, "z_hard")
        return res

    # Test fixed phi_rsst8 (d57=d67=0) vs shifted phi_BI (d57, d67 >= 0) across realistic I-side regimes!
    print("\n--- PART A: FIXED phi_rsst8 (d57=0, d67=0) — MAX B_E7 ON 7 in B! ---", flush=True)
    probe("s7 BF56=0.05 tau=[.04,0,.004] BE56=0.04",        "strict7", 0.05, 0.00, (0.04, 0.0, 0.004), 0.04, 0.04, False, "be7")
    probe("s7 BF56=0.05 tau=[.04,0,.004] BE56=0.07",        "strict7", 0.05, 0.00, (0.04, 0.0, 0.004), 0.07, 0.07, False, "be7")
    probe("s7 BF56=0.05 tau=[.10,.05,.05] BE56=0.07",       "strict7", 0.05, 0.00, (0.10, 0.05, 0.05), 0.07, 0.07, False, "be7")
    probe("s7 BF56=0.05 tau=[.04,0,.004] BE56=0.07 be7_56", "strict7", 0.05, 0.00, (0.04, 0.0, 0.004), 0.07, 0.07, False, "be7_56")
    probe("a56 BF56=0.05 BF7a7=0.05 tau=[.1,.05,.05] BE56=0.07", "a56_7", 0.05, 0.05, (0.10, 0.05, 0.05), 0.07, 0.07, False, "be7")
    probe("a56 BF56=0.07 BF7a7=0.10 tau=[.1,.05,.05] BE56=0.07", "a56_7", 0.07, 0.10, (0.10, 0.05, 0.05), 0.07, 0.07, False, "be7")
    probe("a56 BF56=0.10 BF7a7=0.10 tau=[.1,.05,.05] BE56=0.07", "a56_7", 0.10, 0.10, (0.10, 0.05, 0.05), 0.07, 0.07, False, "be7")

    print("\n--- PART B: SHIFTED (5->7, 6->7) SHARED phi_BI (d57>=0, d67>=0) — MAX B_E7 ON 7 in B! ---", flush=True)
    probe("SHIFT a56 BF56=0.10 BF7a7=0.10 tau=[.1,.05,.05] BE56=0.07", "a56_7", 0.10, 0.10, (0.10, 0.05, 0.05), 0.07, 0.07, True, "be7")
    probe("SHIFT a56 BF56=0.10 BF7a7=0.10 tau=[.1,.05,.05] BE56=0.07 (7<-56)", "a56_7", 0.10, 0.10, (0.10, 0.05, 0.05), 0.07, 0.07, True, "be7_56")
    probe("SHIFT s7  BF56=0.05 tau=[.1,.05,.05] BE56=0.07", "strict7", 0.05, 0.00, (0.10, 0.05, 0.05), 0.07, 0.07, True, "be7")


if __name__ == "__main__":
    main()
