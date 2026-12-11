#!/usr/bin/env python3
"""
1-Minute Structural Test: Do exact conservative `(H, B, B)` 1-ring face-corner transfers
`f(a; b, c)` (`max(a,b,c) >= 8`, `f(a;b,c)+f(b;a,c)+f(c;a,b) == 0`, ZERO `I`-coupling!)
break the `T3` `z_pure = +0.005179` `M_8 / M_9` barrier (`step2u_dual_support.npz`)?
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
for p in (str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
from hb_airtight_basis import build_airtight_hb_basis_bb_hat567, exact_seam_terms_for_word


def main():
    t0 = time.time()
    ds = np.load(EXP / "step2u_dual_support.npz")
    supp = ds["supp_idx"].tolist()
    z_old = float(ds["z_pure"])
    shells_all = json.loads((EXP / "step2u_laser_shells.json").read_text())
    shells = [shells_all[i] for i in supp]
    print(f"Loaded T3 dual support: {len(shells)} shells, old z_pure={z_old:+.6f} [{time.time()-t0:.1f}s]", flush=True)

    # Enumerate ALL conservative (H, B, B) 1-ring face-corner transfer basis vectors!
    # For each triangle type `tri = (a <= b <= c)` with `c >= 8` and `|set(tri)| >= 2`:
    #   If distinct degrees are `d_0 < d_1` (2 distinct): 1 free variable moving charge `d_0 <-> d_1`
    #     (if multiplicity is (2, 1), e.g. (7, 7, 8): each 7 gets -1, the 8 gets +2 -> sum = 0!).
    #   If distinct degrees are `d_0 < d_1 < d_2` (3 distinct): 2 free variables (`d_0 <-> d_2`, `d_1 <-> d_2`).
    face_vars = []  # list of (tri, {deg: coeff})
    for a in range(5, 10):
        for b in range(a, 10):
            for c in range(max(b, 8), 10):
                tri = (a, b, c)
                degs = sorted(set(tri))
                if len(degs) == 2:
                    d0, d1 = degs
                    m0 = tri.count(d0); m1 = tri.count(d1)
                    # Conservative: m0 * c0 + m1 * c1 == 0 -> c0 = -m1, c1 = +m0
                    face_vars.append((tri, {d0: -float(m1), d1: float(m0)}))
                elif len(degs) == 3:
                    d0, d1, d2 = degs
                    face_vars.append((tri, {d0: -1.0, d2: 1.0}))
                    face_vars.append((tri, {d1: -1.0, d2: 1.0}))
    n_fv = len(face_vars)
    print(f"Built {n_fv} strictly conservative (H, B, B) 1-ring face-transfer variables (0 I-coupling!)", flush=True)

    # Check exact Farkas feasibility on the 2,383 support shells using ONLY:
    #   - the existing T3 dual weights `y_sh[supp]` (we already saw |g(7)-g(8)| = 1310.17!),
    #   - PLUS an actual LP over `face_vars` + `hb_w0` (no 10k basis needed!) vs `step2u_laser_w_ckpt.npy`!
    f1 = json.load(open(F1 / "prong2c_surgical_cdcl_results.json"))
    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1["final_schemas"]]
    hb_basis, hb_w0 = build_airtight_hb_basis_bb_hat567(base_sc, pump["open_lmax8"])[:2]
    K = len(hb_basis)
    w_ckpt = hb_w0.copy()
    print(f"Loaded airtight basis K={K}, hb_w0 nnz={int(np.count_nonzero(np.abs(w_ckpt) > 1e-9))} [{time.time()-t0:.1f}s]", flush=True)

    # Evaluate current residual Q(w_ckpt, theta_r28) on all 2,383 support shells
    iz = np.load(OUT / "clamped_I_coupled_exact_int.npz")
    SCALE = 720720
    be_int = {(int(k[0]), int(k[1]), (int(k[2]), int(k[3])), (int(k[4]), int(k[5]))): int(v) for k, v in zip(iz["edge5_keys"].tolist(), iz["beta_E_hb"].tolist())}
    bf_int = {(int(k[0]), int(k[1]), int(k[2])): int(v) for k, v in zip(iz["face12_keys"].tolist(), iz["beta_F_hb"].tolist())}
    tau_int = [int(v) for v in iz["tau_hb"].tolist()]
    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls = ev.expand_signed_schemas(rsst8_sc)
    rsst8_S = [(rl[0], rl[1] * (SCALE // 10), rl[2]) for rl in rsst8_rls]
    _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_ckpt), SCALE)
    comb_by_nu = defaultdict(list)
    for rl in (rsst8_S + adj_rls):
        comb_by_nu[rl[0]].append(rl)

    # Compute current Q_i(w_ckpt) + face_row_i for all 2,383 support shells
    ri, cj, vl, rb = [], [], [], []
    max_q_before = -1e9
    for idx, w in enumerate(shells):
        d = int(w["d"]); lk = [int(x) for x in w["link"]]
        sh = {int(k): int(v) for k, v in w["witness_shell"].items()}
        fit = gfp._make_sym_fitter(d, lk)
        q_z = (6 - d) * SCALE
        if d <= 8:
            for i in range(d):
                for rl in comb_by_nu[d]:
                    rs = fit(True, i, rl)
                    if rs is not None and all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in rs[1]):
                        q_z -= rs[0]
        for i in range(d):
            L = lk[i]
            if L <= 8:
                for rl in comb_by_nu[L]:
                    rs = fit(False, i, rl)
                    if rs is not None and all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in rs[1]):
                        q_z += rs[0]
        # Add exact 2-ring seam if B-word
        if d <= 7 and max(lk) >= 8:
            # Evaluate exact seam at this shell
            # Use max seam over S <= I_cand(lk) consistent with sh
            ic = [i for i in range(d) if lk[(i-1)%d] <= 7 and lk[i] <= 7 and lk[(i+1)%d] <= 7]
            # Check which ic[b] have all 2-ring neighbors <= 7 in sh
            seam_z = 0
            if ic:
                # conservative upper bound over all subsets of ic
                from step2q_close_global_HB_with_theta_star import compute_seam_ub_int
                seam_z = compute_seam_ub_int(d, lk, be_int, bf_int, tau_int, 0.5)
            q_z += seam_z
        q_f = q_z / SCALE
        if q_f > max_q_before: max_q_before = q_f
        hard = 0.0 if d <= 9 else -0.05
        # Face-transfer coefficients at this vertex
        dc = min(d, 9)
        f_acc = defaultdict(float)
        for j in range(d):
            b = min(lk[j], 9); c = min(lk[(j + 1) % d], 9)
            if max(dc, b, c) >= 8:
                tri = tuple(sorted((dc, b, c)))
                for fv_i, (ftri, fmap) in enumerate(face_vars):
                    if ftri == tri and dc in fmap:
                        f_acc[fv_i] += fmap[dc]
        for fv_i, val in f_acc.items():
            ri.append(idx); cj.append(fv_i); vl.append(val)
        ri.append(idx); cj.append(n_fv); vl.append(-1.0)
        rb.append(hard - q_f)

    # Solve LP: min z_face s.t. q_i + face_i(x) <= hard_i + z_face, |x| <= 0.15
    A = csc_matrix((vl, (ri, cj)), shape=(len(shells), n_fv + 1))
    b = np.array(rb)
    bnds = [(-0.15, 0.15)] * n_fv + [(0.0, None)]
    c = np.zeros(n_fv + 1); c[n_fv] = 1.0
    res = linprog(c, A_ub=A, b_ub=b, bounds=bnds, method="highs-ds")
    print(f"\n=== RESULT ON 2,383 T3 DUAL-SUPPORT SHELLS (FIXED w_ckpt, ONLY +{n_fv} (H,B,B) FACE VARS!) ===", flush=True)
    print(f"  max_q BEFORE (H,B,B) face transfers : {max_q_before:+.6f}", flush=True)
    print(f"  z_face AFTER (H,B,B) face transfers : {float(res.x[n_fv]):+.6f}  [{time.time()-t0:.1f}s]", flush=True)
    nz = [(face_vars[i][0], face_vars[i][1], float(res.x[i])) for i in range(n_fv) if abs(res.x[i]) > 1e-4]
    print(f"  Active (H,B,B) face vars ({len(nz)}/{n_fv}):")
    for tri, fmap, val in sorted(nz, key=lambda t: -abs(t[2]))[:12]:
        print(f"    tri={tri} {fmap} : x={val:+.5f}")


if __name__ == "__main__":
    main()
