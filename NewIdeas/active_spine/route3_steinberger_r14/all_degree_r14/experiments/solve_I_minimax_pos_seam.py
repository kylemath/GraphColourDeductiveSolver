#!/usr/bin/env python3
"""
Solve the `147,663`-Tile `dist >= 2`-Sound `I`-ONLY Minimax-Positive-Seam LP!

Why: `ep_fast_unif` minimized `sum(beta_E)` with `beta_E in [-0.80, +0.80]`, which traded `-0.80`
on easy edges for `56` huge `+0.20..+0.80` spikes (`pos_seam` up to `+1.7412` on B-words!).
Here we keep `ep_fast_unif`'s tight fixed `beta_F` (eliminating all 43,352 `A_fc` rows in HiGHS
Presolve for a fast ~4-minute Status 7 Optimal solve!) and minimize:
    100 * B_E_max + 1.0 * sum(max(0, beta_E[e])) + 0.05 * sum(beta_E[e]) + 10 * sum(tau)
subject to `beta_E[e] <= B_E_max` and `beta_E[e] in [-0.30, 0.80]`.

Saves `experiments/joint_HBI_minimax_seam.npz` (100% compatible with
`certify_joint_I_half_exact_int.py` and `step2r_cg_close_global_HB.py`).
"""
from __future__ import annotations

import math
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
from solve_joint_HBI_420_seam_lp import face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from hb_airtight_basis import exact_seam_terms_for_word


def main() -> None:
    t0 = time.time()
    print("=== I-ONLY MINIMAX-POSITIVE-SEAM LP (ALL 147,663 dist>=2-SOUND TILES, FIXED TIGHT beta_F) ===", flush=True)

    edge5_keys = []
    for u in (5, 6, 7):
        for v in (5, 6, 7):
            pairs = [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)]
            for i, sA in enumerate(pairs):
                for sB in pairs[i:]:
                    if u == 5 and max(sA[1], sB[1]) <= 6:
                        continue
                    edge5_keys.append((u, v, sA, sB))
    edge5_id = {k: i for i, k in enumerate(edge5_keys)}
    face12_keys = sorted({
        face_type_key(a, b, c)
        for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
        if face_type_key(a, b, c) is not None
    })
    face12_id = {k: i for i, k in enumerate(face12_keys)}
    n_be, n_bf = len(edge5_keys), len(face12_keys)

    # Load proven-feasible tight fixed beta_F from joint_HBI_5926_coupled.npz!
    ref = np.load(EXP / "joint_HBI_5926_coupled.npz")
    bf_ref = {tuple(int(x) for x in k): float(v) for k, v in zip(ref["face12_keys"].tolist(), ref["beta_F"].tolist())}
    bf_fixed = [bf_ref[fk] for fk in face12_keys]
    print(f"Using fixed tight beta_F (max={max(bf_fixed):.4f}): {dict(zip(face12_keys, [round(x, 4) for x in bf_fixed]))}", flush=True)

    A_I, b_I, bnds_I, meta = build_I_only_lp(edge5_keys, edge5_id, face12_keys, face12_id, t0)
    nvars_I = meta["nvars"]
    off_be = meta["off_be"]
    off_bf = meta["off_bf"]
    off_tau = meta["off_tau"]

    # Fix beta_F to bf_fixed (so HiGHS Presolve deletes all 43,352 A_fc rows!) and clamp beta_E lower bound to -0.30
    bnds_mod = list(bnds_I)
    for k in range(n_bf):
        bnds_mod[off_bf + k] = (bf_fixed[k], bf_fixed[k])
    for k in range(n_be):
        bnds_mod[off_be + k] = (-0.30, 0.80)

    # Add 1 scalar var `B_E_max` + n_be vars `be_pos[k] >= max(0, beta_E[k])`!
    n_extra = 1 + n_be
    off_bmax = nvars_I
    off_bpos = nvars_I + 1
    nvars = nvars_I + n_extra

    A_I_ext = hstack([A_I, csc_matrix((A_I.shape[0], n_extra))], format="csc")
    ri, cj, vl = [], [], []
    row = 0
    for k in range(n_be):
        # beta_E[k] - B_E_max <= 0
        ri.extend([row, row]); cj.extend([off_be + k, off_bmax]); vl.extend([1.0, -1.0]); row += 1
        # beta_E[k] - be_pos[k] <= 0
        ri.extend([row, row]); cj.extend([off_be + k, off_bpos + k]); vl.extend([1.0, -1.0]); row += 1
    A_mm = coo_matrix((vl, (ri, cj)), shape=(row, nvars)).tocsc()
    A_full = vstack([A_I_ext, A_mm], format="csc")
    b_full = np.concatenate([b_I, np.zeros(row, dtype=np.float64)])
    bnds_full = bnds_mod + [(0.0, 0.80)] + [(0.0, 0.80)] * n_be

    c = np.zeros(nvars, dtype=np.float64)
    c[off_bmax] = 100.0
    c[off_bpos:off_bpos + n_be] = 1.0
    c[off_be:off_be + n_be] = 0.05
    c[off_tau:off_tau + 3] = 10.0

    print(f"Solving HiGHS IPM on {A_full.shape} (nnz={A_full.nnz:,})...", flush=True)
    ts = time.time()
    res = linprog(c, A_ub=A_full, b_ub=b_full, bounds=bnds_full, method="highs-ipm", options={"disp": True})
    print(f"HiGHS finished in {time.time()-ts:.1f}s: status={res.status} ({res.message})", flush=True)
    assert res.success, f"LP failed: {res.message}"

    x = res.x
    b_e = x[off_be:off_be + n_be]
    b_f = x[off_bf:off_bf + n_bf]
    tau = x[off_tau:off_tau + 3]
    b_max = float(x[off_bmax])

    be_s = sorted(b_e.tolist())
    print(f"\n*** MINIMAX SEAM RESULT: B_E_max = {b_max:+.6f} (WAS +0.8000!!) ***", flush=True)
    print(f"  beta_E: min={be_s[0]:+.4f} q25={be_s[n_be//4]:+.4f} med={be_s[n_be//2]:+.4f} q75={be_s[3*n_be//4]:+.4f} q90={be_s[int(0.9*n_be)]:+.4f} max={be_s[-1]:+.4f}", flush=True)
    print(f"  beta_E > +0.05: {sum(v > 0.05 for v in be_s)}, > +0.10: {sum(v > 0.10 for v in be_s)}, > +0.20: {sum(v > 0.20 for v in be_s)}", flush=True)
    print(f"  tau   : {[round(float(v), 5) for v in tau]}", flush=True)

    # Compute exact max pos_seam across ALL 7,448 B-words!
    SCALE_FIN = 720720
    be_int = {edge5_keys[i]: int(math.ceil(float(b_e[i]) * SCALE_FIN)) + 1 for i in range(n_be)}
    bf_int = {face12_keys[i]: max(0, 2 * (int(math.ceil(float(b_f[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(n_bf)}
    tau_int = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()]
    top_seams = []
    for d in (5, 6, 7):
        for lk in gfp.gen_expected_words(d):
            if max(lk) < 8:
                continue
            terms = exact_seam_terms_for_word(d, list(lk), be_int, bf_int, tau_int)
            ps = sum(w for w, _ in terms if w > 0) / SCALE_FIN
            if ps > 0:
                top_seams.append((ps, d, list(lk)))
    top_seams.sort(reverse=True)
    print(f"  B-words with pos_seam > 0: {len(top_seams)}/7,448 | MAX pos_seam = {top_seams[0][0] if top_seams else 0.0:+.4f} (WAS +1.7412!!)", flush=True)
    for ps, d, lk in top_seams[:8]:
        print(f"    pos_seam={ps:+.4f} d={d} lk={lk}", flush=True)

    # Save exact .npz compatible with certify_joint_I_half_exact_int.py!
    na5 = len(meta["a5_keys"]); na6 = len(meta["a6_keys"]); na7 = len(meta["a7_keys"])
    npsi = len(meta["p_keys"]); ns = len(meta["s_keys"])
    out_npz = EXP / "joint_HBI_minimax_seam.npz"
    np.savez_compressed(
        out_npz,
        share_56=np.array(0.5),
        w_hb=np.zeros(5926, dtype=np.float64),
        beta_E=b_e.astype(np.float64),
        beta_F=b_f.astype(np.float64),
        tau=tau.astype(np.float64),
        tau_55q8=tau.astype(np.float64),
        edge5_keys=np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in edge5_keys], dtype=np.int16),
        face12_keys=np.array(face12_keys, dtype=np.int16),
        al5=x[meta["off_a5"]:meta["off_a5"] + na5].astype(np.float64),
        al6=x[meta["off_a6"]:meta["off_a6"] + na6].astype(np.float64),
        al7=x[meta["off_a7"]:meta["off_a7"] + na7].astype(np.float64),
        psi=x[meta["off_p"]:meta["off_p"] + npsi].astype(np.float64),
        phi=x[meta["off_s"]:meta["off_s"] + ns].astype(np.float64),
        bc=x[meta["off_bc"]:meta["off_bc"] + 4].astype(np.float64),
        a5_keys=meta["a5_keys"],
        a6_keys=meta["a6_keys"],
        a7_keys=meta["a7_keys"],
        p_keys=meta["p_keys"],
        s_keys=meta["s_keys"],
        S6_mids=meta["S6_mids"],
        S7_mids=meta["S7_mids"],
    )
    print(f"*** SAVED {out_npz} in {time.time()-t0:.1f}s!! ***", flush=True)


if __name__ == "__main__":
    main()
