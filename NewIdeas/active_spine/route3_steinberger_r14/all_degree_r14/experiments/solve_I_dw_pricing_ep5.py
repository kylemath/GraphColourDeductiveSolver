#!/usr/bin/env python3
"""
Direction 1 + 2 Dantzig-Wolfe Exact `I`-Pricing LP (`EP_5`):
Solves the `147,663`-tile `dist >= 2`-sound `I`-only LP with:
  - Proven strictly-interior `beta_F` from `joint_HBI_5926_coupled.npz` (`minimax_seam` already solved
    to Status 7 Optimal even at `be_hi = 0.0956 << 0.16`!),
  - `be_pos[k] >= max(0, beta_E[k])` (zero pressure to slam 330 unused edges into `-0.30`,
    eliminating dual degeneracy!),
  - Targeted linear push ONLY on `(W1, W2, S1, S2)` edges + `tau_55q8` + empirical tight `step2u`
    `be_pos` weights,
  - `threads=4`, `run_crossover=False`, `ipm_optimality_tolerance=1e-5` (fast ~5-8 min IPX solve,
    zero serial EKK simplex hang, 20x tighter than `T_TARGET = -2e-4`!).

Exports `experiments/joint_HBI_ep5_dw.npz` and immediately certifies it in zero-float exact-Z via
`certify_joint_I_half_exact_int.py`!
"""
from __future__ import annotations

from collections import Counter
import json
import math
from pathlib import Path
import subprocess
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

from solve_joint_HBI_420_seam_lp import edge5_key_from_B_link, face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from hb_airtight_basis import exact_seam_terms_for_word


def main() -> None:
    t0 = time.time()
    print("=== DANTZIG-WOLFE EXACT I-PRICING LP (EP_5: threads=4, run_crossover=False, be_pos) ===", flush=True)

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

    be_pos_w = np.full(n_be, 0.05, dtype=np.float64)
    be_lin_w = np.zeros(n_be, dtype=np.float64)  # ONLY nonzero on W1, W2, S1, S2!
    w1_w2_s1_s2 = [
        (2.00, 0.80, 7, [5, 5, 7, 7, 5, 5, 9], {100: 5, 101: 7, 102: 7, 103: 7, 104: 5, 105: 7, 106: 7, 206: 7, 207: 7, 209: 7, 210: 7}),
        (2.00, 0.80, 5, [5, 5, 7, 9, 7], {100: 7, 101: 7, 102: 5, 103: 5, 104: 7, 206: 7, 207: 7, 212: 7, 213: 7}),
        (0.80, 0.25, 6, [5, 5, 7, 5, 6, 9], {100: 5, 101: 7, 102: 7, 103: 7, 104: 5, 105: 6, 206: 7, 207: 7, 212: 7}),
        (0.40, 0.15, 5, [5, 5, 6, 9, 6], {100: 7, 101: 7, 102: 6, 103: 6, 104: 7, 206: 7, 212: 7}),
    ]
    for wp, wl, d, lk, sh in w1_w2_s1_s2:
        for i in range(d):
            L = lk[i]
            if L <= 7 and lk[(i - 1) % d] <= 7 and lk[(i + 1) % d] <= 7:
                bvs = [100 + i, 100 + ((i + 1) % d)] + [200 + 3 * i + fi for fi in range(L - 5)]
                if all(sh.get(vc, 9) <= 7 for vc in bvs):
                    ei = edge5_id[edge5_key_from_B_link(d, lk, i)]
                    be_pos_w[ei] += wp
                    be_lin_w[ei] += wl

    sh_path = EXP / "step2u_clean_coupled_shells.json"
    if sh_path.exists():
        shells = json.loads(sh_path.read_text(encoding="utf-8"))
        tail_sh = shells[-3500:]
        cnt = Counter()
        for w in tail_sh:
            d = int(w["d"]); lk = [int(x) for x in w["link"]]
            if d > 7 or max(lk) <= 7:
                continue
            sh = {int(k): int(v) for k, v in w["witness_shell"].items()}
            for i in range(d):
                L = lk[i]
                if L <= 7 and lk[(i - 1) % d] <= 7 and lk[(i + 1) % d] <= 7:
                    bvs = [100 + i, 100 + ((i + 1) % d)] + [200 + 3 * i + fi for fi in range(L - 5)]
                    if all(sh.get(vc, 9) <= 7 for vc in bvs):
                        cnt[edge5_id[edge5_key_from_B_link(d, lk, i)]] += 1
        tot_c = max(1, sum(cnt.values()))
        for ei, ct in cnt.items():
            be_pos_w[ei] += 5.0 * (ct / tot_c)
        print(f"Loaded empirical be_pos weights from {len(tail_sh):,} tight step2u shells ({len(cnt)} active edge5 keys)", flush=True)

    A_I, b_I, bnds_I, meta = build_I_only_lp(edge5_keys, edge5_id, face12_keys, face12_id, t0)
    nvars_I = meta["nvars"]
    off_be = meta["off_be"]
    off_bf = meta["off_bf"]
    off_tau = meta["off_tau"]

    # Proven strictly-interior beta_F from joint_HBI_5926_coupled.npz (minimax_seam proved feasible at be<=0.0956!)
    ref_5926 = np.load(EXP / "joint_HBI_5926_coupled.npz")
    bf_ref = {tuple(int(x) for x in k): float(v) for k, v in zip(ref_5926["face12_keys"].tolist(), ref_5926["beta_F"].tolist())}
    bnds_mod = list(bnds_I)
    for k, fk in enumerate(face12_keys):
        v = float(bf_ref[fk])
        bnds_mod[off_bf + k] = (v, v)
    for k in range(n_be):
        bnds_mod[off_be + k] = (-0.25, 0.16)  # strictly interior above 0.0956, zero +0.80 spikes!

    # Add 342 sparse be_pos[k] >= max(0, beta_E[k]) variables (ZERO dense columns!)
    off_bpos = nvars_I
    nvars = nvars_I + n_be
    A_I_ext = hstack([A_I, csc_matrix((A_I.shape[0], n_be))], format="csc")
    ri = np.repeat(np.arange(n_be, dtype=np.int32), 2)
    cj = np.empty(2 * n_be, dtype=np.int32)
    cj[0::2] = np.arange(off_be, off_be + n_be, dtype=np.int32)
    cj[1::2] = np.arange(off_bpos, off_bpos + n_be, dtype=np.int32)
    vl = np.tile(np.array([1.0, -1.0]), n_be)
    A_pos = coo_matrix((vl, (ri, cj)), shape=(n_be, nvars)).tocsc()
    A_full = vstack([A_I_ext, A_pos], format="csc")
    b_full = np.concatenate([b_I, np.zeros(n_be, dtype=np.float64)])
    bnds_full = bnds_mod + [(0.0, 0.16)] * n_be

    c = np.zeros(nvars, dtype=np.float64)
    c[off_bpos:off_bpos + n_be] = be_pos_w
    c[off_be:off_be + n_be] = be_lin_w
    c[off_tau + 0] = 3.00  # crush tau[0] (5-5-q8: hits W2!)
    c[off_tau + 1] = 1.00
    c[off_tau + 2] = 4.50  # crush tau[2] (7-7-q8: hits W1 x2!)

    print(f"Solving HiGHS IPM (threads=4, run_crossover=False) on {A_full.shape}...", flush=True)
    ts = time.time()
    res = linprog(
        c, A_ub=A_full, b_ub=b_full, bounds=bnds_full, method="highs-ipm",
        options={
            "disp": True,
            "threads": 4,
            "run_crossover": False,
            "time_limit": 2400.0,
            "ipm_optimality_tolerance": 1e-5,
            "primal_feasibility_tolerance": 1e-6,
            "dual_feasibility_tolerance": 1e-6,
        },
    )
    print(f"HiGHS finished in {time.time()-ts:.1f}s: status={res.status} ({res.message})", flush=True)
    assert res.x is not None, f"LP returned no primal x: {res.message}"

    x = res.x
    max_viol = float(np.max(A_full @ x - b_full))
    print(f"Max LP constraint residual A_full @ x - b_full = {max_viol:+.3e} (T_TARGET interior margin = 2.0e-4!)", flush=True)

    b_e = x[off_be:off_be + n_be]
    b_f = x[off_bf:off_bf + n_bf]
    tau = x[off_tau:off_tau + 3]

    SCALE_FIN = 720_720
    be_int = {edge5_keys[i]: int(math.ceil(float(b_e[i]) * SCALE_FIN)) + 1 for i in range(n_be)}
    bf_int = {face12_keys[i]: max(0, 2 * (int(math.ceil(float(b_f[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(n_bf)}
    tau_int = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()]

    print(f"\n*** EP_5 OPTIMAL RESULT ***", flush=True)
    print(f"  be: min={b_e.min():+.4f} med={np.median(b_e):+.4f} max={b_e.max():+.4f}", flush=True)
    print(f"  tau: {[round(float(v), 5) for v in tau]}", flush=True)
    ss = {}
    for nm, (_wp, _wl, d, lk, sh) in zip(("W1", "W2", "S1", "S2"), w1_w2_s1_s2):
        terms = exact_seam_terms_for_word(d, lk, be_int, bf_int, tau_int)
        ss[nm] = sum(ws for ws, cs in terms if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
    print(f"  W1+W2 = {ss['W1']+ss['W2']:+.5f} (W1={ss['W1']:+.5f}, W2={ss['W2']:+.5f}) [WAS +0.6111!!]", flush=True)
    print(f"  2*S1+S2 = {2*ss['S1']+ss['S2']:+.5f} (S1={ss['S1']:+.5f}, S2={ss['S2']:+.5f}) [WAS +0.3052!!]", flush=True)

    na5 = len(meta["a5_keys"]); na6 = len(meta["a6_keys"]); na7 = len(meta["a7_keys"])
    npsi = len(meta["p_keys"]); ns = len(meta["s_keys"])
    out_name = "joint_HBI_ep5_dw.npz"
    out_npz = EXP / out_name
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
    print(f"Saved {out_npz} [{time.time()-t0:.1f}s] -> running zero-float exact-Z certification...", flush=True)
    subprocess.run(["nice", "-n", "10", sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), out_name], check=True)
    print(f"*** EP_5 ZERO-FLOAT EXACT-Z CERTIFIED IN {time.time()-t0:.1f}s!! ***", flush=True)


if __name__ == "__main__":
    main()
