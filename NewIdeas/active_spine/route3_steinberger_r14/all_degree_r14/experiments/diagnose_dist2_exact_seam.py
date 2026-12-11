#!/usr/bin/env python3
"""
Exact zero-float diagnostic of the `dist == 2` seam for `phase11_om0_minseam_exact_int.npz`
coupled with `front1_orig` (and `ref_map` fallback on `diamond12` with `fpu/fpv/fxu/fxv >= 8`).
"""
from __future__ import annotations
from collections import Counter, defaultdict
import json
from pathlib import Path
import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"

import sys
sys.path.insert(0, str(REPO / "NewIdeas/active_spine/route3_steinberger_r14"))
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import verify_steinberger_567_r14_exact_int as v567
import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev

REF_S1 = {
    (5, 6): -200_000_000, (6, 5): +200_000_000,
    (5, 7): -300_000_000, (7, 5): +300_000_000,
    (6, 7): -100_000_000, (7, 6): +100_000_000,
    (5, 5): 0, (6, 6): 0, (7, 7): 0,
}

def main():
    cert = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S1 = int(cert["scale"].item())
    al5 = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a5_keys"].tolist(), cert["al5"].tolist())}
    al6 = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a6_keys"].tolist(), cert["al6"].tolist())}
    al7 = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a7_keys"].tolist(), cert["al7"].tolist())}
    psi = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["p_keys"].tolist(), cert["psi"].tolist())}
    phi = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["s_keys"].tolist(), cert["phi"].tolist())}
    bc = [int(v) for v in cert["bc"].tolist()]

    # 1. Exact face negative bounds by degree of root u (5, 6, 7) and by opposite wing q!
    print("=== 1. EXACT FACE NEGATIVE BOUNDS (phase11_om0_minseam_exact_int.npz, S1=10^9) ===")
    for name, mp in [("al5", al5), ("al6", al6), ("al7", al7), ("psi_d5", {k: v for k, v in psi.items() if k[0] == 5}),
                     ("psi_d6", {k: v for k, v in psi.items() if k[0] == 6}), ("psi_d7", {k: v for k, v in psi.items() if k[0] == 7})]:
        if not mp:
            continue
        mn_all = min(mp.values())
        mn_q5 = min((v for k, v in mp.items() if k[4] == 5), default=0)
        mn_q67 = min((v for k, v in mp.items() if k[4] in (6, 7)), default=0)
        # Also when p==5 or r==5 (zr>=8 or zq>=8 triggers at dist==2!)
        mn_pr5 = min((v for k, v in mp.items() if k[3] == 5 or k[5] == 5), default=0)
        print(f"  {name:6s}: min_all={mn_all/S1:+.6f} | min(q==5)={mn_q5/S1:+.6f} | min(q in 6,7)={mn_q67/S1:+.6f} | min(p==5 or r==5)={mn_pr5/S1:+.6f}")

    # 2. Exact edge jump bounds relative to ref_map and relative to 0!
    print("\n=== 2. EXACT EDGE JUMP BOUNDS (phi vs ref_map and vs 0) ===")
    for du in (5, 6, 7):
        for dv in (5, 6, 7):
            vals = [v for k, v in phi.items() if k[0] == du and k[1] == dv]
            ref = REF_S1[(du, dv)]
            mn = min(vals); mx = max(vals)
            max_dev = max(abs(v - ref) for v in vals)
            print(f"  ({du}->{dv}): ref={ref/S1:+.4f} | phi in [{mn/S1:+.6f}, {mx/S1:+.6f}] | max|phi-ref|={max_dev/S1:.6f}")

    # 3. Compare `front1_orig` exact pure-{5,6,7} dart range against `phi`!
    f1 = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
    f1_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1["final_schemas"]]
    rls = ev.expand_signed_schemas(f1_sc)
    by_du = defaultdict(list)
    for rl in rls:
        by_du[rl[0]].append(rl)

    print("\n=== 3. FRONT1_ORIG DART RANGE ON (u in {5,6,7}, v in {5,6,7}) WITH lmax(u)<=7, lmax(v)>=8 ===")
    # Check raw directed transfer range for each (du, dv) in {5,6,7}^2!
    # Wait: for u at dist=2 (lmax(u)<=7), u -> v uses ONLY pure-{5,6,7} rules if v <= 7, EXCEPT hat/fan of v can be >= 8!
    # Let's check which schemas in front1_orig have nU in {5,6,7} and receiver sp[2] in {5,6,7}:
    sc_567_to_567 = []
    for a, nu, w, conds in f1_sc:
        if nu > 7:
            continue
        sp2 = [v for k, v in conds if k == ".sp" and v[0] == 2]
        if not sp2 or sp2[0][1] <= 7:
            sc_567_to_567.append((a, nu, w, conds))
    print(f"  Total front1_orig schemas with nU in {{5,6,7}} that can fire on v <= 7: {len(sc_567_to_567)}")
    for du in (5, 6, 7):
        for dv in (5, 6, 7):
            # Sum all positive/negative weights of schemas from du -> dv
            cnt = 0; w_pos = 0; w_neg = 0
            for a, nu, w, conds in sc_567_to_567:
                if nu != du:
                    continue
                sp2 = [v for k, v in conds if k == ".sp" and v[0] == 2]
                lo, hi = (sp2[0][1], sp2[0][2]) if sp2 else (5, 9)
                if lo <= dv <= hi:
                    mult = 1 if a else 2
                    cnt += 1
                    if w > 0: w_pos += w * mult
                    else: w_neg += w * mult
            if cnt > 0:
                print(f"    {du} -> {dv}: {cnt:2d} schemas, raw weight sum bounds [{w_neg/10:+.2f}, {w_pos/10:+.2f}] (ref={-REF_S1[(du,dv)]/S1:+.2f})")

if __name__ == "__main__":
    main()
