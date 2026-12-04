#!/usr/bin/env python3
"""Test & crush ALL 3 remaining lmax=8 open d=7 words under `pumped_678_to_9plus_ckpt.json`!"""
import json, sys, time
from pathlib import Path

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(F1)); sys.path.insert(0, str(REPO / "referee_kit")); sys.path.insert(0, str(OUT))

import solve_signed_b2_r14_lp as lp
import exact_slack_sink_xray_33 as xr
import refined_box_cdcl_all_deg as rbc


def main():
    o = lp.FastExactOracle(xr.BANK_OUT_TXT)
    ckpt = json.load(open(xr.PUMP_CKPT))
    cur_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in ckpt["final_schemas"]]
    cur_rls = xr.expand_sc(cur_sc)
    cp5, m5g, _ = lp.compute_exact_cp5_fast(cur_rls, 10)
    words = {d: [list(w) for w in lp.gen_words_from_cp5(cp5, m5g, 10, (5, 6, 7, 8))[d]] for d in (5, 6, 7, 8)}
    l8 = [list(x) for x in ckpt["open_lmax8"]]
    open_set = {tuple(x) for x in ckpt["open_lmax7"] + ckpt["open_lmax8"]}

    closed_l8 = []
    for lk in l8:
        t0 = time.time()
        ok, psc, prls, wit, msg = xr.build_zero_reg_multispoke_patch(o, words, cur_rls, lk, open_set)
        print(f"[L8] {lk} -> ok={ok} | {msg} ({time.time()-t0:.1f}s)", flush=True)
        if wit:
            ge8 = {k: v for k, v in wit["witness_shell"].items() if v >= 8}
            print(f"     wit: d={wit['d']} {wit['link']} q={wit['witness_q']} ge8={ge8}", flush=True)
        if ok:
            cur_sc.extend(psc); cur_rls.extend(prls); open_set.discard(tuple(lk))
            closed_l8.append(lk)

    print(f"\nLMAX8 CLOSED UNDER PUMPED SLACK: {len(closed_l8)}/3 -> {closed_l8}", flush=True)
    if closed_l8:
        out_p = OUT / "pumped_lmax8_progress_ckpt.json"
        out_p.write_text(json.dumps({
            "scale": 10, "closed_l8": closed_l8,
            "open_lmax8": [x for x in l8 if x not in closed_l8],
            "open_lmax7": ckpt["open_lmax7"],
            "final_schemas": cur_sc,
        }, indent=2), encoding="utf-8")
        print(f"Saved {out_p.name}!", flush=True)


if __name__ == "__main__":
    main()
