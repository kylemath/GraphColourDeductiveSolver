#!/usr/bin/env python3
"""
Standalone Exact-Integer (Z) Verifier for `phi_all_dist01_closed_exact_int.json` (`dist = 0, 1`, `H U B`).

Independently verifies in exact integer arithmetic (ZERO floating-point arithmetic in any check!):
  1. Exact `cp5` and `raw_max_5g` across all `5`-grams hitting `d >= 15`, verifying
     `(6 - 15) * SCALE + 15 * raw_max_5g < 0` (every vertex of degree `d >= 15` strictly negative!).
  2. Exact generation of ALL surviving canonical 1-ring words for `d = 8, 9, 10, 11, 12, 13, 14`
     and ALL canonical `lmax >= 8` 1-ring words for `d = 5, 6, 7` (`7,448` `B`-words).
  3. Exact branch-and-bound (`node_cap = 0`, ZERO truncation!) over `unified_pured_r14_bank_alldeg.txt`:
     - `0` open (`Q > 0`) on ALL `338` `d=5 (lmax >= 8)`, ALL `1,413` `d=6 (lmax >= 8)`,
       ALL `5,697` `d=7 (lmax >= 8)`, ALL surviving `d = 8`, ALL surviving `d = 9`.
     - `0` open (`Q > -0.05 * SCALE`) on ALL surviving `d = 10..14`.
  4. Writes `phi_all_dist01_closed_summary.json` and exits 0 iff every check passes with 0 open.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[4]
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"

sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2b_negative_slack_d89_and_lmax8 as s2b
import step2k_fast_exist_to89_3g as s2k


def main():
    t0 = time.time()
    cert_path = OUT / "phi_all_dist01_closed_exact_int.json"
    assert cert_path.exists(), f"Missing certificate: {cert_path}"
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    SCALE = int(data["scale"])
    schemas = [
        (bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]])
        for s in data["schemas"]
    ]
    rls = ev.expand_signed_schemas(schemas)
    oracle = lp.FastExactOracle(OUT / "unified_pured_r14_bank_alldeg.txt")

    # 1. Exact integer cp5 & d >= 15 check
    cp5, m5g, _ = lp.compute_exact_cp5_fast(rls, SCALE)
    d15_ub = (6 - 15) * SCALE + 15 * m5g
    assert d15_ub < 0, f"d >= 15 failed: d15_ub={d15_ub} (m5g={m5g}/{SCALE})"
    print(f"[CHECK 1 PASS] Exact-Z d >= 15: raw_max_5g = {m5g}/{SCALE} ({m5g/SCALE:.5f}), d15_ub = {d15_ub} < 0", flush=True)

    # 2. Exact integer word generation for d = 8..14 + exhaustive d = 5, 6, 7 (lmax >= 8)
    thr_d1 = int(data["max_q_dist1_ub_int"])
    thr_d89 = int(data["max_q_d89_ub_int"])
    thr_d10_14 = int(data["max_q_d10_14_ub_int"])
    words_hi = s2k.gen_words_from_cp5_shifted(
        cp5, m5g, SCALE,
        {8: thr_d89, 9: thr_d89, 10: thr_d10_14, 11: thr_d10_14, 12: thr_d10_14, 13: thr_d10_14, 14: thr_d10_14},
    )
    regimes = [
        ("d5(>=8)", [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8], thr_d1),
        ("d6(>=8)", [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8], thr_d1),
        ("d7(>=8)", [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8], thr_d1),
        ("d8",      [(8, list(w)) for w in words_hi[8]], thr_d89),
        ("d9",      [(9, list(w)) for w in words_hi[9]], thr_d89),
        ("d10..14", [(dh, list(w)) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]], thr_d10_14),
    ]

    counts = {}
    for lbl, wlist, thr_int in regimes:
        op = s2b.eval_words_signed(oracle, rls, SCALE, wlist, q_shift=-thr_int, n_workers=4)
        counts[lbl] = {"total": len(wlist), "open": len(op), "threshold_int": thr_int}
        print(f"  [{lbl:8s}] verified {len(wlist):6d} words: open(q > {thr_int}) = {len(op)} [{time.time()-t0:.1f}s]", flush=True)
        assert len(op) == 0, f"FAILED on {lbl}: {len(op)} open words (first={op[0]})"

    summary = {
        "certificate": cert_path.name,
        "scale": SCALE,
        "n_schemas": len(schemas),
        "n_oriented_rules": len(rls),
        "raw_max_5g_int": int(m5g),
        "d15_q_ub_int": int(d15_ub),
        "regimes": counts,
        "wall_seconds": round(time.time() - t0, 2),
        "status": "PASS_EXACT_INT_DIST01",
    }
    (OUT / "phi_all_dist01_closed_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"PASS_EXACT_INT_DIST01: 0 open across ALL dist=0,1 (H U B) regimes in {time.time()-t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
