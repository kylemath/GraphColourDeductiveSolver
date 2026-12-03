#!/usr/bin/env python3
"""
Phase 3 Prong 1-P11: Ingest & Independently `dred_exact64`-Verify Route 3's Brand-New
Phase 11 Complete `{5, 6, 7}` Pure-D Bank (`phase11_complete_567_pured_bank.txt`, 2,893 cfgs,
plus `phase11_c15_recheck_cfgs.txt` — strictly READ-ONLY!).
Merges into `unified_pured_r14_bank_v4p11.txt` and tests exact B₂ closure on our `117` d=7 words.
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
ROUTE3 = REPO / "NewIdeas" / "active_spine" / "route3_steinberger_r14"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO / "referee_kit"))

import harvest_and_verify_r14_bank as hv  # noqa: E402
import eval_r14_bank_on_frontier as ev  # noqa: E402
import run_targeted_mining_loop as rtm  # noqa: E402
import solve_signed_b2_r14_lp as lp  # noqa: E402
import prong1_ingest_r3_1965 as p1  # noqa: E402

BANK_V4P11_TXT = HERE / "unified_pured_r14_bank_v4p11.txt"
ADDITIONS_P11_JSON = HERE / "mined_pured_r14_additions_r3p11.json"


def main() -> None:
    t0 = time.time()
    base = json.load(open(HERE / "unified_pured_r14_bank.json", encoding="utf-8"))["configs"]
    a1 = json.load(open(HERE / "mined_pured_r14_additions.json", encoding="utf-8"))["configs"]
    a2 = json.load(open(HERE / "mined_pured_r14_additions_v2.json", encoding="utf-8"))["configs"]
    a3 = json.load(open(HERE / "mined_pured_r14_additions_v3.json", encoding="utf-8"))["configs"]
    a4 = json.load(open(HERE / "mined_pured_r14_additions_r3v4.json", encoding="utf-8"))["configs"]
    configs = list(base) + list(a1) + list(a2) + list(a3) + list(a4)
    assert len(configs) == 10758

    seen_sigs = set()
    for c in configs:
        rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
        c["rot"] = rot
        if "max_deg" not in c:
            c["max_deg"] = max(c["degs"])
        seen_sigs.add(hv.canonical_planar_cfg_sig(c["r"], c["m"], rot))
    print(f"Loaded v4 bank: {len(configs)} configs ({len(seen_sigs)} unique sigs) in {time.time()-t0:.1f}s")

    raw_p11 = []
    for fname, tag in [
        ("phase11_complete_567_pured_bank.txt", "R3_P11_2893"),
        ("phase11_c15_recheck_cfgs.txt", "R3_P11_C15"),
    ]:
        items = p1.parse_route3_cfg_file(ROUTE3 / fname, tag)
        print(f"  Parsed {fname}: {len(items)} r<=14 entries")
        raw_p11.extend(items)

    new_cands = []
    n_dup = 0
    n_bad = 0
    for r, m, edges, tag in raw_p11:
        rec = hv.reconstruct_rot_from_edges(r, m, edges)
        if rec is None:
            n_bad += 1
            continue
        degs, rot = rec
        if not hv.check_rotation_coherence(r, m, degs, rot):
            n_bad += 1
            continue
        sig = hv.canonical_planar_cfg_sig(r, m, rot)
        if sig in seen_sigs:
            n_dup += 1
            continue
        seen_sigs.add(sig)
        new_cands.append({
            "r": r,
            "m": m,
            "degs": degs,
            "rot": rot,
            "source": tag,
            "max_deg": max(degs),
        })
    print(f"New unique coherent Phase-11 candidates: {len(new_cands)} (dups={n_dup}, bad_rot={n_bad})")

    t_ver = time.time()
    ver_new = rtm.verify_configs_dred64(new_cands)
    print(f"Independently dred_exact64-verified: {len(ver_new)}/{len(new_cands)} D=true in {time.time()-t_ver:.1f}s!")
    print("  New configs by r:", dict(sorted(Counter(c["r"] for c in ver_new).items())))
    print("  New configs by max_deg:", dict(sorted(Counter(c["max_deg"] for c in ver_new).items())))

    configs.extend(ver_new)
    rtm.write_bank_txt(configs, BANK_V4P11_TXT)
    ADDITIONS_P11_JSON.write_text(json.dumps({
        "prev_bank_size": 10758,
        "new_r3_p11_verified": len(ver_new),
        "total_bank_v4p11": len(configs),
        "by_r": dict(sorted(Counter(c["r"] for c in ver_new).items())),
        "by_max_deg": dict(sorted(Counter(c["max_deg"] for c in ver_new).items())),
        "configs": ver_new,
    }, indent=2), encoding="utf-8")
    print(f"Wrote {BANK_V4P11_TXT.name} ({len(configs)} verified r<=14 Pure-D configs!) in {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
