#!/usr/bin/env python3
"""
Phase 3 Prong 1: Harvest & 100% Exact-Verify Route 3's New Phase 8/9A/9B/10 Pure-D Configs
(`master_verified_pured_1965.txt`, `phase9A_t_inf_killers.txt`, `phase9B_tight_wheels_verified_cfgs.txt`,
`phase10_t_57_killers.txt` — strictly READ-ONLY!), merge into `unified_pured_r14_bank_v4.txt`,
and immediately test exact B₂ closure on our `117` surviving `d = 7` words!
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
ROUTE3 = REPO / "NewIdeas" / "active_spine" / "route3_steinberger_r14"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp  # noqa: E402
import harvest_and_verify_r14_bank as hv  # noqa: E402
import eval_r14_bank_on_frontier as ev  # noqa: E402
import run_targeted_mining_loop as rtm  # noqa: E402
import solve_signed_b2_r14_lp as lp  # noqa: E402

BANK_V4_TXT = HERE / "unified_pured_r14_bank_v4.txt"
ADDITIONS_R3V4_JSON = HERE / "mined_pured_r14_additions_r3v4.json"
OUT_JSON = HERE / "prong1_r3_1965_recheck.json"


def parse_route3_cfg_file(path: Path, tag: str) -> list[tuple[int, int, list[tuple[int, int]], str]]:
    out = []
    if not path.is_file():
        return out
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line.startswith("CFG "):
            continue
        rm = re.search(r"r=(\d+)\s+m=(\d+)", line)
        em = re.search(r"edges=\d+\s+(.*)$", line)
        if not rm or not em:
            continue
        r, m = int(rm.group(1)), int(rm.group(2))
        if not (4 <= r <= 14):
            continue
        edges = []
        for tok in em.group(1).split():
            if ":" in tok:
                u, v = tok.split(":")
                edges.append((int(u), int(v)))
        out.append((r, m, edges, tag))
    return out


def main() -> None:
    t0 = time.time()
    # Load our 10,210 verified bank (base + v1 + v2 + v3)
    base = json.load(open(HERE / "unified_pured_r14_bank.json", encoding="utf-8"))["configs"]
    a1 = json.load(open(HERE / "mined_pured_r14_additions.json", encoding="utf-8"))["configs"]
    a2 = json.load(open(HERE / "mined_pured_r14_additions_v2.json", encoding="utf-8"))["configs"]
    a3 = json.load(open(HERE / "mined_pured_r14_additions_v3.json", encoding="utf-8"))["configs"]
    configs = list(base) + list(a1) + list(a2) + list(a3)
    assert len(configs) == 10210

    seen_sigs = set()
    for c in configs:
        rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
        c["rot"] = rot
        if "max_deg" not in c:
            c["max_deg"] = max(c["degs"])
        seen_sigs.add(hv.canonical_planar_cfg_sig(c["r"], c["m"], rot))
    print(f"Loaded v3 bank: {len(configs)} configs ({len(seen_sigs)} unique sigs) in {time.time()-t0:.1f}s")

    # Read-only parse of Route 3's brand-new verified config files
    raw_r3 = []
    for fname, tag in [
        ("master_verified_pured_1965.txt", "R3_1965"),
        ("phase9A_t_inf_killers.txt", "R3_P9A"),
        ("phase9B_tight_wheels_verified_cfgs.txt", "R3_P9B"),
        ("phase10_t_57_killers.txt", "R3_P10"),
    ]:
        items = parse_route3_cfg_file(ROUTE3 / fname, tag)
        print(f"  Parsed {fname}: {len(items)} r<=14 entries")
        raw_r3.extend(items)

    # Reconstruct rotation tables, check coherence, dedup against our 10,210 bank
    new_cands = []
    n_dup = 0
    n_bad = 0
    for r, m, edges, tag in raw_r3:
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
    print(f"New unique coherent Route-3 candidates: {len(new_cands)} (dups={n_dup}, bad_rot={n_bad})")

    # Independent 100% single-threaded `dred_exact64` verification (0 false positives!)
    t_ver = time.time()
    ver_new = rtm.verify_configs_dred64(new_cands)
    print(f"Independently dred_exact64-verified: {len(ver_new)}/{len(new_cands)} D=true in {time.time()-t_ver:.1f}s!")
    print("  New configs by r:", dict(sorted(Counter(c["r"] for c in ver_new).items())))
    print("  New configs by max_deg:", dict(sorted(Counter(c["max_deg"] for c in ver_new).items())))

    configs.extend(ver_new)
    rtm.write_bank_txt(configs, BANK_V4_TXT)
    ADDITIONS_R3V4_JSON.write_text(json.dumps({
        "prev_bank_size": 10210,
        "new_r3_verified": len(ver_new),
        "total_bank_v4": len(configs),
        "by_r": dict(sorted(Counter(c["r"] for c in ver_new).items())),
        "by_max_deg": dict(sorted(Counter(c["max_deg"] for c in ver_new).items())),
        "configs": ver_new,
    }, indent=2), encoding="utf-8")
    print(f"Wrote {BANK_V4_TXT.name} ({len(configs)} verified r<=14 Pure-D configs!)")

    # Immediately re-evaluate our 56-schema (106-rule) ruleset on d=7 in B₂!
    r2 = json.load(open(HERE / "round2_smash_under_100_results.json", encoding="utf-8"))
    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])
    sc56 = [to_sc(s) for s in r2["final_schemas"]]
    rls106 = ev.expand_signed_schemas(sc56)

    oracle_v4 = lp.FastExactOracle(BANK_V4_TXT)
    d7_v4 = oracle_v4.evaluate_rules_exact(rls106, 10, degrees=(7,), max_open_store=600, check_567=True)
    print(
        f"\n[PRONG 1 B₂ RECHECK (bank={len(configs)}, 56 sch / 106 rls)] "
        f"d=7 OPEN: 117 -> {d7_v4['open_total']} | 567={d7_v4['has_567_by_d']} "
        f"| lmax={d7_v4['link_max_by_d']} ({d7_v4['elapsed_s']}s)"
    )

    OUT_JSON.write_text(json.dumps({
        "bank_v4_size": len(configs),
        "new_r3_added": len(ver_new),
        "d7_b2_before": 117,
        "d7_b2_after": d7_v4["open_total"],
        "d7_v4_eval": d7_v4,
        "elapsed_s": round(time.time() - t0, 2),
    }, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
