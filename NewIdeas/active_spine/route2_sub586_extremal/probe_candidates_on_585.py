#!/usr/bin/env python3
"""
Fast exact probe of:
  1) Individual rare-specialist `1-for-0` drops from `active_585` on `rules281_s20.txt`
  2) `k-for-1` super-configuration swaps (`2457`, `4037`, and all 9 swaps of `active_573_disjoint`,
     plus subgraph/collar super-configs in `unified_pool_r14.txt`), verifying 2-cone `check_pure_d_cert` first!
"""

from __future__ import annotations
import json
import subprocess
import time
from pathlib import Path
from typing import Dict, List, Set, Tuple

from pure_tangle_kempe_exact import check_pure_d_cert, load_pool_confs

HERE = Path(__file__).resolve().parent
BIN = HERE / "route2_hitting_281"
POOL = HERE / "unified_pool_r14.txt"
RULES = HERE / "rules281_s20.txt"
ACTIVE_585 = HERE / "active_585_rsst_only.txt"
ARCHIVE_SUB = Path("/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/race_to_corners/team_valley/sub586")
ARCHIVE_FRONT = Path("/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/swarm_3ball/frontier")


def run_sep_probe(active_ids: Set[int], degs: str = "") -> dict:
    af = HERE / "tmp_probe_active.txt"
    of = HERE / "tmp_probe_out.jsonl"
    sf = HERE / "tmp_probe_sum.json"
    af.write_text("".join(f"{c}\n" for c in sorted(active_ids)))
    cmd = [
        "nice", "-n", "5", str(BIN),
        "--pool", str(POOL),
        "--rules", str(RULES),
        "--active", str(af),
        "--mode", "sep",
        "--no-ext",
        "--max-emit", "64",
        "--threads", "4",
        "--out", str(of),
        "--summary", str(sf),
    ]
    if degs:
        cmd.extend(["--degs", degs])
    p = subprocess.run(cmd, capture_output=True, text=True)
    s = json.loads(sf.read_text())
    # Parse per-degree viol from stdout
    by_d = {}
    for ln in p.stdout.splitlines():
        if ln.strip().startswith("d="):
            parts = ln.split("|")
            d_val = int(parts[0].split("=")[1].strip())
            v_str = parts[2].split("=")[1].strip()
            v_boxes = int(v_str.split()[0])
            if v_boxes > 0:
                by_d[d_val] = v_str
    s["by_d"] = by_d
    af.unlink(missing_ok=True)
    of.unlink(missing_ok=True)
    sf.unlink(missing_ok=True)
    return s


def main() -> None:
    confs = load_pool_confs(POOL)
    base_585 = {int(x) for x in ACTIVE_585.read_text().split()}
    prof = json.loads((HERE / "profile_586_summary.json").read_text())
    f1_words = {int(k): int(v) for k, v in prof["forced1_words"].items()}
    f1_boxes = {int(k): int(v) for k, v in prof["forced1_boxes"].items()}

    print("=== 1. Inspecting Config Degrees of Top Rare Specialists in `active_585` ===")
    rare_cands = sorted(base_585, key=lambda c: (f1_boxes.get(c, 0), f1_words.get(c, 0)))[:35]
    high_deg_rares = []
    low_deg_rares = []
    for c in rare_cands:
        meta, cf = confs[c]
        degs = [len(cf.ring_adj[u]) + len(cf.int_adj[u]) for u in range(cf.m)]
        mx_d = max(degs)
        info = (c, meta["name"], meta["kind"], meta["ring"], meta["m"], mx_d, f1_words[c], f1_boxes[c])
        print(f"  cid={c:3d} ({meta['name']:10s}) kind={meta['kind']} r={meta['ring']:2d} m={meta['m']:2d} max_int_deg={mx_d:2d} | f1_words={f1_words[c]:3d} f1_boxes={f1_boxes[c]:6d}")
        if mx_d >= 9:
            high_deg_rares.append(c)
        else:
            low_deg_rares.append(c)

    # Also check ALL configs in base_585 with max_int_deg >= 9 sorted by f1_boxes!
    all_ge9 = []
    for c in sorted(base_585):
        meta, cf = confs[c]
        mx_d = max(len(cf.ring_adj[u]) + len(cf.int_adj[u]) for u in range(cf.m))
        if mx_d >= 9:
            all_ge9.append((f1_boxes[c], f1_words[c], c, mx_d, meta["name"], meta["kind"], meta["ring"], meta["m"]))
    all_ge9.sort()
    print(f"\n=== 2. Rarest `d >= 9` Hub Configs in `active_585` (total {len(all_ge9)} with max_int_deg >= 9) ===")
    for fb, fw, c, mxd, nm, kd, rg, mm in all_ge9[:25]:
        print(f"  cid={c:3d} ({nm:10s}) kind={kd} r={rg:2d} m={mm:2d} hub_d={mxd:2d} | f1_words={fw:2d} f1_boxes={fb:6d}")

    # Map archive IDs to unified_pool_r14 IDs by exact configuration `name`!
    name_to_uid = {confs[i][0]["name"]: i for i in range(len(confs))}
    ext_names = [
        "nl2651_r12", "nl2653_r12", "nl2695_r12", "nl2704_r13", "nl2710_r13",
        "nl2711_r12", "nl2713_r12", "nl2797_r12", "nl8026_r12",
        "nl3009_r13", "nl2275_r13", "nl1583_r11", "nl6326_r13",
    ]
    print("\n=== 3. Checking Exact 2-Cone `PureTangleKempe` on Super-Config Candidates (Mapped by Name) ===")
    ok_ext = {}
    added_9 = []
    for idx_n, nm in enumerate(ext_names):
        if nm not in name_to_uid:
            print(f"  WARN: {nm} not found in unified_pool_r14!")
            continue
        ec = name_to_uid[nm]
        meta, cf = confs[ec]
        degs = [len(cf.ring_adj[u]) + len(cf.int_adj[u]) for u in range(cf.m)]
        ok = check_pure_d_cert(cf)
        ok_ext[ec] = ok
        if idx_n < 9:
            added_9.append(ec)
        print(f"  uid={ec:4d} ({meta['name']:14s}) r={meta['ring']:2d} m={meta['m']:2d} max_deg={max(degs):2d} -> 2-cone PureD = {ok}")

    s573 = {int(x) for x in (ARCHIVE_SUB / "active_573_disjoint.txt").read_text().split()}
    dropped_23 = sorted((base_585 | {299, 593}) & ({int(x) for x in (ARCHIVE_FRONT / "active_587_drop619.txt").read_text().split()} - s573))
    print(f"\n  active_573_disjoint drops 23 RSST: {dropped_23}")
    print(f"  active_573_disjoint adds   9 Ext (unified IDs): {added_9} (all 2-cone={all(ok_ext.get(x, False) for x in added_9)})")

    cand_571 = (base_585 - set(dropped_23)) | set(added_9)
    print(f"\n=== 4. Probing `cand_571` (`585 - 23 RSST + 9 Super-Configs = {len(cand_571)}`) on `rules281` (d=9..14) ===", flush=True)
    t0 = time.time()
    res_571 = run_sep_probe(cand_571, degs="9,10,11,12,13,14")
    print(f"  cand_571 ({len(cand_571)} cfgs) on rules281: violated_boxes={res_571['violated_boxes']} ({res_571['violated_words']}w) | by_d={res_571['by_d']} ({time.time()-t0:.2f}s)", flush=True)

    print("\n=== 5. Mapping Each of the 9 Super-Configs to the RSST Configs It Covers on `rules281` ===", flush=True)
    # Single pass: run `--mode profile --k-thin 1` on `base_585` + `--degs 9,10` or test each super-config against `base_585 - set(dropped_23)`!
    # Even faster: for each r_id in dropped_23, test on degs="9,10"!
    base_v_by_rsst = {}
    for r_id in dropped_23:
        st = run_sep_probe(base_585 - {r_id}, degs="9,10")
        base_v_by_rsst[r_id] = (st["violated_boxes"], st["violated_words"])

    for ec in added_9:
        helped = []
        for r_id in dropped_23:
            st = run_sep_probe((base_585 - {r_id}) | {ec}, degs="9,10")
            v0, w0 = base_v_by_rsst[r_id]
            v1, w1 = st["violated_boxes"], st["violated_words"]
            if v1 < v0:
                helped.append((r_id, f"{v0}->{v1} ({w0}w->{w1}w)"))
        print(f"  Super-config uid={ec} ({confs[ec][0]['name']}): helps {len(helped)} RSST configs -> {helped}", flush=True)


if __name__ == "__main__":
    main()
