#!/usr/bin/env python3
"""
Select, FABLE-polish, MILP-minimize, and emit the Pareto-optimal South-West
(active_c<C>.txt, rules_c<C>_<R>.txt) milestone files in compact_rules/.
"""
import glob
import json
import os
import re
import subprocess
import sys

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules"
BEAT_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_4095 = f"{BEAT_DIR}/data/pool_input.txt"
POOL_EXP = f"{OUT_DIR}/sw_pool_expanded.txt"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"

sys.path.insert(0, T1_DIR)
sys.path.insert(1, OUT_DIR)

import rules_io  # noqa: E402
from polish_milestones import fable_exact_merge_parts, solve_exact_hitting_set_milp  # noqa: E402
from verify_sw_compact import write_mirror_rules, write_rules_txt_local  # noqa: E402


def quick_fc_ok(rules_path, active_path, pool_path):
    os.makedirs(f"{OUT_DIR}/work/polish_tmp", exist_ok=True)
    mir_path = f"{OUT_DIR}/work/polish_tmp/mir_tmp.txt"
    write_mirror_rules(rules_path, mir_path)
    for rp in (rules_path, mir_path):
        out_j = f"{OUT_DIR}/work/polish_tmp/fc_tmp.jsonl"
        p = subprocess.run(
            [FAST_COMPRESS, "--pool", pool_path, "--rules", rp, "--active", active_path, "--mode", "sep", "--out", out_j, "--threads", "4"],
            capture_output=True, text=True,
        )
        if p.returncode != 0:
            return False
    return True


def main():
    os.makedirs(f"{OUT_DIR}/work/polish_tmp", exist_ok=True)
    # Remove any stale root active_c*.txt / rules_c*_*.txt before emitting clean Pareto set
    for old_f in glob.glob(f"{OUT_DIR}/active_c*.txt") + glob.glob(f"{OUT_DIR}/rules_c*_*.txt"):
        os.remove(old_f)

    ckpt_rules = sorted(glob.glob(f"{OUT_DIR}/work*/ckpt_r*_c*_rules.txt"))
    candidates = []
    for rf in ckpt_rules:
        m = re.search(r"ckpt_r(\d+)_c(\d+)_rules\.txt$", rf)
        if not m:
            continue
        pfx = rf[: -len("_rules.txt")]
        af = pfx + "_active.txt"
        cf = pfx + "_clauses.txt"
        if not os.path.exists(af):
            continue

        scale_M, rparts = rules_io.load_rules_txt(rf)
        merged_parts = fable_exact_merge_parts(rparts, n_seeds=64)

        with open(af) as f:
            act_orig = sorted({int(x) for x in f.read().split()})
        ext_orig = [x for x in act_orig if x >= 633]
        milp_ext = solve_exact_hitting_set_milp(cf) if os.path.exists(cf) else None

        if milp_ext is not None and len(milp_ext) <= len(ext_orig):
            act_ids = list(range(633)) + sorted(milp_ext)
        else:
            act_ids = act_orig

        max_cid = max(act_ids)
        pool_path = POOL_4095 if max_cid < 4095 else POOL_EXP

        candidates.append({
            "src_dir": os.path.basename(os.path.dirname(rf)),
            "src_prefix": pfx,
            "scale_M": scale_M,
            "r_raw": len(rparts),
            "parts": len(merged_parts),
            "cfgs": len(act_ids),
            "ext_cnt": len(act_ids) - 633,
            "merged_parts": merged_parts,
            "act_ids": act_ids,
            "pool_path": pool_path,
        })

    # Compute Pareto-undominated frontier (strictly minimal cfgs for each parts count, and strictly decreasing parts with cfgs)
    best_by_r = {}
    for c in candidates:
        r = c["parts"]
        # Prefer pool_4095 on exact (cfgs, parts) tie so standard fast_compress works without custom pool flag!
        key = (c["cfgs"], 0 if c["pool_path"] == POOL_4095 else 1)
        if r not in best_by_r or key < (best_by_r[r]["cfgs"], 0 if best_by_r[r]["pool_path"] == POOL_4095 else 1):
            best_by_r[r] = c

    pareto = []
    min_r_so_far = 10**9
    for c in sorted(best_by_r.values(), key=lambda d: (d["cfgs"], d["parts"])):
        if c["parts"] < min_r_so_far:
            pareto.append(c)
            min_r_so_far = c["parts"]

    print(f"[PARETO] Found {len(pareto)} undominated (C, R) Pareto points across {len(candidates)} checkpoints:")
    for p in pareto:
        print(f"  C={p['cfgs']:4d} (ext={p['ext_cnt']:4d}) | R={p['parts']:2d} (raw={p['r_raw']:2d}) | src={p['src_dir']}")

    # Ensure unique C filenames (active_c<C>.txt corresponds 1-to-1 with rules_c<C>_<R>.txt):
    # Since pareto has strictly increasing C and strictly decreasing R, all C values in pareto are ALREADY strictly distinct!
    # Select up to ~12 well-spaced milestones including endpoints + key canyon targets (633, ~650, ~680, ~750, ~854, ~1050, ~1400, floor)
    if len(pareto) <= 14:
        selected = pareto
    else:
        targets_c = [633, 640, 655, 680, 720, 760, 810, 854, 950, 1050, 1200, 1400, 1700, 2200]
        picked_idx = {0, len(pareto) - 1}
        for tc in targets_c:
            best_i = min(range(len(pareto)), key=lambda i: abs(pareto[i]["cfgs"] - tc))
            picked_idx.add(best_i)
        # Also include every R drop >= 2
        for i in range(1, len(pareto)):
            if pareto[i - 1]["parts"] - pareto[i]["parts"] >= 2:
                picked_idx.add(i)
        selected = [pareto[i] for i in sorted(picked_idx)]

    emitted = []
    for s in selected:
        c_val = s["cfgs"]
        r_val = s["parts"]
        rf_out = f"{OUT_DIR}/rules_c{c_val}_{r_val}.txt"
        af_out = f"{OUT_DIR}/active_c{c_val}.txt"
        write_rules_txt_local(rf_out, s["scale_M"], s["merged_parts"])
        with open(af_out, "w") as f:
            for x in s["act_ids"]:
                f.write(f"{x}\n")

        if not quick_fc_ok(rf_out, af_out, s["pool_path"]):
            # Fallback to original greedy active set from checkpoint if MILP active set missed an unrecorded clause
            orig_af = s["src_prefix"] + "_active.txt"
            with open(orig_af) as f:
                orig_ids = sorted({int(x) for x in f.read().split()})
            os.remove(rf_out)
            os.remove(af_out)
            c_val = len(orig_ids)
            rf_out = f"{OUT_DIR}/rules_c{c_val}_{r_val}.txt"
            af_out = f"{OUT_DIR}/active_c{c_val}.txt"
            write_rules_txt_local(rf_out, s["scale_M"], s["merged_parts"])
            with open(af_out, "w") as f:
                for x in orig_ids:
                    f.write(f"{x}\n")
            assert quick_fc_ok(rf_out, af_out, s["pool_path"]), f"Fallback failed on ({c_val}, {r_val})!"

        emitted.append({"cfgs": c_val, "parts": r_val, "src": s["src_dir"], "pool": os.path.basename(s["pool_path"])})
        print(f"  [EMITTED & VERIFIED] active_c{c_val}.txt + rules_c{c_val}_{r_val}.txt ({os.path.basename(s['pool_path'])})")

    with open(f"{OUT_DIR}/work/emitted_milestones.json", "w") as f:
        json.dump({"full_pareto_count": len(pareto), "emitted": emitted}, f, indent=2)


if __name__ == "__main__":
    main()
