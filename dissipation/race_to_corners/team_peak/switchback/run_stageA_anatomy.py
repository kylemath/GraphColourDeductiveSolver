#!/usr/bin/env python3
"""Measure exact Stage-A (k=0) violated 3-ball box anatomy across degrees d=5..17
using fast_compress_3b --mode sep, and export mirror rule file regC_k0_u_mir.txt."""
import collections
import json
import os
import re
import subprocess
import sys
import tempfile
import time

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FABLE_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code/fable"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"

sys.path.insert(0, FAM_CODE)
sys.path.insert(0, FABLE_CODE)
sys.path.insert(0, BEAT_DIR)
sys.path.insert(0, T1_DIR)

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import rules_io

SW_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/switchback"
FAST_COMPRESS_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"

REGC_366 = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k0_fable_u.txt"
REGC_366_MIR = f"{SW_DIR}/regC_k0_u_mir.txt"
MC_259 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_mc_hull_c587_259.txt"
REGA_66_MC = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regA_k45_fable_mc.txt"
REGC_64_U = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"


def export_mirror(src, dst):
    scale_M, rparts = rules_io.load_rules_txt(src)
    mparts = [(t + "_mir", h, w, rules_io.mirror_slots(s)) for t, h, w, s in rparts]
    rules_io.export_txt(mparts, scale_M, dst)
    return len(mparts)


def run_fc3b_anatomy(label, rpath, apath, allow_chiral=False, threads=8):
    with tempfile.TemporaryDirectory() as tmpd:
        out_p = os.path.join(tmpd, "cuts.jsonl")
        cmd = [
            FAST_COMPRESS_3B,
            "--pool", POOL_TXT,
            "--rules", rpath,
            "--active", apath,
            "--mode", "sep",
            "--degs", "5,6,7,8,9,10,11,12,13,14,15,16,17",
            "--threads", str(threads),
            "--out", out_p,
        ]
        if allow_chiral:
            cmd.append("--allow-chiral")
        t0 = time.time()
        p = subprocess.run(cmd, capture_output=True, text=True)
        dt = round(time.time() - t0, 2)

        by_deg = collections.Counter()
        by_word = collections.Counter()
        max_ub = 0
        if os.path.exists(out_p):
            with open(out_p) as f:
                for line in f:
                    line = line.strip()
                    if not line:
                        continue
                    obj = json.loads(line)
                    d = obj["d"]
                    by_deg[d] += 1
                    wkey = f"{d}:{''.join(str(x) for x in obj['link'])}"
                    by_word[wkey] += 1
                    if obj.get("ub", 0) > max_ub:
                        max_ub = obj["ub"]

        viol_m = re.findall(r"violated=(\d+)", p.stdout)
        thin_m = re.findall(r"thin=(\d+)", p.stdout)
        tail_m = re.findall(r"tail_d0=(\d+)", p.stdout)
        lam_m = re.findall(r"lambda\*=([0-9]+/[0-9]+)", p.stdout)

        res = {
            "label": label,
            "rules": rpath,
            "active": apath,
            "allow_chiral": allow_chiral,
            "rc": p.returncode,
            "elapsed_s": dt,
            "violated_total": int(viol_m[-1]) if viol_m else sum(by_deg.values()),
            "thin": int(thin_m[-1]) if thin_m else 0,
            "tail_d0": int(tail_m[-1]) if tail_m else None,
            "lambda_star": lam_m[-1] if lam_m else None,
            "violated_by_deg": {str(k): v for k, v in sorted(by_deg.items())},
            "violated_distinct_words": len(by_word),
            "max_ub_scale60": max_ub,
            "sample_words": dict(list(by_word.most_common(12))),
        }
        print(
            f"[{label}] rc={res['rc']} viol={res['violated_total']} "
            f"words={res['violated_distinct_words']} by_deg={res['violated_by_deg']} ({dt}s)",
            flush=True,
        )
        return res


def main():
    nm = export_mirror(REGC_366, REGC_366_MIR)
    print(f"Exported {REGC_366_MIR} ({nm} parts)", flush=True)

    F_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier"
    runs = [
        ("basecamp_c587_r259_mc", MC_259, f"{F_DIR}/active_587_drop619.txt", False),
        ("sb1_c574_r259_mc", MC_259, f"{SW_DIR}/active_574_add575.txt", False),
        ("sb1_c573_r259_mc", MC_259, f"{F_DIR}/active_pass_swaps.txt", False),
        ("sb1_c573_r366_chiral_R", REGC_366, f"{F_DIR}/active_pass_swaps.txt", True),
        ("sb1_c573_r366_chiral_mirR", REGC_366_MIR, f"{F_DIR}/active_pass_swaps.txt", True),
        ("sb2_c565_r259_mc", MC_259, f"{SW_DIR}/active_565_sk1867.txt", False),
        ("sb2_c560_r259_mc", MC_259, f"{SW_DIR}/active_560_sk1930.txt", False),
        ("sb2_c556_r259_mc", MC_259, f"{SW_DIR}/active_556_sk2002.txt", False),
        ("sb2_c587_r66_mc", REGA_66_MC, f"{F_DIR}/active_587_drop619.txt", False),
        ("sb2_c573_r64_chiral", REGC_64_U, f"{F_DIR}/active_pass_swaps.txt", True),
    ]
    out = []
    for lbl, rp, ap, ch in runs:
        out.append(run_fc3b_anatomy(lbl, rp, ap, allow_chiral=ch, threads=8))

    out_json = f"{SW_DIR}/stageA_k0_anatomy.json"
    with open(out_json, "w") as f:
        json.dump({"runs": out}, f, indent=2)
    print(f"Saved {out_json}", flush=True)


if __name__ == "__main__":
    main()
