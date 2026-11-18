#!/usr/bin/env python3
"""Test FABLE box-merge (both mirror-closed and unrestricted enantiopure) on baseline 604 and tie-broken 462/459/411 rule sets, plus spoke-aligned tie-breaking."""
import collections as C
import json
import os
import random
import re
import subprocess
import sys
import time

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code/fable")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge")

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import parts as parts_mod
import common, merge, rules_io
from step2_mirror_and_caveat import merge_mirror_closed
import verify_compact_4ct as v4

BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
LEDGER_META = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/ledger_meta.json"
SPLIT_RES = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/split_results.jsonl"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure"


def load_fable_parts(rpath):
    scale_M, P = parts_mod.parse(rpath)
    return scale_M, P


def run_fable_both(rpath, n_seeds=32):
    scale_M, P = load_fable_parts(rpath)
    best_u = None
    for s in range(n_seeds):
        nd, W = merge.reduce(P, s)
        if best_u is None or len(W) < len(best_u):
            best_u = W
    best_mc = None
    for s in range(n_seeds):
        W = merge_mirror_closed(P, s)
        if best_mc is None or len(W) < len(best_mc):
            best_mc = W
    return scale_M, len(P), nd, best_mc, best_u


def run_sep(rpath, apath, cpath, threads=8):
    t0 = time.time()
    p = subprocess.run(
        [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rpath, "--active", apath, "--mode", "sep", "--out", cpath, "--threads", str(threads)],
        capture_output=True,
        text=True,
    )
    dt = round(time.time() - t0, 2)
    karp_line = [l.strip() for l in p.stdout.splitlines() if l.startswith("[KARP]")]
    done_line = [l.strip() for l in p.stdout.splitlines() if l.startswith("[DONE]")]
    mk = re.search(r"tail_d0=(\d+)", karp_line[0]) if karp_line else None
    md = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line[0]) if done_line else None
    return {
        "rc": p.returncode,
        "elapsed_s": dt,
        "tail_d0": int(mk.group(1)) if mk else None,
        "violated": int(md.group(1)) if md else None,
        "thin": int(md.group(2)) if md else None,
    }


def check_sphere_only(rpath):
    scale_M, rparts = rules_io.load_rules_txt(rpath)
    v4_parts = [(tag, w, subs) for tag, h, w, subs in rparts]
    mc_ok, mc_bad = v4.check_weighted_mirror_closed(v4_parts)
    parts_by_n = {5: [], 6: [], 7: [], 8: []}
    for tag, h, w, subs in rparts:
        parts_by_n[h].append((tag, w, list(subs)))
    T_ico = v4.make_icosahedron()
    v4.verify_sphere_discharging_and_windows(T_ico, scale_M, parts_by_n)
    T_mix = v4.build_mixed_degree_sphere()
    v4.verify_sphere_discharging_and_windows(T_mix, scale_M, parts_by_n)
    return {"mirror_closed": mc_ok, "mirror_bad": str(mc_bad), "sphere_conservation_passed": True}


def write_mirror_rules(rpath, out_path):
    scale_M, rparts = rules_io.load_rules_txt(rpath)
    mparts = [(tag + "_mir", h, w, rules_io.mirror_slots(subs)) for tag, h, w, subs in rparts]
    rules_io.export_txt(mparts, scale_M, out_path)


def main():
    for lbl, rpath in [
        ("orig_604", RULES_588),
        ("joint_69_asymmc6_symrac33", f"{OUT_DIR}/joint_69_asymmc6_symrac33_rules.txt"),
        ("joint_72_symchiral_asymmc6", f"{OUT_DIR}/joint_72_symchiral_asymmc6_rules.txt"),
        ("joint_65_all_chiral6_1part", f"{OUT_DIR}/joint_65_all_chiral6_1part_rules.txt"),
    ]:
        scale_M, n_orig, n_dedup, W_mc, W_u = run_fable_both(rpath, n_seeds=32)
        sp_chk = check_sphere_only(rpath)

        # Also check mirror(R) on fast_compress --mode sep for chiral sets
        mir_path = f"{OUT_DIR}/{lbl}_mirror_rules.txt"
        write_mirror_rules(rpath, mir_path)
        mir_sep = run_sep(mir_path, ACTIVE_588, f"{OUT_DIR}/{lbl}_mirror_sep.jsonl", threads=8)

        # Export merged MC and merged U and test fast_compress --mode sep on them
        mc_list = rules_io.parts_dict_to_list(W_mc, "MC")
        mc_path = f"{OUT_DIR}/{lbl}_fable_mc_{len(mc_list)}.txt"
        rules_io.export_txt(mc_list, scale_M, mc_path)
        mc_sep = run_sep(mc_path, ACTIVE_588, f"{OUT_DIR}/{lbl}_fable_mc_sep.jsonl", threads=8)
        mc_sp = check_sphere_only(mc_path)

        u_list = rules_io.parts_dict_to_list(W_u, "U")
        u_path = f"{OUT_DIR}/{lbl}_fable_u_{len(u_list)}.txt"
        rules_io.export_txt(u_list, scale_M, u_path)
        u_sep = run_sep(u_path, ACTIVE_588, f"{OUT_DIR}/{lbl}_fable_u_sep.jsonl", threads=8)
        u_sp = check_sphere_only(u_path)

        # Also check mirror(u_path)
        u_mir_path = f"{OUT_DIR}/{lbl}_fable_u_mirror.txt"
        write_mirror_rules(u_path, u_mir_path)
        u_mir_sep = run_sep(u_mir_path, ACTIVE_588, f"{OUT_DIR}/{lbl}_fable_u_mir_sep.jsonl", threads=8)

        print(
            f"=== {lbl} ===\n"
            f"  orig={n_orig} (mc={sp_chk['mirror_closed']}, sphere={sp_chk['sphere_conservation_passed']}) | mirror(R) sep: viol={mir_sep['violated']}\n"
            f"  dedup={n_dedup}\n"
            f"  fable_mc={len(mc_list)} (mc={mc_sp['mirror_closed']}, sphere={mc_sp['sphere_conservation_passed']}) | sep: viol={mc_sep['violated']} tail_d0={mc_sep['tail_d0']}\n"
            f"  fable_u ={len(u_list)} (mc={u_sp['mirror_closed']}, sphere={u_sp['sphere_conservation_passed']}) | sep: viol={u_sep['violated']} tail_d0={u_sep['tail_d0']} | mirror(fable_u) sep: viol={u_mir_sep['violated']}",
            flush=True,
        )


if __name__ == "__main__":
    main()
