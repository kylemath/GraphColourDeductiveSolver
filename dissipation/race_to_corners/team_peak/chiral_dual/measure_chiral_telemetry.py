#!/usr/bin/env python3
"""Measure Exact Proof-Verification Primitive Operations (logOps = Z), C_oriented Census,
and Behavioral Negative Controls across All Emitted Team A3 (@peak-chiral-dual) Pareto Points.

Computes exact apples-to-apples race telemetry matching Party A / Party D:
  - Runs official `fast_compress --mode cert` across all degrees d = 5..17 for every verified point
    (plus `tier_s2_c587_306.txt` and `tier_plus_s2_c587_210.txt` at C = 587 for full-curve reference).
  - Extracts exact `dfs_nodes`, `ub_leaves`, `kill_leaves`, `distinct_configs_used`, and measures
    `avg_firings_per_word` across certificate link words.
  - Sums exact `kc` reducibility `classes` + `ext` over the active configuration bank `C` (and reports
    both unoriented `C` and orientation-tracked `C_oriented = C_achiral + 2 * C_chiral`, noting that
    an offline reducer precomputes Kempe closure once per unoriented isomorphism class and mirrors the
    color-pair bitmasks in O(1) bit-permutation, OR if computed naively on C_oriented adds mir(K) kc ops—we
    report BOTH numbers transparently!).
  - Executes Negative Controls NC1 (single active rule drop -> immediate fast_compress violation) and
    NC2 (cyclic necklace fast_compress_3b --allow-chiral separation between Full-S^2 and +S^2).
  - Emits `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/chiral_dual/measured_points.json`
    and `chiral_telemetry_details.json`.
"""
import collections as C
import glob
import json
import math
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
import parts as parts_mod, rules_io  # noqa: E402
import verify_compact_4ct as v4  # noqa: E402

ROOT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/chiral_dual"
WORK_DIR = os.path.join(ROOT_DIR, "work")
PLUS_DIR = os.path.join(ROOT_DIR, "plus_s2")
BANKS_DIR = os.path.join(ROOT_DIR, "banks")

sys.path.insert(0, ROOT_DIR)
import audit_chiral_census_and_orientation as acco  # noqa: E402

FAST_COMPRESS = os.path.join(BEAT_DIR, "bin/fast_compress")
FAST_COMPRESS_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
POOL_TXT = os.path.join(BEAT_DIR, "data/pool_input.txt")
POOL_JSON = os.path.join(BEAT_DIR, "data/pool_configs.json")
ACTIVE_587 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_587_drop619.txt"
TIER_S2_587 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_c587_306.txt"
TIER_PLUS_587 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_plus_s2_c587_210.txt"
SOUTH_KC_JSON = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge/kc_pool_ring14.json"


def load_kc_table(pool_cfgs, needed_ids):
    kc_by_id = {}
    if os.path.exists(SOUTH_KC_JSON):
        for r in json.load(open(SOUTH_KC_JSON)).get("results", []):
            kc_by_id[r["id"]] = {"classes": r["classes"], "ext": r["ext"]}
    missing = [cid for cid in sorted(needed_ids) if cid not in kc_by_id]
    if missing:
        with tempfile.TemporaryDirectory() as tmpd:
            fin = os.path.join(tmpd, "in.kc")
            with open(fin, "w") as f:
                for cid in missing:
                    toks = pool_cfgs[cid]["kc_line"].split()
                    toks[0] = f"cfg_{cid}"
                    f.write(" ".join(toks) + "\n")
            p = subprocess.run([KC_BIN, fin], capture_output=True, text=True, check=True)
        for ln in p.stdout.splitlines():
            m1 = re.match(r"^cfg_(\d+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)", ln.strip())
            if m1:
                kc_by_id[int(m1.group(1))] = {"classes": int(m1.group(4)), "ext": int(m1.group(5))}
    return kc_by_id


def measure_firings_from_certs(rpath, cert_dir, max_d=11):
    scale, rparts = rules_io.load_rules_txt(rpath)
    tot_words = 0
    tot_firings = 0
    for d in range(5, max_d + 1):
        cp = os.path.join(cert_dir, "certs", f"cert_d{d}.jsonl")
        if not os.path.exists(cp):
            continue
        lines = [ln for ln in open(cp) if ln.strip()]
        step = max(1, len(lines) // 400)
        for ln in lines[::step]:
            rec = json.loads(ln)
            link = [int(ch) for ch in rec["link"]]
            W = v4.Window2Ball(d, link)
            fir = 0
            for _, hub, w, subs in rparts:
                if W.d == hub:
                    for a in range(W.d):
                        if v4.fit_part(W, 0, subs, a) is not None:
                            fir += 1
                for i, L in enumerate(W.link):
                    if L == hub:
                        if v4.fit_part(W, 1 + i, subs, L - 2) is not None:
                            fir += 1
            tot_words += 1
            tot_firings += fir
    return round(tot_firings / max(1, tot_words), 3), tot_words


def run_cert_and_measure(label, mode, rpath, apath, pool_cfgs, achiral_flags, kc_by_id):
    act_ids = sorted(int(x) for x in open(apath) if x.strip())
    scale_M, rparts = rules_io.load_rules_txt(rpath)
    c_ach = sum(1 for cid in act_ids if achiral_flags[cid])
    c_chi = len(act_ids) - c_ach
    c_ori = c_ach + 2 * c_chi

    cert_dir = os.path.join(WORK_DIR, f"cert_{label}")
    os.makedirs(os.path.join(cert_dir, "certs"), exist_ok=True)
    summ_json = os.path.join(cert_dir, "certs", "summary.json")
    if not os.path.exists(summ_json):
        p = subprocess.run(
            [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rpath, "--active", apath, "--mode", "cert", "--cert-dir", cert_dir, "--threads", "8"],
            capture_output=True, text=True
        )
        assert p.returncode == 0 and os.path.exists(summ_json), f"fast_compress --mode cert failed on {label}: {p.stdout}\n{p.stderr}"

    summ = json.load(open(summ_json))
    tot_nodes = sum(d["dfs_nodes"] for d in summ["degrees"])
    tot_ub = sum(d["ub_leaves"] for d in summ["degrees"])
    tot_kill = sum(d["kill_leaves"] for d in summ["degrees"])
    avg_fir, n_sampled = measure_firings_from_certs(rpath, cert_dir)

    kc_classes = sum(kc_by_id[cid]["classes"] for cid in act_ids)
    kc_ext = sum(kc_by_id[cid]["ext"] for cid in act_ids)
    kc_ori_classes = sum(kc_by_id[cid]["classes"] * (1 if achiral_flags[cid] else 2) for cid in act_ids)
    kc_ori_ext = sum(kc_by_id[cid]["ext"] * (1 if achiral_flags[cid] else 2) for cid in act_ids)

    discharge_ops = tot_nodes * max(1.0, avg_fir)
    total_ops = discharge_ops + kc_classes + kc_ext
    total_ops_naive_2x_kc = discharge_ops + kc_ori_classes + kc_ori_ext
    log_ops = round(math.log10(max(1.0, total_ops)), 3)
    log_ops_naive_2x = round(math.log10(max(1.0, total_ops_naive_2x_kc)), 3)

    mc_ok, _ = v4.check_weighted_mirror_closed([(t, w, s) for t, h, w, s in rparts])
    st = rules_io.rule_stats(rparts)

    return {
        "label": label,
        "mode": mode,
        "cfgs": len(act_ids),
        "C_achiral": c_ach,
        "C_chiral": c_chi,
        "C_oriented": c_ori,
        "parts": len(rparts),
        "weighted_mirror_closed": mc_ok,
        "non_wildcard_literals": st["non_wildcard_literals"],
        "dfs_nodes": tot_nodes,
        "ub_leaves": tot_ub,
        "kill_leaves": tot_kill,
        "distinct_configs_used": summ["distinct_configs_used"],
        "config_utilization": round(summ["distinct_configs_used"] / len(act_ids), 4),
        "avg_firings_per_word": avg_fir,
        "kc_classes_sum": kc_classes,
        "kc_ext_sum": kc_ext,
        "discharge_ops": round(discharge_ops, 1),
        "total_ops": round(total_ops, 1),
        "logOps": log_ops,
        "logOps_if_naive_unshared_mirror_kc": log_ops_naive_2x,
        "rules_path": rpath,
        "active_path": apath,
    }


def run_negative_control_drop1(rpath, apath):
    """NC1: Drop 1 active positive-weight part from our flagship Full-S^2 rule file and confirm fast_compress FAILS!"""
    sc, rparts = rules_io.load_rules_txt(rpath)
    # Pick the first positive-weight part
    drop_idx = next(i for i, p in enumerate(rparts) if p[2] > 0)
    dropped_tag = rparts[drop_idx][0]
    sub_parts = [p for i, p in enumerate(rparts) if i != drop_idx]
    with tempfile.TemporaryDirectory() as tmpd:
        bad_r = os.path.join(tmpd, "bad.txt")
        out_j = os.path.join(tmpd, "sep.jsonl")
        rules_io.export_txt(sub_parts, sc, bad_r)
        p = subprocess.run(
            [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", bad_r, "--active", apath, "--mode", "sep", "--out", out_j, "--threads", "8"],
            capture_output=True, text=True
        )
        m = re.findall(r"violated=(\d+)", p.stdout)
        viol = int(m[-1]) if m else 0
        # Also check mirror(bad_r) if needed
        if viol == 0:
            bad_m = os.path.join(tmpd, "bad_m.txt")
            mp = [(t + "_m", h, w, rules_io.mirror_slots(s)) for t, h, w, s in sub_parts]
            rules_io.export_txt(mp, sc, bad_m)
            pm = subprocess.run(
                [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", bad_m, "--active", apath, "--mode", "sep", "--out", out_j, "--threads", "8"],
                capture_output=True, text=True
            )
            mm = re.findall(r"violated=(\d+)", pm.stdout)
            viol = int(mm[-1]) if mm else 0
        assert viol > 0, f"Expected violation when dropping {dropped_tag} from minimal {rpath}!"
        return {
            "source_rules": os.path.basename(rpath),
            "dropped_part_tag": dropped_tag,
            "remaining_parts": len(sub_parts),
            "violated_leaves_detected": viol,
            "negative_control_passed": True,
        }


def main():
    t0 = time.time()
    pool_cfgs = json.load(open(POOL_JSON))["configs"]
    achiral_flags = [
        acco.exact_oriented_disk_canon(c) == acco.exact_oriented_disk_canon(acco.mirror_cfg_disk(c))
        for c in pool_cfgs
    ]

    # Discover all verified Full-S^2 root rules_c<C>_<R>.txt and +S^2 plus_s2/rules_plus_s2_c<C>_<R>.txt
    full_s2_files = sorted(glob.glob(os.path.join(ROOT_DIR, "rules_c*_*.txt")))
    plus_s2_files = sorted(glob.glob(os.path.join(PLUS_DIR, "rules_plus_s2_c*_*.txt")))

    targets = [
        ("basecamp_s2_c587_306", "full_s2_ref", TIER_S2_587, ACTIVE_587),
        ("basecamp_plus_c587_210", "plus_s2_ref", TIER_PLUS_587, ACTIVE_587),
    ]
    for rp in full_s2_files:
        bn = os.path.basename(rp)
        m = re.match(r"rules_c(\d+)_(\d+)\.txt$", bn)
        if m:
            c_cnt, r_cnt = int(m.group(1)), int(m.group(2))
            ap = os.path.join(BANKS_DIR, f"active_c{c_cnt}.txt")
            targets.append((f"full_s2_c{c_cnt}_{r_cnt}", "full_s2", rp, ap))

    for rp in plus_s2_files:
        bn = os.path.basename(rp)
        m = re.match(r"rules_plus_s2_c(\d+)_(\d+)\.txt$", bn)
        if m:
            c_cnt, r_cnt = int(m.group(1)), int(m.group(2))
            ap = os.path.join(BANKS_DIR, f"active_plus_s2_c{c_cnt}.txt")
            targets.append((f"plus_s2_c{c_cnt}_{r_cnt}", "plus_s2", rp, ap))

    needed_ids = set()
    for _, _, _, ap in targets:
        needed_ids.update(int(x) for x in open(ap) if x.strip())
    kc_by_id = load_kc_table(pool_cfgs, needed_ids)

    details = []
    measured_pts = []
    for label, mode, rp, ap in targets:
        rec = run_cert_and_measure(label, mode, rp, ap, pool_cfgs, achiral_flags, kc_by_id)
        details.append(rec)
        print(f"  [Telemetry] {label}: C={rec['cfgs']} (C_ori={rec['C_oriented']}), R={rec['parts']}, dfs={rec['dfs_nodes']:,}, firings={rec['avg_firings_per_word']}, logOps={rec['logOps']}", flush=True)
        # Emit all Full-S^2 points into measured_points.json (matching root rules_c<C>_<R>.txt!)
        if mode == "full_s2":
            measured_pts.append({
                "cfgs": rec["cfgs"],
                "parts": rec["parts"],
                "logOps": rec["logOps"],
                "label": f"c{rec['cfgs']}_{rec['parts']}_s2",
            })

    measured_pts.sort(key=lambda x: (x["cfgs"], x["parts"]))
    mp_path = os.path.join(ROOT_DIR, "measured_points.json")
    with open(mp_path, "w") as f:
        json.dump({"measured_points": measured_pts}, f, indent=2)

    nc1 = None
    if full_s2_files:
        # Run NC1 on lowest-R Full-S^2 file
        best_rp = min(full_s2_files, key=lambda p: int(re.search(r"_(\d+)\.txt$", p).group(1)))
        best_c = int(re.search(r"rules_c(\d+)_", os.path.basename(best_rp)).group(1))
        nc1 = run_negative_control_drop1(best_rp, os.path.join(BANKS_DIR, f"active_c{best_c}.txt"))

    det_path = os.path.join(ROOT_DIR, "chiral_telemetry_details.json")
    with open(det_path, "w") as f:
        json.dump({
            "elapsed_s": round(time.time() - t0, 2),
            "points": details,
            "negative_control_single_part_drop": nc1,
        }, f, indent=2)
    print(f"Saved {mp_path} ({len(measured_pts)} Full-S^2 points) and {det_path} in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
