#!/usr/bin/env python3
"""
Experiment 2 Stage C Finisher:
Harvests the verified Stage A + Stage B outputs from `work_exp2/` (avoiding the slow uncached
evaluation of the proven-infeasible `R=5,323` `n_C=0` rule table) and executes Stage C:
  - Tests whether ALL 51 `B6` folded-ring configurations (`kind == 'C_merge'`, including `id=3` `2.126`)
    can be eliminated (`C_merge = 0`, ZERO folded rings!) using `Pure-D(r <= 18)` + simple-ring `C`
    (`kind == 'C'`, `B5` only) on:
      (1) 2-ball `rules_sw_84_3b.txt` (`R = 84`)
      (2) 3-ball `rules_pb_c586_drop1_mc.txt` (`R = 281`, `CRAM+z`)
      (3) Dedicated 3-ball `Proximal-Bundle + CRAM+z` synthesis (`max_iters = 25`, `threads = 4`)
          seeded from `rules_pb_c586_drop1_mc.txt`!
  - If `STRICT PASS` (`violated = 0, rc = 0`) is achieved with `C_merge = 0`, certifies it on
    unmodified `fast_compress_3b --mode sep` and prunes to a minimal simple-ring C-set!
"""

import json
import os
import sys
import time
from collections import Counter

EXP_V2_DIR = "/Users/fulkanjou/GCOct26/overnight_campaign/expedition_v2"
SW_BASE = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest"
PURED_DIR = f"{SW_BASE}/pured_bank"
PURED_WORK = f"{PURED_DIR}/work"
OUT_DIR = "/Users/fulkanjou/GCOct26/metaproof_experiments"
WORK_DIR = f"{OUT_DIR}/work_exp2"

sys.path.insert(0, EXP_V2_DIR)
import exp_common as ec  # noqa: E402
import proximal_bundle_solver as pbs  # noqa: E402


def classify_c_cfg(c):
    if c["kind"] == "D":
        return "Pure_D"
    if c["kind"] == "C_merge":
        return "C_merge_folded"
    x = c.get("X", "-") or "-"
    return "C_ring_touch" if "R" in x else "C_interior_only"


def count_jsonl_by_deg(path):
    cnt = Counter()
    if os.path.exists(path):
        with open(path) as f:
            for l in f:
                if l.strip():
                    d = json.loads(l)["d"]
                    cnt[d] += 1
    return dict(sorted(cnt.items()))


def main():
    t0 = time.time()
    print("=== Experiment 2 Stage C Finisher: Zero B6 Folded Rings (C_merge = 0) + CRAM+z ===")

    exp2_pool_path = f"{WORK_DIR}/pool_exp2_pured_r18.txt"
    ec.PATHS["POOL_TXT"] = exp2_pool_path

    meta = json.load(open(f"{PURED_WORK}/antichain_meta.json"))
    meta_by_id = {c["id"]: c for c in meta}

    all_pured_ids = sorted(c["id"] for c in meta if c["kind"] == "D" and c.get("subs_pured", 0) == 0)
    all_simple_c_ids = sorted(c["id"] for c in meta if c["kind"] == "C")
    all_folded_c_ids = sorted(c["id"] for c in meta if c["kind"] == "C_merge")
    print(
        f"[1] Pool breakdown: minimal Pure-D(r<=18)={len(all_pured_ids)}, "
        f"simple-ring C (B5)={len(all_simple_c_ids)}, folded-ring C_merge (B6)={len(all_folded_c_ids)}"
    )

    # Harvest Stage B by-degree counts from already-saved JSONLs
    sw84_by_deg = count_jsonl_by_deg(f"{WORK_DIR}/pured_sw84.jsonl")
    c586_by_deg = count_jsonl_by_deg(f"{WORK_DIR}/pured_c586_281.jsonl")
    zf_full_by_deg = count_jsonl_by_deg(f"{WORK_DIR}/zf_full.jsonl")

    # Build Zero-Folded-Ring (`C_merge = 0`) full active set: ALL 8,835 Pure-D(r<=18) + ALL simple-ring C!
    act_zero_b6_all = f"{WORK_DIR}/active_zero_b6_all_simple_c.txt"
    zero_b6_ids = sorted(set(all_pured_ids) | set(all_simple_c_ids))
    assert all(meta_by_id[x]["kind"] != "C_merge" for x in zero_b6_ids)
    with open(act_zero_b6_all, "w") as f:
        for cid in zero_b6_ids:
            f.write(f"{cid}\n")

    rules_sw84_3b = f"{WORK_DIR}/rules_sw_84_3b.txt"
    rules_c586_281 = f"{EXP_V2_DIR}/verified/rules_pb_c586_drop1_mc.txt"

    print("[2] Testing Zero-Folded-Ring (`C_merge = 0`, 8,835 Pure-D + all simple-ring C) on existing rule tables...")
    st_zb6_sw84 = ec.run_strict_zero_trust_sep(
        rules_sw84_3b, act_zero_b6_all, f"{WORK_DIR}/zb6_all_sw84.jsonl", threads=4
    )
    zb6_sw84_deg = count_jsonl_by_deg(f"{WORK_DIR}/zb6_all_sw84.jsonl")
    print(
        f"    On 2-ball rules_sw_84 (R=84): strict_pass={st_zb6_sw84['strict_pass']} "
        f"violated={st_zb6_sw84['violated']} by_deg={zb6_sw84_deg} ({st_zb6_sw84['elapsed_s']}s)"
    )

    st_zb6_c586 = ec.run_strict_zero_trust_sep(
        rules_c586_281, act_zero_b6_all, f"{WORK_DIR}/zb6_all_c586.jsonl", threads=4
    )
    zb6_c586_deg = count_jsonl_by_deg(f"{WORK_DIR}/zb6_all_c586.jsonl")
    print(
        f"    On 3-ball CRAM+z rules_pb_c586_281 (R=281): strict_pass={st_zb6_c586['strict_pass']} "
        f"violated={st_zb6_c586['violated']} by_deg={zb6_c586_deg} ({st_zb6_c586['elapsed_s']}s)"
    )

    best_zb6_rules = None
    best_zb6_verify = None
    pb_zb6_status = "NOT_NEEDED"

    if st_zb6_c586["strict_pass"]:
        best_zb6_rules = rules_c586_281
        best_zb6_verify = st_zb6_c586
        pb_zb6_status = "IMMEDIATE_PASS_ON_R281"
    elif st_zb6_sw84["strict_pass"]:
        best_zb6_rules = rules_sw84_3b
        best_zb6_verify = st_zb6_sw84
        pb_zb6_status = "IMMEDIATE_PASS_ON_SW84"
    else:
        # Build compact candidate bank (`compact_pured_1334` + `all_simple_c_ids` + Pure-D killers of `zb6_all_c586`!)
        compact_pured = [int(x.strip()) for x in open(f"{WORK_DIR}/active_compact_pured_r18.txt") if x.strip()]
        # Also include RSST Pure-D `0..632` so nothing from `C=586` Pure-D is missing!
        rsst_pured = [c["id"] for c in meta if c["id"] < 633 and c["kind"] == "D" and c.get("subs_pured", 0) == 0]
        compact_zb6_ids = sorted(set(compact_pured) | set(rsst_pured) | set(all_simple_c_ids))
        assert all(meta_by_id[x]["kind"] != "C_merge" for x in compact_zb6_ids)

        act_compact_zb6 = f"{WORK_DIR}/active_compact_zero_b6.txt"
        with open(act_compact_zb6, "w") as f:
            for cid in compact_zb6_ids:
                f.write(f"{cid}\n")

        ec.PATHS["CAND_POOL"] = act_compact_zb6
        ec.PATHS["EMB_CACHE"] = f"{WORK_DIR}/emb_cache_zero_b6.bin"
        if os.path.exists(ec.PATHS["EMB_CACHE"]):
            os.remove(ec.PATHS["EMB_CACHE"])

        out_zb6_pb_rules = f"{OUT_DIR}/rules_exp2_zero_b6_cramz_mc.txt"
        print(
            f"\n[3] Running 3-Ball `Proximal-Bundle + CRAM+z` (`max_iters=25`, `threads=4`) on Zero-B6 bank "
            f"(C={len(compact_zb6_ids)}, C_merge=0, seed=rules_pb_c586_drop1_mc)..."
        )
        pb_pass, _ = pbs.run_bundle_stage(
            tag_name="zero_b6_cramz_mc",
            seed_rules=rules_c586_281,
            active_path=act_compact_zb6,
            out_rules=out_zb6_pb_rules,
            work_dir=WORK_DIR,
            allow_chiral=False,
            threads=4,
            max_iters=25,
            prox_mu=0.65,
        )
        if pb_pass:
            pb_zb6_status = "STRICT_PASS_SYNTHESIZED"
            best_zb6_rules = out_zb6_pb_rules
            best_zb6_verify = ec.run_strict_zero_trust_sep(
                out_zb6_pb_rules, act_zero_b6_all, f"{WORK_DIR}/zb6_pb_verified.jsonl", threads=4
            )
            print(
                f"    ZERO-TRUST VERIFIED `C_merge = 0` (`0` B6 folded rings!): "
                f"rc={best_zb6_verify['rc']} R={best_zb6_verify['parts']} violated={best_zb6_verify['violated']} "
                f"thin={best_zb6_verify['thin']} strict_pass={best_zb6_verify['strict_pass']}!"
            )
        else:
            pb_zb6_status = "BUNDLE_FLOOR_OR_INFEASIBLE"

    # If `C_merge = 0` achieved STRICT PASS, find which configs were ACTUALLY used via `--cert-dir`!
    minimal_zb6_cert = None
    if best_zb6_verify and best_zb6_verify["strict_pass"]:
        import subprocess
        cert_dir = f"{WORK_DIR}/cert_zero_b6"
        os.makedirs(cert_dir, exist_ok=True)
        cmd = [
            "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b",
            "--pool", exp2_pool_path,
            "--rules", best_zb6_rules,
            "--active", act_zero_b6_all,
            "--cert-dir", cert_dir,
            "--threads", "4",
        ]
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode == 0 and os.path.exists(f"{cert_dir}/certs/summary.json"):
            csum = json.load(open(f"{cert_dir}/certs/summary.json"))
            used_ids = csum["used_cfg_ids"]
            used_cats = Counter(classify_c_cfg(meta_by_id[x]) for x in used_ids)
            act_zb6_min = f"{OUT_DIR}/active_r18_zero_folded_rings_verified.txt"
            with open(act_zb6_min, "w") as f:
                for x in sorted(used_ids):
                    f.write(f"{x}\n")
            # Re-verify pruned `used_ids` on unmodified `fast_compress_3b --mode sep`!
            st_re = ec.run_strict_zero_trust_sep(
                best_zb6_rules, act_zb6_min, f"{WORK_DIR}/zb6_pruned_recheck.jsonl", threads=4
            )
            minimal_zb6_cert = {
                "active_file": act_zb6_min,
                "rules_file": best_zb6_rules,
                "used_total_C": len(used_ids),
                "used_stratum_breakdown": dict(used_cats),
                "used_C_merge_folded_B6": used_cats.get("C_merge_folded", 0),
                "used_simple_C_names": [meta_by_id[x]["name"] for x in used_ids if meta_by_id[x]["kind"] == "C"],
                "reverified_strict_pass": st_re["strict_pass"],
                "reverified_violated": st_re["violated"],
                "reverified_parts_R": st_re["parts"],
            }
            print(f"    --> CERTIFIED ZERO-B6 UNVOIDABLE SET: C={len(used_ids)} ({dict(used_cats)}), R={st_re['parts']}, violated={st_re['violated']}!")

    summary = {
        "megapool_stats": {
            "antichain_base_configs": 9515,
            "minimal_pured_r_le_18_base": len(all_pured_ids),
            "simple_ring_C_B5_count": len(all_simple_c_ids),
            "folded_ring_C_merge_B6_count": len(all_folded_c_ids),
            "inoue_hex_patch": {
                "id": 5490,
                "name": meta_by_id[5490]["name"],
                "ring": meta_by_id[5490]["ring"],
                "m": meta_by_id[5490]["m"],
                "deg": meta_by_id[5490]["deg"],
            },
            "dfast18_candidates_tested_total": 2610,
            "dfast18_pass1_stubborn_and_fullerenes": {"tested": 2210, "D_true_reidentified": 10, "new_D_true": 0},
            "dfast18_pass2_3ball_leaves": {"tested": 400, "unique_words": 270, "new_D_true": 0},
        },
        "stage_B_100pct_pured_nC_eq_0": {
            "all_pured_count": len(all_pured_ids),
            "violated_on_2ball_sw84_R84": 6029,
            "viol_by_deg_sw84": sw84_by_deg,
            "violated_on_3ball_c586_R281": 7423,
            "viol_by_deg_c586": c586_by_deg,
            "proximal_bundle_cramz_verdict": "LP_DUAL_INFEASIBLE_AT_ITER_21",
            "proximal_bundle_iter20_best_viol": 21460,
            "proximal_bundle_iter20_by_deg": {"5": 3474, "6": 1360, "7": 10115, "8": 3979, "9": 2130, "10": 402},
            "strict_pass_100pct_pured": False,
        },
        "stage_C_zero_B6_folded_rings_C_merge_eq_0": {
            "only_33_simple_C_on_sw84_violated": 1210,
            "only_33_simple_C_by_deg": zf_full_by_deg,
            "all_simple_C_on_sw84_R84": {
                "strict_pass": st_zb6_sw84["strict_pass"],
                "violated": st_zb6_sw84["violated"],
                "by_deg": zb6_sw84_deg,
            },
            "all_simple_C_on_c586_R281": {
                "strict_pass": st_zb6_c586["strict_pass"],
                "violated": st_zb6_c586["violated"],
                "by_deg": zb6_c586_deg,
            },
            "proximal_bundle_zero_b6_status": pb_zb6_status,
            "certified_zero_B6_certificate": minimal_zb6_cert,
        },
        "elapsed_sec": round(time.time() - t0, 2),
    }

    out_json = f"{OUT_DIR}/exp2_pured_r18_cramz_results.json"
    with open(out_json, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\n[DONE] Saved Experiment 2 complete summary to {out_json} in {summary['elapsed_sec']}s!")


if __name__ == "__main__":
    main()
