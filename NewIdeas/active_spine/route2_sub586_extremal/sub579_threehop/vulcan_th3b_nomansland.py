#!/usr/bin/env python3
"""
16-Task Parallel PAICE / Vulcan `TH3B` 3-Hop No Man's Land Array Driver
=======================================================================
Launches 16 independent 16-core Xeon Gold 6448Y workers (`256` total cores) attacking:
  - Tasks 0..7 : Bundled `N = 579 -> 578` (and chaining -> `577`!) via `TH3B` 3-hop zero-splash relays
  - Tasks 8..15: Pure-RSST `N = 580 ⊂ 633 -> 579 ⊂ 633` (and chaining -> `578 ⊂ 633`!)

Every certified zero-boxes win is immediately audited by the full 5-gate independent referee
(`referee_verify_sub584.verify_sub584_champion`).
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

HERE = Path(__file__).resolve().parent
BUNDLE = HERE.parent / "sub584_bundle"
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))
sys.path.insert(0, str(BUNDLE))
sys.path.insert(0, str(HERE))

from pure_tangle_kempe_exact import check_pure_d_cert, load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402
import vulcan_dec2hop_cascade as w1  # noqa: E402
import referee_verify_sub584 as ref5  # noqa: E402
import sniper_th3b_nomansland as s3  # noqa: E402


def build_task_spec(task_id: int, name_to_uid: Dict[str, int]) -> Tuple[str, Path, Path, List[Tuple[str, List[int], List[int], bool]]]:
    """Returns `(mode, seed_active_path, seed_rules_path, target_chain)`."""
    bundled_act = BUNDLE / "verified_dec2hop_w2_sh2_active_C579_drop1_174_fb.txt"
    bundled_rul = BUNDLE / "verified_dec2hop_w2_sh2_rules_C579_drop1_174_fb.txt"
    pure_act = BUNDLE / "verified_dec2hop_w2_sh0_active_C580_pureRSST_drop311_fb.txt"
    pure_rul = BUNDLE / "verified_dec2hop_w2_sh0_rules_C580_pureRSST_drop311_fb.txt"

    dc267 = name_to_uid["dc_super_267_r13_m10"]
    dc113 = name_to_uid["dc_super_113_r12_m8"]
    dc31 = name_to_uid["dc_super_31_r13_m9"]
    dc2 = name_to_uid["dc_super_2_r12_m9"]

    bundled_specs: Dict[int, List[Tuple[str, List[int], List[int], bool]]] = {
        0: [("drop1_500", [], [500], False), ("dc267_d7_2for1", [dc267], [532, 533], False), ("drop1_604", [], [604], False)],
        1: [("drop1_500_ul", [], [500], True), ("dc267_d7_2for1_ul", [dc267], [532, 533], True)],
        2: [("dc267_d7_2for1", [dc267], [532, 533], False), ("drop1_500", [], [500], False)],
        3: [("dc267_d7_2for1_ul", [dc267], [532, 533], True), ("drop1_500_ul", [], [500], True)],
        4: [("dc113_d8_2for1", [dc113], [489, 398], False), ("drop1_500", [], [500], False)],
        5: [("dc31_d8_2for1", [dc31], [406, 462], False), ("drop1_500", [], [500], False)],
        6: [("drop1_604", [], [604], False), ("dc2_d8_2for1", [dc2], [554, 528], False)],
        7: [("drop1_63", [], [63], False), ("drop1_82", [], [82], False)],
    }
    pure_specs: Dict[int, List[Tuple[str, List[int], List[int], bool]]] = {
        8:  [("pure_drop500", [], [500], False), ("pure_drop604", [], [604], False)],
        9:  [("pure_drop500_ul", [], [500], True), ("pure_drop604_ul", [], [604], True)],
        10: [("pure_drop604", [], [604], False), ("pure_drop63", [], [63], False)],
        11: [("pure_drop63", [], [63], False), ("pure_drop82", [], [82], False)],
        12: [("pure_drop82", [], [82], False), ("pure_drop388", [], [388], False)],
        13: [("pure_drop388", [], [388], False), ("pure_drop61", [], [61], False)],
        14: [("pure_drop61", [], [61], False), ("pure_drop502", [], [502], False)],
        15: [("pure_drop502", [], [502], False), ("pure_drop526", [], [526], False)],
    }

    if task_id in bundled_specs:
        return "bundled579", bundled_act, bundled_rul, bundled_specs[task_id]
    return "pure580", pure_act, pure_rul, pure_specs[task_id]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--task-id", type=int, required=True)
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--max-iters", type=int, default=40)
    ap.add_argument("--time-limit-sec", type=float, default=19800.0)
    args = ap.parse_args()

    t_all = time.time()
    bin_sep = w1.compile_local_sep_bin()
    try:
        confs = load_pool_confs(bch.POOL_PATH)
        name_to_uid = {confs[i][0]["name"]: i for i in range(len(confs))}
        i6c_spheres = w1.load_i6c_sphere_hits()
        cspecs_list = [PARENT / "rsst_c_specs_384.json", PARENT / "custom_c_specs.json", BUNDLE / "wave2_custom_c_specs.json"]

        fast_cfg_cache: Dict[int, FastCfgPy] = {}

        def get_fast_cfg(uid: int) -> FastCfgPy:
            if uid not in fast_cfg_cache:
                fast_cfg_cache[uid] = FastCfgPy(uid, confs[uid][0])
            return fast_cfg_cache[uid]

        mode, seed_act_path, cur_rul, chain = build_task_spec(args.task_id, name_to_uid)
        cur_act: Set[int] = {int(x) for x in seed_act_path.read_text().split() if x.strip()}
        start_N = len(cur_act)
        wins: List[Dict[str, Any]] = []
        attempts: List[Dict[str, Any]] = []
        summary_out = HERE / f"vulcan_th3b_t{args.task_id:02d}_summary.json"

        print(f"=== [VULCAN-TH3B T{args.task_id:02d}] mode={mode} start_N={start_N} threads={args.threads} chain={[c[0] for c in chain]} ===", flush=True)

        for tag, raw_adds, raw_drops, unlock_base in chain:
            if time.time() - t_all > args.time_limit_sec:
                break
            adds = [u for u in raw_adds if u not in cur_act]
            drops = [c for c in raw_drops if c in cur_act]
            if len(drops) <= len(adds):
                continue
            cand_act = (cur_act - set(drops)) | set(adds)
            if mode == "pure580" and not all(bool(shits & cand_act) for shits in i6c_spheres):
                print(f"  [T{args.task_id:02d}] Skipping {tag}: fails I6C sphere hit.", flush=True)
                continue
            if any(not bool(check_pure_d_cert(confs[u][1])) for u in adds if u >= 633):
                print(f"  [T{args.task_id:02d}] Skipping {tag}: added config failed D-cert.", flush=True)
                continue

            act_fcs = [get_fast_cfg(u) for u in sorted(cand_act)]
            add_fcs = [get_fast_cfg(u) for u in adds]
            label = f"t{args.task_id:02d}_{tag}"
            ok, out_act, out_rul, meta = s3.run_th3b_target(
                bin_sep, label, cur_rul, cand_act, act_fcs, add_fcs,
                threads=args.threads, max_iters=args.max_iters,
                max_leaves=5000, max_cols=85000,
                unlock_base=unlock_base, use_nice=False,
            )
            attempts.append(meta)
            if ok and out_act is not None and out_rul is not None:
                ref5_out = HERE / f"verify_th3b_t{args.task_id:02d}_C{len(cand_act)}_{tag}.json"
                ref5.verify_sub584_champion(
                    out_act, out_rul, bch.POOL_PATH, cspecs_list,
                    workers=args.threads, out_json=ref5_out,
                )
                meta["referee_5gate_json"] = ref5_out.name
                cur_act = cand_act
                cur_rul = out_rul
                wins.append(meta)

            summary_out.write_text(json.dumps({
                "task_id": args.task_id,
                "mode": mode,
                "start_N": start_N,
                "current_N": len(cur_act),
                "wins": wins,
                "attempts": attempts,
                "elapsed_s": round(time.time() - t_all, 2),
            }, indent=2))

        print(f"=== [VULCAN-TH3B T{args.task_id:02d} DONE] start_N={start_N} -> current_N={len(cur_act)} wins={len(wins)} ===", flush=True)
        return 0
    finally:
        bin_sep.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
