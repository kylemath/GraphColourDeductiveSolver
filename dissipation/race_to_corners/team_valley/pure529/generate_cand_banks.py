#!/usr/bin/env python3
"""Generate clean nested candidate active banks in pure529/candidates/
from C = 583 down to C = 529 (and <529 probes).

Nested bank hierarchy:
  - cand_583.txt : active_587 + {2457 (-3), 4037 (-1)}                   -> C = 583
  - cand_578.txt : cand_583   + {2459 (-2), 2500 (-2), 2543 (-1)}        -> C = 578
  - cand_573.txt : cand_578   + {2506 (-2), 2487 (-1), 2491 (-1), 2507 (-1)} -> C = 573
  - cand_570.txt : cand_573   - 3 easiest remaining 9+ RSST configs      -> C = 570
  - cand_568.txt : cand_570   - 2 next easiest 9+ RSST configs           -> C = 568
  - cand_565.txt : cand_568   - 3 next easiest 9+ RSST configs           -> C = 565
  - cand_555.txt : cand_565   - 10 next easiest 9+ RSST configs          -> C = 555
  - cand_542.txt : cand_555   - 13 next easiest 9+ RSST configs          -> C = 542
  - cand_529_rsst.txt : pure RSST 529 (all 524 deg<=8 + {566,567,568,621,632}) -> C = 529
  - cand_529_sk.txt   : 524 deg<=8 + {566,567,568,632,2543}              -> C = 529
  - cand_521_sk1867.txt : cand_529_sk + {1867 (-8 net on deg 8!)}        -> C = 521
"""
import json
import os

PURE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
CAND_DIR = f"{PURE_DIR}/candidates"
FRONT_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier"
SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
POOL_JSON = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"


def load_ids(path):
    return sorted({int(x) for x in open(path).read().split()})


def save_ids(path, ids):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        for x in sorted(ids):
            f.write(f"{x}\n")


def main():
    pool_raw = json.load(open(POOL_JSON))
    pool = pool_raw["configs"] if isinstance(pool_raw, dict) else pool_raw
    id_to_cfg = {c["id"]: c for c in pool}
    prof = json.load(open(f"{FRONT_DIR}/profile_588_summary.json"))

    # Rank all max_deg >= 9 RSST configs from easiest to hardest using profile_588_summary
    rank_map = {}
    for idx, item in enumerate(prof["all_588_ranked_low_to_high"]):
        rank_map[item["id"]] = (item["cap100_leaves"], item["s1_all"], item["cap100_max_ub"], idx)

    a587 = set(load_ids(f"{FRONT_DIR}/active_587_drop619.txt"))
    a529_pure = set(load_ids(f"{SUB_DIR}/active_529_pure_rsst.txt"))
    keep_core_9p = {566, 567, 568, 621, 632}

    # Verify nested swaps from 587 -> 583 -> 578 -> 573
    # Note: 4037 covers [623, 626], 2543 covers [621, 631] (disjoint!)
    c583 = (a587 - {575, 584, 585, 602, 623, 626}) | {2457, 4037}
    assert len(c583) == 583

    c578 = (c583 - {574, 595, 617, 572, 605, 615, 621, 631}) | {2459, 2500, 2543}
    assert len(c578) == 578

    c573 = (c578 - {597, 598, 600, 599, 609, 606, 612, 601, 610}) | {2506, 2487, 2491, 2507}
    assert len(c573) == 573

    # Also include 1114 (max_d=6! covers [585, 617], already dropped above, so keep c573 clean).
    # Remaining RSST max_deg >= 9 configs inside c573 (excluding {566, 567, 568, 632}):
    rem_rsst_9p = sorted(
        [cid for cid in c573 if cid < 633 and max(id_to_cfg[cid]["deg"]) >= 9 and cid not in {566, 567, 568, 632}],
        key=lambda c: rank_map.get(c, (999, 999, 999, c)),
    )
    print(f"Remaining droppable RSST 9+ configs in c573: {len(rem_rsst_9p)} -> {rem_rsst_9p[:12]} ...")

    c570 = c573 - set(rem_rsst_9p[:3])
    c568 = c573 - set(rem_rsst_9p[:5])
    c565 = c573 - set(rem_rsst_9p[:8])
    c555 = c573 - set(rem_rsst_9p[:18])
    c542 = c573 - set(rem_rsst_9p[:31])
    c529_sk = set(load_ids(f"{SUB_DIR}/active_529_all9p678.txt"))
    c521_sk1867 = (c529_sk - {335, 338, 341, 347, 359, 360, 394, 395, 412}) | {1867}

    banks = [
        ("cand_583.txt", c583),
        ("cand_578.txt", c578),
        ("cand_573.txt", c573),
        ("cand_570.txt", c570),
        ("cand_568.txt", c568),
        ("cand_565.txt", c565),
        ("cand_555.txt", c555),
        ("cand_542.txt", c542),
        ("cand_529_rsst.txt", a529_pure),
        ("cand_529_sk.txt", c529_sk),
        ("cand_521_sk1867.txt", c521_sk1867),
    ]
    for fn, s in banks:
        save_ids(f"{CAND_DIR}/{fn}", s)
        ext = [x for x in sorted(s) if x >= 633]
        print(f"Saved {fn:20s}: C={len(s):3d} (rsst={len(s)-len(ext):3d}, ext={len(ext):2d})")


if __name__ == "__main__":
    main()
