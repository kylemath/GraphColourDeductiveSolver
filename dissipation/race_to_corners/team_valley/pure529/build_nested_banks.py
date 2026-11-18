#!/usr/bin/env python3
"""Construct and audit nested active configuration banks for @valley-pure529:
C = 583 -> 578 -> 573 -> 570 -> 568 -> 565 -> 555 -> 542 -> 529 (and <529 probes).
Every external config is strictly from the 69 kc-verified D-reducible super-killers.
"""
import collections
import json
import os

PURE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
FRONT_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier"
POOL_JSON = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"


def load_ids(path):
    return sorted({int(x) for x in open(path).read().split()})


def save_ids(path, ids):
    with open(path, "w") as f:
        for cid in sorted(ids):
            f.write(f"{cid}\n")


def main():
    pool_raw = json.load(open(POOL_JSON))
    pool = pool_raw["configs"] if isinstance(pool_raw, dict) else pool_raw
    id_to_cfg = {c["id"]: c for c in pool}
    name_to_id = {c["name"]: c["id"] for c in pool}

    a587 = set(load_ids(f"{FRONT_DIR}/active_587_drop619.txt"))
    a584_sub = set(load_ids(f"{SUB_DIR}/active_584_sk2457.txt"))
    a573_sub = set(load_ids(f"{SUB_DIR}/active_573_disjoint.txt"))
    a573_pass = set(load_ids(f"{FRONT_DIR}/active_pass_swaps.txt"))
    a568_sub = set(load_ids(f"{SUB_DIR}/active_568_drop5.txt"))
    a529_pure = set(load_ids(f"{SUB_DIR}/active_529_pure_rsst.txt"))

    print("a587:", len(a587))
    print("a584_sub (-a587 / +ext):", sorted(a587 - a584_sub), sorted(a584_sub - a587))
    print("a573_sub (-a587 / +ext):", len(a587 - a573_sub), sorted(a573_sub - a587))
    print("a573_pass (-a587 / +ext):", len(a587 - a573_pass), sorted(a573_pass - a587))
    print("a568_sub extra drops vs a573_sub:", sorted(a573_sub - a568_sub))

    # Inspect all 69 kc-verified super-killers against profile_588_cap100.jsonl
    sk_names = [l.split()[0] for l in open(f"{FRONT_DIR}/super_killers_69_kc.txt") if l.strip()]
    sk_ids = [name_to_id[n] for n in sk_names]

    # Build per-active-cfg forced leaves from profile_588_cap100.jsonl
    forced_by_cfg = collections.defaultdict(list)
    for line in open(f"{FRONT_DIR}/profile_588_cap100.jsonl"):
        if not line.strip():
            continue
        r = json.loads(line)
        kS = r.get("kS", [])
        kU = set(r.get("kU", []))
        if len(kS) == 1 and kS[0] in a587:
            forced_by_cfg[kS[0]].append(kU)

    sk_covers = {}
    for eid in sk_ids:
        cov = []
        for cid in sorted(a587):
            fl = forced_by_cfg.get(cid, [])
            if fl and all(eid in ku for ku in fl):
                cov.append(cid)
        if len(cov) >= 2:
            all_9p = all(max(id_to_cfg[c]["deg"]) >= 9 for c in cov)
            sk_covers[eid] = (cov, all_9p, max(id_to_cfg[eid]["deg"]))

    print(f"\nSuper-killers covering >=2 active configs: {len(sk_covers)}")
    for eid, (cov, all_9p, mdeg) in sorted(sk_covers.items(), key=lambda kv: (-len(kv[1][0]), kv[0])):
        if all_9p or len(cov) >= 3:
            print(f"  ext={eid:4d} ({id_to_cfg[eid]['name']:12s}, max_d={mdeg:2d}) covers {len(cov)}: {cov} (all_9p={all_9p})")

    # Greedy maximum net-drop packing of all_9p super-killers!
    used_rsst = set()
    chosen_9p_swaps = []
    for eid, (cov, all_9p, mdeg) in sorted(sk_covers.items(), key=lambda kv: (-len(kv[1][0]), kv[0])):
        if not all_9p:
            continue
        avail = [c for c in cov if c not in used_rsst and c not in {566, 567, 568, 632}]
        if len(avail) >= 2:
            chosen_9p_swaps.append((eid, avail))
            used_rsst.update(avail)

    cur = set(a587)
    print("\nGreedy disjoint all-9+ super-killer swap chain from 587:")
    for eid, avail in chosen_9p_swaps:
        cur = (cur - set(avail)) | {eid}
        print(f"  +{eid} -{avail} -> C={len(cur)}")


if __name__ == "__main__":
    main()
