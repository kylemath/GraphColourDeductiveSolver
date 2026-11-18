#!/usr/bin/env python3
"""Profile-guided configuration pruning for the South-to-East Ridge-to-Valley Descent."""
import argparse
import collections
import json
import os
import re
import subprocess
import sys
import time

BIN_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"


def load_active(path):
    return [int(l.strip()) for l in open(path) if l.strip()]


def save_active(path, ids):
    with open(path, "w") as f:
        for cid in sorted(ids):
            f.write(f"{cid}\n")


def run_3b(mode, rules_path, active_path, out_path, threads=10, k_thin=2, degs=None):
    t0 = time.time()
    cmd = [
        BIN_3B, "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path,
        "--mode", mode, "--out", out_path, "--threads", str(threads),
    ]
    if mode == "profile":
        cmd.extend(["--k-thin", str(k_thin)])
    if degs:
        cmd.extend(["--degs", degs])
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    karp_line, done_line = "", ""
    for line in p.stdout.splitlines():
        if line.startswith("[KARP-3B]"):
            karp_line = line.strip()
        elif line.startswith("[DONE]"):
            done_line = line.strip()
    mk = re.search(r"parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(-?\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", karp_line)
    mdone = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
    return {
        "rc": p.returncode,
        "elapsed_s": dt,
        "parts": int(mk.group(1)) if mk else None,
        "active_cfgs": int(mk.group(2)) if mk else None,
        "max_cp": int(mk.group(3)) if mk else None,
        "lambda_star": mk.group(4) if mk else None,
        "tail_d0": int(mk.group(5)) if mk else None,
        "violated": int(mdone.group(1)) if mdone else None,
        "thin": int(mdone.group(2)) if mdone else None,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--active", required=True)
    parser.add_argument("--rules", required=True)
    parser.add_argument("--out-dir", required=True)
    parser.add_argument("--target-c", type=int, default=550)
    parser.add_argument("--threads", type=int, default=10)
    parser.add_argument("--milestones", default="1200,1000,900,750,700,633,588,584,573")
    args = parser.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)
    milestones = sorted([int(x) for x in args.milestones.split(",") if x], reverse=True)

    cur_ids = load_active(args.active)
    cur_path = os.path.join(args.out_dir, f"active_{len(cur_ids)}.txt")
    save_active(cur_path, cur_ids)

    sep0 = run_3b("sep", args.rules, cur_path, os.path.join(args.out_dir, f"sep_{len(cur_ids)}.jsonl"), threads=args.threads)
    print(f"[INIT] C={len(cur_ids)} R={sep0['parts']} rc={sep0['rc']} viol={sep0['violated']} tail_d0={sep0['tail_d0']} ({sep0['elapsed_s']}s)", flush=True)
    if sep0["rc"] != 0 or sep0["violated"] != 0:
        print("Initial (active, rules) has violations! Solve with Benders first.", flush=True)
        return 1

    round_idx = 0
    while len(cur_ids) > args.target_c:
        round_idx += 1
        prof_path = os.path.join(args.out_dir, f"prof_r{round_idx}_c{len(cur_ids)}.jsonl")
        prof = run_3b("profile", args.rules, cur_path, prof_path, threads=args.threads, k_thin=2)
        print(f"[ROUND {round_idx}] profile C={len(cur_ids)} thin={prof['thin']} ({prof['elapsed_s']}s)", flush=True)

        unique_cnt = collections.Counter()
        pair_adj = collections.defaultdict(set)
        pair_cnt = collections.Counter()
        total_ks_cnt = collections.Counter()
        with open(prof_path) as f:
            for line in f:
                if not line.strip():
                    continue
                rec = json.loads(line)
                ks = rec.get("kS", [])
                for c in ks:
                    total_ks_cnt[c] += 1
                if len(ks) == 1:
                    unique_cnt[ks[0]] += 1
                elif len(ks) == 2:
                    a, b = ks[0], ks[1]
                    if a != b:
                        pair_adj[a].add(b)
                        pair_adj[b].add(a)
                        pair_cnt[a] += 1
                        pair_cnt[b] += 1

        # Candidates to drop: 0 unique leaves
        zero_unique = [cid for cid in cur_ids if unique_cnt[cid] == 0]
        if not zero_unique:
            print(f"[STALL] All {len(cur_ids)} configs have >=1 unique leaf under current rules! Min unique_cnt={min(unique_cnt[c] for c in cur_ids)}", flush=True)
            # Save top-40 lowest-unique-leaf configs for Benders pruning
            ranked = sorted(cur_ids, key=lambda c: (unique_cnt[c], pair_cnt[c], total_ks_cnt[c], c))
            with open(os.path.join(args.out_dir, f"ranked_c{len(cur_ids)}.json"), "w") as f:
                json.dump([{"id": c, "unique": unique_cnt[c], "pair2": pair_cnt[c], "tot_ks": total_ks_cnt[c]} for c in ranked[:40]], f, indent=2)
            break

        # Unbiased sort: drop configs with fewest thin-leaf appearances first
        zero_unique.sort(key=lambda c: (pair_cnt[c], total_ks_cnt[c], c))
        dropped = set()
        for cid in zero_unique:
            # Do not drop if any neighbor in pair_adj is already dropped
            if any(nb in dropped for nb in pair_adj[cid]):
                continue
            dropped.add(cid)
            # Respect next milestone if we are crossing one
            rem = len(cur_ids) - len(dropped)
            if rem <= args.target_c:
                break
            hit_ms = [m for m in milestones if m < len(cur_ids) and rem == m]
            if hit_ms:
                break

        if not dropped:
            print("[STALL] Independent set of 0-unique configs is empty.", flush=True)
            break

        new_ids = [c for c in cur_ids if c not in dropped]
        new_path = os.path.join(args.out_dir, f"active_{len(new_ids)}.txt")
        save_active(new_path, new_ids)
        sep_path = os.path.join(args.out_dir, f"sep_{len(new_ids)}.jsonl")
        sep = run_3b("sep", args.rules, new_path, sep_path, threads=args.threads)
        print(f"  -> dropped {len(dropped)} -> C={len(new_ids)} rc={sep['rc']} viol={sep['violated']} ({sep['elapsed_s']}s)", flush=True)

        if sep["violated"] == 0 and sep["rc"] == 0:
            cur_ids = new_ids
            cur_path = new_path
        else:
            # Restore only configs that hit the newly violated leaves!
            viol_cuts = [json.loads(l) for l in open(sep_path) if l.strip()]
            print(f"  [!] {len(viol_cuts)} violated leaves on C={len(new_ids)}; falling back to safe half-batch.", flush=True)
            # Simple safe fallback: drop half of `dropped`
            half_drop = set(sorted(dropped)[: max(1, len(dropped) // 2)])
            new_ids = [c for c in cur_ids if c not in half_drop]
            new_path = os.path.join(args.out_dir, f"active_{len(new_ids)}.txt")
            save_active(new_path, new_ids)
            sep = run_3b("sep", args.rules, new_path, sep_path, threads=args.threads)
            print(f"  -> half-batch C={len(new_ids)} rc={sep['rc']} viol={sep['violated']} ({sep['elapsed_s']}s)", flush=True)
            if sep["violated"] == 0 and sep["rc"] == 0:
                cur_ids = new_ids
                cur_path = new_path
            else:
                print("  [STOP] Half-batch still violated; stopping profile prune here.", flush=True)
                break


if __name__ == "__main__":
    main()
