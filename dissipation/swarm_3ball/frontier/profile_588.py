#!/usr/bin/env python3
"""Profile the 588 active configurations for Window3Ball (<550) synthesis.

Ranks the 588 active configs by:
1. Forced-leaf burden (stage1_ext_profile.jsonl + synth_rules_588 cap-100 & d=5,6 uncapped)
2. Single-7-neighbor bottlenecks (config internal deg>=7 count & forced-leaf link >=7 count)
3. 2-for-1 external super-killer coverage from pool_configs[633:]
"""
import collections
import json
import os

POOL_JSON = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
STAGE1_PROF = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/stage1_ext_profile.jsonl"

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier"
CAP100_PROF = f"{OUT_DIR}/profile_588_cap100.jsonl"
D56_PROF = f"{OUT_DIR}/profile_588_d5_6.jsonl"
OUT_JSON = f"{OUT_DIR}/profile_588_summary.json"
OUT_MD = f"{OUT_DIR}/PROFILE_588.md"


def main():
    pool = json.load(open(POOL_JSON))["configs"]
    a588 = sorted(set(int(x) for x in open(ACTIVE_588) if x.strip()))
    a588_set = set(a588)

    # 1. Stage-1 profile (71 RSST + 633)
    s1_all = collections.Counter()
    s1_uniq = collections.Counter()
    s1_uniq_ext = collections.defaultdict(collections.Counter)
    with open(STAGE1_PROF) as f:
        for line in f:
            r = json.loads(line)
            for cid in r["kS"]:
                if cid in a588_set:
                    s1_all[cid] += 1
            if len(r["kS"]) == 1 and r["kS"][0] in a588_set:
                c0 = r["kS"][0]
                s1_uniq[c0] += 1
                for e in r["kU"]:
                    if e >= 633:
                        s1_uniq_ext[c0][e] += 1

    # 2. 588 d=5,6 uncapped profile
    d56_cnt = collections.Counter()
    with open(D56_PROF) as f:
        for line in f:
            r = json.loads(line)
            if len(r["kS"]) == 1:
                d56_cnt[r["kS"][0]] += 1

    # 3. 588 all-degree cap-100 profile
    cap_cnt = collections.Counter()
    cap_max_ub = collections.defaultdict(int)
    cap_degs = collections.defaultdict(set)
    cap_single7_leaf = collections.Counter()
    cap_ext_hits = collections.defaultdict(collections.Counter)
    with open(CAP100_PROF) as f:
        for line in f:
            r = json.loads(line)
            if len(r["kS"]) != 1:
                continue
            c0 = r["kS"][0]
            cap_cnt[c0] += 1
            if r["ub"] > cap_max_ub[c0]:
                cap_max_ub[c0] = r["ub"]
            cap_degs[c0].add(r["d"])
            n_ge7_in_window = (1 if r["d"] >= 7 else 0) + sum(1 for ch in r["link"] if int(ch) >= 7)
            if n_ge7_in_window <= 1:
                cap_single7_leaf[c0] += 1
            for e in r["kU"]:
                if e >= 633:
                    cap_ext_hits[c0][e] += 1

    # Build per-config records and external super-killer index
    ext_full_cap = collections.defaultdict(list)
    ext_full_s1 = collections.defaultdict(list)
    ext_both_full = collections.defaultdict(list)

    records = []
    for cid in a588:
        cfg = pool[cid]
        n_ge7 = sum(1 for g in cfg["deg"] if g >= 7)
        n_eq7 = sum(1 for g in cfg["deg"] if g == 7)
        max_d = max(cfg["deg"])

        n_cap = cap_cnt[cid]
        best_ext_id, best_ext_cnt = None, 0
        full_ext_cnt = 0
        if n_cap > 0 and cap_ext_hits[cid]:
            best_ext_id, best_ext_cnt = cap_ext_hits[cid].most_common(1)[0]
            for e, cnt in cap_ext_hits[cid].items():
                if cnt == n_cap:
                    full_ext_cnt += 1
                    ext_full_cap[e].append(cid)
                    if s1_uniq[cid] == 0 or s1_uniq_ext[cid][e] == s1_uniq[cid]:
                        ext_both_full[e].append(cid)

        if s1_uniq[cid] > 0:
            for e, cnt in s1_uniq_ext[cid].items():
                if cnt == s1_uniq[cid]:
                    ext_full_s1[e].append(cid)

        records.append({
            "id": cid,
            "name": cfg["name"],
            "source": cfg["source"],
            "kind": cfg["kind"],
            "ring": cfg["ring"],
            "m": cfg["m"],
            "deg": cfg["deg"],
            "n_ge7": n_ge7,
            "n_eq7": n_eq7,
            "max_deg": max_d,
            "single_7_cfg": (n_ge7 == 1 and max_d == 7),
            "cap100_leaves": n_cap,
            "cap100_capped": (n_cap >= 100),
            "d56_leaves": d56_cnt[cid],
            "s1_all": s1_all[cid],
            "s1_uniq": s1_uniq[cid],
            "cap100_max_ub": cap_max_ub[cid],
            "cap100_degs": sorted(cap_degs[cid]),
            "cap100_single7_leaves": cap_single7_leaf[cid],
            "best_ext_id": best_ext_id,
            "best_ext_cap_cov": round(best_ext_cnt / n_cap, 4) if n_cap > 0 else 0.0,
            "full_ext_cap_cnt": full_ext_cnt,
        })

    # Rank 1: Lowest forced-leaf burden (easiest to drop)
    by_low_burden = sorted(records, key=lambda r: (r["cap100_leaves"], r["d56_leaves"], r["s1_uniq"], r["s1_all"], r["id"]))
    # Rank 2: Highest forced-leaf burden (hardest / load-bearing)
    by_high_burden = sorted(records, key=lambda r: (-r["cap100_leaves"], -r["d56_leaves"], -r["s1_uniq"], -r["s1_all"], r["id"]))
    # Rank 3: Single-7-neighbor bottleneck configs
    single7_cfgs = sorted(
        [r for r in records if r["single_7_cfg"] or r["cap100_single7_leaves"] > 0],
        key=lambda r: (-r["cap100_single7_leaves"], -r["cap100_leaves"], -r["s1_uniq"], r["id"]),
    )
    # Rank 4: External 2-for-1 super-killers from pool_configs[633:]
    super_killers = []
    for e, covered in ext_full_cap.items():
        if len(covered) >= 2:
            super_killers.append({
                "ext_id": e,
                "name": pool[e]["name"],
                "source": pool[e]["source"],
                "ring": pool[e]["ring"],
                "m": pool[e]["m"],
                "deg": pool[e]["deg"],
                "cap100_full_covered_count": len(covered),
                "cap100_full_covered_ids": sorted(covered),
                "both_cap_and_s1_count": len(ext_both_full[e]),
                "both_cap_and_s1_ids": sorted(ext_both_full[e]),
            })
    super_killers.sort(key=lambda x: (-x["both_cap_and_s1_count"], -x["cap100_full_covered_count"], x["ext_id"]))

    zero_cap = [r["id"] for r in records if r["cap100_leaves"] == 0]
    lt10_cap = [r["id"] for r in records if r["cap100_leaves"] < 10]
    lt50_cap = [r["id"] for r in records if r["cap100_leaves"] < 50]
    capped_100 = [r["id"] for r in records if r["cap100_leaves"] >= 100]

    summary = {
        "total_active": len(records),
        "zero_forced_leaves_cap100": len(zero_cap),
        "zero_forced_ids": zero_cap,
        "lt10_forced_leaves_cap100": len(lt10_cap),
        "lt50_forced_leaves_cap100": len(lt50_cap),
        "capped_at_100": len(capped_100),
        "single7_cfg_count": sum(1 for r in records if r["single_7_cfg"]),
        "configs_with_single7_leaves": sum(1 for r in records if r["cap100_single7_leaves"] > 0),
        "configs_with_100pct_ext_cover_cap100": sum(1 for r in records if r["full_ext_cap_cnt"] > 0),
        "ext_2for1_super_killers_count": len(super_killers),
        "top_25_easiest_to_drop": by_low_burden[:25],
        "top_25_hardest_burden": by_high_burden[:25],
        "top_25_single7_bottlenecks": single7_cfgs[:25],
        "top_30_ext_super_killers": super_killers[:30],
        "all_588_ranked_low_to_high": by_low_burden,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(summary, f, indent=2)

    # Write concise Markdown report
    lines = [
        "# Profile of 588 Active Configurations",
        "",
        f"- Total active configs: **{len(records)}**",
        f"- Configs with `0` forced leaves (under `synth_rules_588`): **{len(zero_cap)}** (`{zero_cap}`)",
        f"- Configs with `< 10` forced leaves: **{len(lt10_cap)}**",
        f"- Configs with `< 50` forced leaves: **{len(lt50_cap)}**",
        f"- Configs capped at `>= 100` forced leaves: **{len(capped_100)}**",
        f"- Configs with single degree-7 internal vertex (`n_ge7==1, max_deg==7`): **{summary['single7_cfg_count']}**",
        f"- Configs with `>= 1` forced leaf having `<= 1` `>=7` vertex in 2-ball window: **{summary['configs_with_single7_leaves']}**",
        f"- Configs with 100% cap100 forced-leaf coverage by >=1 external config `[633:]`: **{summary['configs_with_100pct_ext_cover_cap100']}**",
        f"- External `[633:]` 2-for-1+ super-killers (covering 100% cap100 leaves of >=2 active configs): **{len(super_killers)}**",
        "",
        "## Top 20 Easiest Configs to Drop (Lowest Forced-Leaf Burden)",
        "| Rank | ID | Name | deg | cap100 | d5,6 | s1_uniq | s1_all | single7_leaves | best_ext (cov) |",
        "|---:|---:|---|---|---:|---:|---:|---:|---:|---|",
    ]
    for i, r in enumerate(by_low_burden[:20], 1):
        ext_s = f"{r['best_ext_id']} ({r['best_ext_cap_cov']:.2f})" if r["best_ext_id"] is not None else "-"
        lines.append(
            f"| {i} | {r['id']} | `{r['name']}` | `{r['deg']}` | {r['cap100_leaves']} | {r['d56_leaves']} | "
            f"{r['s1_uniq']} | {r['s1_all']} | {r['cap100_single7_leaves']} | {ext_s} |"
        )

    lines += [
        "",
        "## Top 20 Single-7-Neighbor Bottleneck Configs",
        "| Rank | ID | Name | deg | single7_cfg | single7_leaves | cap100 | s1_uniq | best_ext (cov) |",
        "|---:|---:|---|---|---|---:|---:|---:|---|",
    ]
    for i, r in enumerate(single7_cfgs[:20], 1):
        ext_s = f"{r['best_ext_id']} ({r['best_ext_cap_cov']:.2f})" if r["best_ext_id"] is not None else "-"
        lines.append(
            f"| {i} | {r['id']} | `{r['name']}` | `{r['deg']}` | {r['single_7_cfg']} | {r['cap100_single7_leaves']} | "
            f"{r['cap100_leaves']} | {r['s1_uniq']} | {ext_s} |"
        )

    lines += [
        "",
        "## Top 20 External `[633:]` 2-for-1 Super-Killers",
        "| Rank | ext_id | Name | source | deg | cap100_full_cnt | both_cap_s1_cnt | covered_ids |",
        "|---:|---:|---|---|---|---:|---:|---|",
    ]
    for i, sk in enumerate(super_killers[:20], 1):
        lines.append(
            f"| {i} | {sk['ext_id']} | `{sk['name']}` | {sk['source']} | `{sk['deg']}` | "
            f"{sk['cap100_full_covered_count']} | {sk['both_cap_and_s1_count']} | `{sk['cap100_full_covered_ids'][:10]}` |"
        )

    with open(OUT_MD, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"Wrote {OUT_JSON} and {OUT_MD}")


if __name__ == "__main__":
    main()
