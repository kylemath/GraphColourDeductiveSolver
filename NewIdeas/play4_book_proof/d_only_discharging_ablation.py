#!/usr/bin/env python3
"""
Play 4b Ablation: Parallel Exact Unavoidability Coverage Across All 39,235 Canonical Link Words
under 5 Sub-Catalogues of the 633 RSST Configurations (holding the 35 Kirchhoff schemas fixed):
  1. D-only   (249 Pure 2-Cone D-reducible configs, 0 C-configs)
  2. r <= 12  (302 configs; drops all 331 r=13..14 configs)
  3. r <= 13  (496 configs; drops all 137 r=14 configs)
  4. kappa>=2 (378 configs; drops all 255 flat kappa in {0, 1} configs)
  5. no-cf612 (632 configs; drops the former 116 GiB r=14 shard cf_612)
Parallelized across degrees d = 5..14 (completes in ~15-25s on M4 Pro).
"""
from __future__ import annotations

from collections import Counter
import concurrent.futures
from pathlib import Path
import sys
import time

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "referee_kit"))
import generate_from_first_principles as gfp


def solve_degree_worker(d: int):
    schemas, cfgs = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    cfs, _, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))
    rules, _ = gfp.expand_schemas_to_rules(schemas)
    is_c = {cid: (cid in cprogs) for cid in range(633)}
    kappa = {
        cid: sum(6 - (len(cfs[cid]["ringAdj"][a]) + len(cfs[cid]["intAdj"][a])) for a in range(cfs[cid]["m"]))
        for cid in range(633)
    }
    subsets = {
        "D-only (249)": {c for c in range(633) if not is_c[c]},
        "r<=12 (302)": {c for c in range(633) if cfs[c]["r"] <= 12},
        "r<=13 (496)": {c for c in range(633) if cfs[c]["r"] <= 13},
        "kappa>=2 (378)": {c for c in range(633) if kappa[c] >= 2},
        "no-cf612 (632)": {c for c in range(633) if c != 612},
    }
    buckets, rev_slot = gfp.build_2ball_anchor_index(cfgs)
    words = gfp.gen_expected_words(d)
    tot_w = len(words)
    imm_w = 0
    emb_w = 0
    closed = {k: 0 for k in subsets}
    failed_ex = {k: [] for k in subsets}
    sole_killers = Counter()

    for w in words:
        plus_l, minus_l = gfp.build_ub(rules, d, w)
        base = 10 * (6 - d)
        init_p = sum(wt for wt, _ in plus_l)
        init_m = sum(wt for wt, cs in minus_l if not cs)
        if base + init_p - init_m <= 0 or gfp.verify_word_bnb(d, plus_l, minus_l, []):
            imm_w += 1
            continue
        emb_w += 1
        embs = gfp.find_2ball_embs(d, w, cfgs, buckets, rev_slot, plus_l, minus_l)
        cids_hit = {e[0] for e in embs}
        if len(cids_hit) == 1:
            sole_killers[next(iter(cids_hit))] += 1
        for name, allowed in subsets.items():
            sub_embs = [e[4] for e in embs if e[0] in allowed]
            if sub_embs and gfp.verify_word_bnb(d, plus_l, minus_l, sub_embs):
                closed[name] += 1
            elif len(failed_ex[name]) < 4:
                failed_ex[name].append((d, tuple(w)))
    return d, tot_w, imm_w, emb_w, closed, failed_ex, sole_killers


def main() -> None:
    t0 = time.time()
    cfs, _, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))
    is_c = {cid: (cid in cprogs) for cid in range(633)}
    kappa = {
        cid: sum(6 - (len(cfs[cid]["ringAdj"][a]) + len(cfs[cid]["intAdj"][a])) for a in range(cfs[cid]["m"]))
        for cid in range(633)
    }
    sub_names = ["D-only (249)", "r<=12 (302)", "r<=13 (496)", "kappa>=2 (378)", "no-cf612 (632)"]
    by_d = {}
    with concurrent.futures.ProcessPoolExecutor(max_workers=10) as ex:
        for res in ex.map(solve_degree_worker, range(5, 15)):
            d = res[0]
            by_d[d] = res
            print(f"  [deg {d:2d}] words={res[1]:5d}, emb={res[3]:4d}, D-only={res[4]['D-only (249)']:4d}/{res[3]}", flush=True)

    tot_words = sum(r[1] for r in by_d.values())
    tot_imm = sum(r[2] for r in by_d.values())
    tot_emb = sum(r[3] for r in by_d.values())
    sole_all = Counter()
    for r in by_d.values():
        sole_all.update(r[6])

    print(f"\n=== Play 4b Ablation across {tot_words:,} link words ({tot_imm:,} rule-only + {tot_emb:,} 2-ball emb) in {time.time() - t0:.2f}s ===")
    print(f"\n{'Sub-catalogue':18s} | {'Emb closed / 11,764':>22s} | {'Total closed / 39,235':>24s} | {'Surviving emb words':>20s}")
    print("-" * 92)
    for name in sub_names:
        cl = sum(r[4][name] for r in by_d.values())
        surv = tot_emb - cl
        tot_cl = tot_imm + cl
        print(f"{name:18s} | {cl:7,d} / {tot_emb:,d} ({100*cl/tot_emb:5.1f}%) | {tot_cl:7,d} / {tot_words:,d} ({100*tot_cl/tot_words:5.2f}%) | {surv:7,d}")

    print("\nPer-degree 2-ball embedding word closure (closed / emb_words):")
    hdr = f"{'deg':>3s} | {'emb':>5s} | " + " | ".join(f"{k:>15s}" for k in sub_names)
    print(hdr)
    print("-" * len(hdr))
    for d in range(5, 15):
        _, _, _, e, closed, _, _ = by_d[d]
        cols_s = [f"{closed[k]:4d}/{e:<4d}({100*closed[k]/e if e else 100:4.0f}%)" for k in sub_names]
        print(f"{d:3d} | {e:5d} | " + " | ".join(cols_s))

    no612_fail = [x for r in by_d.values() for x in r[5]["no-cf612 (632)"]]
    donly_fail = [x for r in by_d.values() for x in r[5]["D-only (249)"]]
    print(f"\nno-cf612 (632) surviving words: {tot_emb - sum(r[4]['no-cf612 (632)'] for r in by_d.values())} | examples: {no612_fail[:6]}")
    print(f"D-only (249) sample surviving words: {donly_fail[:8]}")
    top10 = [(f"cf_{c} (r={cfs[c]['r']}, C={is_c[c]}, k={kappa[c]})", cnt) for c, cnt in sole_all.most_common(10)]
    print(f"Sole-killer configs (>=1 word hit ONLY by 1 config): {len(sole_all)} ({sum(1 for c in sole_all if not is_c[c])} D + {sum(1 for c in sole_all if is_c[c])} C)")
    print(f"Top-10 sole-killer configs: {top10}")


if __name__ == "__main__":
    main()
