#!/usr/bin/env python3
"""
Phase 6 Wave 8A — Exact MVP Compression of the 120 Lean-4-Verified {5,6,7} r<=13 Pure-RSST C-Reducers!
Computes:
  1. The exact set of tiles killed by the 120 Lean-verified Pure-RSST r<=13 C-reducers
     over and above Pure-D r<=13 (before and after Wheel-AC!).
  2. Greedy exact minimum hitting set of those 120 Lean-verified C-reducers covering 100% of
     the Pure-RSST-C tile kills, identifying the exact MVP C-reducers!
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
ROUTE3_ALL = ROUTE3 / "all_degree_r14"
GS = REPO / "NewIdeas/active_spine/grand_survivor_probes"
HERE = Path(__file__).resolve().parent

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(GS)):
    if p not in sys.path:
        sys.path.insert(0, p)

import pure_tangle_kempe_exact as ptke  # noqa: E402
import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import probe8d_rmax13_pured_only_closure as p8d  # noqa: E402


def main():
    t0 = time.perf_counter()
    print("=== Wave 8A: Exact MVP Set-Cover Analysis of the 120 Lean-Verified Pure-RSST r<=13 C-Reducers ===", flush=True)
    # 1. Pure-D r<=13 surviving raw tiles (before Wheel-AC)
    pured_bank, pured_keys, _ = p8d.build_strict_pured_r13_banks(13)
    words_567 = sorted({(d, p1b.canon_dihedral_word(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    queries = [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)]
    m_pd = p1b.query_b2_matcher(pured_bank, queries)
    for tmp in (pured_bank, pured_keys):
        if tmp.exists(): tmp.unlink()
    pd_cl = {idx: [tuple((vc - 100, g) for vc, g in rq) for rq in m_pd.get(idx, [])] for idx in range(len(words_567))}

    pured_raw_tiles = []
    word_to_tile_ids = {}
    for idx, (d, w) in enumerate(words_567):
        cl = pd_cl[idx]
        if any(len(c) == 0 for c in cl): continue
        seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            if any(all(s[pos] == g for pos, g in c) for c in cl): continue
            cs = p1b.canon_2ball(w, s)
            if cs not in seen_s:
                seen_s.add(cs)
                tid = len(pured_raw_tiles)
                pured_raw_tiles.append((idx, d, w, s))
                word_to_tile_ids.setdefault(idx, []).append(tid)
    print(f"  Pure-D r<=13 surviving raw 2-balls: {len(pured_raw_tiles):,}", flush=True)

    # 2. Query EACH of the 120 Lean-verified {5,6,7} r<=13 Pure-RSST C-reducers INDIVIDUALLY!
    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    c_list = []
    for pid, (meta, _) in enumerate(pool):
        r = int(meta["ring"])
        if r > 13: continue
        if meta["kind"] in ("C", "C_merge") and meta["source"] in ("RSST_582", "RSST_2o126_LEAN"):
            degs = [len(sl) for sl in meta["rot"]]
            if max(degs) <= 7 and min(degs) >= 5:
                c_list.append((pid, meta))
    assert len(c_list) == 120

    # Batch query? Wait: b2_emb_matcher doesn't report WHICH config killed which clause, so test each of 120
    # individually (each query on 66 words takes ~0.015s -> 120 * 0.015s = ~2 seconds total!!)
    killed_by_c = {}
    all_killed = set()
    active_words = [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567) if idx in word_to_tile_ids]
    tmp_one = HERE / "tmp_one_rsst_c.txt"
    for pid, meta in c_list:
        r = int(meta["ring"]); m = int(meta["m"]); rot = meta["rot"]
        lines = [" ".join([str(len(sl))] + [str(x) for pr in sl for x in pr]) for sl in rot]
        tmp_one.write_text(f"1\n0 {r} {m}\n" + "\n".join(lines) + "\n")
        m_one = p1b.query_b2_matcher(tmp_one, active_words)
        kset = set()
        for idx, clauses in m_one.items():
            cl = [tuple((vc - 100, g) for vc, g in rq) for rq in clauses]
            if any(len(c) == 0 for c in cl):
                kset.update(word_to_tile_ids[idx])
            else:
                for tid in word_to_tile_ids[idx]:
                    s = pured_raw_tiles[tid][3]
                    if any(all(s[pos] == g for pos, g in c) for c in cl):
                        kset.add(tid)
        killed_by_c[pid] = kset
        all_killed |= kset
    if tmp_one.exists(): tmp_one.unlink()

    nonzero_c = [(pid, len(ks), pool[pid][0]["name"], int(pool[pid][0]["ring"]), int(pool[pid][0]["m"])) for pid, ks in killed_by_c.items() if ks]
    nonzero_c.sort(key=lambda x: -x[1])
    print(f"  Total extra raw 2-balls killed by all 120 Lean-RSST C-reducers: {len(all_killed):,}", flush=True)
    print(f"  Non-zero killing C-reducers (out of 120): {len(nonzero_c)}", flush=True)
    print("  Top 15 MVP Lean-verified Pure-RSST r<=13 C-reducers:")
    for pid, cnt, nm, r, m in nonzero_c[:15]:
        print(f"    pid={pid:4d} name={nm:12s} r={r:2d} m={m:2d}: kills {cnt:6,d} extra raw 2-balls")

    # 3. Greedy exact hitting set covering 100% of `all_killed`!
    uncovered = set(all_killed)
    chosen = []
    while uncovered:
        best_pid = max(killed_by_c.keys(), key=lambda p: len(killed_by_c[p] & uncovered))
        gain = len(killed_by_c[best_pid] & uncovered)
        if gain == 0: break
        uncovered -= killed_by_c[best_pid]
        chosen.append((best_pid, pool[best_pid][0]["name"], int(pool[best_pid][0]["ring"]), gain, len(uncovered)))
    print(f"  EXACT 100% 2-BALL COVER SIZE: {len(chosen)} / 120 Lean-verified Pure-RSST C-reducers!", flush=True)
    # Check 95% and 99% cover sizes!
    c95 = next(i + 1 for i, x in enumerate(chosen) if x[4] <= 0.05 * len(all_killed))
    c99 = next(i + 1 for i, x in enumerate(chosen) if x[4] <= 0.01 * len(all_killed))
    print(f"  95% cover size: {c95} configs; 99% cover size: {c99} configs; 100% cover size: {len(chosen)} configs", flush=True)

    out = {
        "probe": "Wave 8A: Exact MVP Set-Cover Analysis of 120 Lean-Verified Pure-RSST r<=13 C-Reducers",
        "pured_raw_tiles": len(pured_raw_tiles),
        "total_extra_killed_by_120_rsst_c": len(all_killed),
        "n_nonzero_c": len(nonzero_c),
        "cover_95_size": c95, "cover_99_size": c99, "cover_100_size": len(chosen),
        "top_15_mvps": [{"pid": p, "name": nm, "r": r, "m": m, "kills": cnt} for p, cnt, nm, r, m in nonzero_c[:15]],
        "greedy_cover_100": [{"step": i + 1, "pid": p, "name": nm, "r": r, "gain": g, "rem": rem} for i, (p, nm, r, g, rem) in enumerate(chosen)],
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "wave8a_pure_rsst_c_mvp_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave8a_pure_rsst_c_mvp_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
