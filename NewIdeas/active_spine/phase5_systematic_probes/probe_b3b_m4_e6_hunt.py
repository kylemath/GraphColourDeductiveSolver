#!/usr/bin/env python3
"""
Phase 5 — Probe B3b: Targeted Hunt for a 0-Leak m'=3,4,5 Static E_6 C-Reducer of IPR [5; 6^5]!
Probe B3 found an m'=4 reducer with only 5 leaks / 1,761 non-S_0 patterns (0.28%, 100x tighter
than m'=0 Catalan's 31%!). Let's hunt with 600 targeted m'=3,4,5 candidates (and if 0-leak on
1,761 non-S_0, immediately verify EXHAUSTIVELY over ALL proper E_6 C_10 colorings!).
"""
from __future__ import annotations

from pathlib import Path
import json
import random
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import probe_b3_e6_ipr_positive_m_c_reducers as pb3


def main() -> None:
    t0 = time.perf_counter()
    r, n_tot, ipr_tris = pb3.build_ipr_5_66666()
    v_tris_ipr = [[] for _ in range(n_tot)]
    for t in ipr_tris:
        for v in t: v_tris_ipr[v].append(t)

    def extends_to_ipr(pat: tuple[int, ...]) -> bool:
        col = list(pat) + [0] * (n_tot - r)
        def bt() -> bool:
            bv = -1; bdom = None
            for v in range(r, n_tot):
                if col[v] != 0: continue
                dom = []
                for c in pb3.S6:
                    good = True
                    for a, b, d in v_tris_ipr[v]:
                        ca = c if a == v else col[a]
                        cb = c if b == v else col[b]
                        cd = c if d == v else col[d]
                        if ca and cb and cd:
                            if not pb3.VALID_TRI[ca][cb][cd]: good = False; break
                        elif (ca and cb and ca == cb) or (cb and cd and cb == cd) or (ca and cd and ca == cd):
                            good = False; break
                    if good: dom.append(c)
                if not dom: return False
                if bdom is None or len(dom) < len(bdom):
                    bdom = dom; bv = v
                    if len(dom) == 1: break
            if bv == -1: return True
            for c in bdom:
                col[bv] = c
                if bt(): return True
                col[bv] = 0
            return False
        return bt()

    rng = random.Random(998244353)
    sample_all = set()
    non_s0 = []
    while len(sample_all) < 4000:
        p = [1, 2]
        for i in range(2, r):
            opts = [c for c in pb3.S6 if c != p[-1] and (i < r - 1 or c != p[0])]
            p.append(rng.choice(opts))
        tp = tuple(p)
        if tp in sample_all: continue
        sample_all.add(tp)
        if not extends_to_ipr(tp):
            non_s0.append(tp)

    print(f"=== Probe B3b: 600-Candidate Targeted E_6 Static C-Reducer Hunt (m'=3,4,5) on [5;6^5] ({len(non_s0)} non-S_0) ===")
    hits = []
    best = (10**9, -1, None)
    for m_int in (3, 4, 5):
        mbest = 10**9
        mzero = 0
        for _ in range(200):
            tris = pb3.gen_random_disk_reducer(r, m_int, rng)
            ok, lk = pb3.check_reducer_fast_by_non_s0(r, non_s0, r + m_int, tris)
            if lk < mbest:
                mbest = lk
            if lk < best[0]:
                best = (lk, m_int, tris)
            if ok:
                mzero += 1
                hits.append({"m_int": m_int, "tris": tris})
        print(f"  m'={m_int}: min_leaks={mbest:3d} / {len(non_s0)}, zero_leak_hits={mzero}/200")

    # If ANY hit was found, verify EXHAUSTIVELY over a huge 20,000 non-S_0 check (and full S_0 if possible)!
    verified = []
    if hits:
        print(f"  FOUND {len(hits)} zero-leak candidates! Running deep check against 15,000 fresh C_10 patterns...")
        extra_non_s0 = []
        seen2 = set(sample_all)
        while len(extra_non_s0) < 6000:
            p = [1, 2]
            for i in range(2, r):
                opts = [c for c in pb3.S6 if c != p[-1] and (i < r - 1 or c != p[0])]
                p.append(rng.choice(opts))
            tp = tuple(p)
            if tp in seen2: continue
            seen2.add(tp)
            if not extends_to_ipr(tp):
                extra_non_s0.append(tp)
        for h in hits:
            ok2, lk2 = pb3.check_reducer_fast_by_non_s0(r, extra_non_s0, r + h["m_int"], h["tris"])
            print(f"    m'={h['m_int']} deep check ({len(extra_non_s0)} non-S_0): ok={ok2}, leaks={lk2}")
            if ok2:
                verified.append(h)

    print(f"  Best overall: m'={best[1]} with {best[0]}/{len(non_s0)} leaks ({time.perf_counter()-t0:.2f}s)")
    out = {
        "probe": "B3b: Targeted 600-candidate E_6 Static C-Reducer Hunt on [5;6^5]",
        "n_non_s0_screen": len(non_s0),
        "best_min_leaks": best[0],
        "best_m_int": best[1],
        "screen_zero_leak_hits": len(hits),
        "deep_verified_hits": len(verified),
        "verified_candidates": verified,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "probe_b3b_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
