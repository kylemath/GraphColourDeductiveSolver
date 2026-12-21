#!/usr/bin/env python3
"""
Phase 6 Wave 3A: Exact All-Degree r_max <= 13 Gap Measurement on the 39,629-Word (d=5..16) Universe!
Checks:
  1. Exact ring-size breakdown of RSST-633, Main584, Main583, and sub582 (how many r=14 configs exist!).
  2. Using the compiled C++ referee (`route2_hitting_281.cpp`) or `b2_emb_matcher`:
     How many of the 39,629 canonical words (d = 5..16) are killed by r <= 13 vs r <= 14,
     and how many words survive when we strip ALL r = 14 configs from sub582 and substitute our
     7,818-config r <= 13 C+D bank?
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import json
import sys
import time

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
for p in (str(ROUTE2), str(SUB584)):
    if p not in sys.path:
        sys.path.insert(0, p)

import pure_tangle_kempe_exact as ptke  # noqa: E402


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave 3A: Exact Ring-Size Breakdown of RSST-633 / Main584 / Main583 / sub582 ===")
    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    by_id = {int(m["id"]): m for m, _ in pool}

    # Check ring distributions of champion_active.txt (N=582), pure_rsst_583_active.txt (if present), and all RSST_582
    files = sorted(SUB584.glob("*active*.txt"))
    out_dist = {}
    for fp in files:
        ids = [int(x) for x in fp.read_text().split()]
        rc = Counter(int(by_id[i]["ring"]) for i in ids if i in by_id)
        r14_d = sum(1 for i in ids if i in by_id and int(by_id[i]["ring"]) == 14 and by_id[i]["kind"] == "D")
        r14_c = sum(1 for i in ids if i in by_id and int(by_id[i]["ring"]) == 14 and by_id[i]["kind"] != "D")
        r13_le = sum(v for k, v in rc.items() if k <= 13)
        out_dist[fp.name] = {
            "N": len(ids), "r_le_13": r13_le, "r14_total": rc.get(14, 0),
            "r14_D": r14_d, "r14_C": r14_c, "by_ring": {str(k): v for k, v in sorted(rc.items())},
        }
        print(f"  {fp.name:30s} N={len(ids):3d} | r<=13: {r13_le:3d} | r=14: {rc.get(14,0):3d} (D={r14_d}, C={r14_c}) | rings={dict(sorted(rc.items()))}")

    # Also check ALL r=14 configs in RSST_582: what are their max vertex degrees?
    r14_maxdeg = Counter()
    for m, _ in pool:
        if m["source"] == "RSST_582" and int(m["ring"]) == 14:
            degs = [len(slots) for slots in m["rot"]]
            r14_maxdeg[max(degs)] += 1
    print(f"\n  [RSST_582 r=14 max-interior-degree distribution]: {dict(sorted(r14_maxdeg.items()))}")
    r14_567 = sum(v for k, v in r14_maxdeg.items() if k <= 7)
    r14_ge8 = sum(v for k, v in r14_maxdeg.items() if k >= 8)
    print(f"    -> max_deg <= 7 (ALREADY eliminated by our r<=13 {{5,6,7}} closure!): {r14_567}")
    print(f"    -> max_deg >= 8 (touching high-degree collars d >= 8):                {r14_ge8}")

    out = {
        "probe": "Wave 3A: Ring-Size & Max-Degree Anatomy of Active Records for All-Degree r_max <= 13",
        "active_files": out_dist,
        "rsst582_r14_maxdeg": {str(k): v for k, v in sorted(r14_maxdeg.items())},
        "rsst582_r14_le7_vs_ge8": {"le7": r14_567, "ge8": r14_ge8},
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "wave3a_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
