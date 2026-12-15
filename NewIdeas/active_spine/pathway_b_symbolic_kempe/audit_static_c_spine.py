#!/usr/bin/env python3
"""
Fast Targeted Direction 2A:
  1. Static `tau_12`-symmetric Two-Cone Farkas on ALL `r <= 9` Main584 configs (15/15) +
     ALL `r = 10` active C-reducers (both original RSST contraction AND our NEW minimal
     `|X| = 2` pure-interior zero-ring-merge contraction!).
  2. DoubleHubFan C-reducer spine (`cid = 3` [r=8], `cid = 25` [r=9], `cid = 326` [r=10]).
  3. Saves compact JSON summary `audit_static_twocone_farkas_summary.json`.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any, Dict

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(HERE))

import pure_tangle_kempe_exact as pt  # noqa: E402
import compress_584_twocone_schemas as cs  # noqa: E402
import audit_static_twocone_farkas as asf  # noqa: E402


def main() -> int:
    t0 = time.time()
    print("=" * 98, flush=True)
    print("DIRECTION 2A (FAST): STATIC tau_12 TWO-CONE FARKAS ON ALL r<=9 + ALL r=10 C-REDUCERS + MIN-|X|=2", flush=True)
    print("=" * 98, flush=True)

    act584 = [int(x) for x in (cs.SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()]
    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    cspecs = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in raw_cspecs.items()
    }
    c2_data = json.loads((HERE / "classify_min_c_contractions_summary.json").read_text())
    c2_by_cid = {x["cid"]: x for x in c2_data["results"]}

    targets = []
    for u in act584:
        meta, cf = pool_confs[u]
        if cf.r <= 9 or (cf.r == 10 and u in cspecs):
            targets.append((cf.r, u, cf))
    targets.sort()
    print(f"Targets: {len(targets)} configs (ALL r<=9 + ALL r=10 C-reducers)", flush=True)

    rctx_cache: Dict[int, Any] = {}
    fctx_cache: Dict[int, Any] = {}
    orbits_dir = HERE / "static_tau12_orbits"

    results = []
    for r_val, u, cf in targets:
        is_c = u in cspecs
        eq_r, eq_i = cspecs[u] if is_c else ([], [])
        save_dir = orbits_dir if (r_val <= 8 or u in {25, 326}) else None
        rec = asf.analyze_static_tau12_farkas(u, cf, eq_r, eq_i, is_c, rctx_cache, fctx_cache, save_orbits_dir=save_dir)
        results.append(rec)
        ver = (
            f"INT_OK D={rec.get('den')} nnz={rec.get('nnz_orbs')}/{rec['n_orb']} ({rec.get('support_pct')}%) max|w|={rec.get('max_abs_w')}"
            if rec.get("exact_int_verified")
            else (f"FLOAT_FEAS L1={rec.get('lp_l1_float')}" if rec["static_tau12_feasible"] else "STATIC_INFEAS")
        )
        print(
            f"  cid={u:3d} ({cf.name:11s}) [{rec['kind']}] r={r_val:2d} m={cf.m} | "
            f"|Aut|={rec['aut_order']} orbs={rec['n_orb']:5d} tgt={rec['n_tgt_orbs']:4d} q1={rec['n_q1_orbs']:5d} | "
            f"{ver} [{rec['elapsed_s']:.2f}s]",
            flush=True,
        )

    n_ok = sum(1 for x in results if x["static_tau12_feasible"])
    n_int = sum(1 for x in results if x.get("exact_int_verified"))
    print("-" * 98, flush=True)
    print(f"DONE in {time.time() - t0:.1f}s: Static tau_12 Two-Cone Farkas feasible={n_ok}/{len(results)}, EXACT INT={n_int}/{len(results)}", flush=True)

    out_path = HERE / "audit_static_twocone_farkas_summary.json"
    out_path.write_text(json.dumps({
        "n_tot": len(results),
        "n_static_feasible": n_ok,
        "n_exact_int_verified": n_int,
        "results": results,
    }, indent=2))
    print(f"Saved: {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
