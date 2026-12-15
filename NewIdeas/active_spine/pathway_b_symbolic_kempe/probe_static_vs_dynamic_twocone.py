#!/usr/bin/env python3
"""
Step 2: Sharp Theoretical Probe — 0-Round Static Two-Cone Farkas vs. Multi-Round Dynamic Kempe
  1. Exact On-Target vs. Off-Target Support Decomposition of `cid = 3` (r=8), `cid = 10` (r=10),
     and `cid = 28` (r=10): tests our 1-cube positivity prediction that `L2_c > 1` forces
     non-empty off-target (`U_0 \ T`) boundary weights (explaining why `nnz = 174 = |T|` on
     `cid = 28` is an asymmetric `tau_12`-pair + off-target sum!).
  2. Deepest Iterative Kempe (`L2_c`) `r = 11` C-Reducers + `DF_9_6_3_0` (`cid = 569`):
     tests whether 0-round static `tau_12`-symmetric Two-Cone Farkas STILL holds at `r = 11`
     on high-depth Kempe tangles (`L2_c` up to max at `r = 11`), or where static vs. dynamic
     Two-Cone reducibility separates!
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
    print("STEP 2: STATIC vs. DYNAMIC TWO-CONE FARKAS PROBE (cid=28 DECOMPOSITION + DEEP r=11 C-REDUCERS)", flush=True)
    print("=" * 98, flush=True)

    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    cspecs = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in raw_cspecs.items()
    }
    c358 = json.loads((HERE / "c358_kempe_cache.json").read_text())
    k_by_cid = {int(x["cid"]): x for x in c358}

    rctx_cache: Dict[int, Any] = {}
    fctx_cache: Dict[int, Any] = {}
    orbits_dir = HERE / "static_tau12_orbits"

    # 1. Exact support decomposition of cid = 3, 10, 28
    decomp_records = []
    for u in (3, 10, 28):
        _, cf = pool_confs[u]
        eq_r, eq_i = cspecs[u]
        rec = asf.analyze_static_tau12_farkas(u, cf, eq_r, eq_i, True, rctx_cache, fctx_cache, save_orbits_dir=orbits_dir)
        wf = json.loads((orbits_dir / f"cid_{u}_r{cf.r}_C_tau12_orbits.json").read_text())
        tgt_set = set(wf["tgt_orbs"])
        w_map = {int(o): int(v) for o, v in wf["w1_sparse"]}
        n_on_tgt_nnz = sum(1 for o in w_map if o in tgt_set)
        n_off_tgt_nnz = sum(1 for o in w_map if o not in tgt_set)
        n_tgt_zero = sum(1 for o in tgt_set if o not in w_map)
        d_info = {
            "cid": u,
            "name": cf.name,
            "r": cf.r,
            "L2_c": k_by_cid[u]["L2_c"],
            "n_orb": wf["n_orb"],
            "n_tgt_orbs": len(tgt_set),
            "nnz_total": len(w_map),
            "nnz_on_tgt": n_on_tgt_nnz,
            "nnz_off_tgt": n_off_tgt_nnz,
            "tgt_orbits_with_w1_zero": n_tgt_zero,
            "den": wf["den"],
            "max_abs_w": rec.get("max_abs_w"),
        }
        decomp_records.append(d_info)
        print(
            f"  [SUPPORT-SPLIT] cid={u:2d} ({cf.name:10s}) r={cf.r:2d} L2_c={d_info['L2_c']:2d} | "
            f"|T_orb|={d_info['n_tgt_orbs']:3d}, nnz={d_info['nnz_total']:3d} = "
            f"{n_on_tgt_nnz:3d} ON-target + {n_off_tgt_nnz:3d} OFF-target "
            f"({n_tgt_zero} target orbits have w1=0, covered by tau_12 partner!)",
            flush=True,
        )

    # 2. Rank all r=11 active C-reducers by iterative 2-cone Kempe depth L2_c!
    r11_c = [x for x in c358 if int(x["r"]) == 11]
    r11_c.sort(key=lambda x: -int(x["L2_c"]))
    print(f"\nTotal active r=11 C-reducers in Main584: {len(r11_c)} (max L2_c = {r11_c[0]['L2_c']}, min L2_c = {r11_c[-1]['L2_c']})", flush=True)

    # Pick top 3 deepest L2_c at r=11 with |Aut(cf)| >= 2 (so n_orb ~ 18k solves cleanly without timeout!)
    import probe_parametric_twocone_families as pp
    chosen_cids = []
    for x in r11_c:
        u = int(x["cid"])
        _, cf_u = pool_confs[u]
        if len(pp.ring_automorphisms(cf_u)) >= 2:
            chosen_cids.append(u)
            if len(chosen_cids) >= 3:
                break

    r11_results = []
    for u in chosen_cids:
        _, cf = pool_confs[u]
        eq_r, eq_i = cspecs[u]
        L2_val = k_by_cid[u]["L2_c"]
        rec = asf.analyze_static_tau12_farkas(u, cf, eq_r, eq_i, True, rctx_cache, fctx_cache, save_orbits_dir=None)
        rec["L2_c"] = L2_val
        r11_results.append(rec)
        st = rec["lp_status"]
        ver = "STATIC_TAU12_FEASIBLE" if rec["static_tau12_feasible"] else ("TRUE_STATIC_INFEASIBLE" if st == 2 else f"TIME_LIMIT(status={st})")
        print(
            f"  [r=11 DEEP] cid={u:3d} ({cf.name:12s}) L2_c={L2_val:2d} | "
            f"|Aut|={rec['aut_order']} orbs={rec['n_orb']:5d} tgt={rec['n_tgt_orbs']:4d} q1={rec['n_q1_orbs']:6d} | "
            f"{ver} [{rec['elapsed_s']:.2f}s]",
            flush=True,
        )

    out_path = HERE / "probe_static_vs_dynamic_summary.json"
    out_path.write_text(json.dumps({
        "support_decompositions": decomp_records,
        "n_r11_c_total": len(r11_c),
        "r11_max_L2_c": r11_c[0]["L2_c"],
        "r11_deep_results": r11_results,
        "elapsed_s": round(time.time() - t0, 2),
    }, indent=2))
    print(f"\nSaved: {out_path} ({time.time()-t0:.1f}s)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
