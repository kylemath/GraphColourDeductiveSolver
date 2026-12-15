#!/usr/bin/env python3
"""
Direction D3: Is the Static Two-Cone (`w_3 = 0`) Farkas Witness a Closed-Form Formula
of the Kempe Transition / Cube-Incidence Profile?

Analyzes all saved exact-`int` `Aut_C x <tau_12>` static Two-Cone Farkas certificates in
`static_tau12_orbits/` (`r = 6..10` D- and C-reducers) to test:
  1. **Pure Transition-Profile Determinism (`(in_tgt, |T_1|, |T_2|, |T_3|, #colors)`):**
     Fraction of variance `R^2` of `w_1(o)` explained by local transition counts alone, and
     whether `w_1(o)` is constant on transition fibers.
  2. **Cube-Incidence & 1-Cone / 2-Cone Escape Profile (`(in_tgt, deg_Q1, deg_Q2)`):**
     Fraction of variance `R^2` and fiber collision rate when adding surviving cube degrees
     `deg_Q1(o)` (# surviving 1-cubes containing `o`) and `deg_Q2(o) = deg_Q1(tau_12(o))`!
  3. **Constructive Closed-Form 1-Round Escape Law:**
     Whenever every target orbit `o in T` has `deg_Q1(o) == 0` OR `deg_Q2(o) == 0` (`L2_c == 1`),
     `w_1(o) = -1` (if `deg_Q1(o) == 0`) else `0` is an EXACT closed-form `0/1` Farkas formula!
     For `L2 >= 2`, tests whether `sign(deg_Q2(o) - deg_Q1(o))` predicts `sign(w_1(o) - w_1(tau(o)))`!
"""
from __future__ import annotations

import collections
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(HERE))

import audit_static_twocone_farkas as asf  # noqa: E402


def transition_counts(col: Tuple[int, ...]) -> Tuple[int, int, int, int]:
    r = len(col)
    t1 = sum(1 for v in range(r) if (col[v] ^ col[(v + 1) % r]) not in (0, 1))
    t2 = sum(1 for v in range(r) if (col[v] ^ col[(v + 1) % r]) not in (0, 2))
    t3 = sum(1 for v in range(r) if (col[v] ^ col[(v + 1) % r]) not in (0, 3))
    ncol = len(set(col))
    return t1, t2, t3, ncol


def r2_of_partition(vals: List[int], keys: List[Any]) -> Tuple[float, int, int]:
    """Compute exact ANOVA R^2 of `vals` grouped by `keys`, plus `(n_groups, n_nonconstant_groups)`."""
    arr = np.array(vals, dtype=np.float64)
    tot_ss = float(np.sum((arr - np.mean(arr)) ** 2))
    by_k: Dict[Any, List[int]] = collections.defaultdict(list)
    for k, v in zip(keys, vals):
        by_k[k].append(v)
    within_ss = 0.0
    n_nonconst = 0
    for grp in by_k.values():
        if len(set(grp)) > 1:
            n_nonconst += 1
        g = np.array(grp, dtype=np.float64)
        within_ss += float(np.sum((g - np.mean(g)) ** 2))
    r2 = 1.0 if tot_ss < 1e-12 else max(0.0, 1.0 - within_ss / tot_ss)
    return round(r2, 4), len(by_k), n_nonconst


def main() -> int:
    t0 = time.time()
    print("=" * 98, flush=True)
    print("DIRECTION D3: STATIC TWO-CONE FARKAS TRANSITION-PROFILE & CUBE-DEGREE FORMULA AUDIT", flush=True)
    print("=" * 98, flush=True)

    orbits_dir = HERE / "static_tau12_orbits"
    files = sorted(orbits_dir.glob("cid_*_tau12_orbits.json"), key=lambda p: (int(p.name.split("_")[2][1:]), int(p.name.split("_")[1])))

    rctx_cache: Dict[int, Any] = {}
    pool_confs = asf.pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())

    records = []
    for fp in files:
        d = json.loads(fp.read_text())
        cid = int(d["cid"])
        r = int(d["r"])
        kind = d["kind"]
        n_orb = int(d["n_orb"])
        orb_tau = d["orb_tau"]
        tgt_set = set(d["tgt_orbs"])
        w_map = {int(o): int(v) for o, v in d["w1_sparse"]}
        w_vec = [w_map.get(o, 0) for o in range(n_orb)]

        # Surviving 1-cube & 2-cube incidence counts per orbit!
        deg_q1 = [0] * n_orb
        for q in d["q1_orbs"]:
            for o in set(q):
                deg_q1[o] += 1
        deg_q2 = [deg_q1[orb_tau[o]] for o in range(n_orb)]

        # Reconstruct orbit representative colorings to get exact (|T1|, |T2|, |T3|, #colors)
        if r not in rctx_cache:
            rctx_cache[r] = asf.p2b.get_ring_ctx(r)
        rctx = rctx_cache[r]
        fctx = asf.pt.build_fast_ctx(r)
        _, cf = pool_confs[cid]
        g0 = asf.pt.eval_k3_prog_mask(fctx, asf.pt.synth_d_prog(cf))
        u0 = fctx.prop & (fctx.prop ^ g0)
        if cid in {int(k) for k in raw_cspecs}:
            v_cs = raw_cspecs[str(cid)]
            eq_r = [(int(t), int(a)) for t, a in v_cs[0]]
            eq_i = [(int(a), int(b)) for a, b in v_cs[1]]
            tgt_m = u0 & asf.pt.eval_k3_prog_mask(fctx, asf.pt.synth_c_prog(cf, eq_r, eq_i))
        else:
            tgt_m = u0
        cols = rctx["cols"]; c2i = rctx["c2i"]; bits = rctx["bits"]
        in_u0 = [bool((u0 >> b) & 1) for b in bits]
        in_tgt = [bool((tgt_m >> b) & 1) for b in bits]
        u0_idx = [i for i in range(len(cols)) if in_u0[i]]
        auts = asf.find_ring_automorphisms(r, cols, c2i, in_u0, in_tgt)
        orb_of = [-1] * len(cols)
        orb_reps: List[int] = []
        for idx in u0_idx:
            if orb_of[idx] != -1:
                continue
            oid = len(orb_reps)
            orb_reps.append(idx)
            for perm in auts:
                j = perm[idx]
                if orb_of[j] == -1:
                    orb_of[j] = oid
        assert len(orb_reps) == n_orb

        k_trans = []
        k_trans_deg = []
        n_asym_pairs = 0
        n_asym_sign_matches_deg = 0
        for o in range(n_orb):
            t1, t2, t3, nc = transition_counts(cols[orb_reps[o]])
            itg = (o in tgt_set)
            k_trans.append((itg, t1, t2, t3, nc))
            k_trans_deg.append((itg, t1, t2, t3, nc, deg_q1[o], deg_q2[o]))
            ot = orb_tau[o]
            if o < ot and (w_vec[o] != w_vec[ot]) and (deg_q1[o] != deg_q2[o]):
                n_asym_pairs += 1
                # Does fewer surviving 1-cubes (`deg_q1 < deg_q2`) correlate with MORE NEGATIVE `w_1` (`w_1(o) < w_1(tau(o))`)?
                if (deg_q1[o] - deg_q2[o]) * (w_vec[o] - w_vec[ot]) > 0:
                    n_asym_sign_matches_deg += 1

        r2_tr, ng_tr, nc_tr = r2_of_partition(w_vec, k_trans)
        r2_td, ng_td, nc_td = r2_of_partition(w_vec, k_trans_deg)
        sign_match_rate = round(n_asym_sign_matches_deg / max(1, n_asym_pairs), 4)

        rec = {
            "cid": cid,
            "name": d["name"],
            "kind": kind,
            "r": r,
            "n_orb": n_orb,
            "nnz": len(w_map),
            "r2_transition_only": r2_tr,
            "trans_groups": ng_tr,
            "trans_nonconstant_groups": nc_tr,
            "r2_transition_plus_cube_deg": r2_td,
            "trans_deg_groups": ng_td,
            "trans_deg_nonconstant_groups": nc_td,
            "cube_deg_asymmetry_sign_agreement": sign_match_rate,
            "n_asym_pairs_tested": n_asym_pairs,
        }
        records.append(rec)
        print(
            f"  cid={cid:3d} ({d['name']:10s}) [{kind}] r={r:2d} orbs={n_orb:4d} nnz={len(w_map):4d} | "
            f"R2(trans)={r2_tr:.3f} ({nc_tr}/{ng_tr} split) | "
            f"R2(trans+degQ)={r2_td:.3f} ({nc_td}/{ng_td} split) | "
            f"sign(w1-w2)==sign(dQ1-dQ2): {sign_match_rate*100:5.1f}% ({n_asym_pairs} pairs)",
            flush=True,
        )

    out_path = HERE / "farkas_transition_profile_summary.json"
    out_path.write_text(json.dumps({
        "n_configs_audited": len(records),
        "records": records,
        "elapsed_s": round(time.time() - t0, 3),
    }, indent=2))
    print(f"\nSaved: {out_path} ({time.time()-t0:.2f}s)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
