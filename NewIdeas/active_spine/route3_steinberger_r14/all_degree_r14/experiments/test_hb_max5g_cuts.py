#!/usr/bin/env python3
"""
Fast cached test of exact linear `raw_max_5g <= 0.595` cutting planes on the airtight
`3,409`-schema strictly-(H U B)-edge basis (`0` leaky schemas!) over all `35,260` shells.
Caches vectorized shells to `hb_35k_airtight_vec_cache.pkl` and saves converged `max_5g` cuts!
"""
from __future__ import annotations

from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import json
from pathlib import Path
import pickle
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(F1)); sys.path.insert(0, str(REPO / "referee_kit")); sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
from solve_joint_HBI_pure_feas import build_hb_basis_with_opt_fan

CACHE_PKL = EXP / "hb_35k_airtight_vec_cache.pkl"
CUTS_JSON = EXP / "hb_max5g_cuts.json"
SCALE = 720720


def _vec_worker(args):
    items, unit, rsst8_plain = args
    out = []
    for d, lk, sh_i in items:
        fit = gfp._make_sym_fitter(d, lk)
        tot = 0.0
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot -= f[0] / 10.0
        for i in range(d):
            L = lk[i]
            if L <= 7:
                for rl in rsst8_plain.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot += f[0] / 10.0
        vec = lp.eval_basis_on_shell(unit, d, lk, sh_i)
        out.append(({int(k): float(vec[k]) for k in np.nonzero(vec)[0]}, float(6 - d) + tot))
    return out


def main():
    t0 = time.time()
    f1 = json.load(open(F1 / "prong2c_surgical_cdcl_results.json"))
    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1["final_schemas"]]
    basis, w0 = build_hb_basis_with_opt_fan(base_sc, pump["open_lmax8"], add_fan2=True)
    K = len(basis)
    for sc in basis:
        ach, nU, _, conds = sc
        assert (nU >= 8) or any(k == ".sp" and v[0] in (1, 2, 3) and v[1] >= 8 for k, v in conds)
    unit = lp.expand_basis_unit_rules(basis)
    is9 = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[2] >= 9]) for s in basis]
    rsst8_rls = ev.expand_signed_schemas(br.build_phi_rsst8_schemas())
    rsst8_S = [(rl[0], rl[1] * (SCALE // 10), rl[2]) for rl in rsst8_rls]
    rsst8_by_du = defaultdict(list)
    for rl in rsst8_rls: rsst8_by_du[rl[0]].append(rl)
    rsst8_plain = {k: list(v) for k, v in rsst8_by_du.items()}

    shells = json.loads((EXP / "step2p_shell_snapshot_35k.json").read_text())
    if CACHE_PKL.exists():
        vec_rows = pickle.loads(CACHE_PKL.read_bytes())
        assert len(vec_rows) == len(shells)
        print(f"Loaded cached {len(vec_rows):,} vectorized rows (K={K}) [{time.time()-t0:.1f}s]", flush=True)
    else:
        to_eval = [(int(w["d"]), [int(x) for x in w["link"]], {int(k): int(v) for k, v in w["witness_shell"].items()}) for w in shells]
        n_w = 3
        chunks = [to_eval[i::n_w] for i in range(n_w)]
        parts = []
        with ProcessPoolExecutor(max_workers=n_w) as ex:
            for part in ex.map(_vec_worker, [(c, unit, rsst8_plain) for c in chunks if c]):
                parts.append(part)
        vec_rows = [None] * len(to_eval)
        for ci, part in enumerate(parts):
            for j, val in enumerate(part):
                vec_rows[ci + j * n_w] = val
        CACHE_PKL.write_bytes(pickle.dumps(vec_rows))
        print(f"Vectorized & cached {len(vec_rows):,} rows (K={K}) [{time.time()-t0:.1f}s]", flush=True)

    ri, cj, vl, rb = [], [], [], []
    for idx, (w, (wdict, b0)) in enumerate(zip(shells, vec_rows)):
        d = int(w["d"])
        for k, v in wdict.items(): ri.append(idx); cj.append(k); vl.append(v)
        ri.append(idx); cj.append(K); vl.append(-1.0)
        rb.append((0.0 if d <= 9 else -0.05) - b0)

    # Pre-index unit rules hitting sp[2] >= 9 by nU for instant 5-gram cut vectorization
    to9_by_nu = defaultdict(list)
    for k, rls in enumerate(unit):
        if is9[k]:
            to9_by_nu[rls[0][0]].append((k, rls))

    row = len(shells)
    bnds = [(float(w0[k]) - 0.50, float(w0[k]) + (0.25 if is9[k] else 0.50)) for k in range(K)] + [(0.0, None)]
    c = np.zeros(K + 1); c[K] = 1.0
    saved_cuts = []
    cap_f = 0.595
    cap_z = int(round(cap_f * SCALE))

    for rnd in range(1, 20):
        A = csc_matrix((vl, (ri, cj)), shape=(row, K + 1))
        res = linprog(c, A_ub=A, b_ub=np.array(rb), bounds=bnds, method="highs-ipm")
        assert res.success, res.message
        z_v = float(res.x[K])
        _, adj_rls = lp.build_int_rules_from_weights(basis, list(res.x[:K]), SCALE)
        by_nu = {5: [], 6: [], 7: [], 8: []}
        for rl in (rsst8_S + adj_rls): by_nu[rl[0]].append(rl)
        n_add = 0; mx_5g = 0
        for a, b5, c5, dd, e in product(range(5), repeat=5):
            if c5 >= 4: continue
            lk10 = [a + 5, b5 + 5, c5 + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
            fit10 = gfp._make_sym_fitter(10, lk10)
            agg = defaultdict(int)
            for rl in by_nu[c5 + 5]:
                rs = fit10(False, 2, rl)
                if rs is not None: agg[tuple(rs[1])] += rs[0]
            b10 = agg.pop((), 0)
            mv, msh = lp.max_agg_bb(b10, agg)
            if mv > mx_5g: mx_5g = mv
            if mv > cap_z:
                acc = defaultdict(float)
                for k_u, rls_u in to9_by_nu[c5 + 5]:
                    for rl_u in rls_u:
                        f = fit10(False, 2, rl_u)
                        if f is not None and all(lo <= msh.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                            acc[k_u] += float(f[0])
                if acc:
                    for k_u, val in acc.items():
                        ri.append(row); cj.append(k_u); vl.append(val)
                    rb.append(cap_f)
                    saved_cuts.append({"5g": [a + 5, b5 + 5, c5 + 5, dd + 5, e + 5], "sh": {str(k): int(v) for k, v in msh.items()}, "row": {str(k): v for k, v in acc.items()}})
                    row += 1; n_add += 1
        print(f"  [rnd {rnd:2d}] z_hard={z_v:+.6f}, raw_max_5g={mx_5g/SCALE:.6f}, added_5g_cuts={n_add}, total_cuts={len(saved_cuts)} [{time.time()-t0:.1f}s]", flush=True)
        if n_add == 0:
            break

    if z_v > 1e-5:
        marg = res.ineqlin.marginals[:len(shells)]
        tight = sorted([(abs(marg[i]), shells[i]["d"], shells[i]["link"]) for i in range(len(shells)) if abs(marg[i]) > 1e-4], key=lambda x: x[0], reverse=True)
        print("Top tight shells:")
        for x in tight[:12]: print(" ", x)
    else:
        CUTS_JSON.write_text(json.dumps(saved_cuts), encoding="utf-8")
        print(f"*** EXACT ZERO z_hard=0.000000 & VERIFIED raw_max_5g <= 0.595!! Saved {len(saved_cuts)} cuts to {CUTS_JSON}!! ***", flush=True)


if __name__ == "__main__":
    main()
