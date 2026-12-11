#!/usr/bin/env python3
"""
Fast (`~0.3s` per LP after caching pure 1-ring surviving words!) Exact `H U B` Capacity Test
with FREE Antisymmetric 1-Ring 3-Gram `phi_base(u, v; p, x)` on `(B, I)` Edges!

On `(B, I)` edge `(u in B, v in I)` with flanking `(p, x)`:
  - `phi_I(v -> u) >= phi_base(v -> u; p, x) - B_E(u, v)`
  - `u in B` absorbs `-phi_base(v -> u; p, x) + B_E(u, v)`
where `phi_base` is EXACTLY antisymmetric (`phi_base(v->u; p, x) = -phi_base(u->v; p, x)`),
so on `(I, I)` edges `phi_base` adds ZERO waste!

Also adds:
  - `Phi_H(u, v; p, x)` free antisymmetric 1-ring 3-gram on `(H, H)` & `(H, B)`
  - `Phi_BB(u, v; p, x)` free antisymmetric 1-ring 3-gram on `(B, B)`
  - Optional: `I`-compatibility check directly against ALL `144,479` `U_144k` tiles (or `464` Farkas tiles)
    using `phi_base` alone to see how close `phi_base` is to closing `I`!
"""
from __future__ import annotations

import json
import sys
import time
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
SURV_CACHE = EXP / "surv_1ring_5678.json"


def load_or_build_surv():
    if SURV_CACHE.exists():
        raw = json.loads(SURV_CACHE.read_text())
        return {int(k): v for k, v in raw.items()}
    t0 = time.time()
    surv = {}
    for d in (5, 6, 7, 8):
        ws = [lk for lk in gfp.gen_expected_words(d) if (d == 8 or max(lk) >= 8)]
        q = [(i, d, list(lk), []) for i, lk in enumerate(ws)]
        res = lp.query_matcher_stage(BANK_TXT, q, -1, 4)
        surv[d] = [lk for i, lk in enumerate(ws) if not any(len(rq) == 0 for rq in res.get(i, []))]
        print(f"  built surv[{d}] = {len(surv[d])} [{time.time()-t0:.1f}s]", flush=True)
    SURV_CACHE.write_text(json.dumps({str(k): v for k, v in surv.items()}))
    return surv


def main():
    t0 = time.time()
    surv = load_or_build_surv()
    print(f"Loaded surv: { {d: len(v) for d, v in surv.items()} } [{time.time()-t0:.1f}s]", flush=True)

    # Also load ALL 1-ring surviving {5,6,7} words from U_144k (distinct canonical 1-ring words!)
    i_1rings = defaultdict(set)
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        d = int(p[1]); w = tuple(int(c) for c in p[2])
        wr = w[::-1]
        cw = min([w[r:]+w[:r] for r in range(d)] + [wr[r:]+wr[:r] for r in range(d)])
        i_1rings[d].add(cw)
    i_words = [(d, list(w)) for d in (5, 6, 7) for w in sorted(i_1rings[d])]
    print(f"Loaded distinct U_144k 1-ring words: { {d: len(i_1rings[d]) for d in (5,6,7)} } (total {len(i_words)})", flush=True)

    # Variable table:
    #   - Phi_H(u < v, p <= x) on (H, H) and (H, B)
    #   - Phi_BB(u < v, p <= x) on (B, B)
    #   - phi_base(u < v, p <= x) on (B, I) and (I, I)  (only u,v,p,x in {5,6,7}, u < v -> 18 vars!)
    var_id = {}
    def get_var(cls, u, v, p, x):
        if u == v:
            return None, 0.0
        a, b = min(p, x), max(p, x)
        if u < v:
            return var_id.setdefault((cls, u, v, a, b), len(var_id)), +1.0
        else:
            return var_id.setdefault((cls, v, u, a, b), len(var_id)), -1.0

    for d in (5, 6, 7, 8):
        for lk in surv[d]:
            for i in range(d):
                u = d; v = lk[i]; p = lk[(i - 1) % d]; x = lk[(i + 1) % d]
                if u >= 8 or v >= 8: get_var("H", u, v, p, x)
                else: get_var("BB", u, v, p, x)
    for v in (5, 6, 7, 8):
        for p in (5, 6, 7, 8, 9):
            for x in range(p, 10):
                get_var("H", 9, v, p, x)
    for u in (5, 6, 7):
        for v in range(u + 1, 8):
            for p in (5, 6, 7):
                for x in range(p, 8):
                    get_var("BI", u, v, p, x)

    n_e = len(var_id)
    n_bi = sum(1 for k in var_id if k[0] == "BI")
    print(f"Total antisym 1-ring vars: {n_e} (of which phi_base BI = {n_bi})", flush=True)

    # Pre-enumerate (B-word, exact I-mask) instances
    b_inst = []
    for d in (5, 6, 7):
        for lk in surv[d]:
            amb = [i for i in range(d) if lk[i] <= 7 and lk[(i - 1) % d] <= 7 and lk[(i + 1) % d] <= 7]
            for mask in range(1 << len(amb)):
                is_I = [False] * d
                for bit, pos in enumerate(amb):
                    if (mask >> bit) & 1: is_I[pos] = True
                b_inst.append((d, lk, is_I))

    def run_lp(title, cap9=0.590, include_I_1rings=False, I_margin=0.05, mode="min_t", bbi_split="small_deg",
               be_val=0.0, bf_by_d=None, b7_zero=False):
        """
        mode:
          'min_t': minimize max charge t across d=8 and B (with given be_val, bf_by_d)
          'max_M': maximize single seam margin M where B_E = M and B_F = M (or B_F_7=0 if b7_zero) subject to q <= -0.002!
          'max_BF': fixed be_val, maximize B_F (uniform or B_F_7=0 if b7_zero) subject to q <= -0.002!
        If include_I_1rings=True: ALSO require every U_144k 1-ring word under `phi_base` alone to have
          `6 - d + sum phi_base <= I_margin` (so `phi_base` is close to closing I!).
        """
        if bf_by_d is None: bf_by_d = {5: 0.0, 6: 0.0, 7: 0.0}
        col_x = n_e
        nvars = n_e + 1
        Ri, Rj, Rv, Rb = [], [], [], []
        meta = []
        row = 0

        # d = 8
        for lk in surv[8]:
            acc = defaultdict(float)
            for i in range(8):
                c, sgn = get_var("H", 8, lk[i], lk[(i - 1) % 8], lk[(i + 1) % 8])
                if c is not None: acc[c] += sgn
            if mode == "min_t":
                acc[col_x] -= 1.0; rhs = 2.0
            else:
                rhs = 2.0 - 0.002
            for col, val in acc.items():
                if abs(val) > 1e-12: Ri.append(row); Rj.append(col); Rv.append(val)
            Rb.append(rhs); meta.append(("d8", 8, lk, None)); row += 1

        # cap9 on 9+
        for v in (5, 6, 7, 8):
            for p in (5, 6, 7, 8, 9):
                for x in range(p, 10):
                    c, sgn = get_var("H", 9, v, p, x)
                    if c is not None:
                        Ri.append(row); Rj.append(c); Rv.append(sgn)
                        Rb.append(cap9); meta.append(("cap9", 9, (v, p, x), None)); row += 1

        # Optional I 1-rings: 6 - d + sum phi_base <= I_margin!
        if include_I_1rings:
            for d, lk in i_words:
                acc = defaultdict(float)
                for i in range(d):
                    c, sgn = get_var("BI", d, lk[i], lk[(i - 1) % d], lk[(i + 1) % d])
                    if c is not None: acc[c] += sgn
                for col, val in acc.items():
                    if abs(val) > 1e-12: Ri.append(row); Rj.append(col); Rv.append(val)
                Rb.append(I_margin - (6.0 - d))
                meta.append(("I1r", d, lk, None)); row += 1

        # B instances
        for d, lk, is_I in b_inst:
            acc = defaultdict(float)
            n_bi_spokes = 0
            f_wt = 0.0
            for i in range(d):
                u = d; v = lk[i]; p = lk[(i - 1) % d]; x = lk[(i + 1) % d]
                if v >= 8:
                    c, sgn = get_var("H", u, v, p, x)
                    if c is not None: acc[c] += sgn
                elif not is_I[i]:
                    c, sgn = get_var("BB", u, v, p, x)
                    if c is not None: acc[c] += sgn
                else:
                    # (B, I) edge: u gets phi_base(u <- v; p, x) + B_E
                    c, sgn = get_var("BI", u, v, p, x)
                    if c is not None: acc[c] += sgn
                    n_bi_spokes += 1
            for i in range(d):
                v = lk[i]; w = lk[(i + 1) % d]
                vi = is_I[i]; wi = is_I[(i + 1) % d]
                if vi and wi:
                    f_wt += 2.0
                elif vi or wi:
                    b_deg = w if vi else v
                    if b_deg <= 7:
                        wt = (1.0 if d < b_deg else (0.0 if d > b_deg else 0.5)) if bbi_split == "small_deg" else 0.5
                        f_wt += wt
            if b7_zero and d == 7:
                f_wt = 0.0

            const_add = n_bi_spokes * be_val + f_wt * bf_by_d[d]
            if mode == "min_t":
                acc[col_x] -= 1.0
                rhs = -(6.0 - d + const_add)
            elif mode == "max_M":
                if n_bi_spokes + f_wt > 0:
                    acc[col_x] += (n_bi_spokes + f_wt)
                rhs = -(6.0 - d) - 0.002
            elif mode == "max_BF":
                if f_wt > 0:
                    acc[col_x] += f_wt
                rhs = -(6.0 - d + n_bi_spokes * be_val) - 0.002

            for col, val in acc.items():
                if abs(val) > 1e-12: Ri.append(row); Rj.append(col); Rv.append(val)
            Rb.append(rhs); meta.append(("B", d, lk, is_I)); row += 1

        A = coo_matrix((Rv, (Ri, Rj)), shape=(row, nvars)).tocsc()
        b = np.array(Rb, dtype=np.float64)
        c = np.zeros(nvars)
        if mode == "min_t":
            c[col_x] = 1.0
            bnds = [(-1.5, 1.5)] * n_e + [(None, None)]
        else:
            c[col_x] = -1.0
            bnds = [(-1.5, 1.5)] * n_e + [(0.0, 0.5)]

        ts = time.time()
        res = linprog(c, A_ub=A, b_ub=b, bounds=bnds, method="highs")
        dt = time.time() - ts
        if res.status == 0:
            val = float(res.x[col_x])
            lbl = "t*" if mode == "min_t" else ("MAX (B_E=B_F)" if mode == "max_M" else "MAX B_F")
            print(f"\n[{title}] OPTIMAL in {dt:.2f}s | {lbl} = {val:+.6f}", flush=True)
            if mode != "min_t" or val <= 0:
                # Print learned phi_base!
                bi_items = sorted([(k, res.x[cid]) for k, cid in var_id.items() if k[0] == "BI"])
                print("  Learned phi_base (charge u receives from v, u < v; negative means u sends to v):")
                for (_, u, v, a, b_), vval in bi_items:
                    print(f"    ({u}<-{v}; {a},{b_}): {vval:+.4f}", end="")
                    if (a, b_) == (7, 7): print()
                print()
            else:
                marg = res.ineqlin.marginals
                tight = [(abs(marg[i]), meta[i]) for i in range(len(meta)) if abs(marg[i]) > 1e-4]
                tight.sort(reverse=True)
                print(f"  Tight Farkas witness ({len(tight)} rows, top 10):")
                for mv, (kind, dd, lk, mask) in tight[:10]:
                    ms = "".join("I" if x else "B" for x in mask) if mask else ""
                    print(f"    dual={mv:.4f} {kind:4s} d={dd} lk={lk} {ms}")
        else:
            print(f"\n[{title}] status={res.status} ({res.message}) in {dt:.2f}s", flush=True)
        return res

    # Test 1: Pure H U B with free phi_base (no I constraints yet)
    run_lp("A1. H U B ONLY, cap9=0.330, min_t (B_E=0, B_F=0)", cap9=0.330, include_I_1rings=False, mode="min_t")
    run_lp("A2. H U B ONLY, cap9=0.590, min_t (B_E=0, B_F=0)", cap9=0.590, include_I_1rings=False, mode="min_t")
    run_lp("A3. H U B ONLY, cap9=0.590, MAX(B_E=B_F) uniform", cap9=0.590, include_I_1rings=False, mode="max_M")
    run_lp("A4. H U B ONLY, cap9=0.590, MAX(B_E=B_F) with B_F_7=0", cap9=0.590, include_I_1rings=False, mode="max_M", b7_zero=True)

    # Test 2: H U B + U_144k 1-ring compatibility (I_margin = 0.08, 0.15, 0.25)!
    for im in (0.10, 0.20, 0.30):
        run_lp(f"B. H U B + I_1rings(<=+{im:.2f}), cap9=0.590, min_t (B_E=B_F=0)", cap9=0.590, include_I_1rings=True, I_margin=im, mode="min_t")
        run_lp(f"B. H U B + I_1rings(<=+{im:.2f}), cap9=0.590, MAX(B_E=B_F) uniform", cap9=0.590, include_I_1rings=True, I_margin=im, mode="max_M")
        run_lp(f"B. H U B + I_1rings(<=+{im:.2f}), cap9=0.590, MAX(B_E=B_F) B_F_7=0", cap9=0.590, include_I_1rings=True, I_margin=im, mode="max_M", b7_zero=True)

    # Also check how small I_margin can get on U_144k 1-rings alone!
    run_lp("C. H U B + I_1rings(<=+0.30), cap9=0.330, MAX(B_E=B_F) uniform", cap9=0.330, include_I_1rings=True, I_margin=0.30, mode="max_M")


if __name__ == "__main__":
    main()
