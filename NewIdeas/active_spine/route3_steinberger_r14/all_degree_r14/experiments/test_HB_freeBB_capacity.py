#!/usr/bin/env python3
"""
Exact 1-Ring (H, B, I) Capacity Audit on H U B with FREE (B, B) and FREE (H, B)/(H, H) Edges!

Every vertex is partitioned purely by 1-hop degree:
  H = {deg >= 8},  B = {deg in {5,6,7}, lmax >= 8},  I = {deg in {5,6,7}, lmax <= 7}.

Crucial insight:
  - Edges (H, H), (H, B), and (B, B) NEVER touch I!
  - Therefore Phi_HH, Phi_HB, AND Phi_BB are 100% FREE antisymmetric 1-ring 3-gram rules!
  - On any B-word (d in {5,6,7}, lmax >= 8), at least one neighbor w_k >= 8 is in H,
    so w_{k-1} and w_{k+1} are GUARANTEED in H U B (never in I).
    At most d - 3 <= 4 remaining neighbors can be in I -> at most 2^4 = 16 exact
    (B vs I) mask assignments per surviving B-word!
  - On a (B, I) edge (u in B, v in I), u receives beta(u, v; p, x, fpu_c, fxu_c).
  - On a (B, I, I) face (u in B, v in I, w in I), u receives g_face(u; v, w) + g_face(u; w, v).
  - On a (B, B, I) face (u in B, v in B, w in I), u and v split g_face_BBI (can split
    asymmetrically by degree: e.g., put 100% on smaller degree, 50/50 on equal degree!).

Tests in ~15 seconds:
  1. Pure 1-ring survival count for d=5,6,7 (B-words) and d=8 (and d=9!).
  2. Exact H U B LP with FREE 1-ring Phi_H + FREE 1-ring Phi_BB under:
     (a) ACTUAL phase11_om0_minseam_exact_int.npz exact beta(u,v,p,x,fpu_c,fxu_c) + exact gamma!
     (b) ACTUAL phase11_om0 beta + uniform B_F sweep (find exact max absorbable B_F!).
     (c) ACTUAL phase11_om0 beta + asymmetric B_F (B_F_7 = 0, free B_F_5, B_F_6!).
     (d) RSST-8 beta (upper envelope of -phi_rsst8 over t0, r) + max absorbable B_F & (B_F_5, B_F_6, B_F_7)!
"""
from __future__ import annotations

import itertools
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"


def f_out8(u, v, p, x, t1, q, t0, r):
    s = 0.0
    if u == 5:
        if v >= 6: s += 0.2
        if v >= 7:
            if p == 5: s += 0.1
            if x == 5: s += 0.1
        if v >= 6:
            if t0 == 5 and p in (5, 6): s += 0.1
            if r == 5 and x in (5, 6): s += 0.1
    elif u == 6:
        if v >= 7:
            if p == 5: s += 0.1
            if x == 5: s += 0.1
        if v >= 6:
            if t0 == 5 and p in (5, 6): s += 0.1
            if r == 5 and x in (5, 6): s += 0.1
    elif u == 7 and v >= 7:
        if t0 == 5 and p == 5 and x == 5 and r == 5: s += 0.1
        if t0 == 5 and p == 5 and x == 5 and r >= 6: s += 0.1
        if r == 5 and x == 5 and p == 5 and t0 >= 6: s += 0.1
        if t0 == 5 and p in (5, 6): s += 0.1
        if r == 5 and x in (5, 6): s += 0.1
    return s


def phi_rsst8_val(v, u, p, x, t1, q, t0, r):
    # phi_I(v -> u) where v in I, u in B
    return f_out8(u, v, x, p, r, t0, q, t1) - f_out8(v, u, p, x, t1, q, t0, r)


def build_rsst8_beta():
    """Exact worst-case (max over t1,q,t0,r in {5,6,7}) of -phi_rsst8(v -> u) for (u,v,p,x)."""
    beta = {}
    for u in (5, 6, 7):
        for v in (5, 6, 7):
            for p in (5, 6, 7):
                for x in (5, 6, 7):
                    mx = -1e9
                    for t1, q, t0, r in itertools.product((5, 6, 7), repeat=4):
                        val = -phi_rsst8_val(v, u, p, x, t1, q, t0, r)
                        if val > mx:
                            mx = val
                    beta[(u, v, min(p, x), max(p, x))] = mx
    return beta


def load_p11_beta_and_gamma():
    """Load exact worst-case beta(u, v, p, x, fpu_c, fxu_c) and gamma(u; v, w) from phase11_om0."""
    cert = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S = float(cert["scale"])
    s_keys = cert["s_keys"]
    phi = cert["phi"] / S

    # spoke10(v -> u) = (v, u, p, x, t1, q, t0, r, fpu, fxu)
    # Mirror of (v, u, p, x, t1, q, t0, r, fpu, fxu) is (v, u, x, p, r, t0, q, t1, fxu, fpu)
    # So canonical key for (u, v, p, x, fpu, fxu) is min((p, fpu, x, fxu), (x, fxu, p, fpu))
    beta6 = defaultdict(lambda: -1e9)
    beta4 = defaultdict(lambda: -1e9)
    for k, val in zip(s_keys, phi):
        v, u, p, x, t1, q, t0, r, fpu, fxu = [int(z) for z in k]
        neg_val = -float(val)
        k6 = (u, v) + min((p, fpu, x, fxu), (x, fxu, p, fpu))
        if neg_val > beta6[k6]:
            beta6[k6] = neg_val
        k4 = (u, v, min(p, x), max(p, x))
        if neg_val > beta4[k4]:
            beta4[k4] = neg_val

    # Corner negative lower bounds: for corner (a=v; b=u, c=w), u absorbs -al(v; u, w)
    gamma = defaultdict(float)  # gamma[(u, v, w)] = max(0, -min al(v; u, w))
    for kk, vk in [("a5_keys", "al5"), ("a6_keys", "al6"), ("a7_keys", "al7"), ("p_keys", "psi")]:
        for k, val in zip(cert[kk], cert[vk] / S):
            a, b, c = int(k[0]), int(k[1]), int(k[2])
            neg = max(0.0, -float(val))
            # a is the I-vertex, {b, c} are the other two vertices on the face
            if neg > gamma[(b, a, c)]:
                gamma[(b, a, c)] = neg
            if neg > gamma[(c, a, b)]:
                gamma[(c, a, b)] = neg
    return dict(beta6), dict(beta4), dict(gamma)


def main():
    t0 = time.time()
    print("=== EXACT 1-RING (H, B, I) CAPACITY AUDIT: FREE Phi_BB + FREE Phi_H ===", flush=True)

    # 1. Filter pure 1-ring surviving words for d=5, 6, 7 (B-words) and d=8 (H-words)!
    surv = {}
    for d in (5, 6, 7, 8):
        ws = [lk for lk in gfp.gen_expected_words(d) if (d == 8 or max(lk) >= 8)]
        # Query pure 1-ring matcher (empty var_req => ONLY 1-ring configs, 100% sound!)
        q = [(i, d, list(lk), []) for i, lk in enumerate(ws)]
        res = lp.query_matcher_stage(BANK_TXT, q, -1, 4)
        # Word is killed iff res contains an empty requirement tuple ()
        alive = [lk for i, lk in enumerate(ws) if not any(len(rq) == 0 for rq in res.get(i, []))]
        surv[d] = alive
        print(f"  d={d}: {len(ws):6d} raw -> {len(alive):6d} pure 1-ring surviving [{time.time()-t0:.1f}s]", flush=True)

    # Check if W1, W2, W3 are in surv[7]
    for name, w in [("W1", [5,6,5,6,5,7,8]), ("W2", [5,6,7,8,7,5,7]), ("W3", [5,7,5,7,7,5,8])]:
        cw = min([w[r:]+w[:r] for r in range(7)] + [w[::-1][r:]+w[::-1][:r] for r in range(7)])
        print(f"    {name}={w} in surv[7]? {list(cw) in surv[7] or tuple(cw) in [tuple(x) for x in surv[7]]}")

    # 2. Define canonical antisymmetric 1-ring 3-gram variables!
    # For edge class C in {'H', 'BB'}:
    #   Directed edge (u -> v; p, x) where u, v in {5,6,7,8,9}, p <= x in {5,6,7,8,9}.
    #   (Wait: symmetry swaps (p, x) -> (x, p) via reflection across edge (u, v)!
    #    And reversing edge direction swaps (u, v; p, x) -> (v, u; x, p) = (v, u; p, x) under reflection!)
    #   Therefore, canonical unordered edge key is min((u, v, min(p,x), max(p,x)), (v, u, min(p,x), max(p,x))).
    #   When u == v, antisymmetry forces Phi(u -> u; p, x) == 0 identically!
    #   (Wait: if p != x, wait: reflection across (u, v) swaps (p, x) -> (x, p); rotation by 180 deg
    #    maps (u, v; p, x) -> (v, u; x, p). If u == v and p == x, 180 deg rotation fixes it so Phi = 0.
    #    If u == v and p != x, 180 deg rotation maps (u, u; p, x) -> (u, u; x, p) AND reflection maps
    #    (u, u; p, x) -> (u, u; x, p) => combining both fixes (u, u; p, x) while reversing edge => Phi = 0!
    #    GOOD CATCH: pure 1-ring 3-gram is ALWAYS 0 on equal-degree edges (u == v)!
    #    We can also test 5-gram (adding fpu, fxu) if needed — let's check pure 3-gram FIRST!)

    var_id = {}
    def get_edge_var(cls, u, v, p, x):
        # Returns (col_idx, sign) where charge received by u from v is sign * x[col_idx],
        # and charge received by v from u is -sign * x[col_idx].
        if u == v:
            return None, 0.0
        a, b = min(p, x), max(p, x)
        if u < v:
            key = (cls, u, v, a, b)
            return var_id.setdefault(key, len(var_id)), +1.0
        else:
            key = (cls, v, u, a, b)
            return var_id.setdefault(key, len(var_id)), -1.0

    # Pre-register all variables used on surv[5..8] plus all (v -> 9; a, b)
    for d in (5, 6, 7, 8):
        for lk in surv[d]:
            for i in range(d):
                u = d; v = lk[i]; p = lk[(i - 1) % d]; x = lk[(i + 1) % d]
                if u >= 8 or v >= 8:
                    get_edge_var("H", u, v, p, x)
                else:
                    get_edge_var("BB", u, v, p, x)
    # Also register all (v -> 9; p, x) for 5-gram cap on d >= 9!
    for v in (5, 6, 7, 8):
        for p in (5, 6, 7, 8, 9):
            for x in range(p, 10):
                get_edge_var("H", 9, v, p, x)

    n_edge_vars = len(var_id)
    print(f"  Total antisymmetric 1-ring edge vars (Phi_H + Phi_BB): {n_edge_vars}", flush=True)

    # Build exact 9+ 3-gram cap (uniform spoke <= cap9) AND exact worst-case 5-gram cap on 9+!
    # For a 9+ vertex with link (..., a, b, c, d, e, ...), the spoke at c receives Phi_H(9 <- c; b, d).
    # Notice this is ALREADY a 3-gram! So max charge per spoke on d >= 9 is SIMPLY:
    #   max_{b, c, d} Phi_H(9 <- c; b, d) <= cap9  (for d >= 9 with 0 configs: cap9 < 3/9 = 0.3333!
    #   Or for d >= 10 with 0 configs: cap9 < 4/10 = 0.400; for d >= 15: cap9 < 9/15 = 0.600!)
    # Let's check exact worst-case d=9 cap: 6 - 9 + 9*cap9 <= t => cap9 <= 1/3!
    # Wait: even better, on d=9, a 9-vertex CANNOT have all 9 neighbors = 5 (that's 9-wheel of 5s, reducible?
    # Let's check with exact 3-gram cap9 = 0.330 FIRST, then cap9 = 0.590 + surviving d=9!)

    beta_rsst8 = build_rsst8_beta()
    beta6_p11, beta4_p11, gamma_p11 = load_p11_beta_and_gamma()
    print(f"  Loaded p11 beta6 ({len(beta6_p11)} keys), beta4 ({len(beta4_p11)} keys), rsst8 beta ({len(beta_rsst8)} keys)", flush=True)

    # Pre-enumerate all (B-word, I-mask) pairs!
    b_instances = []
    for d in (5, 6, 7):
        for lk in surv[d]:
            # Neighbors adjacent to any >=8 are FORCED in H U B!
            amb = [i for i in range(d) if lk[i] <= 7 and lk[(i - 1) % d] <= 7 and lk[(i + 1) % d] <= 7]
            # Wait: also deduplicate masks equivalent under symmetry of lk!
            seen_m = set()
            for mask in range(1 << len(amb)):
                is_I = [False] * d
                for bit, pos in enumerate(amb):
                    if (mask >> bit) & 1:
                        is_I[pos] = True
                # Canonicalize (lk, is_I) under dihedral symmetry? Not needed if <= 16, fast enough!
                m_tup = tuple(is_I)
                if m_tup in seen_m:
                    continue
                seen_m.add(m_tup)
                b_instances.append((d, lk, is_I))
    print(f"  Total (B-word, exact I-mask) instances across d=5,6,7: {len(b_instances):,}", flush=True)

    # Helper to solve H U B LP!
    def solve_hb_lp(name, beta_mode, face_mode, cap9=0.330, bbi_split="small_deg", free_beta=False):
        """
        beta_mode: 'p11_6', 'p11_4', 'rsst8', or 'free'
        face_mode:
          ('const', bf5, bf6, bf7) -> every corner of v in I touching u in B has leak bf[u]
          ('p11',) -> exact gamma_p11[(u, v, w)]
          ('max_uniform',) -> maximize uniform B_F (variable!) subject to q <= -0.001
          ('max_B7_zero',) -> B_F_7 = 0, maximize min(B_F_5, B_F_6) subject to q <= -0.001
        """
        # Extra vars:
        # col_obj: t (minimize max charge) OR B_F (maximize face leak absorption)
        # If free_beta: add beta4[(u, v, min(p,x), max(p,x))] vars!
        beta_var = {}
        if free_beta:
            for u in (5, 6, 7):
                for v in (5, 6, 7):
                    for p in (5, 6, 7):
                        for x in range(p, 8):
                            beta_var[(u, v, p, x)] = n_edge_vars + len(beta_var)

        col_extra = n_edge_vars + len(beta_var)
        nvars = col_extra + 1  # col_extra is either t or B_F

        Ri, Rj, Rv, Rb = [], [], [], []
        row_meta = []
        row = 0

        # 1. d = 8 rows (all edges are (H, B) or (H, H) -> Phi_H!)
        for lk in surv[8]:
            acc = defaultdict(float)
            for i in range(8):
                c, sgn = get_edge_var("H", 8, lk[i], lk[(i - 1) % 8], lk[(i + 1) % 8])
                if c is not None:
                    acc[c] += sgn
            if face_mode[0] in ("const", "p11"):
                acc[col_extra] -= 1.0  # <= t
                rhs = -(6.0 - 8.0)     # = +2.0
            else:
                rhs = -(6.0 - 8.0) - 0.001  # q <= -0.001
            for col, val in acc.items():
                if abs(val) > 1e-12:
                    Ri.append(row); Rj.append(col); Rv.append(val)
            Rb.append(rhs)
            row_meta.append(("d8", 8, lk, None))
            row += 1

        # 2. d >= 9 spoke cap: Phi_H(9 <- v; p, x) <= cap9
        for v in (5, 6, 7, 8):
            for p in (5, 6, 7, 8, 9):
                for x in range(p, 10):
                    c, sgn = get_edge_var("H", 9, v, p, x)
                    if c is not None:
                        Ri.append(row); Rj.append(c); Rv.append(sgn)
                        Rb.append(cap9)
                        row_meta.append(("cap9", 9, (v, p, x), None))
                        row += 1

        # 3. B-instances (d=5,6,7, lmax>=8, all exact I-masks!)
        for d, lk, is_I in b_instances:
            acc = defaultdict(float)
            const_add = 0.0
            bf_coef = 0.0
            for i in range(d):
                u = d; v = lk[i]; p = lk[(i - 1) % d]; x = lk[(i + 1) % d]
                if v >= 8:
                    c, sgn = get_edge_var("H", u, v, p, x)
                    if c is not None: acc[c] += sgn
                elif not is_I[i]:
                    # (B, B) edge!
                    c, sgn = get_edge_var("BB", u, v, p, x)
                    if c is not None: acc[c] += sgn
                else:
                    # (B, I) edge! v in I, p <= 7, x <= 7!
                    fpu = min(lk[(i - 2) % d], 7)
                    fxu = min(lk[(i + 2) % d], 7)
                    if beta_mode == "p11_6":
                        k6 = (u, v) + min((p, fpu, x, fxu), (x, fxu, p, fpu))
                        val = beta6_p11.get(k6, beta4_p11.get((u, v, min(p, x), max(p, x)), 0.0))
                        const_add += val
                    elif beta_mode == "p11_4":
                        const_add += beta4_p11.get((u, v, min(p, x), max(p, x)), 0.0)
                    elif beta_mode == "rsst8":
                        const_add += beta_rsst8[(u, v, min(p, x), max(p, x))]
                    elif beta_mode == "free":
                        acc[beta_var[(u, v, min(p, x), max(p, x))]] += 1.0

            # Faces (u, w_i, w_{i+1})!
            for i in range(d):
                v = lk[i]; w = lk[(i + 1) % d]
                vi = is_I[i]; wi = is_I[(i + 1) % d]
                if not vi and not wi:
                    continue  # (B, B, B) or (B, H, *) -> ZERO face leak!
                if vi and wi:
                    # (B, I, I) face: u absorbs -(al(v; u, w) + al(w; u, v))
                    if face_mode[0] == "const":
                        const_add += 2.0 * face_mode[1][d]
                    elif face_mode[0] == "p11":
                        const_add += gamma_p11.get((d, v, w), 0.0) + gamma_p11.get((d, w, v), 0.0)
                    elif face_mode[0] == "max_uniform":
                        bf_coef += 2.0
                    elif face_mode[0] == "max_B7_zero":
                        if d != 7:
                            bf_coef += 2.0
                else:
                    # (B, B, I) face! Let b_deg be the OTHER B-vertex, i_deg be the I-vertex.
                    b_deg = w if vi else v
                    i_deg = v if vi else w
                    if b_deg >= 8:
                        continue  # impossible since v/w in I cannot be adjacent to H!
                    if bbi_split == "small_deg":
                        # Put 100% on smaller degree B-vertex, 0% on larger, 50/50 on tie!
                        if d < b_deg:
                            wt = 1.0
                        elif d > b_deg:
                            wt = 0.0
                        else:
                            wt = 0.5
                    else:
                        wt = 0.5
                    if wt > 0.0:
                        if face_mode[0] == "const":
                            const_add += wt * face_mode[1][d]
                        elif face_mode[0] == "p11":
                            const_add += wt * gamma_p11.get((d, i_deg, b_deg), 0.0)
                        elif face_mode[0] == "max_uniform":
                            bf_coef += wt
                        elif face_mode[0] == "max_B7_zero":
                            if d != 7:
                                bf_coef += wt

            if face_mode[0] in ("const", "p11"):
                acc[col_extra] -= 1.0
                rhs = -(6.0 - d + const_add)
            else:
                if bf_coef > 0.0:
                    acc[col_extra] += bf_coef
                rhs = -(6.0 - d + const_add) - 0.001

            for col, val in acc.items():
                if abs(val) > 1e-12:
                    Ri.append(row); Rj.append(col); Rv.append(val)
            Rb.append(rhs)
            row_meta.append(("B", d, lk, is_I))
            row += 1

        A = coo_matrix((Rv, (Ri, Rj)), shape=(row, nvars)).tocsc()
        b = np.array(Rb, dtype=np.float64)
        c = np.zeros(nvars)
        if face_mode[0] in ("const", "p11"):
            c[col_extra] = 1.0  # minimize t
            bnds = [(-1.5, 1.5)] * n_edge_vars + [(-1.5, 1.5)] * len(beta_var) + [(None, None)]
        else:
            c[col_extra] = -1.0  # maximize B_F!
            bnds = [(-1.5, 1.5)] * n_edge_vars + [(-1.5, 1.5)] * len(beta_var) + [(0.0, 0.5)]

        ts = time.time()
        res = linprog(c, A_ub=A, b_ub=b, bounds=bnds, method="highs")
        dt = time.time() - ts
        if res.status == 0:
            val = float(res.x[col_extra])
            print(f"\n[{name}] cap9={cap9:.3f} | OPTIMAL in {dt:.2f}s | {'t*' if face_mode[0] in ('const','p11') else 'MAX B_F'} = {val:+.6f}", flush=True)
            if face_mode[0] in ("const", "p11") and val > 0:
                marg = res.ineqlin.marginals
                tight = [(abs(marg[i]), row_meta[i]) for i in range(len(row_meta)) if abs(marg[i]) > 1e-4]
                tight.sort(reverse=True)
                print(f"  Tight Farkas witness ({len(tight)} rows, top 10):")
                for mv, (kind, dd, lk, mask) in tight[:10]:
                    ms = "".join("I" if x else "B" for x in mask) if mask else ""
                    print(f"    dual={mv:.4f} {kind:4s} d={dd} lk={lk} {ms}")
        else:
            print(f"\n[{name}] cap9={cap9:.3f} | status={res.status} ({res.message}) in {dt:.2f}s", flush=True)
        return res

    # Run all decisive probes!
    solve_hb_lp("1a. RSST8 beta + B_F=0 (cap9=0.330, ZERO d>=9 configs)", "rsst8", ("const", {5:0.0,6:0.0,7:0.0}), cap9=0.330)
    solve_hb_lp("1b. RSST8 beta + MAX uniform B_F (cap9=0.330)", "rsst8", ("max_uniform",), cap9=0.330)
    solve_hb_lp("1c. RSST8 beta + MAX B_F_{5,6} with B_F_7=0 (cap9=0.330)", "rsst8", ("max_B7_zero",), cap9=0.330)
    solve_hb_lp("1d. RSST8 beta + MAX uniform B_F (cap9=0.590)", "rsst8", ("max_uniform",), cap9=0.590)
    solve_hb_lp("2a. ACTUAL p11_om0 beta6 + B_F=0 (cap9=0.330)", "p11_6", ("const", {5:0.0,6:0.0,7:0.0}), cap9=0.330)
    solve_hb_lp("2b. ACTUAL p11_om0 beta6 + ACTUAL p11 gamma (cap9=0.330)", "p11_6", ("p11",), cap9=0.330)
    solve_hb_lp("2c. ACTUAL p11_om0 beta6 + ACTUAL p11 gamma (cap9=0.590)", "p11_6", ("p11",), cap9=0.590)
    solve_hb_lp("2d. ACTUAL p11_om0 beta6 + MAX uniform B_F (cap9=0.590)", "p11_6", ("max_uniform",), cap9=0.590)
    solve_hb_lp("2e. ACTUAL p11_om0 beta6 + MAX B_F_{5,6} with B_F_7=0 (cap9=0.590)", "p11_6", ("max_B7_zero",), cap9=0.590)
    print(f"\nTotal wall time: {time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
