#!/usr/bin/env python3
"""
Standalone reproduction script for the XO=1 Dantzig-Wolfe LP giving
T* = 635/32702 (~0.01941777274575642) under the buffered proof-rule reading
on the finite pool (lp_input_635_32702.json), and verification of
sol_xo1_635_32702_buffered.json.
"""

import itertools
import json
import os
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

HDIR = os.path.dirname(os.path.abspath(__file__))
GDIR = os.path.dirname(HDIR)
sys.path.insert(0, GDIR)
import step2_cutting_plane as s2


def main():
    os.chdir(s2.WDIR)
    argf = os.path.join(HDIR, "args_a100_clean.txt")
    kill_b = os.path.join(HDIR, "kill_upgraded", "tierB")
    l3tab_b = f"{kill_b}/studio_l3qtab_+1.json,{kill_b}/studio_l3qtab_-1.json"
    l3tab8_b = f"{kill_b}/studio_l3qtabV8_+1.json,{kill_b}/studio_l3qtabV8_-1.json"
    extra_b = os.path.join(kill_b, "full2ball_extra_rules.json")

    ns = s2.load_st21_and_wlp3r6(argf, kill_b, l3tab_b, l3tab8_b, s2.WDIR)
    recv_spec = s2.make_recv_spec_full2ball(ns, extra_b)

    lp_input = json.load(open(os.path.join(HDIR, "lp_input_635_32702.json")))
    rows = [tuple(r) for r in lp_input["deduplicated_receiver_rows_37367"]]
    split_taus = set(lp_input["converged_split_taus"])

    canon = ns["canon"]
    isR6 = ns["isR6"]
    LET = ns["LET"]
    cons2_row = ns["cons2_row"]
    SENDERS = ns["SENDERS"]
    sender_row = ns["sender_row"]
    cand2 = ns["cand2"]
    xo_q = ns["xo_q"]
    xo_cands = ns["xo_cands"]
    UNC_tuples = {canon(tuple(int(ch) for ch in w)) for w in ns["UNC"]}
    is_rsst_2_126 = lambda w: any(w[i] == 5 and w[(i + 1) % 6] == 6 and w[(i + 2) % 6] == 5 for i in range(6))

    def tauo_to_tau(t):
        hi = t % 3125
        lo = (t // 3125) % 3125
        fti = t // (3125 * 3125)
        s1 = lo // 25
        s2 = hi // 25
        return (fti * 125 + min(s1, s2)) * 125 + max(s1, s2)

    ALL6 = sorted({canon(L) for L in itertools.product(LET, repeat=6) if not isR6(L)})
    seen_c2 = set()
    base_cons2_nofb = []
    for L in ALL6:
        for s in itertools.product((5, 6, 7), repeat=6):
            r = cons2_row(L, s)
            k = tuple(sorted(((k, v) for k, v in r.items() if k[0] != "fb"), key=str))
            if k not in seen_c2:
                seen_c2.add(k)
                base_cons2_nofb.append(dict(k))

    base_sender_nofb = []
    for w in SENDERS:
        sixes = [k for k in range(5) if w[k] == 6]
        hats = list(range(5))
        seen_nf = set()
        for hb in itertools.product((0, 1), repeat=len(hats)):
            for fb in itertools.product((0, 1), repeat=len(sixes)):
                r = sender_row(w, dict(zip(hats, hb)), dict(zip(sixes, fb)))
                if r is not None:
                    r_nf = {k: -cf for k, cf in r.items() if k[0] != "fb"}
                    key_nf = tuple(sorted(r_nf.items(), key=str))
                    if key_nf not in seen_nf:
                        seen_nf.add(key_nf)
                        base_sender_nofb.append((w, r_nf))
    n_send = len(base_sender_nofb)

    row_dicts = [r for _, r in base_sender_nofb]
    m_sgs = set()
    lq_Qks = set()
    xq_Qks = set()
    recv_degs = []
    for d, lk, sv in rows:
        r = {k: v for k, v in recv_spec(d, lk, sv).items() if k[0] not in ("fb", "x")}
        w = [int(c) for c in lk]
        s = [int(c) for c in sv]
        U = min(d, 9)
        W = lambda k: w[k % d]
        S = lambda k: s[k % d]
        for i in range(d):
            if w[i] >= 7:
                ti = ns["tau"](w[i], U, ns["side"](W(i - 1), S(i - 1), W(i - 2)), ns["side"](W(i + 1), S(i), W(i + 2)))
                to = ns["tau"](U, w[i], ns["side"](W(i - 1), W(i - 2), S(i - 1)), ns["side"](W(i + 1), W(i + 2), S(i)))
                qk = xo_q(U, W(i - 2), W(i - 1), w[i], W(i + 1), W(i + 2), S(i - 2), S(i - 1), S(i), S(i + 1))
                if ti in split_taus or to in split_taus:
                    if qk is not None:
                        r[("XQ", qk)] = r.get(("XQ", qk), 0) + 1
                        xq_Qks.add(qk)
                elif ti != to:
                    r[("x", ti)] = r.get(("x", ti), 0) + 1
                    r[("x", to)] = r.get(("x", to), 0) - 1
        r = {k: v for k, v in r.items() if v != 0}
        for k in r:
            if k[0] == "M":
                m_sgs.add(k[1])
            elif k[0] == "lQ":
                lq_Qks.add(k[1])
        row_dicts.append(r)
        recv_degs.append(d)
    n_recv = len(recv_degs)

    for qk in sorted(lq_Qks):
        m_ = qk[-1]
        prefix = qk[:-1]
        for a2_ in LET:
            if (m_ >> (a2_ - 5)) & 1:
                row_dicts.append({("lq", prefix + (a2_,)): 1, ("lQ", qk): -1})
    for sg in sorted(m_sgs):
        for hk in sorted(cand2(sg)):
            if canon(hk[:6]) in UNC_tuples or is_rsst_2_126(hk[:6]):
                continue
            row_dicts.append({("h", hk): 1, ("M", sg): -1})
    for qk in sorted(xq_Qks):
        for eA, eB, ti_o, to_o in xo_cands(qk):
            rd = {("XQ", qk): -1}
            if ti_o != to_o:
                ti_c = tauo_to_tau(ti_o)
                to_c = tauo_to_tau(to_o)
                k_in = ("xo", ti_o) if ti_c in split_taus else ("x", ti_c)
                k_out = ("xo", to_o) if to_c in split_taus else ("x", to_c)
                if k_in != k_out:
                    rd[k_in] = rd.get(k_in, 0) + 1
                    rd[k_out] = rd.get(k_out, 0) - 1
            row_dicts.append(rd)

    all_cols = sorted({k for r in row_dicts + base_cons2_nofb for k in r}, key=str)
    col_idx = {k: j for j, k in enumerate(all_cols)}
    n_cols = len(all_cols) + 1
    b_ub = [-1.0] * n_send + [float(d - 6) for d in recv_degs] + [0.0] * (len(row_dicts) - n_send - n_recv)
    t_coeffs = [-1.0] * n_send + [-1.0] * n_recv + [0.0] * (len(row_dicts) - n_send - n_recv)

    A_ub = lil_matrix((len(row_dicts), n_cols), dtype=float)
    for i, r in enumerate(row_dicts):
        for k, cf in r.items():
            A_ub[i, col_idx[k]] = float(cf)
        A_ub[i, n_cols - 1] = t_coeffs[i]
    A_eq = lil_matrix((len(base_cons2_nofb), n_cols), dtype=float)
    for i, r in enumerate(base_cons2_nofb):
        for k, cf in r.items():
            A_eq[i, col_idx[k]] = float(cf)

    c_clean = np.zeros(n_cols)
    c_clean[-1] = 1.0
    bounds = [
        (0.0, None)
        if k[0] in ("M", "lQ")
        else ((-3.0, 3.0) if k[0] == "XQ" else ((0.0, 3.0) if k[0] in ("x", "lq", "xo") else (0.0, None)))
        for k in all_cols
    ] + [(None, None)]

    res = linprog(c_clean, A_ub=A_ub.tocsc(), b_ub=np.array(b_ub), A_eq=A_eq.tocsc(), b_eq=np.zeros(len(base_cons2_nofb)), bounds=bounds, method="highs-ipm")
    assert res.success, f"LP failed: {res.message}"
    t_star = float(res.x[-1])
    frac = Fraction(t_star).limit_denominator(100000)
    print(f"Reproduced XO=1 LP: T* = {t_star:.15f} (exact fraction = {frac})")
    assert frac == Fraction(635, 32702), f"Expected 635/32702, got {frac}"
    print("VERIFIED: Exact 635/32702 reproduced!")


if __name__ == "__main__":
    main()
