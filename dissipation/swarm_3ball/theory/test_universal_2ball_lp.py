"""Test universal 2-ball LP on world_567_7_std.pkl:
- 5->7, 5->6 depend on full S-row (w5, H, F) + slot j (worst-cased at 6, 7 over kite)
- 6->7 depends on full C-row (L6, sc) + slot i (worst-cased at 7 over kite)
- 7->7 depends on full 7-link w7 + slot i + kite (worst-cased at receiver over kite)
Also test on the 6 rrz core receivers (where w16 got t >= 1/37 = 0.027027).
"""
import pickle
import collections
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

PKL = "/Users/fulkanjou/GraphColour/dissipation/w16/data/world_567_7_std.pkl"

def b7(x):
    return 1 if x >= 7 else 0

def solve_lp(r_rows, s_rows, c_rows, label):
    t0 = time.time()
    var_idx = {}
    def get_var(k):
        if k not in var_idx:
            var_idx[k] = len(var_idx) + 1
        return var_idx[k]

    Ai, Aj, Av, b = [], [], [], []
    Ei, Ej, Ev, be = [], [], [], []
    mrow_pairs = set()

    # S rows: 1 - out <= t  =>  -out - t <= -1
    for s_id, (_, w5, H, F) in enumerate(s_rows):
        r = len(b); b.append(-1.0)
        Ai.append(r); Aj.append(0); Av.append(-1.0)
        coef = collections.Counter()
        for j in range(5):
            v = w5[j]
            x, y = w5[(j - 1) % 5], w5[(j + 1) % 5]
            hx, hy = w5[(j - 2) % 5], w5[(j + 2) % 5]
            gx7, gy7 = H[(j - 1) % 5], H[j]
            if v == 7:
                kite = tuple(sorted([(x, hx, gx7), (y, hy, gy7)]))
                sk = ("57_s", s_id, j)
                mk = ("57_maxin", kite)
                mrow_pairs.add((sk, mk))
                coef[get_var(sk)] -= 1.0
            elif v == 6:
                o6 = F[j]
                kite = (tuple(sorted([(x, b7(hx), gx7), (y, b7(hy), gy7)])), o6)
                sk = ("56_s", s_id, j)
                mk = ("56_maxin", kite)
                # Note: 6 is an equality row (in_6 - out_6 == 0), so 6 needs BOTH min and max?
                # Wait: in 6's equality row, 5->6 is incoming to 6, and 6->7 is outgoing from 6!
                # If 5->6 depends on 5's H, 6's equality row splits into <=0 and >=0;
                # to keep C exact, keep 5->6 on the shared 56-kite!
                coef[get_var(("56_kite", kite))] -= 1.0
        for vid, val in coef.items():
            Ai.append(r); Aj.append(vid); Av.append(val)

    # C rows: in_6 - out_6 == 0 (or in_6 - out_6 <= 0? In w16, C is equality because 6 has 0 initial charge,
    # so for a 6-row, min_in <= out_6? No: worst-case for a 6 is max_in - min_out <= 0!)
    # Let's use <= 0: max_in(5->6) - out(6->7) <= 0! (Strictly weaker/more general than == 0!)
    for c_id, (_, L6, sc) in enumerate(c_rows):
        r = len(b); b.append(0.0)
        coef = collections.Counter()
        for i in range(6):
            u = L6[i]
            x, y = L6[(i - 1) % 6], L6[(i + 1) % 6]
            hx, hy = L6[(i - 2) % 6], L6[(i + 2) % 6]
            gx7, gy7 = b7(sc[(i - 1) % 6]), b7(sc[i])
            if u == 5:
                o6 = b7(L6[(i + 3) % 6])
                kite = (tuple(sorted([(x, b7(sc[(i - 1) % 6]), b7(hx)), (y, b7(sc[i]), b7(hy))])), o6)
                coef[get_var(("56_kite", kite))] += 1.0
            elif u == 7:
                kite = tuple(sorted([(x, hx, gx7), (y, hy, gy7)]))
                sk = ("67_s", c_id, i)
                mk = ("67_maxin", kite)
                mrow_pairs.add((sk, mk))
                coef[get_var(sk)] -= 1.0
        for vid, val in coef.items():
            Ai.append(r); Aj.append(vid); Av.append(val)

    # R7 rows: -1 + in - out <= t  =>  in - out - t <= 1
    for _, d, w7, s7 in r_rows:
        r = len(b); b.append(1.0)
        Ai.append(r); Aj.append(0); Av.append(-1.0)
        coef = collections.Counter()
        for i in range(7):
            u = w7[i]
            x, y = w7[(i - 1) % 7], w7[(i + 1) % 7]
            gx7, gy7 = b7(w7[(i - 2) % 7]), b7(w7[(i + 2) % 7])
            hx, hy = s7[(i - 1) % 7], s7[i]
            if u == 5:
                kite = tuple(sorted([(x, hx, gx7), (y, hy, gy7)]))
                coef[get_var(("57_maxin", kite))] += 1.0
            elif u == 6:
                kite = tuple(sorted([(x, hx, gx7), (y, hy, gy7)]))
                coef[get_var(("67_maxin", kite))] += 1.0
            elif u == 7:
                kite_uv = tuple(sorted([(x, w7[(i - 2) % 7], hx), (y, w7[(i + 2) % 7], hy)]))
                kite_vu = tuple(sorted([(x, hx, w7[(i - 2) % 7]), (y, hy, w7[(i + 2) % 7])]))
                sk = ("77_s", w7, i)
                mk_uv = ("77_maxin", kite_uv)
                mk_vu = ("77_maxin", kite_vu)
                mrow_pairs.add((sk, mk_uv))
                coef[get_var(sk)] -= 1.0
                coef[get_var(mk_vu)] += 1.0
        for vid, val in coef.items():
            if val != 0.0:
                Ai.append(r); Aj.append(vid); Av.append(val)

    for sk, mk in sorted(mrow_pairs):
        r = len(b); b.append(0.0)
        Ai.append(r); Aj.append(get_var(sk)); Av.append(1.0)
        Ai.append(r); Aj.append(get_var(mk)); Av.append(-1.0)

    nv = len(var_idx) + 1
    A = coo_matrix((Av, (Ai, Aj)), shape=(len(b), nv)).tocsr()
    c = np.zeros(nv); c[0] = 1.0
    bounds = [(None, None)] * nv
    res = linprog(c, A_ub=A, b_ub=np.array(b), bounds=bounds, method="highs")
    print(f"[{label}] rows={len(b)} (mrows={len(mrow_pairs)}), vars={nv-1} -> status={res.status}, t* = {res.fun:.10f} [{time.time()-t0:.1f}s]")

def main():
    rows = pickle.load(open(PKL, "rb"))
    r_rows = [r for r in rows if r[0] == "R"]
    s_rows = [r for r in rows if r[0] == "S"]
    c_rows = [r for r in rows if r[0] == "C"]

    # First test on the 6 rrz core receivers!
    rrz_targets = {
        ((5,5,5,6,6,6,7), (7,5,7,6,6,7,7)),
        ((5,5,5,6,6,7,7), (7,5,7,6,7,5,7)),
        ((5,5,5,7,5,5,7), (5,7,7,7,7,7,7)),
        ((5,7,5,7,5,7,7), (5,5,7,7,5,6,7)),
        ((5,7,5,7,6,7,7), (5,5,5,6,6,5,7)),
        ((5,7,5,7,6,7,7), (5,5,7,7,6,5,7)),
    }
    def canon_ws(w, s):
        best = None
        for rev in (False, True):
            ww = w[::-1] if rev else w
            ss = s[::-1] if rev else s
            for k in range(7):
                cand = (ww[k:] + ww[:k], ss[(k - (1 if rev else 0)) % 7:] + ss[:(k - (1 if rev else 0)) % 7])
                if best is None or cand < best:
                    best = cand
        return best

    rrz_canon = {canon_ws(w, s) for w, s in rrz_targets}
    r_rrz = [r for r in r_rows if canon_ws(r[2], r[3]) in rrz_canon]
    print(f"Matched {len(r_rrz)}/6 rrz core receivers")
    solve_lp(r_rrz, s_rows, c_rows, "6_rrz_core")
    solve_lp(r_rows, s_rows, c_rows, "full_567_world")

if __name__ == "__main__":
    main()
