"""Test Window3Ball 7<->7 edge-coupled rules (both endpoints' full (n5, n7) + kite)
on ALL 114,091 rows of world_567_7_std.pkl!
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

def main():
    t0 = time.time()
    rows = pickle.load(open(PKL, "rb"))
    r_rows = [r for r in rows if r[0] == "R"]
    s_rows = [r for r in rows if r[0] == "S"]
    c_rows = [r for r in rows if r[0] == "C"]

    # Map each 7-slot view (kite from R7's side) to the set of possible (n5, n7) of the neighbor 7,
    # Wait: in Window3Ball, BOTH u and v know each other's 2-ball!
    # Wait: if a rule T(u -> v) on 7->7 depends on (n5(u), n7(u)) and (n5(v), n7(v)) and kite,
    # then in a 3-ball realization around u, u sees v's (n5(v), n7(v)), AND v sees u's (n5(u), n7(u)).
    # However, on 2-ball rows R7(w, s), u does NOT know v's far-side (n5(v), n7(v))!
    # So if we test a 2-ball-evaluatable rule where 7->7 depends ONLY on u's (n5(u), n7(u), kite)
    # (i.e. outgoing from u, and v worst-cases over u's unknown far-side -> Window2Ball), vs
    # Window3Ball where u and v BOTH know each other's (n5, n7):
    # Wait: in Window3Ball, if T(u->v) depends on u's (n5(u), n7(u)) and v's (n5(v), n7(v)),
    # then for a fixed 2-ball row R7(w, s) of u, an adversary can choose v's far-side (n5(v), n7(v))
    # independently at each 7-slot of u!
    # So the worst-case 3-ball for u is: sum_i max_{v ~ view(u,i)} T(u -> v) <= t!
    # Wait: if T(u->v) is antisymmetric (T(u->v) = f(u,v) - f(v,u)), then maximizing over v at each slot i
    # is the EXACT 3-ball worst-case!
    # Let's first test: what if u's 7->7 outgoing depends on u's (n5(u), n7(u)) and kite,
    # AND v's incoming is worst-cased over u's compatible (n5(u), n7(u)) (Window2Ball-style with full n5,n7)?
    # Even better: let's test the Window2Ball upper bound FIRST (via mrow-like slack variables M_in[view, (n5_u, n7_u)]? No,
    # M_out[view] >= T(u->v) for all u compatible with view!).
    # Wait: that's linear!!
    # For each 7-7 kite-view K (from receiver v's side: (x, y, hx, hy, gx, gy)):
    #   Let max_in[K] be an LP variable >= T(u -> v) for all u whose (n5(u), n7(u)) is compatible with K!
    #   Wait: if T(u -> v) = send(u, K) - recv(v, K)? No, if T(u -> v) is general,
    #   max_in[K] >= send(u, K) for all u ~ K.
    #   Then at u: sum_i send(u, K_i) >= ... (no, u pays send(u, K_i) and receives max_in[K_i_rev]!).
    # Let's test this exact LP! It has only ~1,000 extra max_in[K] variables and is 100% sound for Window2Ball AND Window3Ball!
    var_idx = {}
    def get_var(k):
        if k not in var_idx:
            var_idx[k] = len(var_idx) + 1
        return var_idx[k]

    Ai, Aj, Av, b = [], [], [], []
    Ei, Ej, Ev, be = [], [], [], []

    for _, w5, H, F in s_rows:
        r = len(b); b.append(-1.0)
        Ai.append(r); Aj.append(0); Av.append(-1.0)
        coef = collections.Counter()
        for j in range(5):
            v = w5[j]
            x, y = w5[(j - 1) % 5], w5[(j + 1) % 5]
            hx, hy = w5[(j - 2) % 5], w5[(j + 2) % 5]
            gx7, gy7 = H[(j - 1) % 5], H[j]
            if v == 7:
                k = ("57", tuple(sorted([(x, hx, gx7), (y, hy, gy7)])))
                coef[get_var(k)] += 1.0
            elif v == 6:
                o6 = F[j]
                k = ("56", tuple(sorted([(x, b7(hx), gx7), (y, b7(hy), gy7)])), o6)
                coef[get_var(k)] += 1.0
        for vid, val in coef.items():
            Ai.append(r); Aj.append(vid); Av.append(-val)

    for _, L6, sc in c_rows:
        r = len(be); be.append(0.0)
        coef = collections.Counter()
        for i in range(6):
            u = L6[i]
            x, y = L6[(i - 1) % 6], L6[(i + 1) % 6]
            hx, hy = L6[(i - 2) % 6], L6[(i + 2) % 6]
            gx7, gy7 = b7(sc[(i - 1) % 6]), b7(sc[i])
            if u == 5:
                o6 = b7(L6[(i + 3) % 6])
                k = ("56", tuple(sorted([(x, b7(sc[(i - 1) % 6]), b7(hx)), (y, b7(sc[i]), b7(hy))])), o6)
                coef[get_var(k)] += 1.0
            elif u == 7:
                k = ("67", tuple(sorted([(x, hx, gx7), (y, hy, gy7)])))
                coef[get_var(k)] -= 1.0
        for vid, val in coef.items():
            Ei.append(r); Ej.append(vid); Ev.append(val)

    # Track all (send_key, max_in_key) pairs for mrow constraints: send_key - max_in_key <= 0
    mrow_pairs = set()
    for _, d, w7, s7 in r_rows:
        r = len(b); b.append(1.0)
        Ai.append(r); Aj.append(0); Av.append(-1.0)
        n5_u = w7.count(5)
        n7_u = w7.count(7)
        coef = collections.Counter()
        for i in range(7):
            u = w7[i]
            x, y = w7[(i - 1) % 7], w7[(i + 1) % 7]
            gx7, gy7 = b7(w7[(i - 2) % 7]), b7(w7[(i + 2) % 7])
            hx, hy = s7[(i - 1) % 7], s7[i]
            if u == 5:
                k = ("57", tuple(sorted([(x, hx, gx7), (y, hy, gy7)])))
                coef[get_var(k)] += 1.0
            elif u == 6:
                k = ("67", tuple(sorted([(x, hx, gx7), (y, hy, gy7)])))
                coef[get_var(k)] += 1.0
            elif u == 7:
                # Kite from sender u's perspective (u = this center, v = w7[i]):
                # v's nbrs next to x,y are hx, hy; u's nbrs next to x,y are w7[i-2], w7[i+2]
                kite_uv = tuple(sorted([(x, w7[(i - 2) % 7], hx), (y, w7[(i + 2) % 7], hy)]))
                # Kite from receiver u's perspective (v = w7[i] is sender, u = this center is receiver):
                kite_vu = tuple(sorted([(x, hx, w7[(i - 2) % 7]), (y, hy, w7[(i + 2) % 7])]))
                sk = ("77_send", (n5_u, n7_u), kite_uv)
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
    print(f"LP built: {len(b)} ub rows ({len(mrow_pairs)} mrows), {len(be)} eq rows, {nv-1} vars [{time.time()-t0:.1f}s]")
    A = coo_matrix((Av, (Ai, Aj)), shape=(len(b), nv)).tocsr()
    E = coo_matrix((Ev, (Ei, Ej)), shape=(len(be), nv)).tocsr()
    c = np.zeros(nv); c[0] = 1.0
    bounds = [(None, None)] * nv
    res = linprog(c, A_ub=A, b_ub=np.array(b), A_eq=E, b_eq=np.array(be), bounds=bounds, method="highs")
    print(f"HiGHS status={res.status} ({res.message}), t* = {res.fun:.10f} [{time.time()-t0:.1f}s]")

if __name__ == "__main__":
    main()
