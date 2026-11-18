"""Test whether general kite / 2-ball / 3-ball edge-coupled LP rules break
the W16 5/6/7-world t >= 0.0063146 obstruction on world_567_7_std.pkl,
and profile the single-7-neighbor bottleneck.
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
    print(f"Loaded {len(rows)} rows: R={len(r_rows)}, S={len(s_rows)}, C={len(c_rows)} [{time.time()-t0:.1f}s]")

    # Profile single-7-neighbor and binding rows
    n7_cnt = collections.Counter(r[2].count(7) for r in r_rows)
    print("R7 n7 distribution:", sorted(n7_cnt.items()))
    r_set = set((r[2], r[3]) for r in r_rows)
    named = [
        ("Stage1_5556676/5776677", (5,5,5,6,6,7,6), (5,7,7,6,6,7,7)),
        ("Stage1_5556776/5776567", (5,5,5,6,7,7,6), (5,7,7,6,5,6,7)),
        ("W16_rrz_1", (5,5,5,6,6,6,7), (5,7,7,6,6,6,7)),
        ("W16_rrz_2", (5,5,5,6,6,7,7), (5,7,7,6,7,5,7)),
        ("W16_rrz_3", (5,5,5,7,5,5,7), (5,7,7,7,7,7,7)),
    ]
    for name, w, s in named:
        # check all dihedral shifts
        found = False
        for rev in (False, True):
            ww = w[::-1] if rev else w
            ss = s[::-1] if rev else s
            for k in range(7):
                w2 = ww[k:] + ww[:k]
                # if rev, hat alignment shifts by 1
                s2 = ss[(k - (1 if rev else 0)) % 7:] + ss[:(k - (1 if rev else 0)) % 7]
                if (w2, s2) in r_set:
                    found = True
                    break
            if found:
                break
        print(f"  {name}: in_world={found}")

    # Build a rich symmetric edge-coupled LP using observables simultaneously visible
    # in R7(w, s), S(w5, H, F), and C(L6, sc) in world_567_7_std.pkl.
    # Let's see what observables are shared:
    # 1) 5 -> 7 edge (u=5, v=7):
    #    From S(w5, H, F) at position j where w5[j] == 7:
    #      common nbrs: x = w5[(j-1)%5], y = w5[(j+1)%5]
    #      5's other nbrs: h_x = w5[(j-2)%5], h_y = w5[(j+2)%5]
    #      v's hats across (u, x) and (u, y): H[j-1], H[j] (as 0/1: >=7)
    #      (unordered pair of sides ((x, h_x, H[j-1]), (y, h_y, H[j])))
    #    From R7(w, s) at position i where w[i] == 5:
    #      common nbrs: x = w[(i-1)%7], y = w[(i+1)%7]
    #      5's other nbrs (v's hats!): h_x = s[(i-1)%7], h_y = s[i]
    #      v's other nbrs next to x, y: w[(i-2)%7], w[(i+2)%7] -> mapped to b7()!
    #    Wait: BOTH S and R7 see the EXACT same 3-tuple per side:
    #      side_L = (x, h_x, b7(g_x)), side_R = (y, h_y, b7(g_y))!
    #    Let's check! For 5->7, unordered pair of sides has ~ (3*3*2)^2 / 2 = 171 keys!
    #
    # 2) 5 -> 6 edge (u=5, v=6):
    #    From S(w5, H, F) at position j where w5[j] == 6:
    #      x = w5[(j-1)%5], y = w5[(j+1)%5]
    #      h_x = w5[(j-2)%5], h_y = w5[(j+2)%5]
    #      g_x = H[(j-1)%5], g_y = H[j] (0/1: >=7)
    #      o_6 = F[j] (0/1: >=7, 6's vertex opposite 5)
    #    From C(L6, sc) at position i where L6[i] == 5:
    #      x = L6[(i-1)%6], y = L6[(i+1)%6]
    #      h_x = sc[(i-1)%6], h_y = sc[i] (Wait: in C, sc is in {5, 7}! Let's check!)
    #      g_x = b7(L6[(i-2)%6]), g_y = b7(L6[(i+2)%6])
    #      o_6 = b7(L6[(i+3)%6])
    #    Wait: in C, sc only has {5, 7}, meaning 5 and 6 are NOT distinguished in sc!
    #    Let's check what values sc actually takes in c_rows!
    sc_vals = sorted({v for r in c_rows for v in r[2]})
    print("C row sc values:", sc_vals)

    # Let's build the LP with:
    # - 5 -> 7: key = ('57', tuple(sorted([(x, h_x, gx7), (y, h_y, gy7)])))
    # - 5 -> 6: key = ('56', tuple(sorted([(x, b7(h_x), gx7), (y, b7(h_y), gy7)])), o_6)
    # - 6 -> 7: key = ('67', tuple(sorted([(x, b7(h_x), gx7), (y, b7(h_y), gy7)])), b7(o_5))
    #           Wait: in R7, 6's opposite vertex o_5 is a private fan of w[i]=6, which is NOT in (w, s)!
    #           So R7 does NOT know b7(o_5) or b7(h_x) if h_x is 5 vs 6!
    #           In R7, for w[i]=6, R7 knows: x=w[i-1], y=w[i+1], h_x=s[i-1], h_y=s[i], gx7=b7(w[i-2]), gy7=b7(w[i+2]).
    #           In C(L6, sc) at L6[i]=7: C knows x=L6[i-1], y=L6[i+1], h_x=L6[i-2], h_y=L6[i+2], gx7=b7(sc[i-1]), gy7=b7(sc[i]).
    #           So BOTH R7 and C know ('67', tuple(sorted([(x, b7(h_x), gx7), (y, b7(h_y), gy7)])))!
    #           (Actually R7 knows h_x in {5,6,7} AND C knows h_x in {5,6,7}! So we don't even need b7(h_x)!)
    # - 6 -> 6: key = ('66', tuple(sorted([(x, gx7), (y, gy7)]))) -- wait, C knows ALL of L6!
    # - 7 -> 7: key = ('77', tuple(sorted([(x, b7(g_x), g2_x), (y, b7(g_y), g2_y)])))
    #           Wait: in R7, for edge u=7 -> v=7 (at w[i]=7):
    #           u sees: x=w[i-1], y=w[i+1], v's hats s[i-1], s[i] (which are v's neighbors next to x, y!),
    #           and u's neighbors next to x, y: w[i-2], w[i+2]!
    #           Both u and v see (x, y) and each other's neighbors next to x, y!
    #           Wait: if u sends T(u->v) - T(v->u) along 7<->7, an antisymmetric rule on
    #           side_u = (x, w[i-2]), side_v = (x, s[i-1]) etc. is 100% visible to BOTH u and v!
    #           Let's include full 7<->7 kite transfer:
    #           From u's side: pair_u = tuple(sorted([(w[i-1], w[i-2], s[i-1]), (w[i+1], w[i+2], s[i])]))
    #           Wait: u's pair_u uses (x, u_nbr_x, v_nbr_x), and v's pair_v uses (x, v_nbr_x, u_nbr_x)!
    #           Let's test this exact observable!

    var_idx = {}
    def get_var(k):
        if k not in var_idx:
            var_idx[k] = len(var_idx) + 1  # 0 is t
        return var_idx[k]

    Ai, Aj, Av, b = [], [], [], []
    Ei, Ej, Ev, be = [], [], [], []

    # S rows: sum_{out} - t <= -1  (i.e. 1 - sum_{out} <= t  <=> -sum_{out} - t <= -1)
    # Wait: in w16lib.py: S has +1 initial charge, R has (d-6)=1 initial charge?
    # Let's match w16lib.py:
    # S: sum + t >= 1  => -sum - t <= -1 (sum is net INFLOW, or outflow? In w16lib, coef is +outflow or -outflow?
    # Let's make it explicit: let var >= 0 (or free!) be transfer FROM low/equal TO high/equal:
    #   S (deg 5): 1 - out_5 <= t  => -out_5 - t <= -1
    #   C (deg 6): in_6 - out_6 == 0
    #   R (deg 7): -1 + in_7 - out_7 <= t  => in_7 - out_7 - t <= 1
    for _, w5, H, F in s_rows:
        r = len(b)
        b.append(-1.0)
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
        r = len(be)
        be.append(0.0)
        coef = collections.Counter()
        for i in range(6):
            u = L6[i]
            x, y = L6[(i - 1) % 6], L6[(i + 1) % 6]
            hx, hy = L6[(i - 2) % 6], L6[(i + 2) % 6]
            gx7, gy7 = b7(sc[(i - 1) % 6]), b7(sc[i])
            if u == 5:
                o6 = b7(L6[(i + 3) % 6])
                # Wait: in C row, sc[(i-1)%6] is 5's neighbor next to x, which is h_x!
                k = ("56", tuple(sorted([(x, b7(sc[(i - 1) % 6]), b7(hx)), (y, b7(sc[i]), b7(hy))])), o6)
                coef[get_var(k)] += 1.0  # inflow to 6
            elif u == 7:
                k = ("67", tuple(sorted([(x, hx, gx7), (y, hy, gy7)])))
                coef[get_var(k)] -= 1.0  # outflow from 6 to 7
        for vid, val in coef.items():
            Ei.append(r); Ej.append(vid); Ev.append(val)

    for _, d, w7, s7 in r_rows:
        r = len(b)
        b.append(1.0)
        Ai.append(r); Aj.append(0); Av.append(-1.0)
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
                # 7 <-> 7 kite transfer: net flow from u -> v (this center)
                # u is sender, v is this center:
                # u's side: (x, u_nbr_x=hx, v_nbr_x=w7[i-2]), (y, u_nbr_y=hy, v_nbr_y=w7[i+2])
                side_in = tuple(sorted([(x, hx, w7[(i - 2) % 7]), (y, hy, w7[(i + 2) % 7])]))
                side_out = tuple(sorted([(x, w7[(i - 2) % 7], hx), (y, w7[(i + 2) % 7], hy)]))
                coef[get_var(("77", side_in))] += 1.0
                coef[get_var(("77", side_out))] -= 1.0
        for vid, val in coef.items():
            if val != 0.0:
                Ai.append(r); Aj.append(vid); Av.append(val)

    nv = len(var_idx) + 1
    print(f"LP built: {len(b)} ub rows, {len(be)} eq rows, {nv-1} kite vars [{time.time()-t0:.1f}s]")
    A = coo_matrix((Av, (Ai, Aj)), shape=(len(b), nv)).tocsr()
    E = coo_matrix((Ev, (Ei, Ej)), shape=(len(be), nv)).tocsr()
    c = np.zeros(nv); c[0] = 1.0
    bounds = [(None, None)] + [(None, None)] * (nv - 1)  # free signed transfers!
    res = linprog(c, A_ub=A, b_ub=np.array(b), A_eq=E, b_eq=np.array(be), bounds=bounds, method="highs")
    print(f"HiGHS status={res.status} ({res.message}), t* = {res.fun:.10f} [{time.time()-t0:.1f}s]")

if __name__ == "__main__":
    main()
