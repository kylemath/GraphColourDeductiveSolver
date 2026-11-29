#!/usr/bin/env python3
"""
Round 15 tether forensics harness (reproduces every scratch result quoted in THEOREM_22_AND_V71_REFUTATION.md).

All models are closed 20-cycles with v0 = 0.  Three flip-set models share one encoder:
  C1-STRONG : any union of {a_t,b_t}-Kempe components containing u2(t), no other ring vertex
  C1-POCKET : C1-STRONG + lazy Theorem-22 wall-opacity cuts (no distance variables, no depth bound)
  TRUE      : C1-STRONG + tether clauses  sel(t) & F(t,v) -> D(t,v,MD), MD = |V|-2 by default (exact)
alpha-safety is enforced lazily with the exact Theorem 17B certificate; every SAT model is a genuine cycle.

Usage (PYTHONPATH=NewIdeas/ueno_jordan_tether python3 NewIdeas/ueno_jordan_tether/tether_forensics.py CMD ...):
  contrast GRAPH [MD]   bridge-lemma negations under the three models, both ring orientations
  islands  GRAPH [MD]   is C1-POCKET strictly larger than TRUE (a pocket-confined cycle recolouring an island)?
  cores                 T67: minimal tethered-phase and tethered-vertex cores for [1,2] and [0,5]
  single                T67: which pairs of alpha-safe phases a single tethered phase rules out
  deep GRAPH MD [N]     closed TRUE cycles with an E_t vertex deeper than 18 (tether depth <= MD); sample N of them
  rootcause             V71_I6C, repo solver: P-EO negation at MD=18 (UNSAT) versus MD=26 (SAT)
  poles GRAPH [V0,...]  every other degree-5 vertex as v0: do closed 20-cycles exist, do the lemmas hold?
GRAPH in {Errera, HB_L5, T67, T77, V71, R5r}.  Indicative times: contrast T67 ~3 min, cores ~4 min,
deep V71 34 ~5 min, rootcause ~5 min; V71/R5r under C1-POCKET or MD = |V|-2 did not finish in 45 CPU-min.
"""
from __future__ import annotations
import sys
import time
from collections import deque
from pysat.solvers import Solver

import ueno_core as uc

GRAPHS = {"Errera": uc.build_errera, "HB_L5": uc.build_hb_l5, "T67": uc.build_t67, "T77": uc.build_t77,
          "V71": uc.build_v71_i6c, "R5r": uc.build_ring_d7_5r}


def res(r):
    return "SAT" if r else ("UNSAT" if r is False else "BUDGET")


class Lab:
    """C1-STRONG closed 20-cycle model with selectable tether clauses and lazy lock / pocket / 17B cuts."""

    def __init__(self, T, v0, cyc, MD=None, per_vertex_sel=False, complete_to=0):
        self.T, self.v0, self.cyc, self.L = T, v0, list(cyc), 20
        V = self.V = T["V"]
        adj = self.adj = T["adj"]
        self.MD = MD = (V - 2) if MD is None else MD
        self.bcols, self.swaps = uc.ueno_schedule(20)
        self._n = 0
        self.Cv = [[[self.new() for _ in range(4)] for _ in range(V)] for _ in range(20)]
        self.Fv = [[self.new() for _ in range(V)] for _ in range(20)]
        self.Sv = [[self.new() for _ in range(V)] for _ in range(20)]
        self.Dv = [[[self.new() for _ in range(MD + 1)] for _ in range(V)] for _ in range(20)]
        self.sel = [self.new() for _ in range(20)]                       # sel[t]: phase t is tethered
        self.selv = [[self.new() for _ in range(V)] for _ in range(20)] if per_vertex_sel else None
        self.P = [self.new() for _ in range(20)]                         # P[t]: phase t is alpha-safe
        self.Z = [self.new() for _ in range(V)]                          # Z[v]: v is never recoloured
        self.PK = self.new()                                             # guard of the pocket cuts
        self.cyc_s = set(cyc)
        self.interior = [v for v in range(V) if v != v0 and v not in self.cyc_s]
        s = self.s = Solver(name="cadical195")
        C, F, S, D = self.Cv, self.Fv, self.Sv, self.Dv
        for t in range(20):
            i0, i1, i2, i3, i4, a_t, b_t = self.swaps[t]
            nt = (t + 1) % 20
            for j in range(5):
                s.add_clause([C[t][cyc[j]][self.bcols[t][j]]])
                s.add_clause([F[t][cyc[j]]] if j == i2 else [-F[t][cyc[j]]])
            for v in range(V):
                if v == v0:
                    continue
                s.add_clause([C[t][v][c] for c in range(4)])
                for c1 in range(4):
                    for c2 in range(c1 + 1, 4):
                        s.add_clause([-C[t][v][c1], -C[t][v][c2]])
                s.add_clause([-C[t][v][0], -S[t][v]]); s.add_clause([-C[t][v][1], -S[t][v]])
                s.add_clause([-C[t][v][2], S[t][v]]); s.add_clause([-C[t][v][3], S[t][v]])
                for c in range(4):
                    if c in (a_t, b_t):
                        oc = b_t if c == a_t else a_t
                        s.add_clause([-C[t][v][c], -F[t][v], C[nt][v][oc]])
                        s.add_clause([-C[t][v][c], F[t][v], C[nt][v][c]])
                    else:
                        s.add_clause([-C[t][v][c], -F[t][v]])
                        s.add_clause([-C[t][v][c], C[nt][v][c]])
                s.add_clause([-self.Z[v], -F[t][v]])
                s.add_clause([D[t][v][0]] if v == cyc[i2] else [-D[t][v][0]])
                s.add_clause([-self.sel[t], -F[t][v], D[t][v][MD]] + ([-self.selv[t][v]] if per_vertex_sel else []))
                nbs = [w for w in adj[v] if w != v0]
                for d in range(1, MD + 1):
                    s.add_clause([-D[t][v][d], F[t][v]])
                    s.add_clause([-D[t][v][d], D[t][v][d - 1]] + [D[t][w][d - 1] for w in nbs])
                for d in range(1, min(complete_to, MD) + 1):             # optional exact (iff) distance layers
                    s.add_clause([-D[t][v][d - 1], D[t][v][d]])
                    for w in nbs:
                        s.add_clause([-D[t][w][d - 1], -F[t][v], D[t][v][d]])
            for u in range(V):
                if u == v0:
                    continue
                for w in adj[u]:
                    if w > u and w != v0:
                        for c in range(4):
                            s.add_clause([-C[t][u][c], -C[t][w][c]])
                        for ca, cb in ((a_t, b_t), (b_t, a_t)):
                            s.add_clause([-C[t][u][ca], -C[t][w][cb], -F[t][u], F[t][w]])
                            s.add_clause([-C[t][u][ca], -C[t][w][cb], F[t][u], -F[t][w]])

    def new(self):
        self._n += 1
        return self._n

    # ---- negations of the bridge lemmas, as assumption literals -------------------------------------------
    def g_peo(self):
        g = self.new()
        self.s.add_clause([-g] + [self.P[2 * k] for k in range(10)])
        self.s.add_clause([-g] + [self.P[2 * k + 1] for k in range(10)])
        return g

    def g_fse(self):
        g, aux = self.new(), []
        for t in range(20):
            team_b_is_23 = self.bcols[t][self.swaps[t][3]] in (2, 3)
            for z in self.interior:
                a = self.new()
                self.s.add_clause([-a, self.Z[z]]); self.s.add_clause([-a, self.P[t]])
                self.s.add_clause([-a, self.Sv[t][z] if team_b_is_23 else -self.Sv[t][z]])
                aux.append(a)
        self.s.add_clause([-g] + aux)
        return g

    def g_kf_empty(self):
        g = self.new()
        for z in self.interior:
            self.s.add_clause([-g] + [self.Fv[t][z] for t in range(20)])
        return g

    def g_deeper_than(self, d):
        """Some recoloured vertex is NOT within F_t-distance d of u2(t); needs complete_to >= d."""
        g, aux = self.new(), []
        for t in range(20):
            for v in range(1, self.V):
                a = self.new()
                self.s.add_clause([-a, self.Fv[t][v]]); self.s.add_clause([-a, -self.Dv[t][v][d]])
                aux.append(a)
        self.s.add_clause([-g] + aux)
        return g

    # ---- model access and lazy cuts ------------------------------------------------------------------------
    def E_true(self, t, col_t):
        i2, a_t, b_t = self.swaps[t][2], self.swaps[t][5], self.swaps[t][6]
        return uc.kempe_comp(self.adj, self.v0, col_t, self.cyc[i2], (a_t, b_t))

    def alpha_safe(self, col_t):
        return uc.steiner_anchored_spin_cert(self.T, self.v0, self.cyc, col_t)[0]

    def solve(self, assumps, extra=None, budget=None):
        """Exact CEGAR.  Returns (True, cols, flips) | (False, core, None) | (None, None, None) on budget."""
        s, V, v0 = self.s, self.V, self.v0
        Cf = lambda t, v, c: self.Cv[t][v][c]
        Ff = lambda t, v: self.Fv[t][v]
        while True:
            if budget:
                s.conf_budget(budget)
                r = s.solve_limited(assumptions=assumps)
            else:
                r = s.solve(assumptions=assumps)
            if r is None:
                return None, None, None
            if not r:
                return False, list(s.get_core() or []), None
            m = set(x for x in s.get_model() if x > 0)
            cols = [[(-1 if v == v0 else next(c for c in range(4) if self.Cv[t][v][c] in m)) for v in range(V)] for t in range(20)]
            cuts = 0
            for t in range(20):                                            # 1-step locks (automatic on closed cycles)
                i0, i1, i2, i3, i4, _, _ = self.swaps[t]
                for pr, tgt in (((self.bcols[t][i1], self.bcols[t][i3]), self.cyc[i3]), ((self.bcols[t][i1], self.bcols[t][i4]), self.cyc[i4])):
                    vis = uc.kempe_comp(self.adj, v0, cols[t], self.cyc[i1], pr)
                    if tgt not in vis:
                        bnd = {w for x in vis for w in self.adj[x] if w != v0 and w not in vis}
                        s.add_clause([self.Cv[t][w][pr[0]] for w in bnd] + [self.Cv[t][w][pr[1]] for w in bnd])
                        cuts += 1
            if cuts == 0 and self.PK in assumps:
                cuts = uc.add_pocket_cuts_22(s, self.T, v0, self.cyc, Cf, Ff, cols, guard=self.PK)
            if cuts == 0:
                for tp in range(20):
                    if self.P[tp] in m:
                        ok, S_cert = uc.steiner_anchored_spin_cert(self.T, v0, self.cyc, cols[tp])
                        if not ok:
                            s.add_clause([-self.P[tp]] + [(-self.Sv[tp][v] if cols[tp][v] in (2, 3) else self.Sv[tp][v]) for v in S_cert if v not in self.cyc_s])
                            cuts += 1
            if cuts == 0 and extra is not None:
                cuts = extra(cols)
            if cuts == 0:
                flips = [{v for v in range(1, V) if cols[t][v] != cols[(t + 1) % 20][v]} for t in range(20)]
                return True, cols, flips

    def model(self, name):
        if name == "C1-STRONG":
            return [-x for x in self.sel]
        if name == "C1-POCKET":
            return [-x for x in self.sel] + [self.PK]
        return list(self.sel)


def orientations(T, v0=0):
    c = uc.get_vertex_cycle(T, v0)
    return (("fwd", c), ("rev", list(reversed(c))))


def minimize_core(lab, fixed, cand):
    r, core, _ = lab.solve(fixed + cand)
    assert r is False
    cur = [x for x in cand if x in set(core)]
    i = 0
    while i < len(cur):
        trial = cur[:i] + cur[i + 1:]
        r, core, _ = lab.solve(fixed + trial)
        if r is False:
            cur = [x for x in trial if x in set(core)]
        else:
            i += 1
    return cur


def depth_of(lab, t, col_t):
    E = lab.E_true(t, col_t)
    src = lab.cyc[lab.swaps[t][2]]
    d = {src: 0}
    q = deque([src])
    while q:
        x = q.popleft()
        for y in lab.adj[x]:
            if y in E and y not in d:
                d[y] = d[x] + 1
                q.append(y)
    return max(d.values())


# ---------------------------------------------------------------------------------------------------------------
def cmd_contrast(name, MD=None):
    T = GRAPHS[name]()
    for orient, cyc in orientations(T):
        lab = Lab(T, 0, cyc, MD=MD)
        cs = lab.cyc_s
        gP, gF, gK, AL = lab.g_peo(), lab.g_fse(), lab.g_kf_empty(), lab.new()

        def wl3a(cols):                                                    # AL: every phase has |L| > |R|
            n = 0
            for tp in range(20):
                L_sz, R_sz, Sw = uc.spin_wall_20c(T, 0, cyc, cols[tp])
                if L_sz <= R_sz:
                    lab.s.add_clause([-AL] + [(-lab.Sv[tp][v] if cols[tp][v] in (2, 3) else lab.Sv[tp][v]) for v in Sw if v not in cs])
                    n += 1
            return n
        for mdl in ("C1-POCKET", "TRUE", "C1-STRONG"):
            t0 = time.time()
            out = []
            for nm, g, ex in (("closed20", None, None), ("P-EO-viol", gP, None), ("FSE-viol", gF, None), ("Kf=empty", gK, None), ("all|L|>|R|", AL, wl3a)):
                r, _, _ = lab.solve(lab.model(mdl) + ([g] if g else []), extra=ex if g == AL else None, budget=4000000)
                out.append(f"{nm}:{res(r)}")
            print(f"{name} {orient} {mdl:9s} (tether depth {lab.MD if mdl == 'TRUE' else 'n/a'}): " + " | ".join(out) + f" ({time.time() - t0:.0f}s)", flush=True)
        lab.s.delete()


def cmd_islands(name, MD=None):
    T = GRAPHS[name]()
    for orient, cyc in orientations(T):
        MDX = (T["V"] - 2) if MD is None else MD
        lab = Lab(T, 0, cyc, MD=MDX, complete_to=MDX)
        r, cols, fl = lab.solve(lab.model("C1-POCKET") + [lab.g_deeper_than(MDX)])
        if r:
            st = {t: sorted(fl[t] - lab.E_true(t, cols[t])) for t in range(20) if fl[t] - lab.E_true(t, cols[t])}
            print(f"{name} {orient}: C1-POCKET cycle recolouring outside E_t: SAT {st}", flush=True)
        else:
            print(f"{name} {orient}: no C1-POCKET cycle recolours a vertex outside E_t (within depth {MDX}) => C1-POCKET = TRUE here", flush=True)
        lab.s.delete()


def cmd_cores():
    T = uc.build_t67()
    cyc = uc.get_vertex_cycle(T, 0)
    V = T["V"]
    lab = Lab(T, 0, cyc, MD=40, per_vertex_sel=True)
    allv = [lab.selv[t][v] for t in range(20) for v in range(1, V)]
    for pair in ((1, 2), (0, 5)):
        fixed = [lab.P[pair[0]], lab.P[pair[1]]] + allv
        c1 = sorted(lab.sel.index(x) for x in minimize_core(lab, fixed, list(lab.sel)))
        c2 = sorted(lab.sel.index(x) for x in minimize_core(lab, fixed, list(reversed(lab.sel))))
        print(f"T67 [{pair[0]},{pair[1]}]: minimal tethered-phase cores {c1} and {c2}", flush=True)
        for phases in {tuple(c1), tuple(c2)}:
            fx = [lab.P[pair[0]], lab.P[pair[1]]] + [(lab.sel[t] if t in phases else -lab.sel[t]) for t in range(20)]
            fx += [lab.selv[t][v] for t in range(20) if t not in phases for v in range(1, V)]
            core = minimize_core(lab, fx, [lab.selv[t][v] for t in phases for v in range(1, V)])
            print(f"    phases {list(phases)}: minimal tethered (phase, vertex) core " + str(sorted((t, lab.selv[t].index(x)) for x in core for t in phases if x in lab.selv[t])), flush=True)


def cmd_single():
    T = uc.build_t67()
    cyc = uc.get_vertex_cycle(T, 0)
    lab = Lab(T, 0, cyc, MD=40)
    base = [lab.sel[0]] + [-lab.sel[t] for t in range(1, 20)]
    print("tether only phase 0; single alpha-safe phase:", "".join("S" if lab.solve(base + [lab.P[i]])[0] else "U" for i in range(20)), flush=True)
    uns = [(i, j) for i in range(20) for j in range(i + 1, 20) if not lab.solve(base + [lab.P[i], lab.P[j]])[0]]
    print("tether only phase 0; UNSAT pairs:", uns, flush=True)
    c1s = lab.model("C1-STRONG")
    print("pure C1-STRONG; UNSAT pairs:", [(i, j) for i in range(20) for j in range(i + 1, 20) if not lab.solve(c1s + [lab.P[i], lab.P[j]])[0]], flush=True)


def cmd_deep(name, MD, n=4):
    T = GRAPHS[name]()
    for orient, cyc in orientations(T):
        lab = Lab(T, 0, cyc, MD=MD, complete_to=18)
        g, gP, gF, gK = lab.g_deeper_than(18), lab.g_peo(), lab.g_fse(), lab.g_kf_empty()
        true = lab.model("TRUE")
        blk = lab.new()
        for it in range(n):
            r, cols, _ = lab.solve(true + [g, blk])
            if not r:
                print(f"{name} {orient}: no (further) closed TRUE cycle with E_t depth in [19,{MD}]", flush=True)
                break
            assert all(uc.ueno_step_plus_raw(T, 0, cyc, cols[t]) == cols[(t + 1) % 20] for t in range(20))
            kf = [v for v in lab.interior if len({cols[t][v] for t in range(20)}) == 1]
            print(f"{name} {orient} deep cycle {it}: depths {[depth_of(lab, t, cols[t]) for t in range(20)]} K_frozen={kf} "
                  f"alpha-safe phases {[t for t in range(20) if lab.alpha_safe(cols[t])]}", flush=True)
            lab.s.add_clause([-blk] + [-lab.Cv[0][v][cols[0][v]] for v in lab.interior])
        for nm, ass in (("P-EO-viol", [gP]), ("FSE-viol", [gF]), ("Kf=empty", [gK]), ("all 20 alpha-safe", list(lab.P))):
            r, _, _ = lab.solve(true + ass)
            print(f"{name} {orient} TRUE with tether depth <= {MD}: {nm}: {res(r)}", flush=True)
        lab.s.delete()


def cmd_rootcause():
    T = uc.build_v71_i6c()
    V = T["V"]
    cyc = uc.get_vertex_cycle(T, 0)
    cyc_s = set(cyc)
    for MD in (18, 26):
        t0 = time.time()
        s, Cvar, Fvar, Svar, top_id, add_locks = uc.make_closed_true_ueno_20_solver(T, 0, cyc, MD=MD)
        P = [top_id + 1 + t for t in range(20)]
        g = top_id + 21
        s.add_clause([-g] + [P[2 * k] for k in range(10)])
        s.add_clause([-g] + [P[2 * k + 1] for k in range(10)])
        s.solve()
        out = None
        while out is None:
            if not s.solve(assumptions=[g]):
                out = "UNSAT"
                break
            m = set(x for x in s.get_model() if x > 0)
            cols = [[(-1 if v == 0 else next(c for c in range(4) if Cvar(t, v, c) in m)) for v in range(V)] for t in range(20)]
            cuts = add_locks(cols)
            if cuts == 0:
                for tp in range(20):
                    if P[tp] in m:
                        ok, S_cert = uc.steiner_anchored_spin_cert(T, 0, cyc, cols[tp])
                        if not ok:
                            s.add_clause([-P[tp]] + [(-Svar(tp, v) if cols[tp][v] in (2, 3) else Svar(tp, v)) for v in S_cert if v not in cyc_s])
                            cuts += 1
            if cuts == 0:
                assert all(uc.ueno_step_plus_raw(T, 0, cyc, cols[t]) == cols[(t + 1) % 20] for t in range(20))
                out = f"SAT, alpha-safe phases {[t for t in range(20) if uc.steiner_anchored_spin_cert(T, 0, cyc, cols[t])[0]]}"
        print(f"V71_I6C make_closed_true_ueno_20_solver(MD={MD}), P-EO negation: {out} ({time.time() - t0:.0f}s)", flush=True)
        s.delete()


def cmd_poles(name, v0s=None):
    T = GRAPHS[name]()
    V, adj = T["V"], T["adj"]
    deg5 = [v for v in range(V) if len(adj[v]) == 5]
    print(name, "degree-5 vertices:", deg5, flush=True)
    for v0 in (v0s or deg5):
        for orient, cyc in orientations(T, v0):
            t0 = time.time()
            lab = Lab(T, v0, cyc)                                          # exact tether, MD = |V|-2
            true = lab.model("TRUE")
            r, cols, _ = lab.solve(true, budget=3000000)
            line = f"{name} v0={v0} {orient}: closed20={res(r)}"
            if r:
                gL, aux = lab.new(), []
                for t in range(20):
                    a = lab.new()
                    lab.s.add_clause([-a, lab.P[t]]); lab.s.add_clause([-a, lab.P[(t + 1) % 20]])
                    aux.append(a)
                lab.s.add_clause([-gL] + aux)
                for nm, ass in (("Kf=empty", [lab.g_kf_empty()]), ("P-EO-viol", [lab.g_peo()]), ("FSE-viol", [lab.g_fse()]), ("L1-viol", [gL]), ("all20safe", list(lab.P))):
                    line += f" | {nm}:{res(lab.solve(true + ass, budget=3000000)[0])}"
            print(line, f"({time.time() - t0:.0f}s)", flush=True)
            lab.s.delete()


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    cmd = a[0]
    if cmd == "contrast":
        cmd_contrast(a[1], int(a[2]) if len(a) > 2 else None)
    elif cmd == "islands":
        cmd_islands(a[1], int(a[2]) if len(a) > 2 else None)
    elif cmd == "cores":
        cmd_cores()
    elif cmd == "single":
        cmd_single()
    elif cmd == "deep":
        cmd_deep(a[1], int(a[2]), int(a[3]) if len(a) > 3 else 4)
    elif cmd == "rootcause":
        cmd_rootcause()
    elif cmd == "poles":
        cmd_poles(a[1], [int(x) for x in a[2].split(",")] if len(a) > 2 else None)
    else:
        sys.exit(__doc__)
