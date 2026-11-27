#!/usr/bin/env python3
"""
collab_sat_step5.py -- exact SAT-based decision procedure for Step 5 moves (independent second engine).

QUESTION decided here, for a simple connected cubic graph G (planar or not), a perfect matching M and an
integer `target`:

    does ONE simple M-alternating cycle A exist with  n_odd(M xor A) <= target ?

(n_odd = number of odd cycles of the 2-factor E \\ M.  With target = n_odd(M) - 2 this is exactly
 "engine cls == 1", i.e. Conjecture-5.1-at-this-state.)

ENCODING (PySAT, CaDiCaL 1.5.3 by default).  M' := M xor A is the unknown perfect matching.
  m_e, a_e, b_e   one-hot "colour" of every edge e:  m_e  <=>  e in M',  a_e / b_e = the two colours used on
                  the 2-factor E \\ M'.
  d_v             "defect" at vertex v: the two non-M' edges at v are allowed to carry the same colour.
  exactly one of m_e, a_e, b_e per edge;  exactly one m-edge per vertex;
  (-a_e -a_f d_v), (-b_e -b_f d_v) for the three edge pairs at v;   sum_v d_v <= target  (incremental totalizer).
  Soundness of the defect count:  along a cycle of E \\ M' the colours alternate except at defect vertices, so a
  cycle of length L carries #defects == L (mod 2): every odd cycle needs >= 1 defect, an even cycle needs none.
  Hence  "exists (a, b, d) with sum d <= target"  <=>  n_odd(M') <= target.   (target 0 = Tait colouring.)
  Redundant clauses (a_e1 a_e2 a_e3 d_v), (b_e1 b_e2 b_e3 d_v) and the symmetry breaker -b_{e0} (swap a/b on the
  cycle through e0) only speed things up.

CONNECTIVITY ("M xor M' is ONE cycle") is enforced lazily.  After each model, D = M xor M' is decomposed into
its alternating cycles A_1..A_k:
  k == 0  (M' = M, only possible if target >= n_odd(M)): add  OR_{e in M} -m_e  and re-solve.
  k == 1  answer YES with A_1.
  k >= 2  each A_i is tested directly (is n_odd(M xor A_i) <= target ?  -> YES with A_i); otherwise we add
     (C1) the "component cut"   OR_{e in A_i \\ M} -m_e .
          VALID: every vertex of A_i is covered by a non-M edge of A_i, so a matching M' containing all of
          A_i \\ M agrees with M xor A_i on V(A_i); then A_i is a connected component of M xor M'.  If M xor M'
          is a single cycle it equals A_i, i.e. M' = M xor A_i, which was just tested and misses the target.
          So no solution contains all non-M edges of A_i.
     (C2) (cuts="strong" only) the "subtour cut" for S = V(A_i):
              [D touches S] and [D touches V \\ S]  ->  OR_{e in delta(S)} m_e .
          VALID: S is closed under M-mates, so delta(S) contains no M edge; a single cycle D meeting both S and
          its complement uses an edge of delta(S), and that edge is in D \\ M = M' \\ M.  "D touches X" is
          encoded with one fresh variable t and the one-sided definitions (m_f OR t) for the M-edges f inside X
          (f not in M'  <=>  f in D); one-sided definitions never remove a solution.
          (C2 implies C1 for all M' except M xor A_i itself, which the target constraint already excludes.)
  UNSAT  ->  NO.   Every cut is guarded by a per-state activation literal, so ONE solver per graph is reused
  for all states and all targets (learnt clauses about the colouring structure are shared).

Every YES returns the cycle (format of collab_s5.flip: [s, M(s), x, M(x), ...]) and is re-verified here by
re-tracing the 2-factor; the self-check additionally re-verifies with collab_s5.ref_potential.

Timeouts: the solver is driven in conflict-budget slices and the wall clock is checked between slices, so a
call returns "unknown" shortly after `timeout` seconds (default and hard cap: 30 s).
"""
from __future__ import annotations

import time

from pysat.card import ITotalizer
from pysat.solvers import Solver

YES, NO, UNKNOWN = "yes", "no", "unknown"
HARD_TIMEOUT = 30.0


# ----------------------------------------------------------------------------- plain-python graph helpers
def cubic_edges(adj):
    n = len(adj)
    edges = sorted({(min(u, v), max(u, v)) for u in range(n) for v in adj[u]})
    assert len(edges) == 3 * n // 2 and all(len(set(a)) == 3 for a in adj), "simple cubic graph expected"
    return edges


def two_factor_cycles(adj, mate):
    """Cycles (vertex lists) of the 2-factor E \\ M."""
    n = len(adj)
    seen = [False] * n
    out = []
    for s in range(n):
        if seen[s]:
            continue
        cyc, prev, cur = [], -1, s
        while not seen[cur]:
            seen[cur] = True
            cyc.append(cur)
            a, b = [x for x in adj[cur] if x != mate[cur]]
            nxt = b if a == prev else a
            prev, cur = cur, nxt
        out.append(cyc)
    return out


def n_odd_of(adj, mate):
    return sum(len(c) & 1 for c in two_factor_cycles(adj, mate))


def is_perfect_matching(adj, mate):
    n = len(adj)
    return len(mate) == n and all(0 <= mate[u] < n and mate[mate[u]] == u and mate[u] in adj[u] for u in range(n))


def flip_cycle(mate, cycle):
    """M xor A for A = [s, M(s), x, M(x), ...] (same convention as collab_s5.flip)."""
    m2 = list(mate)
    k = len(cycle)
    for t in range(1, k, 2):
        a, b = cycle[t], cycle[(t + 1) % k]
        m2[a], m2[b] = b, a
    return m2


def check_alternating_cycle(adj, mate, cycle):
    """True iff `cycle` is a simple M-alternating cycle in the convention [s, M(s), x, M(x), ...]."""
    k = len(cycle)
    if k < 4 or k & 1 or len(set(cycle)) != k:
        return False
    for t in range(k):
        a, b = cycle[t], cycle[(t + 1) % k]
        if b not in adj[a]:
            return False
        if (t & 1) == 0 and mate[a] != b:
            return False
        if (t & 1) == 1 and mate[a] == b:
            return False
    return True


def difference_cycles(mate, mate2):
    """Components of M xor M' as alternating cycles [s, M(s), M'(M(s)), ...]."""
    n = len(mate)
    seen = [False] * n
    out = []
    for s in range(n):
        if seen[s] or mate[s] == mate2[s]:
            continue
        cyc = []
        cur = s
        while not seen[cur]:
            seen[cur] = True
            x = mate[cur]
            seen[x] = True
            cyc.append(cur)
            cyc.append(x)
            cur = mate2[x]
        out.append(cyc)
    return out


# ----------------------------------------------------------------------------- the solver
class SatStep5:
    """One incremental SAT solver per graph; decide(mate, target) for any number of states."""

    def __init__(self, G, solver: str = "cadical153", kmax: int = 6, cuts: str = "strong", phases: str = "m",
                 slice_conflicts: int = 20000):
        self.adj = [list(a) for a in (G.adj if hasattr(G, "adj") else G)]
        self.n = n = len(self.adj)
        self.edges = cubic_edges(self.adj)
        self.E = E = len(self.edges)
        self.eid = {e: i for i, e in enumerate(self.edges)}
        self.inc = [[self.eid[(min(u, v), max(u, v))] for v in self.adj[u]] for u in range(n)]
        self.solver_name = solver
        self.cuts = cuts
        self.phases = phases
        self.slice_conflicts = slice_conflicts
        self.kmax = max(0, min(kmax, n))
        self.nvars = 3 * E + n
        self.calls = 0
        self.stats_total = {"models": 0, "cuts_c1": 0, "cuts_c2": 0, "solver_calls": 0, "time": 0.0}
        self._build()

    # variable numbering
    def vm(self, e):
        return 1 + e

    def va(self, e):
        return 1 + self.E + e

    def vb(self, e):
        return 1 + 2 * self.E + e

    def vd(self, v):
        return 1 + 3 * self.E + v

    def _new_var(self):
        self.nvars += 1
        return self.nvars

    def _build(self):
        E, n = self.E, self.n
        cl = []
        for e in range(E):
            m, a, b = self.vm(e), self.va(e), self.vb(e)
            cl += [[m, a, b], [-m, -a], [-m, -b], [-a, -b]]
        for v in range(n):
            e1, e2, e3 = self.inc[v]
            d = self.vd(v)
            cl.append([self.vm(e1), self.vm(e2), self.vm(e3)])
            for (x, y) in ((e1, e2), (e1, e3), (e2, e3)):
                cl.append([-self.vm(x), -self.vm(y)])
                cl.append([-self.va(x), -self.va(y), d])
                cl.append([-self.vb(x), -self.vb(y), d])
            cl.append([self.va(e1), self.va(e2), self.va(e3), d])  # redundant
            cl.append([self.vb(e1), self.vb(e2), self.vb(e3), d])  # redundant
        cl.append([-self.vb(0)])  # symmetry: edge 0, if on the 2-factor, has colour a
        self.solver = Solver(name=self.solver_name, bootstrap_with=cl)
        self.n_base_clauses = len(cl)
        # incremental totalizer over the defect variables: assuming -rhs[k] enforces sum d <= k  (k <= kmax)
        self.tot = ITotalizer(lits=[self.vd(v) for v in range(n)], ubound=self.kmax, top_id=self.nvars)
        self.nvars = max(self.nvars, self.tot.top_id)
        for c in self.tot.cnf.clauses:
            self.solver.add_clause(c)
        self.n_base_clauses += len(self.tot.cnf.clauses)

    def close(self):
        if self.solver is not None:
            self.solver.delete()
            self.solver = None
            self.tot.delete()

    def __del__(self):
        try:
            self.close()
        except Exception:
            pass

    # ------------------------------------------------------------------ main entry
    def decide(self, mate, target: int, timeout: float = HARD_TIMEOUT, try_components: bool = True):
        """Returns dict(status=yes|no|unknown, cycle, n_odd_new, n_odd, models, cuts, conflicts, time)."""
        t0 = time.perf_counter()
        timeout = min(float(timeout), HARD_TIMEOUT)
        deadline = t0 + timeout
        adj, n, E = self.adj, self.n, self.E
        mate = list(mate)
        assert is_perfect_matching(adj, mate), "mate is not a perfect matching of the graph"
        assert target >= 0
        if target > self.kmax:
            raise ValueError("target %d exceeds kmax=%d of this SatStep5 instance" % (target, self.kmax))
        nodd0 = n_odd_of(adj, mate)
        S = self.solver
        self.calls += 1
        in_M = [False] * E
        medge = [0] * n  # edge id of the M-edge at v
        for u in range(n):
            e = self.eid[(min(u, mate[u]), max(u, mate[u]))]
            in_M[e] = True
            medge[u] = e
        if self.phases == "m":
            S.set_phases([self.vm(e) if in_M[e] else -self.vm(e) for e in range(E)])
        act = self._new_var()
        assumptions = [act, -self.tot.rhs[target]]
        aux_units = []
        res = {"status": UNKNOWN, "cycle": None, "n_odd_new": None, "n_odd": nodd0, "target": target,
               "models": 0, "cuts": 0, "solver_calls": 0}
        conf0 = self._conflicts()
        try:
            while True:
                # ---- one (budgeted) solver call
                while True:
                    if self.slice_conflicts > 0:
                        S.conf_budget(self.slice_conflicts)
                        r = S.solve_limited(assumptions=assumptions)
                    else:
                        r = S.solve(assumptions=assumptions)
                    res["solver_calls"] += 1
                    if r is not None:
                        break
                    if time.perf_counter() > deadline:
                        return res  # unknown
                if r is False:
                    res["status"] = NO
                    return res
                model = S.get_model()
                res["models"] += 1
                mate2 = [-1] * n
                for e in range(E):
                    if model[e] > 0:  # m_e is variable e+1
                        u, v = self.edges[e]
                        assert mate2[u] == -1 and mate2[v] == -1
                        mate2[u], mate2[v] = v, u
                assert -1 not in mate2
                comps = difference_cycles(mate, mate2)
                if not comps:  # M' == M
                    S.add_clause([-act] + [-self.vm(e) for e in range(E) if in_M[e]])
                    res["cuts"] += 1
                    continue
                if len(comps) == 1:
                    A = comps[0]
                    k2 = n_odd_of(adj, mate2)
                    assert k2 <= target, "model violates the target: encoding bug"
                    res.update(status=YES, cycle=A, n_odd_new=k2)
                    return res
                bad = []
                for A in comps:
                    if try_components:
                        k2 = n_odd_of(adj, flip_cycle(mate, A))
                        if k2 <= target:
                            res.update(status=YES, cycle=A, n_odd_new=k2)
                            return res
                    bad.append(A)
                if not try_components:
                    # without the direct test (C1) would be unsound, so only (C2) may be used
                    assert self.cuts == "strong"
                for A in bad:
                    if try_components:
                        # (C1): not all non-M edges of A_i   (pairs (A[1],A[2]), (A[3],A[4]), ...)
                        k = len(A)
                        c1 = [-act]
                        for t in range(1, k, 2):
                            a, b = A[t], A[(t + 1) % k]
                            c1.append(-self.vm(self.eid[(min(a, b), max(a, b))]))
                        S.add_clause(c1)
                        res["cuts"] += 1
                        self.stats_total["cuts_c1"] += 1
                    if self.cuts == "strong":
                        inS = [False] * n
                        for v in A:
                            inS[v] = True
                        tS, uS = self._new_var(), self._new_var()
                        aux_units += [tS, uS]
                        for e in range(E):
                            if in_M[e]:
                                S.add_clause([self.vm(e), tS if inS[self.edges[e][0]] else uS])
                        c2 = [-act, -tS, -uS]
                        for e in range(E):
                            u, v = self.edges[e]
                            if inS[u] != inS[v]:
                                c2.append(self.vm(e))
                        S.add_clause(c2)
                        res["cuts"] += 1
                        self.stats_total["cuts_c2"] += 1
                if time.perf_counter() > deadline:
                    return res
        finally:
            # retire this state's cuts: the activation literal is switched off for good
            S.add_clause([-act])
            for t in aux_units:
                S.add_clause([t])
            res["conflicts"] = self._conflicts() - conf0
            res["time"] = time.perf_counter() - t0
            self.stats_total["models"] += res["models"]
            self.stats_total["solver_calls"] += res["solver_calls"]
            self.stats_total["time"] += res["time"]

    def _conflicts(self):
        try:
            return self.solver.accum_stats().get("conflicts", 0)
        except Exception:
            return 0

    # ------------------------------------------------------------------ plain colourability (no M)
    def min_odd_matching(self, target: int = 0, timeout: float = HARD_TIMEOUT):
        """Any perfect matching M' with n_odd(M') <= target (target 0: a Tait colouring class), or None/'unknown'."""
        deadline = time.perf_counter() + min(float(timeout), HARD_TIMEOUT)
        S = self.solver
        while True:
            S.conf_budget(self.slice_conflicts)
            r = S.solve_limited(assumptions=[-self.tot.rhs[target]])
            if r is not None:
                break
            if time.perf_counter() > deadline:
                return UNKNOWN
        if r is False:
            return None
        model = S.get_model()
        mate2 = [-1] * self.n
        for e in range(self.E):
            if model[e] > 0:
                u, v = self.edges[e]
                mate2[u], mate2[v] = v, u
        assert n_odd_of(self.adj, mate2) <= target
        return mate2


_CACHE = {}


def sat_lower_exists(G, mate, target, timeout: float = HARD_TIMEOUT, solver: str = "cadical153",
                     cuts: str = "strong"):
    """Exact decision: is there ONE simple M-alternating cycle A with n_odd(M xor A) <= target ?

    Returns (status, cycle, info):  status in {"yes", "no", "unknown"};  cycle is the witness for "yes"
    (re-verified: simple, M-alternating, n_odd(M xor A) <= target);  info = statistics dict.
    One incremental solver is cached per graph object."""
    adj = G.adj if hasattr(G, "adj") else G
    key = (id(G), solver, cuts)
    ent = _CACHE.get(key)
    if ent is None or ent[0] != adj or ent[1].kmax < target:
        if ent is not None:
            ent[1].close()
        if len(_CACHE) > 8:
            for k in list(_CACHE):
                _CACHE.pop(k)[1].close()
        ent = ([list(a) for a in adj], SatStep5(adj, solver=solver, kmax=max(6, target), cuts=cuts))
        _CACHE[key] = ent
    res = ent[1].decide(mate, target, timeout)
    if res["status"] == YES:
        A = res["cycle"]
        assert check_alternating_cycle(ent[0], mate, A), "witness is not a simple alternating cycle"
        assert n_odd_of(ent[0], flip_cycle(mate, A)) == res["n_odd_new"] <= target, "witness misses the target"
    return res["status"], res["cycle"], res


if __name__ == "__main__":
    # tiny smoke test; the real validation lives in collab_sat_selfcheck.py
    import collab_s5 as s5

    G = s5.dual_of_triangulation(s5.icosahedron_faces(), "dodecahedron")
    pms = G.all_pms()
    bad = 0
    for m in pms:
        k = n_odd_of(G.adj, m)
        if k == 0:
            continue
        st, cyc, info = sat_lower_exists(G, m, k - 2)
        eng = G.analyze(m)["cls"]
        bad += (st == YES) != (eng == 1)
    print("dodecahedron: %d matchings, SAT/engine disagreements: %d" % (len(pms), bad))
    raise SystemExit(1 if bad else 0)
