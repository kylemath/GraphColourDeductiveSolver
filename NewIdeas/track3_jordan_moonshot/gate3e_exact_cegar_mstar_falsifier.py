#!/usr/bin/env python3
"""Track 3 — Gate 3E: Exact Zero-Sampling CEGAR-SAT Falsifier & Certifier for
`m*(T, xy, phi) <= K_0` (`K_0 = 4, 5, 6`) on Strictly-`I6C` Spheres!

Searches over ALL proper 4-colorings `phi` of `(T \\ {xy}) / {z1 = z2}` (`phi(x)=phi(y)=0, phi(z1)=phi(z2)=2`)
for ANY `BOTH_SL` state satisfying `m*(T, xy, phi) > K_0`, using 100% mathematically sound planar
separator & boundary-coboundary blocking clauses (ZERO heuristic over-blocking, ZERO depth truncation!).

Built-In Soundness & Completeness Calibration Gate:
  1. `Errera` (V=17, 45 edges):
       - `K_0 = 4`: MUST return `SAT` (catching one of the 10 known `m* = 5` `BOTH_SL` states!), AND
         verifies that ZERO blocking clauses ever falsify any of the 10 exhaustive `m* = 5` witnesses!
       - `K_0 = 5`: MUST return `UNSAT` across 100% of edge orbits!
  2. `ChiralHB_L5_STRICT_I6C` (V=27, 75 edges):
       - `K_0 = 4`: MUST return `SAT` (catching one of the 22 known `m* = 5` `BOTH_SL` states!), AND
         verifies ZERO false blocks across all 22 exhaustive `m* = 5` witnesses!
       - `K_0 = 5`: MUST return `UNSAT` across 100% of edge orbits!

Target Strictly-`I6C` Discovery Sweep (`K_0 = 5`, escalating to `K_0 = 6, 7` if `SAT`!):
  - `Grinberg44` (V=24, non-Hamiltonian `strict_I6C`, 100% of edge orbits)
  - `Grinberg46` (V=25, non-Hamiltonian `strict_I6C`, 100% of edge orbits)
  - `ChiralHB_L9_STRICT_I6C` (V=47, long barrel `strict_I6C`)
  - `Err^4_STRICT_I6C` (V=47, 4-spliced Errera Pachner-stabilized `strict_I6C`)
  - `V71_I6C` (V=71, `strict_I6C`)
"""
from __future__ import annotations
import os
import sys
import time
from collections import Counter, defaultdict, deque

import networkx as nx
from networkx.algorithms import isomorphism
from pysat.solvers import Solver

REPO_ROOT = "/Users/kylemathewson/GraphColourDeductiveSolver"
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/moonshot1_heawood_f3"))
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/ueno_jordan_tether"))
sys.path.insert(0, "/Users/kylemathewson/.gemini/antigravity/brain/e9223762-c2b1-4ef7-ab6b-431eca7b9669/scratch")
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/track3_jordan_moonshot"))

import heawood_f3_explorer as hf
import dissect_gp9_and_stress_planar as dg
from collab_zoo_named_data import HOG
import ueno_core as uc
import trackB_kempe_locked_bond_anatomy as tb
import step_a2_coupled_regime_b_unlock as sa2
import flagship_a_i6c_d3_falsifier as fa3
import gate3a_inductive_quotient_lift as g3a
import gate3c_nonham_m5c4_polytope_fusion as g3c
import gate3d_coupled_coboundary_sac_and_small_disk as g3d


def shrink_vertex_separator(adj, V: int, cand_sep: set[int], srcs: set[int], dsts: set[int], forbid_edge=None) -> set[int]:
    """Greedily shrinks `cand_sep` (disjoint from `srcs` and `dsts`) to an inclusion-minimal vertex
    separator between `srcs` and `dsts` in `(V, adj \\ {forbid_edge})`."""
    assert cand_sep.isdisjoint(srcs) and cand_sep.isdisjoint(dsts)
    if not srcs or not dsts:
        return set()

    def separates(sep_set: set[int]) -> bool:
        vis = set(srcs)
        dq = deque(srcs)
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if forbid_edge is not None and {u, w} == forbid_edge:
                    continue
                if w in sep_set or w in vis:
                    continue
                if w in dsts:
                    return False
                vis.add(w)
                dq.append(w)
        return True

    assert separates(cand_sep), "Initial cand_sep does NOT separate srcs from dsts?!"
    cur = set(cand_sep)
    for v in sorted(cand_sep):
        if separates(cur - {v}):
            cur.remove(v)
    return cur


def get_edge_orbit_representatives(T: dict) -> list[tuple[int, int]]:
    """Computes exact undirected edge orbit representatives under `Aut(T)`."""
    V = T["V"]
    Gp = nx.Graph({u: T["adj"][u] for u in range(V)})
    gm = isomorphism.GraphMatcher(Gp, Gp)
    autos = list(gm.isomorphisms_iter())
    seen = set()
    reps = []
    for u, w in sorted(T["edges"]):
        e = (min(u, w), max(u, w))
        if e in seen:
            continue
        reps.append(e)
        for iso in autos:
            au, aw = iso[u], iso[w]
            seen.add((min(au, aw), max(au, aw)))
    return reps


class CoupledOuterEncoder:
    """Variable encoding for `phi : V(T) -> {0, 1, 2, 3}` on `(T \\ {x0, y0}) / {z1 = z2}`:
      - `p0(v) = 2*v + 1` (`phi(v) & 1`)
      - `p1(v) = 2*v + 2` (`(phi(v) >> 1) & 1 == t_a(v)`)
      - `tb(v) = 2*V + v + 1` (`p1(v) ^ p0(v) == t_b(v) == 1_{phi(v) in {1,2}}`)
    """

    def __init__(self, T: dict, x0: int, y0: int, z1: int, z2: int):
        self.T = T
        self.V = V = T["V"]
        self.x0 = x0
        self.y0 = y0
        self.z1 = z1
        self.z2 = z2
        self.clauses = []

        # Proper 4-coloring on all edges of T \ {x0, y0}:
        for u, w in T["edges"]:
            if {u, w} == {x0, y0}:
                continue
            for b0 in (0, 1):
                for b1 in (0, 1):
                    self.clauses.append([
                        -self.p0(u) if b0 else self.p0(u),
                        -self.p0(w) if b0 else self.p0(w),
                        -self.p1(u) if b1 else self.p1(u),
                        -self.p1(w) if b1 else self.p1(w),
                    ])

        # Define tb(v) <-> p1(v) ^ p0(v):
        for v in range(V):
            p0v, p1v, tbv = self.p0(v), self.p1(v), self.tb(v)
            self.clauses += [
                [-p1v, -p0v, -tbv],
                [p1v, p0v, -tbv],
                [-p1v, p0v, tbv],
                [p1v, -p0v, tbv],
            ]

        # Pin phi(x0) = phi(y0) = 0 and phi(z1) = phi(z2) = 2:
        for v0 in (x0, y0):
            self.clauses += [[-self.p0(v0)], [-self.p1(v0)]]
        for z in (z1, z2):
            self.clauses += [[-self.p0(z)], [self.p1(z)]]

    def p0(self, v: int) -> int:
        return 2 * v + 1

    def p1(self, v: int) -> int:
        return 2 * v + 2

    def tb(self, v: int) -> int:
        return 2 * self.V + v + 1

    def lit_team_eq(self, d_tag: str, v: int, val: int) -> int:
        """Literal asserting `t_d(phi(v)) == val` (`val in {0, 1}`)."""
        var = self.p1(v) if d_tag == "a" else self.tb(v)
        return var if val == 1 else -var

    def lits_phi_d_eq(self, d_tag: str, v: int, c_d: int) -> list[int]:
        """Conjunction of 2 literals asserting `phi^{(d)}(v) == c_d` (`c_d in {0, 1, 2, 3}`),
        where `phi^{(a)} = phi` and `phi^{(b)}` swaps colors `1 <-> 3` of `phi`!"""
        if d_tag == "a":
            c_orig = c_d
        else:
            c_orig = 3 if c_d == 1 else (1 if c_d == 3 else c_d)
        b0 = c_orig & 1
        b1 = (c_orig >> 1) & 1
        return [
            self.p0(v) if b0 else -self.p0(v),
            self.p1(v) if b1 else -self.p1(v),
        ]

    def decode_model(self, mod_set: set[int]) -> list[int]:
        return [
            (1 if self.p0(v) in mod_set else 0) + (2 if self.p1(v) in mod_set else 0)
            for v in range(self.V)
        ]

    def eval_lit_on_phi(self, lit: int, phi: list[int]) -> bool:
        var = abs(lit)
        pos = lit > 0
        if var <= 2 * self.V:
            v = (var - 1) // 2
            bit_idx = (var - 1) % 2
            b = (phi[v] >> bit_idx) & 1
        else:
            v = var - 2 * self.V - 1
            b = 1 if phi[v] in (1, 2) else 0
        return (b == 1) if pos else (b == 0)


def build_sound_lemma_b1_blocking_clause(enc: CoupledOuterEncoder, phi: list[int], d_tag: str) -> list[int] | None:
    """If `phi` is unlocked on Team `d_tag` (`'a'` or `'b'`) via `Lemma B.1 + Free Gauge`, returns a
    100%-sound blocking clause `OR_i -ell_i` (`all literals FALSE on phi`). Otherwise returns `None`."""
    T = enc.T
    V = enc.V
    adj = T["adj"]
    x0, y0 = enc.x0, enc.y0
    xy_set = {x0, y0}

    phi_d = list(phi) if d_tag == "a" else [3 if c == 1 else (1 if c == 3 else c) for c in phi]
    t_d = [0 if c in (0, 1) else 1 for c in phi_d]
    assert t_d[x0] == 0 and t_d[y0] == 0

    # Subcase 1A: x0 and y0 are NOT connected in (T \ {xy})[{t_d == 0}]!
    c_x0 = {x0}
    dq = deque([x0])
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if {u, w} == xy_set:
                continue
            if t_d[w] == 0 and w not in c_x0:
                c_x0.add(w)
                dq.append(w)
    if y0 not in c_x0:
        w_raw = {w for u in c_x0 for w in adj[u] if {u, w} != xy_set and w not in c_x0}
        assert all(t_d[w] == 1 for w in w_raw) and y0 not in w_raw
        w_min = shrink_vertex_separator(adj, V, w_raw, {x0}, {y0}, forbid_edge=xy_set)
        req_lits = [enc.lit_team_eq(d_tag, w, 1) for w in sorted(w_min)]
        return [-l for l in req_lits]

    # Subcase 1B: Search free-gauge lifts of `phi_d` (flipping detached {0,1}-components not containing {x0,y0},
    # and flipping {2,3}-components) for `y0 not in K_{x0, {0, c*}}(phi_g)`!
    # Identify components of (T \ {xy})[t_d == 0] and T[t_d == 1]:
    l_other = []
    vis0 = set(c_x0)
    for s in range(V):
        if t_d[s] == 0 and s not in vis0:
            cp = {s}
            vis0.add(s)
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for w in adj[u]:
                    if {u, w} != xy_set and t_d[w] == 0 and w not in vis0:
                        vis0.add(w)
                        cp.add(w)
                        dq.append(w)
            l_other.append(cp)

    w_comps = []
    vis1 = set()
    for s in range(V):
        if t_d[s] == 1 and s not in vis1:
            cp = {s}
            vis1.add(s)
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for w in adj[u]:
                    if t_d[w] == 1 and w not in vis1:
                        vis1.add(w)
                        cp.add(w)
                        dq.append(w)
            w_comps.append(cp)

    kf = len(l_other) + len(w_comps)
    found_g = None
    found_cstar = -1
    # Check mask=0 (`phi_d` itself!) FIRST so W_{flip} is empty whenever possible!
    for mask in range(1 << min(kf, 14)):
        pg = list(phi_d)
        for il, cp in enumerate(l_other):
            if (mask >> il) & 1:
                for v in cp:
                    pg[v] = 1 - pg[v]
        for iw, cp in enumerate(w_comps):
            if (mask >> (len(l_other) + iw)) & 1:
                for v in cp:
                    pg[v] = 5 - pg[v]
        for c_star in (2, 3):
            u_comp = {x0}
            dq = deque([x0])
            while dq:
                u = dq.popleft()
                for w in adj[u]:
                    if {u, w} != xy_set and pg[w] in (0, c_star) and w not in u_comp:
                        u_comp.add(w)
                        dq.append(w)
            if y0 not in u_comp:
                found_g = (pg, u_comp)
                found_cstar = c_star
                break
        if found_g is not None:
            break

    if found_g is None:
        return None

    pg, u_comp = found_g
    c_bar = 5 - found_cstar
    w_raw = {w for u in u_comp for w in adj[u] if {u, w} != xy_set and w not in u_comp}
    assert y0 not in w_raw and all(pg[w] in (1, c_bar) for w in w_raw)
    w_min = shrink_vertex_separator(adj, V, w_raw, {x0}, {y0}, forbid_edge=xy_set)

    w0_keep = {w for w in w_min if t_d[w] == 0 and phi_d[w] == 1}
    w0_flip = {w for w in w_min if t_d[w] == 0 and phi_d[w] == 0}
    w1_keep = {w for w in w_min if t_d[w] == 1 and phi_d[w] == c_bar}
    w1_flip = {w for w in w_min if t_d[w] == 1 and phi_d[w] == found_cstar}
    assert len(w0_keep) + len(w0_flip) + len(w1_keep) + len(w1_flip) == len(w_min)

    req_lits = set()
    for w in w_min:
        req_lits.update(enc.lits_phi_d_eq(d_tag, w, phi_d[w]))

    # Separator for w0_flip against {x0, y0} U w0_keep in (T \ {xy})[t_d == 0]:
    if w0_flip:
        c0_flip = set()
        dq = deque(w0_flip)
        c0_flip.update(w0_flip)
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if {u, w} != xy_set and t_d[w] == 0 and w not in c0_flip:
                    c0_flip.add(w)
                    dq.append(w)
        targets0 = {x0, y0} | w0_keep
        assert c0_flip.isdisjoint(targets0)
        b0_raw = {b for u in c0_flip for b in adj[u] if {u, b} != xy_set and b not in c0_flip}
        assert all(t_d[b] == 1 for b in b0_raw) and b0_raw.isdisjoint(targets0)
        b0_min = shrink_vertex_separator(adj, V, b0_raw, w0_flip, targets0, forbid_edge=xy_set)
        for b in b0_min:
            req_lits.add(enc.lit_team_eq(d_tag, b, 1))

    # Separator for w1_flip against w1_keep in T[t_d == 1]:
    if w1_flip and w1_keep:
        c1_flip = set(w1_flip)
        dq = deque(w1_flip)
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if t_d[w] == 1 and w not in c1_flip:
                    c1_flip.add(w)
                    dq.append(w)
        assert c1_flip.isdisjoint(w1_keep)
        b1_raw = {b for u in c1_flip for b in adj[u] if b not in c1_flip}
        assert all(t_d[b] == 0 for b in b1_raw) and b1_raw.isdisjoint(w1_keep)
        b1_min = shrink_vertex_separator(adj, V, b1_raw, w1_flip, w1_keep, forbid_edge=None)
        for b in b1_min:
            req_lits.add(enc.lit_team_eq(d_tag, b, 0))

    return [-l for l in sorted(req_lits)]


def build_sound_small_disk_blocking_clause(
    enc: CoupledOuterEncoder, phi: list[int], d_tag: str, D: set[int]
) -> list[int]:
    """Given a verified Jordan disk `D` (`|D| <= K_0`, `|{x0, y0} cap D| == 1`) valid for `phi` on Team `d_tag`,
    constructs an exact, 100%-sound blocking clause `OR_i -ell_i` (`all literals FALSE on phi`)!
    """
    T = enc.T
    V = enc.V
    adj = T["adj"]
    phi_d = list(phi) if d_tag == "a" else [3 if c == 1 else (1 if c == 3 else c) for c in phi]
    t_d = [0 if c in (0, 1) else 1 for c in phi_d]

    # Recover an explicit valid `eps` assignment (`phi*(v) = (phi_d(v) ^ 2*1_{v in D}) ^ eps_v`) via 2-coloring T[t*=0], T[t*=1]:
    t_star = [t_d[v] ^ (1 if v in D else 0) for v in range(V)]
    eps = [0] * V
    for tau in (0, 1):
        verts_tau = {v for v in range(V) if t_star[v] == tau}
        # Properly 2-color T[verts_tau]; prefer eps=0 on exterior components whenever possible to minimize B_{k,1}!
        vis = {}
        # Visit vertices in V \ D first so untouched exterior components default to eps = 0!
        order = sorted(verts_tau - D) + sorted(verts_tau & D)
        for s in order:
            if s not in vis:
                vis[s] = phi_d[s] & 1  # sets eps[s] = 0!
                dq = deque([s])
                while dq:
                    u = dq.popleft()
                    for w in adj[u]:
                        if w in verts_tau:
                            if w not in vis:
                                vis[w] = 1 - vis[u]
                                dq.append(w)
                            else:
                                assert vis[w] == 1 - vis[u]
        for v in verts_tau:
            eps[v] = (phi_d[v] & 1) ^ vis[v]

    # Verify proper 4-coloring phi* on ALL edges of T:
    phi_star = [(phi_d[v] ^ (2 if v in D else 0)) ^ eps[v] for v in range(V)]
    for u, w in T["edges"]:
        assert phi_star[u] != phi_star[w], f"Invalid phi_star on edge {(u, w)}?!"

    out_bdy = {w for u in D for w in adj[u] if w not in D}
    req_lits = set()
    for v in (D | out_bdy):
        req_lits.update(enc.lits_phi_d_eq(d_tag, v, phi_d[v]))

    # Subgraph `G_out = T[V \ D]` (build adjacency restricted to `V \ D`):
    adj_out = [set() for _ in range(V)]
    for u in range(V):
        if u in D:
            continue
        for w in adj[u]:
            if w not in D:
                adj_out[u].add(w)

    for k in (0, 1):
        bk0 = {w for w in out_bdy if t_d[w] == k and eps[w] == 0}
        bk1 = {w for w in out_bdy if t_d[w] == k and eps[w] == 1}
        if not bk0 or not bk1:
            continue
        hk1 = set(bk1)
        dq = deque(bk1)
        while dq:
            u = dq.popleft()
            for w in adj_out[u]:
                if t_d[w] == k and w not in hk1:
                    hk1.add(w)
                    dq.append(w)
        assert hk1.isdisjoint(bk0), "Parity contradiction in G_out?!"
        sk_raw = {s for u in hk1 for s in adj_out[u] if s not in hk1}
        assert all(t_d[s] == 1 - k for s in sk_raw) and sk_raw.isdisjoint(bk0)
        sk_min = shrink_vertex_separator(adj_out, V, sk_raw, bk1, bk0, forbid_edge=None)
        for s in sk_min:
            req_lits.add(enc.lit_team_eq(d_tag, s, 1 - k))

    return [-l for l in sorted(req_lits)]


def run_cegar_mstar_search_on_edge(
    T: dict,
    x0: int,
    y0: int,
    K_0: int,
    timeout: float = 45.0,
    known_gt_k0_phis: list[list[int]] | None = None,
):
    """Exact CEGAR search on `(T, x0, y0)` for ANY `BOTH_SL` state `phi` with `m*(T, xy, phi) > K_0`!
    Returns `('SAT', witness_phi, true_m_star, n_iters)` | `('UNSAT', None, None, n_iters)` | `('TIMEOUT', None, None, n_iters)`.
    """
    t0 = time.perf_counter()
    deadline = t0 + timeout
    adj = T["adj"]
    ef = [fi for fi, f in enumerate(T["faces"]) if x0 in f and y0 in f]
    assert len(ef) == 2
    z1 = next(v for v in T["faces"][ef[0]] if v not in (x0, y0))
    z2 = next(v for v in T["faces"][ef[1]] if v not in (x0, y0))
    if z2 in adj[z1]:
        return ("SKIP_Z1_ADJ_Z2", None, None, 0)

    enc = CoupledOuterEncoder(T, x0, y0, z1, z2)
    solver = Solver(name="cadical195", bootstrap_with=enc.clauses)
    iters = 0

    try:
        while True:
            if time.perf_counter() > deadline:
                return ("TIMEOUT", None, None, iters)
            solver.conf_budget(40000)
            r = solver.solve_limited()
            if r is None:
                continue
            if r is False:
                return ("UNSAT", None, None, iters)

            iters += 1
            mod_set = set(solver.get_model())
            phi = enc.decode_model(mod_set)

            # 1. Check if `phi` is unlocked by `Lemma B.1 + Free Gauge` (`Shot A` or `Shot B`):
            b1_cl = build_sound_lemma_b1_blocking_clause(enc, phi, "a")
            if b1_cl is None:
                b1_cl = build_sound_lemma_b1_blocking_clause(enc, phi, "b")
            if b1_cl is not None:
                assert all(not enc.eval_lit_on_phi(lit, phi) for lit in b1_cl), "B1 clause did not block phi?!"
                if known_gt_k0_phis:
                    for kw in known_gt_k0_phis:
                        assert any(enc.eval_lit_on_phi(lit, kw) for lit in b1_cl), "SOUNDNESS BUG: B1 clause blocked known m*>K_0 witness!"
                solver.add_clause(b1_cl)
                continue

            # Double-verify `phi` is genuinely `BOTH_SL`:
            ta = [0 if c in (0, 1) else 1 for c in phi]
            tb_t = [0 if c in (0, 3) else 1 for c in phi]
            assert not sa2.check_projection_unlocks(T, T["V"], x0, y0, ta)
            assert not sa2.check_projection_unlocks(T, T["V"], x0, y0, tb_t)

            # 2. Compute exact `m*(T, xy, phi)`!
            msz, best_D, best_tag = g3d.exact_min_jordan_disk_both_teams(T, x0, y0, phi)
            if msz > K_0:
                return ("SAT", phi, msz, iters)

            # `msz <= K_0`: construct 100%-sound small-disk blocking clause for `(d_tag, best_D)`!
            d_tag = best_tag.split("_")[0]
            disk_cl = build_sound_small_disk_blocking_clause(enc, phi, d_tag, best_D)
            assert all(not enc.eval_lit_on_phi(lit, phi) for lit in disk_cl), "Disk clause did not block phi?!"
            if known_gt_k0_phis:
                for kw in known_gt_k0_phis:
                    assert any(enc.eval_lit_on_phi(lit, kw) for lit in disk_cl), "SOUNDNESS BUG: Disk clause blocked known m*>K_0 witness!"
            solver.add_clause(disk_cl)
    finally:
        solver.delete()


def audit_graph_cegar_mstar(T: dict, K_0: int, max_edges: int | None = None, per_edge_timeout: float = 35.0, known_m5_by_edge=None):
    t0 = time.perf_counter()
    reps = get_edge_orbit_representatives(T)
    tot_orbits = len(reps)
    if max_edges is not None and len(reps) > max_edges:
        reps = reps[:max_edges]

    n_unsat = 0
    n_sat = 0
    n_timeout = 0
    tot_iters = 0
    sat_witness = None

    for x0, y0 in reps:
        kw_list = known_m5_by_edge.get((x0, y0), []) if known_m5_by_edge else None
        st, w_phi, w_msz, iters = run_cegar_mstar_search_on_edge(
            T, x0, y0, K_0=K_0, timeout=per_edge_timeout, known_gt_k0_phis=kw_list
        )
        tot_iters += iters
        if st == "UNSAT":
            n_unsat += 1
        elif st == "SAT":
            n_sat += 1
            if sat_witness is None or w_msz > sat_witness[2]:
                sat_witness = ((x0, y0), w_phi, w_msz, iters)
            # Once SAT is found at this K_0, we already have an exact certified witness!
            break
        elif st == "TIMEOUT":
            n_timeout += 1

    dt = time.perf_counter() - t0
    mode_str = f"ALL {tot_orbits} Aut-orbits ({len(T['edges'])}E)" if len(reps) == tot_orbits else f"{len(reps)}/{tot_orbits} Aut-orbits"
    print(
        f"  [{T['name']:<26s} V={T['V']:2d} | K_0={K_0}] {mode_str}: "
        f"UNSAT={n_unsat}, SAT={n_sat}, TIMEOUT={n_timeout} | tot_CEGAR_iters={tot_iters} ({dt:.2f}s)",
        flush=True,
    )
    if sat_witness is not None:
        xy_w, _, msz_w, it_w = sat_witness
        print(f"    -> CERTIFIED `m* > {K_0}` WITNESS FOUND at xy={xy_w}: exact `m* = {msz_w}` (in {it_w} CEGAR iters)!", flush=True)
    return n_sat, n_unsat, n_timeout, sat_witness


def main():
    t_all = time.perf_counter()
    print("==========================================================================================", flush=True)
    print("TRACK 3 — GATE 3E: EXACT ZERO-SAMPLING CEGAR-SAT FALSIFIER FOR `m*(T, xy, phi) <= K_0`", flush=True)
    print("==========================================================================================", flush=True)

    err = hf.build_errera()
    hb5 = fa3.pachner_kill_5cuts_to_i6c(dg.build_chiral_helical_barrel(5, [0, 1, 0, 1, 1], "HB5"), seed=75)
    hb5["name"] = "ChiralHB_L5_STRICT_I6C"

    print("\n=== STEP 1: SOUNDNESS & COMPLETENESS CALIBRATION (`K_0 = 4` MUST BE `SAT`; `K_0 = 5` MUST BE `UNSAT`!) ===", flush=True)
    for T_cal in (err, hb5):
        sl_all, _, _ = g3a.extract_all_both_sl_states(T_cal)
        m5_by_edge = defaultdict(list)
        for x0, y0, z1, z2, phi, _ in sl_all:
            msz, _, _ = g3d.exact_min_jordan_disk_both_teams(T_cal, x0, y0, phi)
            if msz == 5:
                m5_by_edge[(min(x0, y0), max(x0, y0))].append(phi)
        # Test K_0 = 4 (with active per-iteration soundness guard against all known m*=5 states!):
        s4, _, _, _ = audit_graph_cegar_mstar(T_cal, K_0=4, per_edge_timeout=30.0, known_m5_by_edge=m5_by_edge)
        assert s4 >= 1, f"CALIBRATION FAILED: K_0=4 returned UNSAT on {T_cal['name']}?!"
        # Test K_0 = 5 across 100% of Aut-orbits:
        s5, u5, t5, _ = audit_graph_cegar_mstar(T_cal, K_0=5, per_edge_timeout=30.0)
        assert s5 == 0 and t5 == 0, f"CALIBRATION MISMATCH on K_0=5 for {T_cal['name']}!"

    print("\n=== STEP 2: NON-HAMILTONIAN & LARGE STRICTLY-`I6C` ZERO-SAMPLING CEGAR DISCOVERY SWEEP ===", flush=True)
    _, grin44, _, _, _, i6c_44 = g3c.reconstruct_primal_from_planar_cubic_dual("Grinberg44", HOG["Grinberg44"][2])
    _, grin46, _, _, _, i6c_46 = g3c.reconstruct_primal_from_planar_cubic_dual("Grinberg46", HOG["Grinberg46"][2])
    assert i6c_44 and i6c_46

    hb9 = fa3.pachner_kill_5cuts_to_i6c(dg.build_chiral_helical_barrel(9, [0, 1, 0, 1, 0, 1, 0, 1, 1], "HB9"), seed=79)
    hb9["name"] = "ChiralHB_L9_STRICT_I6C"

    err_5_2 = dg.splice_planar_5cut(err, err, 0, "Err_#5_Err", seed=7)
    err_5_3 = dg.splice_planar_5cut(err_5_2, err, 1, "Err^3", seed=19)
    err_5_4 = dg.splice_planar_5cut(err_5_3, err, 2, "Err^4_5cut", seed=31)
    err4_i6c = fa3.pachner_kill_5cuts_to_i6c(err_5_4, seed=44)
    err4_i6c["name"] = "Err^4_STRICT_I6C"
    assert uc.is_kappa5(err4_i6c) and len(uc.find_nontrivial_5cuts(err4_i6c)) == 0

    hb12 = fa3.pachner_kill_5cuts_to_i6c(dg.build_chiral_helical_barrel(12, [0, 1] * 6, "HB12"), seed=82)
    hb12["name"] = "ChiralHB_L12_STRICT_I6C"
    v71 = uc.build_v71_i6c()

    for T_test, max_e, tout in (
        (grin44, None, 25.0),
        (grin46, None, 25.0),
        (hb9, 12, 20.0),
        (err4_i6c, 12, 20.0),
        (hb12, 12, 20.0),
        (v71, 12, 20.0),
    ):
        ns5, _, _, wit5 = audit_graph_cegar_mstar(T_test, K_0=5, max_edges=max_e, per_edge_timeout=tout)
        if ns5 > 0:
            xy_hit = wit5[0]
            for k_esc in (6, 7):
                st_e, _, msz_e, it_e = run_cegar_mstar_search_on_edge(T_test, xy_hit[0], xy_hit[1], K_0=k_esc, timeout=tout)
                print(f"    [Escalation K_0={k_esc} on {T_test['name']} xy={xy_hit}]: status={st_e}, m*={msz_e}, iters={it_e}", flush=True)
                if st_e != "SAT":
                    break

    print("\n=== STEP 3: MULTI-ORBIT `K_0 = 6` HUNT (`DOES m* >= 7 OCCUR ON V = 47 .. 71?`) ===", flush=True)
    for T_k6 in (hb9, err4_i6c, hb12, v71):
        audit_graph_cegar_mstar(T_k6, K_0=6, max_edges=12, per_edge_timeout=6.0)

    print(f"\n[Gate 3E completed cleanly in {time.perf_counter()-t_all:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
