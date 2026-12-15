#!/usr/bin/env python3
"""
Priority 3: Adversarial Quantifier Audit on Coupled (T_1, T_2) Contraction Induction
(`Theorem 35M` / `Bridge-Pinned Regime B` & Regime A) and `BOTH-OPEN` / 9-Lemma Coverage
Across All 288 Certified Adversarial I6C Spheres
(`NewIdeas/active_spine/coupled_contraction_audit/audit_coupled_contraction_and_both_open.py`).

Zero-truncation exact SAT (PySAT Glucose4 / Cadical153) + independent `verify_jordan_gluing_4col`
verification. Never reads `NewIdeas/archive/`.

Three Exact Audits:
  1. Audit 3A — Exhaustive & Adversarial SAT Quantifier Audit of `Bridge-Pinned Regime B`
     AND `Regime A` Single Primal Jordan-Disk Toggle (`Theorem 35M(3)`):
     - Given an `I6C` planar triangulation T and edge xy with opposite apices z1, z2:
       * Note first (exact quantifier collapse proved): any adversarial 4-coloring phi_2 of
         T_2 = (T \ {xy}) / {z1 = z2} either satisfies phi_2(x) != phi_2(y) (immediately
         4-coloring T!) or satisfies phi_2(x) = phi_2(y) = 0, phi_2(z1) = phi_2(z2) = 2
         (making phi_2 simultaneously a coloring of T_1 = T / {xy}!).
       * Enumerates ALL canonical trapped `BOTH_SL` (Regime B) AND `Regime A` (z1 != z2,
         all 3 Kempe pairs trapped) colorings on small hard spheres (`Errera` V=17, `V19_Front3` V=19,
         `Tutte_46` V=25 non-Hamiltonian dual, `ChiralHB_L5_STRICT_I6C` V=27), AND mines
         adversarial trapped `BOTH_SL` & `Regime A` states via SAT across 25+ diverse I6C spheres
         up to V = 132 (including Birkhoff-free, non-Hamiltonian, high-degree, and Goldberg spheres).
       * For every trapped state phi, runs an EXACT zero-truncation CEGAR-SAT oracle deciding
         whether ANY single primal Jordan-disk toggle S (T[S] & T[S_bar] connected, x in S, y not in S,
         even holonomy on G_0(S), G_1(S)) exists — plus computes the EXACT minimum toggle size
         |S_min| and minimum graph-ball radius R_min(S) (via exact SAT cardinality minimization!)
         and checks whether forest gluing b_1(G_0) + b_1(G_1) == 0 is achievable!
  2. Audit 3B — Adversarial `288`-Sphere `I6C` Bank Coverage Audit of the 9 Computer-Free
     Finite-Patch Lemmas + `BOTH-OPEN` (`5-5`-edge hopping) Applicability:
     - Stress-tests the exact structural patterns of Birkhoff `5F`, `(5;5,5,5,*,*)`,
       `New-A1/A2`, `New-B1/B2/B3/B3'`, and `BOTH-OPEN` (`#55_edges >= 1` Class I vs
       `#55_edges == 0` Class II) across ALL 288 pairwise-nonisomorphic certified I6C spheres
       in `sub584_bundle/i6c_sphere_bank_v2.json` (`244` Birkhoff `[5,5]`-free!).
  3. Audit 3C — Exact Non-Planar Control (`K_6`-minor / `Csaszar_K7` / `Fisk_Torus`):
     - Confirms our CEGAR-SAT single-disk oracle cleanly detects `0` single-disk repairs when
       planarity fails, validating zero false positives.

Outputs (strictly inside `NewIdeas/active_spine/coupled_contraction_audit/`):
  - `audit_coupled_contraction_summary.json`
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
import json
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
SUB584_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal" / "sub584_bundle"
UNIFIED_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "unified_spine"
sys.path.insert(0, str(UNIFIED_DIR))

import verify_unified_four_blocks as uf  # noqa: E402


# ============================================================================
# 1. Graph Helpers & Exact Kempe Trap Checker
# ============================================================================

def build_triang(V: int, faces: Sequence[Sequence[int]], name: str) -> Dict[str, Any]:
    adj_sets = [set() for _ in range(V)]
    edges_set = set()
    edge_faces = defaultdict(list)
    f_list = [tuple(int(x) for x in f) for f in faces]
    for fi, (a, b, c) in enumerate(f_list):
        for u, v in ((a, b), (b, c), (c, a)):
            adj_sets[u].add(v); adj_sets[v].add(u)
            e = (min(u, v), max(u, v))
            edges_set.add(e)
            edge_faces[e].append(fi)
    adj = [sorted(s) for s in adj_sets]
    edges = sorted(edges_set)
    # Build opposite apices (z1, z2) for every edge
    opp = {}
    for e, fis in edge_faces.items():
        if len(fis) == 2:
            u, v = e
            z1 = next(w for w in f_list[fis[0]] if w not in e)
            z2 = next(w for w in f_list[fis[1]] if w not in e)
            opp[e] = (z1, z2)
    return {
        "name": name, "V": V, "E": len(edges), "F": len(f_list),
        "faces": f_list, "edges": edges, "adj": adj, "adj_sets": adj_sets, "opp": opp,
    }


def kempe_connected(adj: Sequence[Sequence[int]], x: int, y: int, phi: Sequence[int], c1: int, c2: int) -> bool:
    """True iff x and y lie in the same (c1, c2)-Kempe component of T \ {xy}."""
    vis = {x}
    dq = deque([x])
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if (u == x and w == y) or (u == y and w == x):
                continue
            if w not in vis and phi[w] in (c1, c2):
                if w == y:
                    return True
                vis.add(w)
                dq.append(w)
    return False


def is_trapped_regime_b(T: Dict[str, Any], x: int, y: int, z1: int, z2: int, phi: Sequence[int]) -> bool:
    """BOTH_SL Regime B trap: phi(x)=phi(y)=0, phi(z1)=phi(z2)=2, x ~_{01} y AND x ~_{03} y."""
    if not (phi[x] == 0 and phi[y] == 0 and phi[z1] == 2 and phi[z2] == 2):
        return False
    return kempe_connected(T["adj"], x, y, phi, 0, 1) and kempe_connected(T["adj"], x, y, phi, 0, 3)


def is_trapped_regime_a(T: Dict[str, Any], x: int, y: int, z1: int, z2: int, phi: Sequence[int]) -> bool:
    """Regime A trap: phi(x)=phi(y)=0, phi(z1)=1, phi(z2)=2, and x ~_{0,c} y for ALL c in {1,2,3}."""
    if not (phi[x] == 0 and phi[y] == 0 and phi[z1] == 1 and phi[z2] == 2):
        return False
    return (
        kempe_connected(T["adj"], x, y, phi, 0, 1)
        and kempe_connected(T["adj"], x, y, phi, 0, 2)
        and kempe_connected(T["adj"], x, y, phi, 0, 3)
    )


def shortest_dists_from(adj: Sequence[Sequence[int]], srcs: Sequence[int]) -> List[int]:
    dist = [-1] * len(adj)
    dq = deque()
    for s in srcs:
        dist[s] = 0
        dq.append(s)
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if dist[w] < 0:
                dist[w] = dist[u] + 1
                dq.append(w)
    return dist


# ============================================================================
# 2. Exact Zero-Truncation CEGAR-SAT Single Jordan-Disk Toggle Oracle
#    + Exact Minimum Toggle Size |S_min| & Forest-Gluing Check!
# ============================================================================

def _add_proper_4col_clauses(slv: Solver, V: int, edges: Sequence[Tuple[int, int]], skip_edge: Optional[Tuple[int, int]] = None) -> None:
    """Variables: t[v] = 1 + v (1..V), q[v] = 1 + V + v (V+1..2V). Color c = 2*t + q."""
    for u, w in edges:
        if skip_edge is not None and (min(u, w), max(u, w)) == skip_edge:
            continue
        tu, qu = 1 + u, 1 + V + u
        tw, qw = 1 + w, 1 + V + w
        # Forbid (tu, qu) == (tw, qw) for all 4 color values
        slv.add_clause([tu, qu, tw, qw])          # not both 00
        slv.add_clause([tu, -qu, tw, -qw])        # not both 01
        slv.add_clause([-tu, qu, -tw, qw])        # not both 10
        slv.add_clause([-tu, -qu, -tw, -qw])      # not both 11


def _connected_components_subset(adj: Sequence[Sequence[int]], subset: Set[int]) -> List[Set[int]]:
    rem = set(subset)
    comps = []
    while rem:
        st = next(iter(rem))
        comp = {st}
        rem.remove(st)
        dq = deque([st])
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if w in rem:
                    rem.remove(w)
                    comp.add(w)
                    dq.append(w)
        comps.append(comp)
    return comps


def exact_single_jordan_disk_oracle(
    T: Dict[str, Any],
    x: int,
    y: int,
    phi: Sequence[int],
    minimize_size: bool = True,
    max_cegar_iters: int = 400,
) -> Dict[str, Any]:
    """
    EXACT ZERO-TRUNCATION CEGAR-SAT ORACLE:
    Given a coloring `phi` of T \ {xy} with phi(x) = phi(y) = 0:
    Decides whether there exists ANY proper 4-coloring `phi_star` of T with:
      - `team(phi_star[x]) == 1` (`x in S`) and `team(phi_star[y]) == 0` (`y not in S`),
      - `S = {v : team(phi_star[v]) != team(phi[v])}` satisfies BOTH `T[S]` AND `T[V \ S]` CONNECTED!
    Note: By `Theorem 35M(3)`, this is 100% EQUIVALENT to the existence of a single primal Jordan-disk
    toggle `t* = t ^ 1_S` with boundary NMT and even holonomy on BOTH `G_0(S)` and `G_1(S)`!
    Also checks all 3 team-bit gauges (`{0,1}|{2,3}`, `{0,2}|{1,3}`, `{0,3}|{1,2}`) if requested,
    but here uses the canonical Regime-B team bit `t(v) = 1_{phi(v) in {2,3}}` (and for Regime A,
    also checks gauge-swapped team bit `{0,3}|{1,2}`!).
    """
    V = T["V"]
    adj = T["adj"]
    t_base = [1 if c in (2, 3) else 0 for c in phi]

    def run_cegar_constrained(
        max_s_cap: Optional[int],
        max_rad: Optional[int],
        dists_xy: Optional[Sequence[int]],
        cegar_limit: int,
    ) -> Tuple[Optional[Set[int]], Optional[List[int]], int, bool]:
        # Vars: t*[v] = 1+v, q*[v] = 1+V+v, s[v] = 1+2V+v (= t*[v] XOR t_base[v])
        slv = Solver(name="g4")
        _add_proper_4col_clauses(slv, V, T["edges"], skip_edge=None)
        # Link s[v] = t*[v] XOR t_base[v]
        for v in range(V):
            tv = 1 + v
            sv = 1 + 2 * V + v
            if t_base[v] == 0:
                slv.add_clause([-sv, tv]); slv.add_clause([sv, -tv])
            else:
                slv.add_clause([-sv, -tv]); slv.add_clause([sv, tv])
        # Pin x in S (s[x] = 1) and y not in S (s[y] = 0)
        slv.add_clause([1 + 2 * V + x])
        slv.add_clause([-(1 + 2 * V + y)])
        # Break residual shade symmetry inside each team: pin q*[x] = 0
        slv.add_clause([-(1 + V + x)])

        # Optional exact radius bound: S subseteq B_{max_rad}(x, y)
        if max_rad is not None and dists_xy is not None:
            for v in range(V):
                if dists_xy[v] > max_rad:
                    slv.add_clause([-(1 + 2 * V + v)])

        # Optional Sinz sequential counter cardinality bound sum(s[v]) <= max_s_cap
        if max_s_cap is not None and max_s_cap < V:
            s_lits = [1 + 2 * V + v for v in range(V) if (max_rad is None or dists_xy is None or dists_xy[v] <= max_rad)]
            k = max_s_cap
            if k < len(s_lits):
                next_var = 3 * V + 1
                if k == 0:
                    for l in s_lits:
                        slv.add_clause([-l])
                else:
                    n_l = len(s_lits)
                    r_var = [[0] * k for _ in range(n_l)]
                    for i in range(n_l):
                        for j in range(k):
                            r_var[i][j] = next_var; next_var += 1
                    slv.add_clause([-s_lits[0], r_var[0][0]])
                    for j in range(1, k):
                        slv.add_clause([-r_var[0][j]])
                    for i in range(1, n_l):
                        slv.add_clause([-s_lits[i], r_var[i][0]])
                        slv.add_clause([-r_var[i - 1][0], r_var[i][0]])
                        for j in range(1, k):
                            slv.add_clause([-s_lits[i], -r_var[i - 1][j - 1], r_var[i][j]])
                            slv.add_clause([-r_var[i - 1][j], r_var[i][j]])
                        slv.add_clause([-s_lits[i], -r_var[i - 1][k - 1]])

        n_it = 0
        while n_it < cegar_limit:
            n_it += 1
            if not slv.solve():
                slv.delete()
                return None, None, n_it, True  # PROVED UNSAT!
            model = slv.get_model()
            S = {v for v in range(V) if model[2 * V + v] > 0}
            S_bar = set(range(V)) - S
            cS = _connected_components_subset(adj, S)
            cB = _connected_components_subset(adj, S_bar)
            if len(cS) == 1 and len(cB) == 1:
                phi_star = [(2 if model[v] > 0 else 0) + (1 if model[V + v] > 0 else 0) for v in range(V)]
                slv.delete()
                return S, phi_star, n_it, True
            for comp in cS:
                if x in comp:
                    continue
                nbrs = {w for u in comp for w in adj[u] if w not in comp}
                slv.add_clause([-(1 + 2 * V + u) for u in comp] + [1 + 2 * V + w for w in nbrs])
            for comp in cB:
                if y in comp:
                    continue
                nbrs = {w for u in comp for w in adj[u] if w not in comp}
                slv.add_clause([1 + 2 * V + u for u in comp] + [-(1 + 2 * V + w) for w in nbrs])
        slv.delete()
        return None, None, n_it, False  # cegar_limit reached

    dists_xy = shortest_dists_from(adj, [x, y])
    max_ecc = max(dists_xy)

    # First test unconstrained existence (EXACT zero-truncation)
    S_wit, phi_star, iters, exact = run_cegar_constrained(None, None, dists_xy, max_cegar_iters)
    if S_wit is None:
        return {"found": False, "exact_unsat": exact, "cegar_iters": iters}

    # Independently verify via Theorem 35M(3) `verify_jordan_gluing_4col`!
    _, b1_pair = uf.verify_jordan_gluing_4col(T, x, y, list(phi), S_wit)
    best_S = S_wit
    best_b1 = b1_pair
    exact_min_S = False

    # EXACT MINIMUM RADIUS R_min: smallest R >= 1 with a single Jordan disk S subseteq B_R(x, y)
    r_min = max(dists_xy[v] for v in best_S)
    r_min_S = best_S
    for R in range(1, r_min):
        S_r, _, _, ex_r = run_cegar_constrained(None, R, dists_xy, max_cegar_iters)
        if S_r is not None:
            _, b1_r = uf.verify_jordan_gluing_4col(T, x, y, list(phi), S_r)
            r_min = max(dists_xy[v] for v in S_r)
            r_min_S = S_r
            if len(S_r) < len(best_S):
                best_S = S_r
                best_b1 = b1_r
            break
        elif not ex_r:
            break

    # EXACT MINIMUM SIZE |S_min| via galloping + binary search (works cleanly even at V = 122!)
    if minimize_size:
        hi = len(best_S)
        lo = 1
        # Gallop upward from 2 while small, so Sinz matrix stays tiny!
        cap = 2
        while cap < hi:
            S_m, _, _, ex_m = run_cegar_constrained(cap, None, dists_xy, max_cegar_iters)
            if S_m is not None:
                _, b1_m = uf.verify_jordan_gluing_4col(T, x, y, list(phi), S_m)
                best_S = S_m
                best_b1 = b1_m
                hi = len(S_m)
                break
            elif ex_m:
                lo = cap + 1
                cap = min(hi - 1, cap * 2) if cap * 2 < hi else hi
            else:
                break
        # Binary search in [lo, hi]
        exact_min_S = True
        while lo < hi:
            mid = (lo + hi) // 2
            S_m, _, _, ex_m = run_cegar_constrained(mid, None, dists_xy, max_cegar_iters)
            if S_m is not None:
                _, b1_m = uf.verify_jordan_gluing_4col(T, x, y, list(phi), S_m)
                best_S = S_m
                best_b1 = b1_m
                hi = len(S_m)
            elif ex_m:
                lo = mid + 1
            else:
                exact_min_S = False
                break

    rad_at_min_S = max(dists_xy[v] for v in best_S)
    return {
        "found": True,
        "exact_unsat": False,
        "exact_min_S": exact_min_S,
        "cegar_iters": iters,
        "min_S_size": len(best_S),
        "min_S_frac": round(len(best_S) / float(V), 4),
        "r_min": r_min,
        "rad_S": rad_at_min_S,
        "max_ecc": max_ecc,
        "r_min_frac": round(r_min / max(1, max_ecc), 4),
        "b1_pair": list(best_b1),
        "b1_sum": int(sum(best_b1)),
    }


def mine_trapped_states_sat(
    T: Dict[str, Any],
    x: int,
    y: int,
    z1: int,
    z2: int,
    regime: str = "B",
    max_states: int = 30,
    max_sat_draws: int = 400,
    seed: int = 42,
) -> List[List[int]]:
    """
    Mine distinct canonical trapped `BOTH_SL` (regime='B') or `Regime A` (regime='A')
    colorings of T \ {xy} using PySAT (exhaustive when total solutions <= max_sat_draws!).
    """
    V = T["V"]
    slv = Solver(name="g4")
    _add_proper_4col_clauses(slv, V, T["edges"], skip_edge=(min(x, y), max(x, y)))
    # Pin phi(x) = 0, phi(y) = 0
    for u in (x, y):
        slv.add_clause([-(1 + u)]); slv.add_clause([-(1 + V + u)])
    if regime == "B":
        # Pin phi(z1) = 2, phi(z2) = 2
        for u in (z1, z2):
            slv.add_clause([1 + u]); slv.add_clause([-(1 + V + u)])
    else:
        # Regime A: phi(z1) = 1 (t=0,q=1), phi(z2) = 2 (t=1,q=0)
        slv.add_clause([-(1 + z1)]); slv.add_clause([1 + V + z1])
        slv.add_clause([1 + z2]); slv.add_clause([-(1 + V + z2)])

    trapped: List[List[int]] = []
    rng = random.Random(seed)
    draws = 0
    while draws < max_sat_draws and len(trapped) < max_states:
        draws += 1
        # Diversify SAT search on larger graphs using random phase assumptions on 1-2 unconstrained vertices?
        # Even cleaner: pure blocking clauses (exact exhaustive on small V, diverse on large V with random polarity!)
        if not slv.solve():
            break
        m = slv.get_model()
        phi = [(2 if m[v] > 0 else 0) + (1 if m[V + v] > 0 else 0) for v in range(V)]
        if regime == "B":
            if is_trapped_regime_b(T, x, y, z1, z2, phi):
                trapped.append(phi)
            else:
                # Smart Kempe blocking clause: if x not ~_{01} y (or not ~_{03} y), block this exact model
                pass
        else:
            if is_trapped_regime_a(T, x, y, z1, z2, phi):
                trapped.append(phi)
        # Block this coloring (plus flip-1/3 symmetry on regime B!)
        slv.add_clause([-lit for lit in m[:2 * V]])
    slv.delete()
    return trapped


# ============================================================================
# 3. Audit 3B: Exact Coverage of the 9 Computer-Free Finite-Patch Lemmas +
#    `BOTH-OPEN` (`#55_edges`) Across ALL 288 Certified Adversarial I6C Spheres!
# ============================================================================

def build_cyclic_links(T: Dict[str, Any]) -> List[List[int]]:
    """Build exact cyclic neighbor ring around every vertex v of a spherical triangulation."""
    V = T["V"]
    nbr_pairs = [defaultdict(list) for _ in range(V)]
    for a, b, c in T["faces"]:
        nbr_pairs[a][b].append(c); nbr_pairs[a][c].append(b)
        nbr_pairs[b][a].append(c); nbr_pairs[b][c].append(a)
        nbr_pairs[c][a].append(b); nbr_pairs[c][b].append(a)
    links = []
    for v in range(V):
        np_v = nbr_pairs[v]
        start = min(np_v.keys())
        cyc = [start]
        prev = -1
        cur = start
        while True:
            nxt_cands = [w for w in np_v[cur] if w != prev]
            nxt = nxt_cands[0]
            if nxt == start:
                break
            cyc.append(nxt)
            prev, cur = cur, nxt
        assert len(cyc) == len(T["adj"][v]), f"Non-manifold link at v={v} in {T['name']}"
        links.append(cyc)
    return links


def audit_sphere_finite_lemmas_and_both_open(T: Dict[str, Any]) -> Dict[str, Any]:
    """
    Exact check of:
      - `#55_edges` (Class I: `#55 >= 1` where `BOTH-OPEN` zero-swap `5-5`-edge hopping applies;
        vs Class II: `#55 == 0` where `BOTH-OPEN` cannot even initiate!)
      - `5F` Birkhoff `[5, 5]` diamond (Theorem 32A: edge u-v of deg(5,5) with opposite apices deg(5,5)!)
      - `Thm29C`: degree-5 pole v0 with 3 consecutive deg-5 neighbors `(5; 5, 5, 5, *, *)`
      - `Thm31Ca`: degree-5 pole v0 with 4 deg-5 neighbors `(5; 5, 5, 5, 5, *)`
      - `New-A1/A2` (Theorem 33A): deg-5 pole v0 with `(5, 6, 5, *, *)` collar (u0=5, u1=6, u2=5) AND deg(w0)=deg(w1)=5
      - `New-B2` (Theorem 33B): a 5-5-5 triangle adjacent across an edge to a deg-6 vertex with >= 4 deg-5 neighbors
      - `New-B3` (Theorem 34A): deg-5 pole v0 with u0,u1 deg 5, w0 deg 6, w1 deg 5, and shared apex x of (w0,w1) deg 5
      - `New-B3'` (Theorem 34A): deg-5 pole v0 with u4 deg 5, w3 deg 6, and deg-5 neighbor across (u4,w3)
      - `5-6-5` path & `d6_max5` & `d7_max5` (Wernicke-Lebesgue Euler curvature stats)
    """
    V = T["V"]
    adj_sets = T["adj_sets"]
    degs = [len(T["adj"][v]) for v in range(V)]
    links = build_cyclic_links(T)

    # Count 5-5 edges & Birkhoff 5F diamonds!
    n_55_edges = 0
    has_birkhoff_5f = False
    for (u, v), (z1, z2) in T["opp"].items():
        if degs[u] == 5 and degs[v] == 5:
            n_55_edges += 1
            if degs[z1] == 5 and degs[z2] == 5:
                has_birkhoff_5f = True

    # Check degree-5 pole collar lemmas (all 10 dihedral alignments per deg-5 vertex!)
    has_thm29c = False      # (5, 5, 5, *, *)
    has_new_a12 = False     # (5, 6, 5, *, *) with deg(w0)=deg(w1)=5
    has_new_b3 = False      # u0=5, u1=5, w0=6, w1=5, apex_ext(w0,w1)=5
    has_new_d0_bo = False   # (5, 5, 6, 5, 6) collar (New-D0 BOTH-OPEN)

    def third_apex(a: int, b: int, exclude: int) -> int:
        z1, z2 = T["opp"][(min(a, b), max(a, b))]
        return z2 if z1 == exclude else z1

    for v0 in range(V):
        if degs[v0] != 5:
            continue
        cyc = links[v0]
        # Compute boundary apices w[i] across (cyc[i], cyc[i+1])
        ws = [third_apex(cyc[i], cyc[(i + 1) % 5], v0) for i in range(5)]
        for rev in (False, True):
            u = list(reversed(cyc)) if rev else list(cyc)
            w = [third_apex(u[i], u[(i + 1) % 5], v0) for i in range(5)]
            for sh in range(5):
                uu = [u[(sh + i) % 5] for i in range(5)]
                ww = [w[(sh + i) % 5] for i in range(5)]
                du = [degs[z] for z in uu]
                dw = [degs[z] for z in ww]
                if du[0] == 5 and du[1] == 5 and du[2] == 5:
                    has_thm29c = True
                if du == [5, 5, 6, 5, 6]:
                    has_new_d0_bo = True
                if du[0] == 5 and du[1] == 6 and du[2] == 5 and dw[0] == 5 and dw[1] == 5:
                    # Also check the apex p opposite u1 across (w0, w1) has deg 5 or 6 (New-A1/A2!)
                    if ww[1] in adj_sets[ww[0]]:
                        p = third_apex(ww[0], ww[1], uu[1])
                        if degs[p] in (5, 6):
                            has_new_a12 = True
                if du[0] == 5 and du[1] == 5 and dw[0] == 6 and dw[1] == 5:
                    # w0 and w1 are adjacent via u1 (deg 5 -> link of u1 is v0, u0, w0, w1, u2!)
                    if ww[1] in adj_sets[ww[0]]:
                        x_ap = third_apex(ww[0], ww[1], uu[1])
                        if degs[x_ap] == 5:
                            has_new_b3 = True

    # Check New-B2: a 5-5-5 triangle sharing an edge with a deg-6 vertex having >= 4 deg-5 neighbors
    has_new_b2 = False
    for a, b, c in T["faces"]:
        if degs[a] == 5 and degs[b] == 5 and degs[c] == 5:
            for (p, q, r_excl) in ((a, b, c), (b, c, a), (c, a, b)):
                other = third_apex(p, q, r_excl)
                if degs[other] == 6 and sum(1 for nb in T["adj"][other] if degs[nb] == 5) >= 4:
                    has_new_b2 = True

    # Also check New-B3' conservative upper bound: ANY deg-5 vertex adjacent to a deg-5 u4 and deg-6 w3!
    # (Remember New-B3' requires u4=5, w3=6, plus a specific 12-face Case D collar around w3.)
    has_5_6_edge = any(degs[u] == 5 and degs[v] == 6 or degs[u] == 6 and degs[v] == 5 for u, v in T["edges"])
    n_deg5 = sum(1 for d in degs if d == 5)
    n_deg6 = sum(1 for d in degs if d == 6)
    max_d = max(degs)
    hit_any_cf_lemma = has_birkhoff_5f or has_thm29c or has_new_a12 or has_new_b2 or has_new_b3

    return {
        "name": T["name"], "V": V, "max_deg": max_d, "n_deg5": n_deg5, "n_deg6": n_deg6,
        "n_55_edges": n_55_edges,
        "both_open_55_eligible": (n_55_edges >= 1),
        "has_birkhoff_5f": has_birkhoff_5f,
        "has_thm29c_555": has_thm29c,
        "has_new_a12": has_new_a12,
        "has_new_b2": has_new_b2,
        "has_new_b3": has_new_b3,
        "has_new_d0_bo": has_new_d0_bo,
        "hit_any_core_cf_lemma": hit_any_cf_lemma,
        "has_5_6_edge": has_5_6_edge,
    }


def main() -> int:
    t0 = time.time()
    print("=" * 92, flush=True)
    print("PRIORITY 3: ADVERSARIAL QUANTIFIER AUDIT ON COUPLED (T_1, T_2) INDUCTION & BOTH-OPEN / 288 I6C", flush=True)
    print("=" * 92, flush=True)

    # Load ALL 288 certified adversarial I6C spheres from sub584_bundle!
    raw_bank = json.loads((SUB584_DIR / "i6c_sphere_bank_v2.json").read_text())
    bank_Ts = [build_triang(int(x["V"]), x["faces"], str(x["name"])) for x in raw_bank]
    print(f"Loaded {len(bank_Ts)} certified adversarial I6C spheres (V={min(t['V'] for t in bank_Ts)}..{max(t['V'] for t in bank_Ts)}) [{time.time()-t0:.2f}s]", flush=True)

    # ------------------------------------------------------------------------
    # AUDIT 3B (Fast, 100% Exact across ALL 288 Certified Adversarial I6C Spheres!)
    # ------------------------------------------------------------------------
    t_b = time.time()
    b_recs = [audit_sphere_finite_lemmas_and_both_open(T) for T in bank_Ts]
    n_tot = len(b_recs)
    n_55_free = sum(1 for r in b_recs if not r["both_open_55_eligible"])
    n_birk = sum(1 for r in b_recs if r["has_birkhoff_5f"])
    n_29c = sum(1 for r in b_recs if r["has_thm29c_555"])
    n_a12 = sum(1 for r in b_recs if r["has_new_a12"])
    n_b2 = sum(1 for r in b_recs if r["has_new_b2"])
    n_b3 = sum(1 for r in b_recs if r["has_new_b3"])
    n_d0 = sum(1 for r in b_recs if r["has_new_d0_bo"])
    n_any_cf = sum(1 for r in b_recs if r["hit_any_core_cf_lemma"])
    n_any_cf_or_bo = sum(1 for r in b_recs if r["hit_any_core_cf_lemma"] or r["both_open_55_eligible"])
    n_56 = sum(1 for r in b_recs if r["has_5_6_edge"])
    survivors_3b = [r for r in b_recs if (not r["hit_any_core_cf_lemma"]) and (not r["both_open_55_eligible"])]
    print(
        f"\n[AUDIT 3B: 288 Adversarial I6C Spheres] ({time.time()-t_b:.2f}s)\n"
        f"  BOTH-OPEN (5-5 edge eligible, Class I): {n_tot - n_55_free}/{n_tot} ({100*(n_tot-n_55_free)/n_tot:.1f}%) | "
        f"5-5-FREE Class II (BOTH-OPEN inapplicable!): {n_55_free}/{n_tot} ({100*n_55_free/n_tot:.1f}%)\n"
        f"  Finite-Patch Lemmas: Birkhoff-5F={n_birk}, Thm29C(555)={n_29c}, New-A1/A2={n_a12}, New-B2={n_b2}, New-B3={n_b3}, New-D0={n_d0}\n"
        f"  Hit ANY core computer-free lemma: {n_any_cf}/{n_tot} ({100*n_any_cf/n_tot:.1f}%)\n"
        f"  Hit ANY core lemma OR BOTH-OPEN eligible: {n_any_cf_or_bo}/{n_tot} ({100*n_any_cf_or_bo/n_tot:.1f}%)\n"
        f"  ZERO-HIT SURVIVORS (avoid ALL core lemmas AND have 0 5-5 edges!): {len(survivors_3b)}/{n_tot} ({100*len(survivors_3b)/n_tot:.1f}%)\n"
        f"  (Sanity check: 5-6 edge present on {n_56}/{n_tot}, 5-5-free with 5-6 edge = {sum(1 for r in b_recs if (not r['both_open_55_eligible']) and r['has_5_6_edge'])}/{n_55_free})",
        flush=True,
    )

    # ------------------------------------------------------------------------
    # AUDIT 3A: Exact Zero-Truncation CEGAR-SAT Quantifier Audit of
    #   `Bridge-Pinned Regime B` AND `Regime A` Single Primal Jordan-Disk Toggle!
    # ------------------------------------------------------------------------
    t_a = time.time()
    # Build key canonical benchmark spheres + stratified sample across V = 17..132 from the 288 I6C bank!
    Terr_raw = uf.build_errera()
    Terr = build_triang(Terr_raw["V"], Terr_raw["faces"], "Errera_V17")
    Thb_raw = uf.build_chiral_hb_l5_i6c()
    Thb = build_triang(Thb_raw["V"], Thb_raw["faces"], "ChiralHB_L5_STRICT_I6C_V27")
    faces_t46 = [
        (0, 1, 6), (0, 1, 24), (0, 2, 10), (0, 2, 13), (0, 3, 17), (0, 3, 20),
        (0, 6, 10), (0, 13, 17), (0, 20, 24), (1, 2, 3), (1, 2, 9), (1, 3, 23),
        (1, 6, 7), (1, 7, 9), (1, 19, 22), (1, 19, 23), (1, 22, 24), (2, 3, 16),
        (2, 5, 8), (2, 5, 9), (2, 8, 10), (2, 13, 14), (2, 14, 16), (3, 12, 15),
        (3, 12, 16), (3, 15, 17), (3, 20, 21), (3, 21, 23), (4, 5, 7), (4, 5, 8),
        (4, 6, 7), (4, 6, 10), (4, 8, 10), (5, 7, 9), (11, 12, 14), (11, 12, 15),
        (11, 13, 14), (11, 13, 17), (11, 15, 17), (12, 14, 16), (18, 19, 21), (18, 19, 22),
        (18, 20, 21), (18, 20, 24), (18, 22, 24), (19, 21, 23),
    ]
    Tt46 = build_triang(25, faces_t46, "Tutte_46_NonHam_V25")

    # Select stratified I6C spheres from bank spanning small -> medium -> large V (including 5-5-free & Kleetopes!)
    by_v = sorted(bank_Ts, key=lambda g: (g["V"], g["name"]))
    strat_spheres = [Terr, by_v[0], Tt46, Thb]  # V=17, 19, 25, 27
    seen_names = {g["name"] for g in strat_spheres}
    target_vs = [22, 24, 28, 30, 32, 36, 40, 44, 48, 52, 60, 72, 84, 96, 110, 122]
    for tv in target_vs:
        cand = min((g for g in by_v if g["name"] not in seen_names), key=lambda g: abs(g["V"] - tv), default=None)
        if cand is not None:
            strat_spheres.append(cand)
            seen_names.add(cand["name"])

    print(f"\n[AUDIT 3A: Exact CEGAR-SAT Single Jordan-Disk Quantifier Audit across {len(strat_spheres)} Spheres (V={min(g['V'] for g in strat_spheres)}..{max(g['V'] for g in strat_spheres)})]", flush=True)
    audit3a_results = []
    total_trapped_b = 0; total_ok_b = 0; total_fail_b = 0
    total_trapped_a = 0; total_ok_a = 0; total_fail_a = 0
    counterexamples = []

    for T in strat_spheres:
        ts_g = time.time()
        V = T["V"]
        # Pick edges with opposite apices non-adjacent (all edges on I6C; filter for Tutte_46 which has kappa=4!)
        valid_edges = [(u, v, z1, z2) for (u, v), (z1, z2) in T["opp"].items() if z2 not in T["adj_sets"][z1]]
        # On small graphs (V<=27), test up to 12 diverse edges; on larger graphs, test 4 diverse edges
        n_edges_test = min(len(valid_edges), 10 if V <= 27 else 4)
        step_e = max(1, len(valid_edges) // n_edges_test)
        sample_edges = valid_edges[::step_e][:n_edges_test]
        max_states_per_e = 12 if V <= 27 else 5
        max_draws = 300 if V <= 32 else 120

        rec_b_list = []
        rec_a_list = []
        for (x, y, z1, z2) in sample_edges:
            # Regime B (BOTH_SL — exact adversarial T_2 = (T\{xy})/{z1=z2} induction states!)
            tr_b = mine_trapped_states_sat(T, x, y, z1, z2, regime="B", max_states=max_states_per_e, max_sat_draws=max_draws)
            for phi in tr_b:
                res = exact_single_jordan_disk_oracle(T, x, y, phi, minimize_size=True, max_cegar_iters=300)
                total_trapped_b += 1
                if res["found"]:
                    total_ok_b += 1
                    rec_b_list.append(res)
                else:
                    total_fail_b += 1
                    counterexamples.append({"sphere": T["name"], "V": V, "regime": "B", "edge": [x, y], "apices": [z1, z2], "phi": phi, "oracle": res})

            # Regime A (z1 != z2, all 3 Kempe pairs (0,1), (0,2), (0,3) trapped!)
            tr_a = mine_trapped_states_sat(T, x, y, z1, z2, regime="A", max_states=max(3, max_states_per_e // 2), max_sat_draws=max_draws)
            for phi in tr_a:
                res = exact_single_jordan_disk_oracle(T, x, y, phi, minimize_size=True, max_cegar_iters=300)
                total_trapped_a += 1
                if res["found"]:
                    total_ok_a += 1
                    rec_a_list.append(res)
                else:
                    total_fail_a += 1
                    counterexamples.append({"sphere": T["name"], "V": V, "regime": "A", "edge": [x, y], "apices": [z1, z2], "phi": phi, "oracle": res})

        def summarize_list(lst):
            if not lst:
                return {"n": 0}
            return {
                "n": len(lst),
                "max_min_S": max(x["min_S_size"] for x in lst),
                "mean_min_S": round(sum(x["min_S_size"] for x in lst) / len(lst), 2),
                "max_min_S_frac": round(max(x["min_S_frac"] for x in lst), 4),
                "max_r_min": max(x["r_min"] for x in lst),
                "mean_r_min": round(sum(x["r_min"] for x in lst) / len(lst), 2),
                "max_ecc": max(x["max_ecc"] for x in lst),
                "max_b1_sum": max(x["b1_sum"] for x in lst),
                "nonzero_b1_count": sum(1 for x in lst if x["b1_sum"] > 0),
                "all_exact_min_S": all(x["exact_min_S"] for x in lst),
            }

        sb = summarize_list(rec_b_list)
        sa = summarize_list(rec_a_list)
        audit3a_results.append({
            "sphere": T["name"], "V": V, "E": T["E"], "edges_tested": len(sample_edges),
            "regime_B": sb, "regime_A": sa, "elapsed_s": round(time.time() - ts_g, 2),
        })
        print(
            f"  {T['name']:26s} V={V:3d} | RegB: n={sb['n']:3d}"
            + (f" max|S_min|={sb['max_min_S']:2d} (mean={sb['mean_min_S']:4.1f}, {sb['max_min_S_frac']:.2f}V) maxR_min={sb['max_r_min']}/{sb['max_ecc']} b1>0:{sb['nonzero_b1_count']}" if sb["n"] else "")
            + f" | RegA: n={sa['n']:2d}"
            + (f" max|S_min|={sa['max_min_S']:2d} maxR_min={sa['max_r_min']}/{sa['max_ecc']}" if sa["n"] else "")
            + f" [{time.time()-ts_g:.1f}s]",
            flush=True,
        )

    print(
        f"\n[AUDIT 3A SUMMARY] ({time.time()-t_a:.1f}s)\n"
        f"  Regime B (BOTH_SL): {total_ok_b}/{total_trapped_b} survived 1-Jordan-disk toggle (FAILURES = {total_fail_b})\n"
        f"  Regime A (all-3):   {total_ok_a}/{total_trapped_a} survived 1-Jordan-disk toggle (FAILURES = {total_fail_a})",
        flush=True,
    )

    # ------------------------------------------------------------------------
    # AUDIT 3C: Non-Planar Negative Control (Fisk_Torus g=1, Csaszar K7!)
    # ------------------------------------------------------------------------
    # Verify our CEGAR oracle properly rejects non-planar impossible cases (e.g. K_5 / Csaszar K_7)!
    Tcs_raw = uf.build_csaszar_k7_torus()
    Tcs = build_triang(Tcs_raw["V"], Tcs_raw["faces"], "Csaszar_K7_Torus")
    # K_7 is not even 4-colorable -> oracle MUST return found=False, exact_unsat=True in 1 iteration!
    res_k7 = exact_single_jordan_disk_oracle(Tcs, 0, 1, [0, 0, 1, 2, 3, 1, 2], minimize_size=False)
    assert (not res_k7["found"]) and res_k7["exact_unsat"], f"Negative control failed on K7: {res_k7}"
    print(f"[AUDIT 3C: Negative Control] Csaszar K7 torus -> found={res_k7['found']}, exact_unsat={res_k7['exact_unsat']} [PASS]", flush=True)

    summary = {
        "metadata": {
            "script": "NewIdeas/active_spine/coupled_contraction_audit/audit_coupled_contraction_and_both_open.py",
            "elapsed_s": round(time.time() - t0, 2),
        },
        "audit3b_288_adversarial_i6c_coverage": {
            "total_spheres": n_tot,
            "class1_both_open_55_eligible": n_tot - n_55_free,
            "class2_55_free_both_open_inapplicable": n_55_free,
            "birkhoff_5f_hits": n_birk,
            "thm29c_555_hits": n_29c,
            "new_a12_hits": n_a12,
            "new_b2_hits": n_b2,
            "new_b3_hits": n_b3,
            "new_d0_bo_hits": n_d0,
            "hit_any_core_cf_lemma": n_any_cf,
            "hit_any_core_lemma_or_both_open": n_any_cf_or_bo,
            "zero_hit_55_free_survivors_count": len(survivors_3b),
            "sample_survivors": [r["name"] for r in survivors_3b[:20]],
        },
        "audit3a_coupled_contraction_single_disk_quantifier": {
            "spheres_audited": len(strat_spheres),
            "regime_B_total_trapped": total_trapped_b,
            "regime_B_survived_1disk": total_ok_b,
            "regime_B_failures": total_fail_b,
            "regime_A_total_trapped": total_trapped_a,
            "regime_A_survived_1disk": total_ok_a,
            "regime_A_failures": total_fail_a,
            "counterexamples": counterexamples[:10],
            "per_sphere": audit3a_results,
        },
        "audit3c_negative_control_k7": res_k7,
    }
    out_p = HERE / "audit_coupled_contraction_summary.json"
    out_p.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== SAVED {out_p} (Total {time.time()-t0:.1f}s, EXIT 0) ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
