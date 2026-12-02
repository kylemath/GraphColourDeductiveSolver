#!/usr/bin/env python3
"""Track 3 — Gate 3G: Hexagonal-Sea Eisenstein `Z[omega]` & `Goldberg(m, n)` Test for
Bounded vs. Unbounded Minimum Jordan-Disk Size `m*(V)`!

Tests BOTH:
  PART 1 — Pure `6`-Regular Eisenstein Patch `H_R subset Z[omega]` (`R = 2, 3, 4, 5`):
    Uses exact zero-false-block CEGAR-SAT to decide Question `Q(R)`:
      "Does there exist a proper 4-coloring `phi` of `H_R \\ {xy}` (`phi(x)=phi(y)=0, phi(z1)=phi(z2)=2`)
       that is already interior-`BOTH_SL` inside `H_R \\ {xy}` (`x ~ y` in `{0,1}`, `{0,2}`, `{0,3}` across
       all interior gauges) AND admits NO connected set `D subseteq H_{R-1}` (`|{x, y} cap D| = 1`,
       `H_R[D]` connected) extending to a proper 4-coloring `phi*(v) = (phi^{(d)}(v) ^ 2*1_{v in D}) ^ eps_v`
       of `H_R`?"
    - Note: Any valid Jordan disk `S` on ANY closed triangulation `T supset H_R` extending `phi` with
      `|S| <= R` (`x in S` or `y in S`, `T[S]` connected) MUST satisfy `S subseteq H_{R-1}` (since every
      vertex of `S` is at distance `<= |S| - 1 <= R - 1` from `{x, y}`!), so `Q(R) == SAT` immediately
      certifies a radius-`R` hexagonal obstacle forcing `m* >= R + 1`!
    - Conversely, `Q(R) == UNSAT` proves that NO local radius-`R` hexagonal patch alone can force `|D| > R`!

  PART 2 — Exact Closed-Sphere CEGAR-SAT on Fullerene / Goldberg Hexagonal-Sea Spheres:
    Runs `gate3e`'s calibrated exact CEGAR-SAT falsifier (`K_0 = 4, 5, 6, 7, 8`) on edges `xy` maximally
    distant from all 12 degree-5 pentagons across:
      - `C60_Dual = Goldberg(1, 1)` (V=32)
      - `Goldberg(2, 0)` (V=42)
      - `Goldberg(2, 1)` (V=72)
      - `Goldberg(3, 0)` (V=92)
      - `Goldberg(3, 1)` (V=132)
      - `Goldberg(4, 0)` (V=162)
"""
from __future__ import annotations
import os
import sys
import time
from collections import Counter, defaultdict, deque

from pysat.solvers import Solver

REPO_ROOT = "/Users/kylemathewson/GraphColourDeductiveSolver"
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/moonshot1_heawood_f3"))
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/ueno_jordan_tether"))
sys.path.insert(0, "/Users/kylemathewson/.gemini/antigravity/brain/e9223762-c2b1-4ef7-ab6b-431eca7b9669/scratch")
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/track3_jordan_moonshot"))

import ueno_core as uc
import gate3d_coupled_coboundary_sac_and_small_disk as g3d
import gate3e_exact_cegar_mstar_falsifier as g3e

DIRS_HEX = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]


def build_eisenstein_hex_ball(R: int) -> dict:
    """Builds the exact radius-`R` ball `H_R subset Z[omega]` around `xy = ((0,0), (1,0))`."""
    vid = {(0, 0): 0, (1, 0): 1}
    verts = [(0, 0), (1, 0)]
    dist = {0: 0, 1: 0}
    dq = deque([(0, 0, 0), (1, 0, 0)])
    while dq:
        p, q, d = dq.popleft()
        if d >= R:
            continue
        for dp, dq_ in DIRS_HEX:
            np_, nq_ = p + dp, q + dq_
            if (np_, nq_) not in vid:
                idx = len(verts)
                vid[(np_, nq_)] = idx
                verts.append((np_, nq_))
                dist[idx] = d + 1
                dq.append((np_, nq_, d + 1))

    V = len(verts)
    adj = [set() for _ in range(V)]
    edges = []
    for i, (p, q) in enumerate(verts):
        for dp, dq_ in DIRS_HEX:
            j = vid.get((p + dp, q + dq_))
            if j is not None and i < j:
                adj[i].add(j)
                adj[j].add(i)
                edges.append((i, j))

    faces = []
    for i in range(V):
        for j in sorted(adj[i]):
            if j > i:
                for k in sorted(adj[i] & adj[j]):
                    if k > j:
                        faces.append((i, j, k))

    interior = {v for v in range(V) if dist[v] < R}
    return {
        "name": f"Eisenstein_H_R{R}",
        "V": V,
        "adj": adj,
        "edges": sorted(edges),
        "faces": faces,
        "F": len(faces),
        "dist": dist,
        "interior": interior,
        "vid": vid,
        "coords": verts,
    }


def find_interior_patch_disk(H: dict, x0: int, y0: int, phi: list[int]):
    """Checks if `phi` on `H \\ {x0, y0}` admits a connected set `D subseteq H['interior']`
    (`|{x0, y0} cap D| == 1`, `H[D]` and `H \\ D` connected) extending to a proper 4-coloring `phi*` of `H`
    on Team `a` or Team `b`!
    Returns `(d_tag, D_set, eps_list)` or `None`.
    """
    V = H["V"]
    adj = H["adj"]
    interior = H["interior"]
    phi_b = [3 if c == 1 else (1 if c == 3 else c) for c in phi]

    for d_tag, p_cur in (("a", phi), ("b", phi_b)):
        for xin, yout in ((x0, y0), (y0, x0)):
            cls = list(g3d.build_s_eps_clauses(H, min(x0, y0), max(x0, y0), p_cur))
            # Force all boundary vertices `v not in interior` to stay OUTSIDE `D` (`s_v = 0`):
            for v in range(V):
                if v not in interior:
                    cls.append((-(v + 1),))
            cls.extend([
                (xin + 1,),
                (-(V + xin + 1),),
                (-(yout + 1),),
                (-(V + yout + 1),),
            ])
            isol = Solver(name="cadical195", bootstrap_with=cls)
            try:
                while isol.solve():
                    im = set(isol.get_model())
                    D = {v for v in range(V) if (v + 1) in im}
                    Dbar = set(range(V)) - D
                    cin = g3d.connected_components_of_subset(adj, D)
                    cout = g3d.connected_components_of_subset(adj, Dbar)
                    if len(cin) == 1 and len(cout) == 1:
                        eps = [1 if (V + v + 1) in im else 0 for v in range(V)]
                        return (d_tag, D, eps)
                    for c_in in cin:
                        if xin not in c_in:
                            ext = {w for u in c_in for w in adj[u] if w not in c_in}
                            isol.add_clause([-(v + 1) for v in c_in] + [w + 1 for w in ext])
                    for c_out in cout:
                        if yout not in c_out:
                            ext = {w for u in c_out for w in adj[u] if w not in c_out}
                            isol.add_clause([v + 1 for v in c_out] + [-(w + 1) for w in ext])
            finally:
                isol.delete()
    return None


def test_pure_eisenstein_patches():
    print("==========================================================================================", flush=True)
    print("PART 1: EXACT CEGAR AUDIT OF PURE `6`-REGULAR EISENSTEIN BALLS `H_R subset Z[omega]` (`Q(R)`)", flush=True)
    print("==========================================================================================", flush=True)

    for R in (2, 3, 4, 5):
        t0 = time.perf_counter()
        H = build_eisenstein_hex_ball(R)
        x0, y0 = 0, 1
        z1, z2 = H["vid"][(1, 1)], H["vid"][(0, -1)]
        enc = g3e.CoupledOuterEncoder(H, x0, y0, z1, z2)
        solver = Solver(name="cadical195", bootstrap_with=enc.clauses)

        iters = 0
        status = "UNKNOWN"
        witness_phi = None
        deadline = t0 + 35.0

        try:
            while True:
                if time.perf_counter() > deadline:
                    status = "TIMEOUT"
                    break
                solver.conf_budget(40000)
                r = solver.solve_limited()
                if r is None:
                    continue
                if r is False:
                    status = "UNSAT"
                    break
                iters += 1
                phi = enc.decode_model(set(solver.get_model()))

                # 1. Require interior `BOTH_SL` inside `H_R \ {xy}` (so ANY extension `T supset H_R` stays `BOTH_SL`?
                # Wait: CAREFUL! If `x` and `y` are DISCONNECTED in `H_R`, an exterior path in `T \ H_R` COULD connect
                # them! Conversely, if `x` and `y` ARE connected inside `H_R` across all interior gauges, they REMAIN
                # connected in `T` — EXCEPT if two interior components merged outside `H_R`, reducing gauge freedom even further,
                # which STILL keeps `phi` `BOTH_SL` in `T`!! DOUBLE CHECK THAT:
                # Merging components outside `H_R` ONLY RESTRICTS the `2^{kf}` gauge flips to a SUBSET of the interior
                # gauge flips on `H_R`! Since `x ~_{02} y` and `x ~_{03} y` held for ALL `2^{kf_int}` interior gauge flips
                # INSIDE `H_R`, they hold A FORTIORI on EVERY closed extension `T supset H_R`!!)
                b1_cl = g3e.build_sound_lemma_b1_blocking_clause(enc, phi, "a")
                if b1_cl is None:
                    b1_cl = g3e.build_sound_lemma_b1_blocking_clause(enc, phi, "b")
                if b1_cl is not None:
                    assert all(not enc.eval_lit_on_phi(lit, phi) for lit in b1_cl)
                    solver.add_clause(b1_cl)
                    continue

                # 2. Check if ANY interior Jordan disk `D subseteq H_{R-1}` repairs `H_R`:
                res_d = find_interior_patch_disk(H, x0, y0, phi)
                if res_d is None:
                    status = "SAT_ESCAPES_HR"
                    witness_phi = phi
                    break

                d_tag, D, _ = res_d
                disk_cl = g3e.build_sound_small_disk_blocking_clause(enc, phi, d_tag, D)
                assert all(not enc.eval_lit_on_phi(lit, phi) for lit in disk_cl)
                solver.add_clause(disk_cl)
        finally:
            solver.delete()

        dt = time.perf_counter() - t0
        print(
            f"  [Eisenstein `H_R` R={R} | V={H['V']:3d}, |H_{R-1}|={len(H['interior']):2d}, E={len(H['edges']):3d}]: "
            f"Q({R}) = {status:<15s} | iters={iters:5d} ({dt:.2f}s)",
            flush=True,
        )
        if witness_phi is not None and R <= 3:
            coord_map = {H["coords"][v]: witness_phi[v] for v in range(H["V"])}
            print(f"    -> Explicit `H_{R}` Escape Coloring `(p,q)->col`: {dict(sorted(coord_map.items()))}", flush=True)


def deepest_hex_sea_edges(T: dict, top_k: int = 4) -> list[tuple[int, int, int]]:
    """Finds edges `(x0, y0)` of `T` at MAXIMUM graph distance from ALL non-degree-6 vertices (`V_5`)!"""
    V = T["V"]
    adj = T["adj"]
    v_non6 = [v for v in range(V) if len(adj[v]) != 6]
    dist_v5 = [-1] * V
    dq = deque(v_non6)
    for v in v_non6:
        dist_v5[v] = 0
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if dist_v5[w] == -1:
                dist_v5[w] = dist_v5[u] + 1
                dq.append(w)

    reps = g3e.get_edge_orbit_representatives(T)
    scored = []
    for u, w in reps:
        d_e = min(dist_v5[u], dist_v5[w])
        scored.append((d_e, u, w))
    scored.sort(key=lambda item: (-item[0], item[1], item[2]))
    return scored[:top_k]


def test_goldberg_hex_sea_spheres():
    print("\n==========================================================================================", flush=True)
    print("PART 2: CLOSED FULLERENE / GOLDBERG SPHERES AT DEEPEST HEX-SEA EDGES (`V = 32 .. 162`)", flush=True)
    print("==========================================================================================", flush=True)

    spheres = [
        ("C60_Dual=G(1,1)", uc.build_goldberg(1, 1)),
        ("Goldberg(2,0)", uc.build_goldberg(2, 0)),
        ("Goldberg(2,1)", uc.build_goldberg(2, 1)),
        ("Goldberg(3,0)", uc.build_goldberg(3, 0)),
        ("Goldberg(3,1)", uc.build_goldberg(3, 1)),
        ("Goldberg(4,0)", uc.build_goldberg(4, 0)),
    ]

    for label, T in spheres:
        T["name"] = label
        deep_edges = deepest_hex_sea_edges(T, top_k=3)
        print(f"\n  === [{label} (V={T['V']}, E={len(T['edges'])})] Deepest Hex-Sea Orbits (dist_to_V5, x0, y0): {deep_edges} ===", flush=True)
        for d_v5, x0, y0 in deep_edges[:2]:
            for k0 in (4, 5, 6, 7, 8):
                t_s = time.perf_counter()
                st, _, msz, it = g3e.run_cegar_mstar_search_on_edge(T, x0, y0, K_0=k0, timeout=15.0)
                dt = time.perf_counter() - t_s
                print(
                    f"    edge=({x0:3d},{y0:3d}) [dist_V5={d_v5}] K_0={k0}: status={st:<7s} | exact_m*={str(msz):<4s} | iters={it:5d} ({dt:.2f}s)",
                    flush=True,
                )
                if st != "SAT":
                    break


def main():
    t_all = time.perf_counter()
    test_pure_eisenstein_patches()
    test_goldberg_hex_sea_spheres()
    print(f"\n[Gate 3G completed cleanly in {time.perf_counter()-t_all:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
