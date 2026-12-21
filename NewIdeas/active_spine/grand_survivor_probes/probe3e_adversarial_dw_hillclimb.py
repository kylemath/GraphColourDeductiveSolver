#!/usr/bin/env python3
"""
Probe 3E (Decisive Stress Test of the 4-Connected Double-Wheel Block-PSD Conjecture!):
So far, ZERO strictly 4-connected planar triangulations or edge-width >= 4 locally planar tori
have exceeded DW(G) <= 4.0 — highest seen was Torus_57_pentahept at 3.9173!

Now throw EVERYTHING we have at trying to BREAK DW(G) <= 4.0 on strictly 4-connected maps:
  1. Higher-oddness locally planar tori:
       - {5, 6, 7} mixed tori (odd+even adjacent vertices -> ODD rim cycles!)
       - {4, 5, 7, 8} / {5, 8} / {5, 9} / {4, 5, 9} tori
       - Twisted 5-7 tori & Goldberg-like tori
  2. Symmetry-reduced exact DW on T_72 ({5^60, 10^12}) and G_132 ({5^120, 15^12})!
  3. Adversarial Hill-Climbing / Diagonal-Flip Search over strictly 4-connected planar
     triangulations at V = 12, 14, 16, 18, 20 explicitly MAXIMIZING DW(G) (and true theta(G_bar))!
  4. ALSO test: does RANK-1 Double-Wheel (or FACE-STAR N[u] u N[v] u N[w]) hold on Kleetope_I12
     and Torus_57_pentahept, and what is the EXACT algebraic closed form of Torus_57_pentahept's
     optimal DW block (is it ALSO rank 1 or higher rank)?
"""
from __future__ import annotations

import json
import random
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import cvxpy as cp
import numpy as np

import probe3_convex_sdp_q2 as p3
import probe3d_4conn_dw_killtest as p3d


def build_mixed_odd_even_torus(Lx: int, Ly: int, flip_rule) -> Tuple[int, List[Tuple[int, int]]]:
    """Start from T_hex(Lx x Ly) and apply edge-flips on selected squares to get arbitrary degree mixtures."""
    def vid(r: int, c: int) -> int:
        return (r % Lx) * Ly + (c % Ly)
    es: Set[Tuple[int, int]] = set()
    def add(a: int, b: int) -> None:
        if a != b:
            es.add((min(a, b), max(a, b)))
    for r in range(Lx):
        for c in range(Ly):
            add(vid(r, c), vid(r, c + 1))
            add(vid(r, c), vid(r + 1, c))
            if flip_rule(r, c):
                add(vid(r + 1, c), vid(r, c + 1))
            else:
                add(vid(r, c), vid(r + 1, c + 1))
    return Lx * Ly, sorted(es)


def build_t72_or_g132_from_bank() -> List[Tuple[str, int, List[Tuple[int, int]]]]:
    """Load T_72 / G_132 / hardest high-degree I6C spheres from i6c_sphere_bank_v2.json."""
    bank_path = (
        Path(__file__).resolve().parents[1]
        / "route2_sub586_extremal/sub584_bundle/i6c_sphere_bank_v2.json"
    )
    if not bank_path.exists():
        return []
    data = json.loads(bank_path.read_text())
    spheres = data.get("spheres", data) if isinstance(data, dict) else data
    out = []
    # Find largest/weirdest deg-patterns up to V=72 (especially Tabu, T72, Snub, Leap, Double-Leap)
    for sp in spheres:
        nm = sp.get("name", "")
        v = int(sp.get("V") or sp.get("n") or 999)
        if any(k in nm for k in ("T72", "G132", "Tabu", "B15_")) and v <= 80:
            out.append((nm, v, p3.edges_from_faces(sp["faces"])))
            if len(out) >= 6:
                break
    # Also grab any Tabu spheres regardless of name
    if len(out) < 4:
        for sp in spheres:
            nm = sp.get("name", "")
            v = int(sp.get("V") or sp.get("n") or 999)
            if v <= 72 and ("Tabu" in nm or "72" in nm or "54" in nm or "60" in nm):
                if all(x[0] != nm for x in out):
                    out.append((nm, v, p3.edges_from_faces(sp["faces"])))
                if len(out) >= 6:
                    break
    return out


def random_4conn_flip_step(n: int, faces: List[Tuple[int, int, int]], rng: random.Random) -> List[Tuple[int, int, int]] | None:
    """Perform one random valid diagonal flip that preserves simplicity AND 4-connectedness (no sep-K3!)."""
    de_to_face: Dict[Tuple[int, int], Tuple[int, int]] = {}
    adj: List[Set[int]] = [set() for _ in range(n)]
    for idx, (a, b, c) in enumerate(faces):
        de_to_face[(a, b)] = (c, idx)
        de_to_face[(b, c)] = (a, idx)
        de_to_face[(c, a)] = (b, idx)
        adj[a].update((b, c))
        adj[b].update((a, c))
        adj[c].update((a, b))
    edges = [(x, y) for (x, y) in de_to_face if x < y]
    rng.shuffle(edges)
    for x, y in edges:
        if len(adj[x]) <= 4 or len(adj[y]) <= 4:
            continue  # flipping would create deg-3 vertex!
        z1, i1 = de_to_face[(x, y)]
        z2, i2 = de_to_face[(y, x)]
        if z1 == z2 or z2 in adj[z1]:
            continue
        nf = [f for j, f in enumerate(faces) if j != i1 and j != i2]
        nf.append((x, z2, z1))
        nf.append((y, z1, z2))
        if not p3d.has_separating_triangle(n, nf):
            return nf
    return None


def random_4conn_triangulation(n: int, rng: random.Random) -> List[Tuple[int, int, int]]:
    """Build a random strictly 4-connected spherical triangulation on n vertices (n >= 6) via vertex splits + flips."""
    # Start from octahedron (n=6)
    faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 1),
        (5, 2, 1), (5, 3, 2), (5, 4, 3), (5, 1, 4),
    ]
    cur_n = 6
    while cur_n < n:
        # Pick a vertex u of deg >= 4 and split along two non-adjacent edges to add vertex cur_n (deg >= 4)
        # Build cyclic order around every vertex
        nxt_n: Dict[Tuple[int, int], int] = {}
        for a, b, c in faces:
            nxt_n[(a, b)] = c
            nxt_n[(b, c)] = a
            nxt_n[(c, a)] = b
        degs = Counter()
        for a, b, c in faces:
            degs[a] += 1; degs[b] += 1; degs[c] += 1
        cands = [u for u in range(cur_n) if degs[u] >= 4]
        rng.shuffle(cands)
        done = False
        for u in cands:
            # Find cyclic neighbor ring around u
            start = next(b for (a, b) in nxt_n if a == u)
            ring = [start]
            c = start
            while True:
                w = nxt_n[(u, c)]
                if w == start:
                    break
                ring.append(w)
                c = w
            d = len(ring)
            # Pick i, j at distance >= 2 mod d so both halves get >= 2 ring nbrs + each other + 2 split nbrs -> deg >= 4!
            pairs = [(i, j) for i in range(d) for j in range(i + 2, d) if not (i == 0 and j == d - 1)]
            rng.shuffle(pairs)
            for i, j in pairs:
                # Split u into u (ring[j..i] inclusive) and v=cur_n (ring[i..j] inclusive)
                v = cur_n
                arc_v = set(ring[i + 1:j])  # strictly inside v's side
                ri, rj = ring[i], ring[j]
                nf = []
                for a, b, c_v in faces:
                    if u not in (a, b, c_v):
                        nf.append((a, b, c_v))
                        continue
                    # Rotate so a == u
                    if b == u:
                        a, b, c_v = b, c_v, a
                    elif c_v == u:
                        a, b, c_v = c_v, a, b
                    # Now face is (u, b, c_v), where c_v follows b in ring!
                    # Check if this face belongs to arc i -> j (i.e. b in ring[i..j-1])
                    idx_b = ring.index(b)
                    if i <= idx_b < j:
                        nf.append((v, b, c_v))
                    else:
                        nf.append((u, b, c_v))
                # Add the two new faces (u, ri, v) and (u, v, rj)!
                # Wait: check orientation: around u, before split we had ... -> rj-1 -> rj -> ... -> ri -> ri+1 ...
                # Face (u, rj-1, rj) stays with u; face (v, ri, ri+1) goes to v.
                # Between (u, ri-1, ri) and (u, rj, rj+1) wait: idx_b in [i, j-1] went to v, so faces staying with u
                # end at edge (u, ri) [from (u, ri-1, ri)] and resume at (u, rj) [from (u, rj, rj+1)].
                # Directed edges around u left exposed: (ri, u) and (u, rj); around v: (rj, v) and (v, ri)!
                # Closing triangles: (u, ri, v) has (u,ri), (ri,v), (v,u) AND (v, rj, u) has (v,rj), (rj,u), (u,v)!
                #Wait: check directed edges of (u, ri-1, ri): has (ri, u) -> needs (u, ri)! So (u, ri, v) works!
                # Check (v, ri, ri+1): has (v, ri) -> needs (ri, v)! (u, ri, v) has (ri, v)! EXACT!
                # Check (v, rj-1, rj): has (rj, v) -> needs (v, rj)! (v, rj, u) has (v, rj)! EXACT!
                # Check (u, rj, rj+1): has (u, rj) -> needs (rj, u)! (v, rj, u) has (rj, u)! EXACT!
                nf.append((u, ri, v))
                nf.append((v, rj, u))
                if not p3d.has_separating_triangle(cur_n + 1, nf):
                    faces = nf
                    cur_n += 1
                    done = True
                    break
            if done:
                break
        if not done:
            # Do a random flip to unlock
            nf = random_4conn_flip_step(cur_n, faces, rng)
            if nf is not None:
                faces = nf
    # Mix with 3*n random 4-conn flips
    for _ in range(3 * n):
        nf = random_4conn_flip_step(n, faces, rng)
        if nf is not None:
            faces = nf
    return faces


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe 3E: Ultimate Adversarial Hunt to Break 4-Connected DW <= 4.0 ===", flush=True)

    # 1. Mixed odd/even & higher-degree locally planar tori!
    print("\n--- Part 1: Mixed-Degree & High-Curvature Locally Planar Tori ---", flush=True)
    tori = [
        ("Torus_567_sparse", *build_mixed_odd_even_torus(6, 6, lambda r, c: (r % 3 == 0 and c % 3 == 0))),
        ("Torus_567_stripes", *build_mixed_odd_even_torus(6, 6, lambda r, c: (r % 2 == 0 and c % 3 == 0))),
        ("Torus_57_pentahept", *p3d.build_cairo_dual_57_torus(3, 3)),
        ("Torus_468_doubleflip", *build_mixed_odd_even_torus(6, 6, lambda r, c: ((r + c) % 3 == 0))),
        ("Torus_5678_asym", *build_mixed_odd_even_torus(6, 6, lambda r, c: ((r % 3 == 0 and c % 2 == 0) or (r % 3 == 1 and c % 3 == 1)))),
        ("Torus_4578_wild", *build_mixed_odd_even_torus(6, 6, lambda r, c: ((r * 2 + c) % 3 == 0))),
    ]
    tori_res = []
    for name, nv, es in tori:
        degs = [0] * nv
        for a, b in es:
            degs[a] += 1; degs[b] += 1
        th = p3.solve_lovasz_theta_bar(nv, es, strict=True)
        b_dw = p3.build_radius_blocks(nv, es, 1, "edge")
        dw = p3.solve_local_block_psd(nv, es, b_dw, strict=True)
        dw_ns = p3.solve_local_block_psd(nv, es, b_dw, strict=False)
        flag = "  <-- EXCEEDS 4!!" if dw > 4.0005 else ""
        tori_res.append({
            "name": name, "V": nv, "deg_hist": dict(sorted(Counter(degs).items())),
            "true_theta": round(th, 6), "DW_strict": round(dw, 6), "DW_nonstrict": round(dw_ns, 6),
        })
        print(f"  {name:22s} (V={nv}, degs={dict(sorted(Counter(degs).items()))}): true={th:.5f} | DW={dw:.6f} (ns={dw_ns:.6f}){flag}", flush=True)

    # 2. Adversarial Hill-Climbing over Strictly 4-Connected Planar Triangulations (V = 14, 18, 22)!
    print("\n--- Part 2: Adversarial Hill-Climbing Maximizing DW(G) Over Strictly 4-Connected Planar Maps ---", flush=True)
    rng = random.Random(20261220)
    hill_res = []
    max_planar_4c_dw = 0.0
    max_planar_4c_info = None
    for n in (14, 18, 22):
        best_val = 0.0
        best_degs = None
        best_th = 0.0
        # 4 random restarts x 18 flip steps each (fast!)
        for restart in range(4):
            cur_f = random_4conn_triangulation(n, rng)
            es = p3.edges_from_faces(cur_f)
            cur_val = p3.solve_local_block_psd(n, es, p3.build_radius_blocks(n, es, 1, "edge"), strict=True)
            for step in range(18):
                cand_f = random_4conn_flip_step(n, cur_f, rng)
                if cand_f is None:
                    continue
                ces = p3.edges_from_faces(cand_f)
                cval = p3.solve_local_block_psd(n, ces, p3.build_radius_blocks(n, ces, 1, "edge"), strict=True)
                if cval >= cur_val - 1e-4:
                    cur_f = cand_f
                    cur_val = cval
            if cur_val > best_val:
                best_val = cur_val
                es = p3.edges_from_faces(cur_f)
                degs = [0] * n
                for a, b in es:
                    degs[a] += 1; degs[b] += 1
                best_degs = dict(sorted(Counter(degs).items()))
                best_th = p3.solve_lovasz_theta_bar(n, es, strict=True)
        if best_val > max_planar_4c_dw:
            max_planar_4c_dw = best_val
            max_planar_4c_info = {"V": n, "DW": round(best_val, 6), "true_theta": round(best_th, 6), "degs": best_degs}
        flag = "  <-- EXCEEDS 4!!" if best_val > 4.0005 else ""
        hill_res.append({"V": n, "best_DW": round(best_val, 6), "true_theta": round(best_th, 6), "degs": best_degs})
        print(f"  [Hill-Climb V={n:2d}] max DW found = {best_val:.6f} (true={best_th:.5f}, degs={best_degs}){flag}", flush=True)

    # 3. Inspect rank of Torus_57_pentahept optimal DW!
    print("\n--- Part 3: Anatomy of Torus_57_pentahept Optimal DW (3.9173) ---", flush=True)
    n57, e57 = p3d.build_cairo_dual_57_torus(3, 3)
    b57 = p3.build_radius_blocks(n57, e57, 1, "edge")
    Pv = [cp.Variable((len(B), len(B)), symmetric=True) for B in b57]
    cons = [P >> 0 for P in Pv]
    t1 = cp.Variable()
    dt = [[] for _ in range(n57)]
    et = {e: [] for e in e57}
    for P, B in zip(Pv, b57):
        for i in range(len(B)):
            dt[B[i]].append(P[i, i])
            for j in range(i + 1, len(B)):
                e = (min(B[i], B[j]), max(B[i], B[j]))
                if e in et:
                    et[e].append(P[i, j])
    for v in range(n57): cons.append(cp.sum(dt[v]) <= t1)
    for e, ts in et.items(): cons.append(cp.sum(ts) == -1.0)
    prob = cp.Problem(cp.Minimize(t1), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    ranks57 = Counter(int(np.sum(np.linalg.eigvalsh(P.value) > 1e-4)) for P in Pv)
    print(f"  Torus_57_pentahept DW = {1.0 + t1.value:.6f}, block rank histogram = {dict(sorted(ranks57.items()))}", flush=True)

    # 4. Also check Face-Star (N[u] u N[v] u N[w]) on Kleetope_I12_V32 (which broke DW at 4.1279!)
    # and on Torus_57_pentahept (3.9173)!
    print("\n--- Part 4: Does Face-Star (N[u] u N[v] u N[w]) drop Torus_57_pentahept way below 3.917? ---", flush=True)
    # Build triangles of Torus_57_pentahept(3x3)
    adj57 = p3.adj_from_edges(n57, e57)
    tris57 = set()
    for u, v in e57:
        for w in adj57[u] & adj57[v]:
            tris57.add(tuple(sorted((u, v, w))))
    fs_blocks57 = [sorted(adj57[a] | adj57[b] | adj57[c] | {a, b, c}) for a, b, c in sorted(tris57)]
    fs_val57 = p3.solve_local_block_psd(n57, e57, fs_blocks57, strict=True)
    print(f"  Torus_57_pentahept Face-Star (max|B|={max(len(b) for b in fs_blocks57)}): {fs_val57:.6f} (vs DW={1.0+t1.value:.6f})", flush=True)

    elapsed = time.perf_counter() - t0
    out = {
        "probe": "Probe 3E: Adversarial Hill-Climb & Mixed-Degree Torus Stress Test of DW <= 4.0",
        "elapsed_sec": round(elapsed, 3),
        "mixed_tori": tori_res,
        "planar_4conn_hillclimb": hill_res,
        "max_planar_4conn_DW_found": max_planar_4c_info,
        "torus57_rank_hist": {str(k): v for k, v in sorted(ranks57.items())},
        "torus57_facestar_val": round(fs_val57, 6),
    }
    out_path = Path(__file__).resolve().parent / "probe3e_adversarial_dw_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 3E finished in {elapsed:.2f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
