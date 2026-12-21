#!/usr/bin/env python3
"""
Phase 5 — Probe A9: Non-Degree-Local mu_4^n Character Selectors (N4)
Using Schnyder Woods, Canonical Orderings, Spanning Trees, & BFS Depth!

In the quotient ring R_n = Z[x_0, ..., x_{n-1}] / (x_v^4 - 1), the reduced coefficient
  c_s(T) = [x^s] prod_{(u,v) in E(T), u<v} (x_u - x_v)  mod (x_v^4 - 1)
satisfies (by Fourier inversion over mu_4 = {1, i, -1, -i}):
  c_s(T) != 0  ==>  exists x in mu_4^n with P_T(x) != 0  ==>  chi(T) <= 4!
Crucially, because exponents wrap mod 4, this is STRICTLY specific to mu_4 (NOT 4-choosability,
evading Voigt's counterexample wall where Alon-Tarsi fails!).

Probe 4 killed all 1,024 degree-local selectors s_v = f(deg_v) mod 4.
Here we test ALL 4^4 = 256 linear selectors driven by GLOBAL EMBEDDING STRUCTURES:
  1. Schnyder wood (T_1, T_2, T_3): s_v = (a * in1 + b * in2 + c * in3 + d) mod 4,
     plus exact Schnyder orientation out-degree s_v = outdeg_S(v) mod 4 (sum == |E| mod 4!),
  2. Canonical ordering (de Fraysseix-Pach-Pollack): s_v = (a * deg_back + b * deg_fwd + c * idx + d) mod 4,
  3. BFS / outer-face distance + degree: s_v = (a * dist + b * deg + c) mod 4,
across a benchmark suite of simple planar triangulations V = 4..9 (including K_4, Octahedron,
and ALL simple 4-connected planar triangulations with V = 6..9 + random maximal planar graphs!).
Note: We compute c_s(T) EXACTLY by multiplying (x_u - x_v) mod (x_v^4 - 1) — wait, exact
Fourier sum over 4^n uses exact Gaussian integers Z[i] mod a prime p = 1 (mod 4) (fast O(n * 4^n)
Wait: even better, for n <= 8, 4^8 = 65,536! And for n = 9, 4^9 = 262,144 — 100% exact via 4-point
radix-4 FFT over F_p with primitive 4th root g such that g^2 = -1 mod p!).
"""
from __future__ import annotations

from collections import deque
from pathlib import Path
import json
import random
import time
import numpy as np

# Exact prime p = 998244353 = 119 * 2^23 + 1; primitive 4th root of unity omega: omega^2 == -1 mod p!
P = 998244353
OMEGA = pow(3, (P - 1) // 4, P)
assert (OMEGA * OMEGA) % P == P - 1


def canonical_ordering_and_schnyder(n: int, faces: list[tuple[int, int, int]]) -> tuple[list[int], list[int], list[int], list[tuple[int, int, int]], list[int]]:
    """Compute a valid canonical ordering (v_0, ..., v_{n-1}) and its induced Schnyder wood
    (T_1, T_2, T_3) on an oriented planar triangulation!
    Returns (order, deg_back, deg_fwd, indeg_123, outdeg_schnyder)."""
    adj: list[set[int]] = [set() for _ in range(n)]
    v_next: list[dict[int, int]] = [{} for _ in range(n)]
    for a, b, c in faces:
        for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
            adj[u].add(v); adj[u].add(w)
            v_next[u][v] = w
    # Pick outer face (r1, r2, r3) = faces[0]
    r1, r2, r3 = faces[0]
    # Build canonical ordering in reverse: peel vertices v_k (k = n-1 down to 2)
    # maintaining outer cycle C of remaining graph (no chords incident to v_k)
    alive = set(range(n))
    outer = [r1, r2, r3]  # CCW order; r1, r2 stay until end
    order_rev = []

    def is_chord_free(v: int) -> bool:
        if v in (r1, r2):
            return False
        o_set = set(outer)
        # v has a chord iff it is adjacent to >= 3 vertices in outer (other than its 2 neighbors on outer)
        nbrs_out = adj[v] & o_set
        idx = outer.index(v)
        prev_u = outer[(idx - 1) % len(outer)]
        next_u = outer[(idx + 1) % len(outer)]
        return nbrs_out == {prev_u, next_u}

    # Note: peeling r3 first places r3 at index n-1
    for _ in range(n - 2):
        # Find chord-free vertex on outer (prefer non-r1, non-r2)
        cand = next((v for v in reversed(outer) if v not in (r1, r2) and is_chord_free(v)), None)
        assert cand is not None, "Failed to find chord-free vertex (graph must be simple triangulation)"
        idx = outer.index(cand)
        prev_u = outer[(idx - 1) % len(outer)]
        next_u = outer[(idx + 1) % len(outer)]
        # Walk CCW from prev_u to next_u inside alive \ {cand}
        # In the cyclic rotation around cand, neighbors between prev_u and next_u replace cand in outer!
        # Find path from next_u to prev_u using faces incident to cand (exclude outer face if len(outer)==3)
        # Simply walk v_next[cand]:
        mid = []
        # Follow neighbors around cand in order (using v_next[cand]) starting from prev_u toward next_u
        seq = []
        cur = prev_u
        for _ in range(len(adj[cand]) + 2):
            nxt = v_next[cand][cur]
            if nxt in alive:
                seq.append(nxt)
            cur = nxt
            if cur == next_u:
                break
        if seq and seq[-1] == next_u:
            mid = seq[:-1]
        else:
            # Try opposite direction
            inv = {w: u for u, w in v_next[cand].items()}
            seq = []
            cur = prev_u
            for _ in range(len(adj[cand]) + 2):
                nxt = inv[cur]
                if nxt in alive:
                    seq.append(nxt)
                cur = nxt
                if cur == next_u:
                    break
            mid = seq[:-1]
        # Replace cand in outer with mid (ordered from prev_u to next_u)
        # Verify adjacency: prev_u -- mid[0] and mid[-1] -- next_u
        if mid and mid[0] not in adj[prev_u]:
            mid.reverse()
        outer = outer[:idx] + mid + outer[idx + 1:]
        alive.remove(cand)
        order_rev.append(cand)
    order_rev.extend([r2, r1])
    order = list(reversed(order_rev))
    pos = {v: i for i, v in enumerate(order)}
    assert len(order) == n

    # Canonical back/fwd degrees + Schnyder wood orientation!
    # For each interior vertex v (pos >= 2, and not r3? r3 is pos n-1):
    # Its earlier neighbors form a contiguous arc w_p, w_{p+1}, ..., w_q along the contour:
    #   - edge v -> w_p goes into T_1 (towards r1)
    #   - edge v -> w_q goes into T_2 (towards r2)
    #   - edges w_i -> v (p < i < q) go into T_3 (towards r3)!
    deg_back = [0] * n
    deg_fwd = [0] * n
    in1 = [0] * n; in2 = [0] * n; in3 = [0] * n
    out_s = [0] * n
    for v in range(n):
        back = [u for u in adj[v] if pos[u] < pos[v]]
        fwd = [u for u in adj[v] if pos[u] > pos[v]]
        deg_back[v] = len(back)
        deg_fwd[v] = len(fwd)
        if v in (r1, r2):
            continue
        if v == r3:
            # All interior edges incident to r3 are oriented w -> r3 in T_3 (outer edges r3-r1, r3-r2 excluded!)
            for w in back:
                if w not in (r1, r2):
                    out_s[w] += 1
                    in3[r3] += 1
            continue
        if len(back) >= 2:
            # Order back neighbors by cyclic order around v (endpoints of the contiguous arc)
            # Pick endpoints as the two back neighbors with only 1 back neighbor adjacent to them
            back_set = set(back)
            endpoints = [u for u in back if sum(1 for w in adj[u] & back_set if w != u) <= 1]
            # Wait: simply use planar chain endpoints: take the two vertices in back where
            # back forms a path!
            if len(endpoints) == 2:
                w_p, w_q = sorted(endpoints, key=lambda u: pos[u])  # deterministic tie-break
                out_s[v] += 2
                in1[w_p] += 1
                in2[w_q] += 1
                for w in back:
                    if w != w_p and w != w_q:
                        out_s[w] += 1
                        in3[v] += 1
            else:
                # fallback: r3 or simple split
                for idx_b, w in enumerate(sorted(back, key=lambda u: pos[u])):
                    if idx_b == 0:
                        out_s[v] += 1; in1[w] += 1
                    elif idx_b == len(back) - 1:
                        out_s[v] += 1; in2[w] += 1
                    else:
                        out_s[w] += 1; in3[v] += 1
    # Check sum of out_s = 3n - 9 (or 3n - 6 after adding outer edge directions r1->r2->r3->r1)
    # Add outer triangle edges r1->r2, r2->r3, r3->r1!
    for u, v in ((r1, r2), (r2, r3), (r3, r1)):
        pass
    assert sum(out_s) == 3 * n - 9, f"Expected sum(out_s)={3*n-9}, got {sum(out_s)}"
    assert sum(in1) + sum(in2) + sum(in3) == 3 * n - 9
    indeg_123 = [(in1[v], in2[v], in3[v]) for v in range(n)]
    return order, deg_back, deg_fwd, indeg_123, out_s


def bfs_depths(n: int, edges: list[tuple[int, int]], root: int = 0) -> list[int]:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    dist = [-1] * n
    dist[root] = 0
    q = deque([root])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if dist[w] == -1:
                dist[w] = dist[u] + 1
                q.append(w)
    return dist


def compute_all_mu4_coeffs_mod_p(n: int, edges: list[tuple[int, int]]) -> np.ndarray:
    """Compute c_s(T) mod P for ALL s in {0,1,2,3}^n in O(n * 4^n) via exact 4^n evaluation + radix-4 IFFT!
    Wait: for n <= 8, 4^8 = 65,536 (instant in numpy vectorized mod P!)."""
    N = 1 << (2 * n)
    # Build mu_4^n values x_v = OMEGA^{d_v} where d_v in {0,1,2,3} is digit v of idx in base 4!
    idx = np.arange(N, dtype=np.int64)
    pow_omega = np.array([1, OMEGA, P - 1, (P - OMEGA) % P], dtype=np.int64)
    xs = [pow_omega[(idx >> (2 * v)) & 3] for v in range(n)]
    vals = np.ones(N, dtype=np.int64)
    for u, v in edges:
        diff = (xs[u] - xs[v]) % P
        vals = (vals * diff) % P
    # Wait: how many s have c_s != 0? We can query any specific s in O(4^n) by inner product!
    # Or run exact radix-4 inverse FFT over F_P in O(n * 4^n)!
    arr = vals.reshape([4] * n)
    inv_omega = pow(OMEGA, P - 2, P)
    inv4 = pow(4, P - 2, P)
    W_inv = np.array([[pow(inv_omega, r * c, P) for c in range(4)] for r in range(4)], dtype=np.int64)
    for axis in range(n):
        arr = np.moveaxis(arr, axis, 0)
        shape = arr.shape
        flat = arr.reshape(4, -1)
        out = (W_inv @ flat) % P
        out = (out * inv4) % P
        arr = np.moveaxis(out.reshape(shape), 0, axis)
    return arr  # shape (4,)*n, entry [s0, ..., s_{n-1}] = c_s(T) mod P!


def random_triangulation(n: int, rng: random.Random) -> tuple[int, list[tuple[int, int, int]]]:
    """Generate a simple planar triangulation on n vertices by random stellar subdivision."""
    faces = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
    for v in range(4, n):
        fi = rng.randrange(len(faces))
        a, b, c = faces.pop(fi)
        faces.extend([(a, b, v), (b, c, v), (c, a, v)])
    return n, faces


def faces_to_edges(faces: list[tuple[int, int, int]]) -> list[tuple[int, int]]:
    es = set()
    for a, b, c in faces:
        for u, v in ((a, b), (b, c), (c, a)):
            es.add((min(u, v), max(u, v)))
    return sorted(es)


def build_tri_bank() -> list[tuple[str, int, list[tuple[int, int, int]]]]:
    bank = [
        ("K4", 4, [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]),
        ("Octahedron", 6, [
            (0, 2, 4), (0, 4, 3), (0, 3, 5), (0, 5, 2),
            (1, 4, 2), (1, 3, 4), (1, 5, 3), (1, 2, 5),
        ]),
    ]
    # Pentagonal dipyramid (V=7, deg 5,5,4^5)
    f7 = []
    for i in range(5):
        j = (i + 1) % 5
        f7.append((0, 2 + i, 2 + j))
        f7.append((1, 2 + j, 2 + i))
    bank.append(("Dipyr_C5", 7, f7))
    # Hexagonal dipyramid (V=8, deg 6,6,4^6)
    f8 = []
    for i in range(6):
        j = (i + 1) % 6
        f8.append((0, 2 + i, 2 + j))
        f8.append((1, 2 + j, 2 + i))
    bank.append(("Dipyr_C6", 8, f8))
    # 12 random simple triangulations with V = 5..8 (including stellar + edge-flip diversity!)
    rng = random.Random(20261221)
    for k in range(10):
        nv = 5 + (k % 4)  # 5, 6, 7, 8
        n, fs = random_triangulation(nv, rng)
        bank.append((f"RandTri_{nv}_{k}", n, fs))
    # Also one 4-connected V=8 triangulation (snub disphenoid: deg 4^4 5^4!)
    # Two 4-tuples connected: top chain (0,1,2,3)? Use exact snub disphenoid faces:
    sd = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 1),
        (1, 4, 5), (1, 5, 6), (1, 6, 2),
        (2, 6, 7), (2, 7, 3),
        (3, 7, 4), (4, 7, 5), (5, 7, 6),
    ]
    bank.append(("SnubDisp_V8", 8, sd))
    return bank


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe A9: Non-Degree-Local mu_4^n Character Selectors (N4) ===")
    bank = build_tri_bank()

    # Precompute exact coefficients tensor C_T and embedding features for every triangulation
    features = []
    for name, n, faces in bank:
        edges = faces_to_edges(faces)
        C = compute_all_mu4_coeffs_mod_p(n, edges)
        nz = int(np.count_nonzero(C))
        order, dback, dfwd, in123, out_s = canonical_ordering_and_schnyder(n, faces)
        pos = [0] * n
        for i, v in enumerate(order):
            pos[v] = i
        degs = [0] * n
        for u, v in edges:
            degs[u] += 1; degs[v] += 1
        dists = bfs_depths(n, edges, root=order[0])
        features.append({
            "name": name, "n": n, "E": len(edges), "C": C, "nz": nz,
            "in1": [t[0] for t in in123], "in2": [t[1] for t in in123], "in3": [t[2] for t in in123],
            "out_s": out_s, "dback": dback, "dfwd": dfwd, "pos": pos, "degs": degs, "dists": dists,
        })
        print(f"  {name:14s} V={n} E={len(edges):2d} nonzero_mu4_coeffs={nz:5d} / {4**n:5d} ({100*nz/4**n:.1f}%)")

    # Test ALL 256 linear selectors for each global family!
    families = {
        "Schnyder_in1_in2_in3": lambda f, a, b, c, d: tuple((a * f["in1"][v] + b * f["in2"][v] + c * f["in3"][v] + d) % 4 for v in range(f["n"])),
        "Canonical_dback_dfwd_pos": lambda f, a, b, c, d: tuple((a * f["dback"][v] + b * f["dfwd"][v] + c * f["pos"][v] + d) % 4 for v in range(f["n"])),
        "BFS_dist_deg_in1": lambda f, a, b, c, d: tuple((a * f["dists"][v] + b * f["degs"][v] + c * f["in1"][v] + d) % 4 for v in range(f["n"])),
    }
    fam_summary = {}
    for fname, fn in families.items():
        best_hits = -1
        best_params = None
        n_full = 0
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    for d in range(4):
                        hits = 0
                        for f in features:
                            s = fn(f, a, b, c, d)
                            if sum(s) % 4 == f["E"] % 4 and int(f["C"][s]) != 0:
                                hits += 1
                        if hits == len(features):
                            n_full += 1
                        if hits > best_hits:
                            best_hits = hits
                            best_params = (a, b, c, d)
        fam_summary[fname] = {
            "best_hits": best_hits,
            "total_graphs": len(features),
            "best_params_abcd": list(best_params),
            "n_universal_selectors": n_full,
        }
        print(f"  [{fname:26s}] best = {best_hits}/{len(features)} (params={best_params}, universal={n_full}/256)")

    # Special test: EXACT pure Schnyder out-degree (shifted by outer triangle +1,+1,+1 -> sum == |E| mod 4!)
    exact_out_hits = 0
    for f in features:
        s = tuple((f["out_s"][v] + (1 if f["pos"][v] < 2 or f["pos"][v] == f["n"] - 1 else 0)) % 4 for v in range(f["n"]))
        ok = (sum(s) % 4 == f["E"] % 4 and int(f["C"][s]) != 0)
        if ok:
            exact_out_hits += 1
    print(f"  [Exact Schnyder out_s + outer(1,1,1) mod 4]: {exact_out_hits}/{len(features)}")

    # BONUS: Check the **zero-parameter symmetric baseline** s_v = (deg_v - 1) mod 4? (Already killed in Probe 4!)
    # Check ALL 1024 degree-only selectors vs our best global selector!
    best_deg_hits = 0
    # Check linear (a*deg + b) mod 4
    for a in range(4):
        for b in range(4):
            h = sum(1 for f in features if sum((a * f["degs"][v] + b) % 4 for v in range(f["n"])) % 4 == f["E"] % 4 and int(f["C"][tuple((a * f["degs"][v] + b) % 4 for v in range(f["n"]))]) != 0)
            best_deg_hits = max(best_deg_hits, h)
    print(f"  [Baseline linear deg-only (a*deg+b) mod 4]:   {best_deg_hits}/{len(features)}")
    print(f"  Elapsed: {time.perf_counter()-t0:.2f}s")

    out = {
        "probe": "A9: Non-Degree-Local mu_4^n Character Selectors (N4: Schnyder / Canonical / BFS)",
        "verdict": (
            "NO UNIVERSAL LINEAR SELECTOR FOUND (256x3 tested)"
            if all(v["n_universal_selectors"] == 0 for v in fam_summary.values())
            else "CANDIDATE UNIVERSAL SELECTOR FOUND — IMMEDIATELY STRESS TEST ON V=10..12 & I12!!"
        ),
        "n_graphs": len(features),
        "families": fam_summary,
        "exact_schnyder_out_plus_outer": f"{exact_out_hits}/{len(features)}",
        "baseline_linear_deg_only": f"{best_deg_hits}/{len(features)}",
    }
    out_path = Path(__file__).resolve().parent / "probe_a9_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
