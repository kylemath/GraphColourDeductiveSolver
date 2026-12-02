#!/usr/bin/env python3
"""
collab_big_graphs.py -- graph families for mission BIG (large Step-5 class graphs, F* = |V(G*)| = 60..240).

Everything is built on the PRIMAL side (triangulation T of the sphere, list of triangles) and then dualised with
collab_s5.dual_of_triangulation, so every graph comes with a planar rotation system.

  leapfrog_T(T)      Goldberg-Coxeter (1,1):  V -> 3V-4,  n = |V(G*)| -> 3n   (new vertices have degree 6)
  chamfer_T(T)       Goldberg-Coxeter (2,0):  V -> 4V-6,  n -> 4n             (new vertices have degree 6)
  tube_T(widths, words)   two poles + rings; annulus r between ring r and r+1 is triangulated by a cyclic word
                     over {U, D} with widths[r] letters U and widths[r+1] letters D.  (UD)^w = regular barrel;
                     U^k D^k (UD)^(w-k) = "fan" of size k; unequal widths = one 5-7 pair (dislocation).
  random_flips(T, k) k random CLASS-PRESERVING diagonal flips (simple, min degree >= 5, no separating triangle).
  pm_count_fkt(G)    exact number of perfect matchings by the FKT / Kasteleyn-Pfaffian method (independent of the
                     engine's enumeration; used to plan the exhaustive censuses and to cross-check n_pm).
  bfs_relabel(G)     same embedded graph with vertices renumbered in BFS order (small frontier => the engine's
                     lowest-free-vertex perfect-matching enumeration has few dead ends).

No file outside the sandbox is touched; nothing here invokes lake/lean/make.
"""
from __future__ import annotations

import os
import random
import sys
from collections import deque
from math import isqrt

sys.dont_write_bytecode = True
os.environ.setdefault("OMP_NUM_THREADS", "1")

import collab_s5 as s5  # noqa: E402


# ----------------------------------------------------------------------------- triangulation helpers
def relabel_T(faces):
    """Relabel the vertices of a triangle list to 0..V-1 (order of first appearance after sorting)."""
    vs = sorted({v for f in faces for v in f})
    idx = {v: i for i, v in enumerate(vs)}
    return [tuple(idx[v] for v in f) for f in faces]


def T_nbrs(faces):
    nb = {}
    for (a, b, c) in faces:
        for x, y in ((a, b), (b, c), (a, c)):
            nb.setdefault(x, set()).add(y)
            nb.setdefault(y, set()).add(x)
    return nb


def T_edge_faces(faces):
    ef = {}
    for fi, f in enumerate(faces):
        for k in range(3):
            a, b = f[k], f[(k + 1) % 3]
            ef.setdefault((min(a, b), max(a, b)), []).append(fi)
    assert all(len(v) == 2 for v in ef.values()), "not a closed surface"
    return ef


def leapfrog_T(faces):
    """T' = kis(dual(T)): keep V(T), add one degree-6 vertex per triangle, replace every edge of T by its dual edge."""
    faces = relabel_T(faces)
    V = 1 + max(v for f in faces for v in f)
    out = []
    for (a, b), (f, g) in T_edge_faces(faces).items():
        out.append((a, V + f, V + g))
        out.append((b, V + f, V + g))
    return out


def chamfer_T(faces):
    """Midpoint subdivision of every triangle into 4 (new vertices = edge midpoints, degree 6)."""
    faces = relabel_T(faces)
    V = 1 + max(v for f in faces for v in f)
    mid = {}
    for (a, b, c) in faces:
        for x, y in ((a, b), (b, c), (a, c)):
            k = (min(x, y), max(x, y))
            if k not in mid:
                mid[k] = V + len(mid)
    m = lambda x, y: mid[(min(x, y), max(x, y))]  # noqa: E731
    out = []
    for (a, b, c) in faces:
        ab, bc, ca = m(a, b), m(b, c), m(c, a)
        out += [(a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)]
    return out


def tube_T(widths, words=None):
    """Two poles (0 below ring 0, 1 above the last ring) and len(widths) rings.  words[r] (optional) is the cyclic
    U/D word of annulus r: 'U' = triangle with base on the lower ring, 'D' = base on the upper ring."""
    L = len(widths)
    assert L >= 2
    R, nxt = [], 2
    for w in widths:
        R.append(list(range(nxt, nxt + w)))
        nxt += w
    faces = []
    for i in range(widths[0]):
        faces.append((0, R[0][i], R[0][(i + 1) % widths[0]]))
    for i in range(widths[-1]):
        faces.append((1, R[-1][i], R[-1][(i + 1) % widths[-1]]))
    for r in range(L - 1):
        a, b = widths[r], widths[r + 1]
        word = words[r] if (words and words[r]) else default_word(a, b)
        assert word.count("U") == a and word.count("D") == b and len(word) == a + b, (r, word, a, b)
        i = j = 0
        for ch in word:
            if ch == "U":
                faces.append((R[r][i % a], R[r][(i + 1) % a], R[r + 1][j % b]))
                i += 1
            else:
                faces.append((R[r + 1][j % b], R[r + 1][(j + 1) % b], R[r][i % a]))
                j += 1
    return faces


def default_word(a, b):
    """Most regular annulus word: (UD)^min(a,b) followed by the surplus letters (one 5-7 pair when |a-b| = 1)."""
    return "UD" * min(a, b) + ("U" * (a - b) if a > b else "D" * (b - a))


def fan_word(w, k):
    """U^k D^k (UD)^(w-k): two degree-drops and two degree-(k+1) fans in one annulus (k=2 is a Stone-Wales flip)."""
    return "U" * k + "D" * k + "UD" * (w - k)


def random_word(a, b, rng, max_run=3):
    """Random cyclic word with a U's and b D's and no run longer than max_run (cyclically)."""
    for _ in range(10000):
        w = ["U"] * a + ["D"] * b
        rng.shuffle(w)
        s = "".join(w)
        t = s + s
        if "U" * (max_run + 1) in t or "D" * (max_run + 1) in t:
            continue
        return s
    raise RuntimeError("no word found")


def random_flips(faces, k, rng, max_tries=None):
    """k random class-preserving diagonal flips on a 4-connected, min-degree->=5 triangulation.
    Flip ab -> cd is allowed iff deg(a), deg(b) >= 6, c !~ d and N(c) & N(d) == {a, b} (no new separating triangle).
    Returns (faces', number of flips done)."""
    nb = T_nbrs(relabel_T(faces))
    edges = [(a, b) for a in nb for b in nb[a] if a < b]
    done, tries = 0, 0
    max_tries = max_tries or 200 * k + 1000
    while done < k and tries < max_tries:
        tries += 1
        ei = rng.randrange(len(edges))
        a, b = edges[ei]
        if len(nb[a]) < 6 or len(nb[b]) < 6:
            continue
        com = nb[a] & nb[b]
        if len(com) != 2:  # cannot happen in a 4-connected triangulation; kept as a guard
            continue
        c, d = sorted(com)
        if d in nb[c]:
            continue
        if (nb[c] & nb[d]) != {a, b}:
            continue
        nb[a].discard(b)
        nb[b].discard(a)
        nb[c].add(d)
        nb[d].add(c)
        edges[ei] = (c, d)
        done += 1
    out = []
    for a in nb:
        for b in nb[a]:
            if b <= a:
                continue
            for c in nb[a] & nb[b]:
                if c > b:
                    out.append((a, b, c))
    V = len(nb)
    assert len(out) == 2 * V - 4, "flip sequence left the class (a 3-cycle is not a face)"
    return out, done


def degree_hist(faces):
    deg = s5.tri_degrees(faces)
    h = {}
    for d in deg.values():
        h[d] = h.get(d, 0) + 1
    return dict(sorted(h.items()))


# ----------------------------------------------------------------------------- cubic side
def bfs_relabel(G: s5.PCG, root: int = 0) -> s5.PCG:
    """Same rotation system, vertices renumbered in BFS order from `root`."""
    order, seen = [root], {root}
    q = deque([root])
    while q:
        u = q.popleft()
        for v in G.adj[u]:
            if v not in seen:
                seen.add(v)
                order.append(v)
                q.append(v)
    assert len(order) == G.n
    idx = {v: i for i, v in enumerate(order)}
    H = s5.PCG([[idx[w] for w in G.adj[v]] for v in order], G.name)
    return H


def dual(faces, name: str = "", relabel: bool = True) -> s5.PCG:
    G = s5.dual_of_triangulation(relabel_T(faces), name)
    if relabel:
        G = bfs_relabel(G)
        G.name = name
    return G


_PRIMES = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549, 2147483543, 2147483497,
           2147483489, 2147483477]


def _det_mod(rows, p):
    import numpy as np
    A = np.array(rows, dtype=np.int64) % p
    n = A.shape[0]
    det = 1
    for k in range(n):
        piv = -1
        col = A[k:, k]
        nz = np.nonzero(col)[0]
        if len(nz) == 0:
            return 0
        piv = k + int(nz[0])
        if piv != k:
            A[[k, piv]] = A[[piv, k]]
            det = (-det) % p
        pv = int(A[k, k])
        det = det * pv % p
        inv = pow(pv, p - 2, p)
        if k + 1 < n:
            fac = (A[k + 1:, k] * inv) % p
            nzr = np.nonzero(fac)[0]
            if len(nzr):
                A[k + 1 + nzr, k:] = (A[k + 1 + nzr, k:] - (fac[nzr, None] * A[k, k:][None, :]) % p) % p
    return det % p


def kasteleyn_orientation(G: s5.PCG):
    """orient[(u, v)] = True iff edge uv is directed u -> v, such that every face except face 0 has an odd number
    of edges agreeing with its traversal direction (all faces are traced with the same handedness)."""
    n = G.n
    faces = G.faces()
    # spanning tree of G
    par = [-1] * n
    seen = [False] * n
    seen[0] = True
    q = deque([0])
    tree = set()
    while q:
        u = q.popleft()
        for v in G.adj[u]:
            if not seen[v]:
                seen[v] = True
                par[v] = u
                tree.add((min(u, v), max(u, v)))
                q.append(v)
    orient = {}
    for (u, v) in tree:
        orient[(u, v)] = True
        orient[(v, u)] = False
    # dual tree on the non-tree edges
    fnb = [[] for _ in faces]
    for (u, v) in G.edges:
        if (u, v) in tree:
            continue
        f, g = G.edge_faces(u, v)  # f = face of dart u->v, g = face of dart v->u
        fnb[f].append((g, u, v))
        fnb[g].append((f, v, u))
    fpar = {0: None}
    order = [0]
    q = deque([0])
    while q:
        f = q.popleft()
        for (g, a, b) in fnb[f]:
            if g not in fpar:
                fpar[g] = (f, b, a)  # in face g the edge is traversed b -> a
                order.append(g)
                q.append(g)
    assert len(order) == len(faces)
    for g in reversed(order[1:]):
        _, a, b = fpar[g]  # face g traverses the parent edge as a -> b
        cyc = faces[g]
        agree = 0
        for t in range(len(cyc)):
            x, y = cyc[t], cyc[(t + 1) % len(cyc)]
            if (x, y) in orient:
                agree += 1 if orient[(x, y)] else 0
            else:
                assert {x, y} == {a, b}, "more than one unoriented edge on a leaf face"
        want = (agree % 2 == 0)  # need odd total: orient a->b iff agree is even
        orient[(a, b)] = want
        orient[(b, a)] = not want
    return orient


def pm_count_fkt(G: s5.PCG) -> int:
    """Exact number of perfect matchings: sqrt(det(Kasteleyn matrix)), det by CRT over 31-bit primes."""
    orient = kasteleyn_orientation(G)
    n = G.n
    rows = [[0] * n for _ in range(n)]
    for (u, v) in G.edges:
        s = 1 if orient[(u, v)] else -1
        rows[u][v] = s
        rows[v][u] = -s
    # |det| <= 3^(n/2)*... ; perfect matchings of a cubic graph <= 6^(n/6)  =>  det <= 6^(n/3) < 2^(0.862 n)
    need_bits = int(0.87 * n) + 8
    mod, res, used = 1, 0, 0
    for p in _PRIMES:
        d = _det_mod(rows, p)
        # CRT
        t = ((d - res) * pow(mod, -1, p)) % p
        res += mod * t
        mod *= p
        used += 1
        if mod.bit_length() > need_bits:
            break
    assert mod.bit_length() > need_bits, "not enough primes"
    r = isqrt(res)
    assert r * r == res, "Kasteleyn determinant is not a perfect square (orientation bug?)"
    return r


# ----------------------------------------------------------------------------- family registry
def class_tag(G: s5.PCG):
    """(in_class, cyclically-5-edge-connected, face histogram) -- always computed, never assumed."""
    rep = G.class_report()
    return bool(rep.get("in_class")), bool(rep.get("cyclic_edge_conn_ge5")), rep.get("face_hist", {})


def plantri_class_T(nv: int, limit: int = 0, stride: int = 1):
    """Triangulations (as triangle lists) of all / every stride-th plantri -m5 -c4 graph on nv vertices."""
    out = []
    for k, G in enumerate(s5.plantri_duals(nv)):
        if k % stride:
            continue
        out.append(("p%d_%d" % (nv, k + 1), G.primal_faces()))
        if limit and len(out) >= limit:
            break
    return out


def family_a(sample_17_20: int = 4):
    """Leapfrog and chamfer of every class graph with V(T) <= 16 and of a sample with V = 17..20, plus the
    icosahedral fullerenes C60, C80, C180, C240.  Yields (name, T)."""
    ico = s5.icosahedron_faces()
    yield "C60_Ih", leapfrog_T(ico)
    yield "C80_Ih", chamfer_T(ico)
    yield "C180_Ih", leapfrog_T(leapfrog_T(ico))
    yield "C240_Ih", chamfer_T(leapfrog_T(ico))
    for nv in (14, 15, 16):
        for nm, T in plantri_class_T(nv):
            yield "leap_" + nm, leapfrog_T(T)
            yield "cham_" + nm, chamfer_T(T)
    for nv in (17, 18, 19, 20):
        allT = plantri_class_T(nv)
        step = max(1, len(allT) // sample_17_20)
        for nm, T in allT[::step][:sample_17_20]:
            yield "leap_" + nm, leapfrog_T(T)
            yield "cham_" + nm, chamfer_T(T)


def family_b(max_n: int = 240, seed: int = 5):
    """Nanotubes: regular barrels (w = 5..8), fan-defected, randomly re-triangulated and 5-7 (width-changing)
    variants.  Yields (name, T).  Class membership is NOT assumed here; the caller filters with class_tag."""
    rng = random.Random(seed)
    for w in (5, 6, 7, 8):
        Lmax = max_n // (2 * w)
        for L in sorted({3, 4, 5, 6, 8, 10, 12, Lmax - 1, Lmax} & set(range(3, Lmax + 1))):
            yield "barrel_w%d_L%d" % (w, L), tube_T([w] * L)
        for L in sorted({6, 10, Lmax} & set(range(5, Lmax + 1))):
            mid = (L - 1) // 2
            for k in (2, 3):
                words = [None] * (L - 1)
                words[mid] = fan_word(w, k)
                yield "fan%d_w%d_L%d" % (k, w, L), tube_T([w] * L, words)
            words = [None] * (L - 1)
            words[mid] = random_word(w, w, rng)
            yield "rndann_w%d_L%d_%s" % (w, L, words[mid]), tube_T([w] * L, words)
    # 5-7 pairs: the ring width changes once (w -> w+1) or twice (bulge w -> w+1 -> w)
    for w in (5, 6, 7):
        for L in (6, 10, 14):
            h = L // 2
            widths = [w] * h + [w + 1] * (L - h)
            if 2 * sum(widths) <= max_n:
                yield "d57_w%d-%d_L%d" % (w, w + 1, L), tube_T(widths)
            a = L // 3
            widths = [w] * a + [w + 1] * (L - 2 * a) + [w] * a
            if 2 * sum(widths) <= max_n:
                yield "bulge_w%d-%d-%d_L%d" % (w, w + 1, w, L), tube_T(widths)


def family_c(bases, seed: int = 7, per_base: int = 2):
    """Random class graphs: random class-preserving flips from the given (name, T) bases.  Yields (name, T)."""
    rng = random.Random(seed)
    for nm, T in bases:
        V = 1 + max(v for f in relabel_T(T) for v in f)
        for j in range(per_base):
            k = (2 + 4 * j) * V
            T2, done = random_flips(T, k, rng)
            yield "flip%d_%s" % (done, nm), T2


if __name__ == "__main__":
    # tiny smoke test (the real self-check is collab_big_check.py)
    ico = s5.icosahedron_faces()
    G = dual(ico, "dodecahedron")
    assert pm_count_fkt(G) == 36
    C60 = dual(leapfrog_T(ico), "C60")
    assert C60.n == 60 and pm_count_fkt(C60) == 12500, pm_count_fkt(C60)
    print("C60 Kekule count 12500 OK;", class_tag(C60))
    for nm, T in list(family_a())[:6]:
        H = dual(T, nm)
        print(nm, H.n, class_tag(H), pm_count_fkt(H))
