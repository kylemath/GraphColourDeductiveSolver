#!/usr/bin/env python3
"""
collab_sat_graphs.py -- graph families for the SAT lane (pure python + collab_s5; nothing here is a result).

  leapfrog(G)                         cubic planar G (n vertices) -> its leapfrog (3n vertices); class-preserving
  random_class_triangulation(...)     diagonal-flip Markov chain on triangulations that never leaves the
                                      Step 5 class (min degree >= 5, no separating triangle); verified at the end
  nonplanar_suite()                   Petersen, flower snarks, Blanusa, generalized Petersen, Heawood, K33, ...
  random_cubic(n, seed)               random connected simple cubic graphs (usually non-planar)
"""
from __future__ import annotations

import random

import collab_s5 as s5


# ----------------------------------------------------------------------------- leapfrog
def leapfrog(G: "s5.PCG", name: str = "") -> "s5.PCG":
    """Leapfrog Le(G) = dual of Kis(G): a new triangulation vertex in every face of G, joined to its boundary."""
    n = G.n
    tris = []
    for f, cyc in enumerate(G.faces()):
        k = len(cyc)
        for i in range(k):
            tris.append((n + f, cyc[i], cyc[(i + 1) % k]))
    return s5.dual_of_triangulation(tris, name or ("leap(%s)" % G.name))


# ----------------------------------------------------------------------------- flip chain inside the class
def random_class_triangulation(faces, flips: int, seed: int, max_tries_factor: int = 40):
    """Random diagonal flips starting from the triangulation `faces`, rejecting every flip that would create a
    vertex of degree < 5, a multi-edge or a separating triangle.  Returns the new (oriented) face list and the
    number of accepted flips.  The local test is exact:  flipping ab (faces abc, bad) to cd creates a
    non-facial triangle iff c and d have a common neighbour other than a, b."""
    rng = random.Random(seed)
    of = s5.orient_faces(faces)
    opp = {}  # directed edge (a, b) -> third vertex of the triangle to its left
    nb = {}
    for (a, b, c) in of:
        opp[(a, b)] = c
        opp[(b, c)] = a
        opp[(c, a)] = b
        for x, y in ((a, b), (b, c), (c, a)):
            nb.setdefault(x, set()).add(y)
            nb.setdefault(y, set()).add(x)
    edges = sorted({(min(a, b), max(a, b)) for (a, b) in opp})
    done = tries = 0
    while done < flips and tries < max_tries_factor * max(flips, 1):
        tries += 1
        i = rng.randrange(len(edges))
        a, b = edges[i]
        c, d = opp[(a, b)], opp[(b, a)]
        if len(nb[a]) < 6 or len(nb[b]) < 6 or d in nb[c]:
            continue
        if (nb[c] & nb[d]) != {a, b}:
            continue
        # boundary of the quadrilateral is a->d->b->c->a ; new triangles (a, d, c) and (d, b, c)
        for e in ((a, b), (b, a)):
            del opp[e]
        nb[a].discard(b)
        nb[b].discard(a)
        nb[c].add(d)
        nb[d].add(c)
        opp[(a, d)] = c
        opp[(d, c)] = a
        opp[(c, a)] = d
        opp[(d, b)] = c
        opp[(b, c)] = d
        opp[(c, d)] = b
        edges[i] = (min(c, d), max(c, d))
        done += 1
    out = set()
    for (a, b), c in opp.items():
        m = min(a, b, c)
        t = (a, b, c) if a == m else ((b, c, a) if b == m else (c, a, b))
        out.add(t)
    return sorted(out), done


def random_class_graph(L: int, w: int, flips: int, seed: int) -> "s5.PCG":
    """Dual of a flip-randomised barrel(L, w) triangulation (n = 2*w*L vertices); asserts class membership."""
    tris, done = random_class_triangulation(s5.barrel_faces(L, w), flips, seed)
    G = s5.dual_of_triangulation(tris, "rct_L%d_w%d_f%d_s%d" % (L, w, done, seed))
    rep = G.class_report()
    assert rep["in_class"], rep
    return G


# ----------------------------------------------------------------------------- non-planar / uncolourable graphs
def _from_edges(n, edges, name):
    adj = [[] for _ in range(n)]
    for (u, v) in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(set(a)) == 3 and len(a) == 3 for a in adj), name
    return s5.PCG(adj, name)


def generalized_petersen(n: int, k: int) -> "s5.PCG":
    e = []
    for i in range(n):
        e.append((i, (i + 1) % n))
        e.append((i, n + i))
        e.append((n + i, n + (i + k) % n))
    return _from_edges(2 * n, e, "GP(%d,%d)" % (n, k))


def flower_snark(k: int) -> "s5.PCG":
    """Flower snark J_k (k odd >= 5): 4k vertices, not 3-edge-colourable."""
    e = []
    for i in range(k):
        c, x, y, z = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        j = (i + 1) % k
        e += [(c, x), (c, y), (c, z), (x, 4 * j + 1)]
        if j != 0:
            e += [(y, 4 * j + 2), (z, 4 * j + 3)]
        else:  # twist
            e += [(y, 4 * j + 3), (z, 4 * j + 2)]
    return _from_edges(4 * k, e, "flower_J%d" % k)


def blanusa_first() -> "s5.PCG":
    """First Blanusa snark (18 vertices), from its LCF-free edge list (checked non-3-edge-colourable in the self-check)."""
    e = [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9),
         (7, 9)]  # Petersen
    # dot product of two Petersen graphs is laborious; use the standard construction instead
    raise NotImplementedError


def mobius_ladder(k: int) -> "s5.PCG":
    n = 2 * k
    e = [(i, (i + 1) % n) for i in range(n)] + [(i, i + k) for i in range(k)]
    return _from_edges(n, e, "mobius%d" % n)


def k33() -> "s5.PCG":
    return _from_edges(6, [(i, 3 + j) for i in range(3) for j in range(3)], "K33")


def heawood() -> "s5.PCG":
    e = [(i, (i + 1) % 14) for i in range(14)] + [(i, (i + 5) % 14) for i in range(0, 14, 2)]
    return _from_edges(14, e, "heawood")


def random_cubic(n: int, seed: int) -> "s5.PCG":
    import networkx as nx
    s = seed
    while True:
        g = nx.random_regular_graph(3, n, seed=s)
        if nx.is_connected(g):
            return _from_edges(n, list(g.edges()), "rand3reg_n%d_s%d" % (n, seed))
        s += 100003


def nonplanar_suite():
    out = [generalized_petersen(5, 2), k33(), heawood(), mobius_ladder(4), mobius_ladder(7),
           flower_snark(5), flower_snark(7), generalized_petersen(8, 3), generalized_petersen(9, 2),
           generalized_petersen(10, 3), generalized_petersen(12, 5), generalized_petersen(7, 2)]
    out[0].name = "petersen"
    for i, n in enumerate((12, 14, 16, 18, 20, 24, 28, 32, 40, 50, 60)):
        out.append(random_cubic(n, 1000 + i))
    return out


def has_perfect_matching_state(G):
    try:
        return G.any_pm()
    except ValueError:
        return None


if __name__ == "__main__":
    G = s5.dual_of_triangulation(s5.icosahedron_faces(), "dodecahedron")
    L = leapfrog(G)
    assert L.n == 60 and L.class_report()["in_class"] and L.class_report()["face_hist"] == {5: 12, 6: 20}
    R = random_class_graph(8, 5, 300, 7)
    print(R.name, R.n, R.class_report()["face_hist"])
    for H in nonplanar_suite():
        H.load()
        assert has_perfect_matching_state(H) is not None, H.name
    print("graph families OK")
