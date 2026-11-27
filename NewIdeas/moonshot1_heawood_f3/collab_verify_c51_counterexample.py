#!/usr/bin/env python3
"""
collab_verify_c51_counterexample.py -- ENGINE-FREE certificate.

Claim certified here (pure Python, no C engine, no legacy imports):

  There is a planar cubic graph G* on 48 vertices, dual of a 4-connected planar triangulation T with
  26 vertices and minimum degree 5 (so G* is in the Step 5 class), and a perfect matching M of G* with
  n_odd(M) = 2, such that NO simple M-alternating cycle A satisfies n_odd(M ^ A) < n_odd(M).

  So "Conjecture 5.1" (a one-step n_odd drop always exists) is FALSE in the Step 5 class.
  The same script confirms that Phi = (n_odd, d_odd) still has a one-step drop at these states,
  i.e. they are NOT counterexamples to Step 5 itself.

Two independent methods are used and must agree:
  (a) polytope adjacency: enumerate ALL perfect matchings M' of G* and test whether M ^ M' is one cycle;
  (b) direct depth-first enumeration of all simple M-alternating cycles.

The graph is plantri's `-m5 -c4 -d 26` graph number 57650 (rotation system included); the four states
are given by their 1-bit-per-face codes (2-colouring of V(T), faces numbered by first dart).
"""
from __future__ import annotations

import sys
from collections import deque

N = 48
ADJ_HEX = None  # filled from the census dump below
GRAPH_INDEX = 57650
STATE_CODES = ["19ca06e", "0ada06e", "19ca662", "0ada662"]


def load_graph():
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "collab_certs", "c51_g57650.txt")
    adj_hex = open(path).read().split()[0]
    b = bytes.fromhex(adj_hex)
    assert len(b) == 3 * N
    return [list(b[3 * u: 3 * u + 3]) for u in range(N)]


def faces_of(adj):
    n = len(adj)
    slot = [{v: i for i, v in enumerate(adj[u])} for u in range(n)]
    dartface, faces = {}, []
    for u in range(n):
        for i in range(3):
            if (u, i) in dartface:
                continue
            f, a, k = [], u, i
            while (a, k) not in dartface:
                dartface[(a, k)] = len(faces)
                f.append(a)
                b = adj[a][k]
                a, k = b, (slot[b][a] + 1) % 3
            faces.append(f)
    return faces, dartface


def check_class(adj):
    """G* simple cubic planar with all faces >= 5, and T = (G*)* simple, min degree 5, no separating triangle."""
    n = len(adj)
    assert all(len(set(a)) == 3 and u not in a for u, a in enumerate(adj)), "not simple cubic"
    assert all(u in adj[v] for u in range(n) for v in adj[u]), "not symmetric"
    faces, dartface = faces_of(adj)
    assert len(faces) == n // 2 + 2, "rotation system is not a planar embedding (Euler)"
    assert min(len(f) for f in faces) >= 5, "a face shorter than 5 (T would have a vertex of degree < 5)"
    # primal triangulation: vertices = faces of G*, triangles = vertices of G*
    tri = []
    for u in range(n):
        t = tuple(sorted(dartface[(u, i)] for i in range(3)))
        assert len(set(t)) == 3
        tri.append(t)
    nb = {}
    for (a, b, c) in tri:
        for x, y in ((a, b), (b, c), (a, c)):
            nb.setdefault(x, set()).add(y)
            nb.setdefault(y, set()).add(x)
    V = len(faces)
    assert sum(len(s) for s in nb.values()) // 2 == 3 * V - 6, "T is not a simple triangulation"
    assert all(len(nb[v]) == len(faces[v]) for v in range(V)), "T has a multiple edge"
    fset = set(tri)
    n3 = sum(1 for a in range(V) for b in nb[a] if b > a for c in (nb[a] & nb[b]) if c > b)
    assert n3 == len(fset), "T has a separating triangle (G* would have a cyclic 3-edge-cut)"
    return faces, dartface, sorted(len(nb[v]) for v in range(V))


def code_to_pm(adj, dartface, code):
    n = len(adj)
    mate = [-1] * n
    for u in range(n):
        for i, v in enumerate(adj[u]):
            if u < v:
                f, g = dartface[(u, i)], dartface[(v, adj[v].index(u))]
                if ((code >> f) ^ (code >> g)) & 1 == 0:
                    assert mate[u] == -1 and mate[v] == -1
                    mate[u], mate[v] = v, u
    assert -1 not in mate
    return mate


def cycles(adj, mate):
    seen, out = [False] * len(adj), []
    for s in range(len(adj)):
        if seen[s]:
            continue
        cyc, prev, cur = [], -1, s
        while not seen[cur]:
            seen[cur] = True
            cyc.append(cur)
            nxt = [x for x in adj[cur] if x != mate[cur] and x != prev]
            prev, cur = cur, nxt[0]
        out.append(cyc)
    return out


def all_pairs_dist(adj):
    D = []
    for s in range(len(adj)):
        d = [-1] * len(adj)
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] < 0:
                    d[v] = d[u] + 1
                    q.append(v)
        D.append(d)
    return D


def potential(adj, mate, D):
    cs = cycles(adj, mate)
    odd = [c for c in cs if len(c) & 1]
    d = sum(min(D[u][v] for u in c for j, c2 in enumerate(odd) if j != i for v in c2) for i, c in enumerate(odd))
    return (len(odd), d, len(cs))


def all_pms(adj):
    n = len(adj)
    mate, out = [-1] * n, []

    def rec():
        try:
            u = mate.index(-1)
        except ValueError:
            out.append(tuple(mate))
            return
        for v in adj[u]:
            if mate[v] == -1:
                mate[u], mate[v] = v, u
                rec()
                mate[u], mate[v] = -1, -1

    rec()
    return out


def adjacent(m1, m2):
    diff = [u for u in range(len(m1)) if m1[u] != m2[u]]
    if not diff:
        return False
    cur, cnt = diff[0], 0
    while True:
        cnt += 2
        cur = m2[m1[cur]]
        if cur == diff[0]:
            break
    return cnt == len(diff)


def alt_cycles(adj, mate):
    """Every simple M-alternating cycle exactly once (start = its smallest vertex, first step = matched edge)."""
    n, out = len(adj), []
    sys.setrecursionlimit(10000)
    for s in range(n):
        if mate[s] < s:
            continue
        path, used = [s, mate[s]], {s, mate[s]}

        def rec(cur):
            for nb in adj[cur]:
                if nb == mate[cur]:
                    continue
                if nb == s:
                    if len(path) >= 4:
                        out.append(list(path))
                    continue
                m = mate[nb]
                if nb in used or nb < s or m in used or m < s:
                    continue
                used.update((nb, m))
                path.extend((nb, m))
                rec(m)
                del path[-2:]
                used.difference_update((nb, m))

        rec(mate[s])
    return out


def flip(mate, cyc):
    m2, k = list(mate), len(cyc)
    for t in range(1, k, 2):
        a, b = cyc[t], cyc[(t + 1) % k]
        m2[a], m2[b] = b, a
    return m2


def main() -> int:
    adj = load_graph()
    faces, dartface, degs = check_class(adj)
    print("G* = plantri(-m5 -c4 -d 26) #%d : n=%d, planar, cubic, all faces >= 5; T simple, 4-connected" % (GRAPH_INDEX, N))
    print("  degree sequence of T:", degs)
    D = all_pairs_dist(adj)
    pms = all_pms(adj)
    pots = [potential(adj, m, D) for m in pms]
    n_tait = sum(1 for p in pots if p[0] == 0)
    print("  perfect matchings: %d  (Tait: %d, odd: %d)" % (len(pms), n_tait, len(pms) - n_tait))
    ok = True
    for code_hex in STATE_CODES:
        mate = code_to_pm(adj, dartface, int(code_hex, 16))
        pot = potential(adj, mate, D)
        cs = sorted(len(c) for c in cycles(adj, mate))
        # (a) polytope adjacency against every perfect matching
        nb_pots = [pots[j] for j, m2 in enumerate(pms) if adjacent(mate, m2)]
        a_drop = sum(1 for p in nb_pots if p[0] < pot[0])
        a_phi = sum(1 for p in nb_pots if p[:2] < pot[:2])
        # (b) direct enumeration of alternating cycles
        acs = alt_cycles(adj, mate)
        b_pots = [potential(adj, flip(mate, c), D) for c in acs]
        b_drop = sum(1 for p in b_pots if p[0] < pot[0])
        b_phi = sum(1 for p in b_pots if p[:2] < pot[:2])
        agree = (len(nb_pots) == len(acs) and sorted(nb_pots) == sorted(b_pots))
        good = agree and a_drop == 0 and b_drop == 0 and a_phi > 0 and pot[0] == 2
        ok &= good
        print("  state %s: (n_odd, d_odd, #cycles)=%s cycle lengths=%s | polytope neighbours=%d "
              "(n_odd-lowering: %d, Phi-lowering: %d) | methods agree: %s  -> %s"
              % (code_hex, pot, cs, len(acs), b_drop, b_phi, agree, "CERTIFIED" if good else "FAILED"))
    print("RESULT:", "Conjecture 5.1 is FALSE in the Step 5 class (4 certified states); "
          "Phi still drops in one step at each of them." if ok else "CERTIFICATE FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
