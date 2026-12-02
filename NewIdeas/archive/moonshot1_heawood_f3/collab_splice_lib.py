#!/usr/bin/env python3
"""
collab_splice_lib.py -- splicing of plane cubic graphs along small cyclic edge cuts (mission SPLICE).

Objects
  Piece   : a plane cubic graph with "holes".  adj[u][k] >= 0 is a neighbour, adj[u][k] == -(h+1) is a dangling
            dart into hole h.  holes[h] = [(vertex, slot), ...] lists the dangling darts of hole h in ROTATION
            order around the (virtual) vertex obtained by contracting the hole (= reverse face-tracing order).
  glue    : P (hole h) + Q (hole g), rotation r, optional mirror of Q:  port i of P  <->  port (r - i) mod k of Q.
            (orientation-reversing identification of the two hole boundaries = the only planar way.)

Sites
  edge_piece(G, u, v)   : delete the adjacent vertices u, v           -> 4 ports   (cyclic 4-edge-cut splice)
  face_piece(G, f)      : delete the vertices of face f (a pentagon)   -> 5 ports   (cyclic 5-edge-cut splice)
  side_piece(G, D)      : delete an arbitrary connected vertex set D   -> one side of a cyclic k-edge-cut

Everything is pure Python and only used to BUILD graphs; all heavy computation is done by the C kernels.
"""
from __future__ import annotations

import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import collab_s5 as s5  # noqa: E402


# ----------------------------------------------------------------------------- pieces
class Piece:
    def __init__(self, adj, holes, name=""):
        self.adj = [list(a) for a in adj]
        self.holes = [list(h) for h in holes]
        self.n = len(self.adj)
        self.name = name

    def mirrored(self) -> "Piece":
        adj = [[a[2], a[1], a[0]] for a in self.adj]
        holes = [[(v, 2 - s) for (v, s) in reversed(h)] for h in self.holes]
        return Piece(adj, holes, self.name + "~")

    def check(self):
        for h, ports in enumerate(self.holes):
            for (v, s) in ports:
                assert self.adj[v][s] == -(h + 1), "port table out of sync"
        cnt = sum(1 for a in self.adj for x in a if x < 0)
        assert cnt == sum(len(h) for h in self.holes)
        for u, a in enumerate(self.adj):
            for x in a:
                if x >= 0:
                    assert u in self.adj[x]

    def to_pcg(self, name="") -> s5.PCG:
        assert not self.holes or all(len(h) == 0 for h in self.holes), "piece still has open holes"
        return s5.PCG(self.adj, name or self.name)


def make_piece(G: s5.PCG, Ds, name="") -> Piece:
    """Delete the vertex sets Ds = [D1, D2, ...] (pairwise disjoint and non-adjacent, each connected) from G."""
    n, adj = G.n, G.adj
    hole_of = {}
    for h, D in enumerate(Ds):
        for x in D:
            assert x not in hole_of
            hole_of[x] = h
    keep = [u for u in range(n) if u not in hole_of]
    idx = {u: i for i, u in enumerate(keep)}
    slot = [{v: i for i, v in enumerate(adj[u])} for u in range(n)]
    padj = [[idx[v] if v in idx else -(hole_of[v] + 1) for v in adj[u]] for u in keep]
    holes = []
    for h, D in enumerate(Ds):
        Dset = set(D)
        dang = [(u, k) for u in keep for k in range(3) if adj[u][k] in Dset]
        assert dang, "empty cut"
        order = [dang[0]]
        while True:
            x, s = order[-1]
            a, k = x, (s + 1) % 3
            steps = 0
            while adj[a][k] not in Dset:
                b = adj[a][k]
                assert b not in hole_of, "holes must be pairwise non-adjacent"
                a, k = b, (slot[b][a] + 1) % 3
                steps += 1
                assert steps <= 3 * n
            if (a, k) == order[0]:
                break
            order.append((a, k))
            assert len(order) <= len(dang)
        assert len(order) == len(dang), "deleted set does not bound a single hole (D or its complement disconnected)"
        order.reverse()  # rotation order around the contracted hole vertex
        holes.append([(idx[u], k) for (u, k) in order])
    P = Piece(padj, holes, name or G.name)
    P.check()
    P.orig = keep  # piece vertex -> original vertex
    return P


def edge_piece(G: s5.PCG, u: int, v: int) -> Piece:
    assert v in G.adj[u]
    return make_piece(G, [[u, v]], "%s-e(%d,%d)" % (G.name, u, v))


def face_piece(G: s5.PCG, f: int) -> Piece:
    return make_piece(G, [list(G.faces()[f])], "%s-f%d" % (G.name, f))


def glue(P: Piece, h: int, Q: Piece, g: int, r: int = 0, mirror: bool = False, name="") -> Piece:
    """Join hole h of P with hole g of Q: port i of P <-> port (r - i) mod k of (possibly mirrored) Q."""
    if mirror:
        Q = Q.mirrored()
    k = len(P.holes[h])
    assert k == len(Q.holes[g]) and k > 0
    off = P.n
    nh_p = len(P.holes)

    def qhole(j):  # new hole id of Q's hole j
        return nh_p + j

    adj = [list(a) for a in P.adj]
    for a in Q.adj:
        adj.append([x + off if x >= 0 else -(qhole(-x - 1) + 1) for x in a])
    holes = [list(hh) for hh in P.holes] + [[(v + off, s) for (v, s) in hh] for hh in Q.holes]
    for i in range(k):
        (pv, ps) = P.holes[h][i]
        (qv, qs) = Q.holes[g][(r - i) % k]
        adj[pv][ps] = qv + off
        adj[qv + off][qs] = pv
    holes[h] = []
    holes[qhole(g)] = []
    # compact the hole list (drop closed holes, renumber)
    remap, new_holes = {}, []
    for j, hh in enumerate(holes):
        if hh:
            remap[j] = len(new_holes)
            new_holes.append(hh)
    for a in adj:
        for t in range(3):
            if a[t] < 0:
                a[t] = -(remap[-a[t] - 1] + 1)
    R = Piece(adj, new_holes, name or ("(%s|%s|r%d%s)" % (P.name, Q.name, r, "m" if mirror else "")))
    return R


def splice(P: Piece, Q: Piece, r: int, mirror: bool, name="") -> s5.PCG:
    """Two one-hole pieces -> closed plane cubic graph."""
    R = glue(P, 0, Q, 0, r, mirror, name)
    G = R.to_pcg(name or R.name)
    return G


# ----------------------------------------------------------------------------- rooted codes / canonical forms
def dart_code(adj, u: int, i: int, sign: int):
    """Code of the plane graph rooted at dart (u, slot i) read with orientation sign (+1 / -1). Complete invariant."""
    n = len(adj)
    lab = [-1] * n
    entry = [0] * n
    lab[u] = 0
    entry[u] = i
    order = [u]
    code = []
    head = 0
    while head < len(order):
        x = order[head]
        head += 1
        e = entry[x]
        ax = adj[x]
        for t in range(3):
            y = ax[(e + sign * t) % 3]
            if lab[y] < 0:
                lab[y] = len(order)
                order.append(y)
                entry[y] = adj[y].index(x)
            code.append(lab[y])
    return bytes(code), order


def canonical_code(G: s5.PCG) -> bytes:
    best = None
    for u in range(G.n):
        for i in range(3):
            for sg in (1, -1):
                c, _ = dart_code(G.adj, u, i, sg)
                if best is None or c < best:
                    best = c
    return best


def edge_site_classes(G: s5.PCG):
    """Edges of G up to automorphisms (reflections included): {key: [edges]} with a canonical key per class."""
    cls = {}
    for (u, v) in G.edges:
        i, j = G.adj[u].index(v), G.adj[v].index(u)
        key = min(dart_code(G.adj, u, i, 1)[0], dart_code(G.adj, u, i, -1)[0],
                  dart_code(G.adj, v, j, 1)[0], dart_code(G.adj, v, j, -1)[0])
        cls.setdefault(key, []).append((u, v))
    return cls


def face_site_classes(G: s5.PCG, length: int = 5):
    """Faces of the given length up to automorphisms (reflections included)."""
    faces = G.faces()
    cls = {}
    for f, cyc in enumerate(faces):
        if len(cyc) != length:
            continue
        key = None
        L = len(cyc)
        for t in range(L):
            a, b = cyc[t], cyc[(t + 1) % L]
            i, j = G.adj[a].index(b), G.adj[b].index(a)
            assert G._dartface[(a, i)] == f
            for c in (dart_code(G.adj, a, i, 1)[0], dart_code(G.adj, b, j, -1)[0]):
                if key is None or c < key:
                    key = c
        cls.setdefault(key, []).append(f)
    return cls


# ----------------------------------------------------------------------------- cyclic k-edge-cuts
def cyclic_cuts(G: s5.PCG, k: int, min_side: int = 6):
    """All vertex sets D (the smaller side, containing a cycle on both sides) of cyclic k-edge-cuts of the plane
    cubic graph G, found as k-cycles of the dual triangulation T (k = 4, 5).  Each cut is returned once (as the
    side not containing face... the smaller side; ties broken by min vertex)."""
    faces = G.faces()
    nf = len(faces)
    tri = G.primal_faces()
    nb = [set() for _ in range(nf)]
    for (a, b, c) in tri:
        for x, y in ((a, b), (b, c), (a, c)):
            nb[x].add(y)
            nb[y].add(x)
    # dual edge (f,g) <-> primal edge of G*
    out = {}
    cycles = set()

    def rec(path):
        if len(path) == k:
            if path[0] in nb[path[-1]]:
                m = min(path)
                i = path.index(m)
                rot = path[i:] + path[:i]
                alt = [rot[0]] + rot[:0:-1]
                cycles.add(tuple(min(rot, alt)))
            return
        for y in nb[path[-1]]:
            if y > path[0] and y not in path:
                rec(path + [y])

    for s in range(nf):
        rec([s])
    for cyc in cycles:
        # chordless?  (a chord gives a shorter separating cycle / trivial structure; keep only chordless cycles)
        ok = True
        for i in range(k):
            for j in range(i + 2, k):
                if (i, j) != (0, k - 1) and cyc[j] in nb[cyc[i]]:
                    ok = False
        if not ok:
            continue
        cut = set()
        for i in range(k):
            a, b = cyc[i], cyc[(i + 1) % k]
            cut.add((min(a, b), max(a, b)))
        # vertices of G* (triangles) are split by removing the dual edges crossing the cut
        comp = [-1] * G.n
        for start in range(G.n):
            if comp[start] >= 0:
                continue
            cid = max(comp) + 1
            comp[start] = cid
            st = [start]
            while st:
                x = st.pop()
                for kk in range(3):
                    y = G.adj[x][kk]
                    f1, f2 = G.edge_faces(x, y)
                    if (min(f1, f2), max(f1, f2)) in cut:
                        continue
                    if comp[y] < 0:
                        comp[y] = cid
                        st.append(y)
        if max(comp) != 1:
            continue
        A = [u for u in range(G.n) if comp[u] == 0]
        B = [u for u in range(G.n) if comp[u] == 1]
        if min(len(A), len(B)) < min_side:
            continue
        D = A if (len(A), A) <= (len(B), B) else B
        out[tuple(D)] = cyc
    return out


# ----------------------------------------------------------------------------- part libraries
_PARTS_CACHE = {}


def class_parts(nv: int):
    """All class graphs (plantri -m5 -c4) with V(T) = nv, in plantri order (cached)."""
    if nv not in _PARTS_CACHE:
        if nv < 12 or nv == 13:
            _PARTS_CACHE[nv] = []
        else:
            gs = list(s5.plantri_duals(nv))
            for k, g in enumerate(gs):
                g.name = "V%d#%d" % (nv, k + 1)
            _PARTS_CACHE[nv] = gs
    return _PARTS_CACHE[nv]


def blocked_graphs():
    """The seven V=26 class graphs carrying blocked (cls 2) states, with their states: [(PCG, [mates])]."""
    path = os.path.join(HERE, "collab_certs", "c51_hits_m5c4_26.txt")
    hits = s5.parse_hits(open(path).read().splitlines())
    by = {}
    for (gi, cls, G, mate) in hits:
        key = gi
        if key not in by:
            G.name = "B26g%d" % gi
            by[key] = (G, [])
        by[key][1].append(mate)
    return [by[k] for k in sorted(by)]


def rigid_pentagons(G: s5.PCG, mate):
    """Faces of length 5 that are odd cycles of the 2-factor E\\M (all 5 boundary edges unmatched)."""
    out = []
    for f, cyc in enumerate(G.faces()):
        if len(cyc) == 5 and all(mate[cyc[i]] != cyc[(i + 1) % 5] for i in range(5)):
            out.append(f)
    return out


if __name__ == "__main__":
    # quick self-test of the gluing conventions: every splice must be a planar embedding
    D = s5.dual_of_triangulation(s5.icosahedron_faces(), "dodecahedron")
    P = edge_piece(D, 0, D.adj[0][0])
    tot = 0
    seen = set()
    for r in range(4):
        for m in (False, True):
            G = splice(P, P, r, m)
            rep = G.class_report()
            assert rep["planar_rotation"] and rep["in_class"], rep
            seen.add(canonical_code(G))
            tot += 1
    print("dodecahedron 4-cut self-splices: %d gluings, %d non-isomorphic, all planar + in class" % (tot, len(seen)))
    Pf = face_piece(D, 0)
    seen = set()
    for r in range(5):
        for m in (False, True):
            G = splice(Pf, Pf, r, m)
            rep = G.class_report()
            assert rep["planar_rotation"] and rep["in_class"], rep
            seen.add(canonical_code(G))
    print("dodecahedron 5-cut self-splices: %d non-isomorphic, all planar + in class" % len(seen))
