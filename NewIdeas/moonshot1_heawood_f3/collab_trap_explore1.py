#!/usr/bin/env python3
"""collab_trap_explore1.py -- exploratory anatomy dump of the blocked (cls 2, no n_odd drop) states.
Scratch tool of the TRAP mission; the self-checking deliverable is collab_trap_anatomy.py."""
from __future__ import annotations

import sys
from collections import Counter, deque

import collab_s5 as s5


def load_hits(path):
    with open(path) as fh:
        return s5.parse_hits(fh.read().splitlines())


def tri_nbrs(G):
    tri = G.primal_faces()
    nb = {}
    for (a, b, c) in tri:
        for x, y in ((a, b), (b, c), (a, c)):
            nb.setdefault(x, set()).add(y)
            nb.setdefault(y, set()).add(x)
    return tri, nb


def link_cycle(G, f):
    """Cyclic order of the neighbours of T-vertex f (= faces around face f of G*)."""
    faces = G.faces()
    cyc = faces[f]
    out = []
    k = len(cyc)
    for t in range(k):
        a, b = cyc[t], cyc[(t + 1) % k]
        f1, f2 = G.edge_faces(a, b)
        out.append(f2 if f1 == f else f1)
    return out


def bfs_T(nb, src):
    d = {src: 0}
    q = deque([src])
    while q:
        u = q.popleft()
        for v in nb[u]:
            if v not in d:
                d[v] = d[u] + 1
                q.append(v)
    return d


def mono_components(nb, col):
    comp = {}
    comps = []
    for v in sorted(nb):
        if v in comp:
            continue
        cid = len(comps)
        comp[v] = cid
        q = deque([v])
        mem = [v]
        while q:
            u = q.popleft()
            for w in nb[u]:
                if w not in comp and col[w] == col[v]:
                    comp[w] = cid
                    q.append(w)
                    mem.append(w)
        comps.append(mem)
    return comp, comps


def describe(G, mate, tag=""):
    faces = G.faces()
    tri, nb = tri_nbrs(G)
    nf = len(faces)
    deg = [len(f) for f in faces]
    code = G.pm_to_code(mate)
    col = [(code >> f) & 1 for f in range(nf)]
    pot = G.potential(mate)
    cyc = s5.ref_cycles(G, mate)
    odd = [c for c in cyc if len(c) & 1]
    # odd cycles as faces?
    face_sets = {frozenset(f): i for i, f in enumerate(faces)}
    oddfaces = [face_sets.get(frozenset(c), -1) for c in odd]
    comp, comps = mono_components(nb, col)
    pr = G.profile(mate)
    out = []
    out.append("%s n=%d V(T)=%d pot=%s degseq=%s" % (tag, G.n, nf, pot, dict(sorted(Counter(deg).items()))))
    out.append("   F cycle lengths=%s  odd cycles are faces: %s" % (sorted(len(c) for c in cyc), oddfaces))
    out.append("   profile: cycles=%d drop=%d same=%d up=%d phi=%d psi=%d minlenphi=%d"
               % (pr["n_cycles"], pr["n_drop"], pr["n_same"], pr["n_up"], pr["n_phi"], pr["n_psi"], pr["min_len_phi"]))
    if all(f >= 0 for f in oddfaces) and len(oddfaces) == 2:
        v1, v2 = oddfaces
        d1 = bfs_T(nb, v1)
        out.append("   pentagon vertices v1=%d v2=%d degT=%d,%d  dist_T(v1,v2)=%d  dist_G*=%d  col=%d,%d"
                   % (v1, v2, deg[v1], deg[v2], d1[v2], pot[1] // 2, col[v1], col[v2]))
        l1, l2 = link_cycle(G, v1), link_cycle(G, v2)
        out.append("   link(v1)=%s deg=%s col=%s" % (l1, [deg[x] for x in l1], [col[x] for x in l1]))
        out.append("   link(v2)=%s deg=%s col=%s" % (l2, [deg[x] for x in l2], [col[x] for x in l2]))
        common = set(l1) & set(l2)
        out.append("   common link vertices: %s (deg %s)" % (sorted(common), [deg[x] for x in sorted(common)]))
        big = max(range(nf), key=lambda f: deg[f])
        out.append("   biggest vertex %d deg=%d col=%d  dist to v1=%d v2=%d ; in link1=%s link2=%s"
                   % (big, deg[big], col[big], d1[big], bfs_T(nb, v2)[big], big in l1, big in l2))
    out.append("   mono components (size, colour, #edges inside): %s"
               % sorted(((len(m), col[m[0]], sum(1 for x in m for y in nb[x] if y in m and y > x)) for m in comps),
                        reverse=True))
    out.append("   colour by vertex: %s" % "".join(str(c) for c in col))
    out.append("   deg by vertex:    %s" % " ".join(str(d) for d in deg))
    return "\n".join(out)


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "collab_certs/c51_hits_m5c4_26.txt"
    hits = load_hits(path)
    print("loaded %d hits from %s" % (len(hits), path))
    for k, (gi, cls, G, mate) in enumerate(hits):
        rep = G.class_report()
        print(describe(G, mate, "[%d] g=%d cls=%d in_class=%s c5=%s" % (k, gi, cls, rep["in_class"],
                                                                      rep.get("cyclic_edge_conn_ge5"))))
    return 0


if __name__ == "__main__":
    sys.exit(main())
