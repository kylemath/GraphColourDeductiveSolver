#!/usr/bin/env python3
"""
collab_zoo_lib.py -- helpers for mission ZOO (named / non-Hamiltonian graphs and non-planar controls).

Low-level tools (compiled on demand with the system C compiler, no make):
  _collab_zoo_build/zoo_ham       collab_zoo_ham.c       bitboard Hamiltonicity filter (two independent exact methods)
  _collab_zoo_build/zoo_cyc       collab_zoo_cyc.c       exact edge / cyclic edge connectivity (no planarity used)
  _collab_zoo_build/zoo_cubicgen  collab_zoo_cubicgen.c  all connected cubic graphs on n vertices (isomorph-free)
Everything else goes through the shared engine (collab_s5), which is imported but never modified.
"""
from __future__ import annotations

import itertools
import os
import subprocess
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import collab_s5 as s5  # noqa: E402

ZB = os.path.join(HERE, "_collab_zoo_build")
OUT = os.path.join(HERE, "collab_out")
CERTS = os.path.join(HERE, "collab_certs")
TOOLS = {"zoo_ham": "collab_zoo_ham.c", "zoo_cyc": "collab_zoo_cyc.c", "zoo_cubicgen": "collab_zoo_cubicgen.c"}
NICE = ["nice", "-n", "10"]


def tool(name: str) -> str:
    return os.path.join(ZB, name)


def build(force: bool = False) -> None:
    os.makedirs(ZB, exist_ok=True)
    for name, src in TOOLS.items():
        srcp, binp = os.path.join(HERE, src), tool(name)
        if not force and os.path.exists(binp) and os.path.getmtime(binp) >= os.path.getmtime(srcp):
            continue
        tmp = "%s.tmp.%d" % (binp, os.getpid())
        cmd = ["cc", "-O3", "-mcpu=native", "-Wall", "-Wextra", "-o", tmp, srcp]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            r = subprocess.run([c for c in cmd if c != "-mcpu=native"], capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError("build of %s failed:\n%s" % (src, r.stderr))
        os.replace(tmp, binp)
    s5.build()


# ----------------------------------------------------------------------------- graph helpers
def pcg_from_adjlists(adj, name=""):
    """PCG from adjacency lists; uses a planar rotation when the graph is planar, the given order otherwise."""
    import networkx as nx
    g = nx.Graph((u, v) for u, a in enumerate(adj) for v in a)
    assert sorted(g.nodes()) == list(range(len(adj)))
    ok, _ = nx.check_planarity(g)
    if ok:
        return s5.PCG.from_networkx(g, name), True
    return s5.PCG([list(a) for a in adj], name), False


def nx_of(G):
    import networkx as nx
    g = nx.Graph()
    g.add_nodes_from(range(G.n))
    g.add_edges_from(G.edges)
    return g


def is_simple_cubic(adj) -> bool:
    n = len(adj)
    return all(len(a) == 3 and len(set(a)) == 3 and u not in a and all(0 <= v < n and u in adj[v] for v in a)
               for u, a in enumerate(adj))


def girth(G) -> int:
    best = 10 ** 9
    for s in range(G.n):
        dist = {s: 0}
        par = {s: -1}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in G.adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def diameter_radius(G):
    D = G.dist()
    ecc = [max(r) for r in D]
    return max(ecc), min(ecc)


def plane_canon(G):
    """(canonical code, #automorphisms of the plane map incl. reflections) of a connected plane cubic graph.
    For 3-connected planar graphs the embedding is unique, so this is a complete isomorphism invariant and the
    count is |Aut(G)|."""
    n, adj = G.n, G.adj
    pos = [{v: i for i, v in enumerate(a)} for a in adj]
    best, cnt = None, 0
    for step in (1, 2):  # 2 == -1 mod 3: mirror image
        for u0 in range(n):
            for i0 in range(3):
                lab = [-1] * n
                order = [u0]
                entry = [0] * n
                lab[u0] = 0
                entry[u0] = i0
                code = []
                k = 0
                while k < len(order):
                    u = order[k]
                    e = entry[u]
                    for t in range(3):
                        v = adj[u][(e + t * step) % 3]
                        if lab[v] < 0:
                            lab[v] = len(order)
                            order.append(v)
                            entry[v] = pos[v][u]
                        code.append(lab[v])
                    k += 1
                tcode = tuple(code)
                if best is None or tcode < best:
                    best, cnt = tcode, 1
                elif tcode == best:
                    cnt += 1
    return best, cnt


def edge_reductions(G):
    """All simple cubic graphs obtained by deleting an edge uv, removing u and v and joining the two other
    neighbours of u, and the two other neighbours of v.  Returns [((u, v), adjacency lists on n-2 vertices)]."""
    out = []
    for (u, v) in G.edges:
        a, b = [x for x in G.adj[u] if x != v]
        c, d = [x for x in G.adj[v] if x != u]
        nb = {w: set(G.adj[w]) for w in range(G.n) if w not in (u, v)}
        for w in (a, b):
            nb[w].discard(u)
        for w in (c, d):
            nb[w].discard(v)
        if a == b or c == d or b in nb[a] or d in nb[c] or {a, b} == {c, d}:
            continue
        nb[a].add(b)
        nb[b].add(a)
        nb[c].add(d)
        nb[d].add(c)
        if any(len(s) != 3 for s in nb.values()):
            continue
        keep = sorted(nb)
        idx = {w: i for i, w in enumerate(keep)}
        out.append(((u, v), [sorted(idx[x] for x in nb[w]) for w in keep]))
    return out


def grinberg_mod3(G):
    """Grinberg's theorem mod 3 for a plane cubic graph.  A Hamiltonian cycle splits the faces into inside/outside
    with  sum_inside (k-2) = sum_outside (k-2);  faces with k = 2 (mod 3) drop out mod 3.  Additionally the three
    faces at a vertex are never all on the same side.  Returns (bad faces [(face index, size)], proves_nonham):
    proves_nonham is True iff NO side assignment of the bad faces satisfies the congruence together with the
    vertex condition restricted to vertices whose three faces are all bad."""
    faces = G.faces()
    bad = [f for f, cyc in enumerate(faces) if (len(cyc) - 2) % 3 != 0]
    if len(bad) > 22:
        return [(f, len(faces[f])) for f in bad], None
    tri = G.primal_faces()
    badset = set(bad)
    triples = sorted({tuple(sorted(t)) for t in tri if set(t) <= badset})
    pos = {f: i for i, f in enumerate(bad)}
    w = [(len(faces[f]) - 2) % 3 for f in bad]
    feasible = False
    for mask in range(1 << len(bad)):
        s = sum(w[i] if mask >> i & 1 else -w[i] for i in range(len(bad)))
        if s % 3:
            continue
        if any(len({mask >> pos[f] & 1 for f in t}) == 1 for t in triples):
            continue
        feasible = True
        break
    return [(f, len(faces[f])) for f in bad], (not feasible)


def py_ham_count(G) -> int:
    """Number of Hamiltonian cycles by a pure-python method (perfect matchings whose complement is one cycle)."""
    return sum(1 for m in s5.ref_all_pms(G) if len(s5.ref_cycles(G, m)) == 1)


# ----------------------------------------------------------------------------- C tool wrappers
def ham_tool(graphs, count=True, b_all=True):
    """Run zoo_ham on a list of PCGs (n <= 64).  Returns [dict(ham, n_ham|first, pms, b, bnodes)] in input order."""
    build()
    data = "".join(G.to_txt() if G.name else s5.PCG(G.adj, "g").to_txt() for G in graphs)
    args = NICE + [tool("zoo_ham"), "--txt", "--verbose"] + (["--count"] if count else []) + (["--b-all"] if b_all else [])
    r = subprocess.run(args, input=data, capture_output=True, text=True)
    if r.returncode not in (0,):
        raise RuntimeError("zoo_ham failed (rc=%d): %s %s" % (r.returncode, r.stdout[-300:], r.stderr[-300:]))
    out = []
    for ln in r.stdout.splitlines():
        if ln.startswith("GRAPH"):
            d = dict(x.split("=", 1) for x in ln.split() if "=" in x)
            out.append({"ham": int(d["ham"]), "n_ham": int(d["n_ham"]) if "n_ham" in d else None,
                        "pms": int(d["pms"]), "b": int(d["b"]), "bnodes": int(d["bnodes"])})
    assert len(out) == len(graphs)
    return out


def ham_filter_stream(data: bytes, tag: str):
    """Run zoo_ham on a planar_code byte string.  Returns ([(index, n, adj_hex, pms, b)], summary dict)."""
    build()
    r = subprocess.run(NICE + [tool("zoo_ham"), "--tag", tag], input=data, capture_output=True)
    if r.returncode != 0:
        raise RuntimeError("zoo_ham failed: " + r.stderr.decode()[-300:])
    return parse_ham_output(r.stdout.decode().splitlines())


def parse_ham_output(lines):
    hits, summary = [], {}
    for ln in lines:
        if ln.startswith("NONHAM"):
            d = dict(x.split("=", 1) for x in ln.split()[1:])
            hits.append((int(d["g"]), int(d["n"]), d["adj"], int(d["pms"]), int(d["b"])))
        elif ln.startswith("ZOOHAM"):
            summary = {k: v for k, v in (x.split("=", 1) for x in ln.split()[1:] if "=" in x)}
    return hits, summary


def cyc_tool(graphs, kmax=5):
    """[(lambda, lambda_c)] per graph via zoo_cyc (lambda_c = 0: no cyclic edge cut of size <= kmax)."""
    build()
    data = "".join(s5.PCG(G.adj, "g%d" % i).to_txt() for i, G in enumerate(graphs))
    r = subprocess.run(NICE + [tool("zoo_cyc"), "--kmax", str(kmax)], input=data, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError("zoo_cyc failed: " + r.stderr[-300:])
    out = []
    for ln in r.stdout.splitlines():
        if ln.startswith("CYC"):
            d = dict(x.split("=") for x in ln.split()[2:])
            out.append((int(d["lambda"]), int(d["lambda_c"])))
    assert len(out) == len(graphs)
    return out


def cubic_graphs(n: int):
    """All connected cubic graphs on n vertices (adjacency lists), from zoo_cubicgen."""
    build()
    r = subprocess.run(NICE + [tool("zoo_cubicgen"), str(n)], capture_output=True, text=True, check=True)
    lines = r.stdout.splitlines()
    assert lines[-1].startswith("CUBICGEN")
    cnt = int(dict(x.split("=") for x in lines[-1].split()[1:])["graphs"])
    out = []
    for ln in lines[:-1]:
        b = bytes.fromhex(ln)
        out.append([list(b[3 * u: 3 * u + 3]) for u in range(n)])
    assert len(out) == cnt
    return out


def plantri_pc(nv: int, opts, res_mod=None) -> bytes:
    """planar_code of the cubic duals of plantri's triangulations (one plantri process, nice'd)."""
    cmd = NICE + [s5.PLANTRI, *opts, "-d", str(nv)]
    if res_mod:
        cmd.append("%d/%d" % res_mod)
    return subprocess.run(cmd, capture_output=True, check=True).stdout


# ----------------------------------------------------------------------------- census record
CENSUS_KEYS = ("n_pm", "n_tait", "n_odd_pm", "cls", "nodd_hist", "n_regB", "n_tight", "rep_min", "rep_states",
               "rep_hist", "fail_slack", "fail_nodd", "n_ham", "nodes_max", "truncated", "n_hits")


def census_record(G, pm_cap: int = 0, minrep: bool = True, node_limit: int = 2_000_000_000):
    c = G.census(pm_cap=pm_cap, minrep=minrep, node_limit=node_limit)
    rec = {k: c[k] for k in CENSUS_KEYS}
    rec["nodd_hist"] = {2 * k: v for k, v in enumerate(c["nodd_hist"]) if v}
    rec["fail_slack"] = {k: v for k, v in enumerate(c["fail_slack"]) if v}
    rec["fail_nodd"] = {2 * k: v for k, v in enumerate(c["fail_nodd"]) if v}
    rec["rep_hist"] = {(">=15" if k == 15 else str(k)): v for k, v in enumerate(c["rep_hist"]) if v}
    rec["cls"] = c["cls"][:7]
    # internal consistency of the engine's tallies
    assert c["n_pm"] == c["n_tait"] + c["n_odd_pm"]
    if not c["truncated"]:
        assert sum(c["cls"][1:7]) == c["n_odd_pm"], (G.name, c["cls"])
        assert c["n_hits"] == sum(c["cls"][2:7])
        assert sum(c["fail_slack"]) == sum(c["cls"][k] for k in (2, 3, 4, 6))
    return rec, c["hits"], c


def verify_state_reference(G, mate):
    """Engine-free verdict for one state via the slow python reference: returns dict(n_odd, d_odd, n_cyc,
    n_alt_cycles, n_drop, n_phi, n_psi, cls)."""
    pot = s5.ref_potential(G, mate)
    drop = phi = psi = tot = 0
    for cyc in s5.ref_alt_cycles(G, mate):
        tot += 1
        p2 = s5.ref_potential(G, s5.flip(mate, cyc))
        if p2[0] < pot[0]:
            drop += 1
        elif p2[:2] < pot[:2]:
            phi += 1
        elif p2 < pot:
            psi += 1
    cls = 0 if pot[0] == 0 else 1 if drop else 2 if phi else 3 if psi else 4
    return {"n_odd": pot[0], "d_odd": pot[1], "n_cyc": pot[2], "n_alt_cycles": tot, "n_drop": drop, "n_phi": phi,
            "n_psi": psi, "cls": cls}
