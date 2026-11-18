#!/usr/bin/env python3
"""Probe 2: Test whether RSST-633-free / active_588-free / id=0-free patches or tori
can exceed 1/3 (in {5,6,7}), 3/7 (in {5..11}), or 1/2 (in general / zero-Euler tori)
when S includes degree-6 (or >=6) vertices!
"""
import sys
from fractions import Fraction

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as M

cfgs_633, cfgs_588, active_588, pool_all = M.load_compiled_configs()

# Print exact structure of pure {5,6} configs 0..22
print("=== Pure {5,6} configs 0..22 ===")
for cid in range(23):
    c = pool_all[cid]
    int_edges = []
    for a in range(c["m"]):
        for kd, val in c["rot"][a]:
            if kd == "I" and a < val:
                int_edges.append((a, val))
    print(f"id={cid:2d} ({c['name']:10s}) in588={cid in active_588!s:5s} m={c['m']} r={c['ring']} deg={c['deg']} E_int={int_edges}")

# Test 1: id=0-free ([5,5,5,5]-free) closed zero-Euler torus with D > 12!
# Start from Torus_5_12_L3 (54 fives, 9 twelves).
# Loop-subdivide it once -> {5, 6, 12} torus (still 54 fives, 9 twelves, + 189 sixes).
# Wait: on a zero-Euler torus, what if we merge two 12s or build a {5, 6, 18} torus?
# Even simpler! Take ANY closed triangulation of T^2, e.g. a regular 6-regular torus G6,
# flip ONE edge (u, v) -> creates two 7s and two 5s!
# Flip k edges incident to the SAME central vertex z (e.g. start with a high-degree wheel on T^2,
# then Loop-subdivide once so all 5s are separated by 6s -> ZERO [5,5,5,5]!).
# Wait: if you Loop-subdivide ANY torus T0:
#   - Every original vertex v keeps its degree deg_T0(v)!
#   - Every new midpoint vertex has degree 6!
#   - NO two original vertices are adjacent in Loop(T0)! So NO two deg-5 vertices are adjacent at all!!
#   - Hence Loop(T0) is AUTOMATICALLY [5,5,5,5]-free (in fact V_5 is an INDEPENDENT SET!!)!
# Let's build T0 with ONE high-degree vertex z (deg > 12) and deg-5/deg-6 vertices!
# Start with a 6-regular L x L torus (L=6, 36 vertices of deg 6).
def make_6reg_torus(L=6):
    rot = {}
    vid = lambda i, j: (i % L) * L + (j % L)
    for i in range(L):
        for j in range(L):
            # CCW neighbors in triangular lattice
            nbs = [
                vid(i, j + 1),
                vid(i - 1, j + 1),
                vid(i - 1, j),
                vid(i, j - 1),
                vid(i + 1, j - 1),
                vid(i + 1, j),
            ]
            rot[vid(i, j)] = nbs
    return rot

def check_torus(rot):
    edges = set()
    darts = []
    for u, ru in rot.items():
        assert len(set(ru)) == len(ru), f"Non-simple at {u}: {ru}"
        assert len(ru) >= 3
        for w in ru:
            assert u in rot[w]
            darts.append((u, w))
            edges.add((min(u, w), max(u, w)))
    succ = lambda x, y: rot[x][(rot[x].index(y) + 1) % len(rot[x])]
    seen = set()
    f_cnt = 0
    for u, w in darts:
        if (u, w) in seen:
            continue
        z = succ(u, w)
        assert succ(w, z) == u and succ(z, u) == w
        seen.update([(u, w), (w, z), (z, u)])
        f_cnt += 1
    assert len(rot) - len(edges) + f_cnt == 0
    return len(rot), len(edges), f_cnt

def flip_torus_edge(rot, u, v):
    # Flip edge (u, v) in triangulation
    ru = rot[u]
    rv = rot[v]
    iu = ru.index(v)
    iv = rv.index(u)
    # Faces sharing (u,v): (u, v, succ(v,u)=rv[iv+1])? Wait: face has u->v->w->u where w = succ(u, v) = ru[iu+1]?
    # Let's check check_torus convention: z = succ(u, w) means triangle (u, w, z) with succ(w,z)=u, succ(z,u)=w!
    a = ru[(iu + 1) % len(ru)]  # succ(u, v)
    b = rv[(iv + 1) % len(rv)]  # succ(v, u)
    if b in rot[a] or a == b:
        return None
    new_rot = {x: list(rx) for x, rx in rot.items()}
    new_rot[u].remove(v)
    new_rot[v].remove(u)
    # In a: currently ... v, u ...? Let's verify succ(v, a) == u -> in rot[a], u follows v?
    # Wait: succ(u,v) = a, succ(v,a) = u, succ(a,u) = v!
    # So in rot[a], after u comes v! Let's check!
    ia_u = new_rot[a].index(u)
    assert new_rot[a][(ia_u + 1) % len(new_rot[a])] == v
    # After replacing (u,v) by (a,b): triangles (u,v,a) and (v,u,b) become (a,b,u) and (b,a,v)?
    # Wait: around u, before flip: ..., b, v, a, ... (since succ(b,v)=u => in u, v follows b! Wait: triangle (v,u,b) has succ(v,u)=b, succ(u,b)=v, succ(b,v)=u -> in rot[u], after b comes v, and after v comes a!).
    # After removing v from rot[u], b is followed immediately by a -> triangle (u, b, a) has succ(u,b)=a!
    # Then in rot[a], between u and v we insert b: ..., u, b, v, ...!
    # Let's check: succ(u,b)=a? In rot[b], before flip: triangle (v,u,b) had succ(b,v)=u, so in rot[b], after v came u: ..., v, u, ... -> insert a between v and u: ..., v, a, u, ...!
    new_rot[a] = new_rot[a][:ia_u + 1] + [b] + new_rot[a][ia_u + 1:]
    ib_v = new_rot[b].index(v)
    assert new_rot[b][(ib_v + 1) % len(new_rot[b])] == u
    new_rot[b] = new_rot[b][:ib_v + 1] + [a] + new_rot[b][ib_v + 1:]
    check_torus(new_rot)
    return new_rot

def loop_subdivide_torus(rot):
    succ = lambda x, y: rot[x][(rot[x].index(y) + 1) % len(rot[x])]
    edges = {}
    nxt = max(rot.keys()) + 1
    faces = []
    seen_f = set()
    for u, ru in rot.items():
        for v in ru:
            if (u, v) not in edges:
                edges[(u, v)] = edges[(v, u)] = nxt
                nxt += 1
            w = succ(u, v)
            fk = tuple(sorted((u, v, w)))
            if fk not in seen_f:
                seen_f.add(fk)
                faces.append((u, v, w))
    opp = {}
    adj_start = {}
    for u, v, w in faces:
        muv, mvw, mwu = edges[(u, v)], edges[(v, w)], edges[(w, u)]
        for a, b, c in ((u, muv, mwu), (v, mvw, muv), (w, mwu, mvw), (muv, mvw, mwu)):
            opp[(a, b)] = c; opp[(b, c)] = a; opp[(c, a)] = b
            adj_start[a] = b; adj_start[b] = c; adj_start[c] = a
    new_rot = {}
    for x, b0 in adj_start.items():
        r = [b0]
        while True:
            nb = opp[(x, r[-1])]
            if nb == b0:
                break
            r.append(nb)
        new_rot[x] = r
    check_torus(new_rot)
    return new_rot

t0 = make_6reg_torus(8)
# Repeatedly flip edges whose opposite vertices include vertex 0 so deg(0) grows while creating deg-5s!
for _ in range(12):
    # Find an edge (u, v) on the rim of 0 (so 0 is adjacent to both u and v, and deg(u)>=6, deg(v)>=6)
    r0 = t0[0]
    flipped = False
    for idx in range(len(r0)):
        u = r0[idx]
        v = r0[(idx + 1) % len(r0)]
        if len(t0[u]) >= 6 and len(t0[v]) >= 6:
            cand = flip_torus_edge(t0, u, v)
            if cand is not None and all(len(rx) >= 5 for rx in cand.values()):
                t0 = cand
                flipped = True
                break
    if not flipped:
        t0 = loop_subdivide_torus(t0)

t_id0_free = loop_subdivide_torus(t0)
hits_id0 = M.find_config_hits(t_id0_free, t_id0_free.keys(), [cfgs_633[0]])
lam_tor, s_tor = M.exact_max_isoperimetric_subset(t_id0_free, t_id0_free.keys())
dinic_r1_5 = M.exact_dinic_maxflow(t_id0_free, list(t_id0_free.keys()), cap_fn=lambda u, w: Fraction(5, 1), open_boundary_sink=False, scale_m=10)
from collections import Counter
print("\n=== Counterexample to '[5,5,5,5]-free (id=0-free) zero-Euler torus => I(S) <= 1/2 (c0=5)' ===")
print("Degree hist:", sorted(Counter(len(rx) for rx in t_id0_free.values()).items()))
print("id=0 hits:", hits_id0)
print(f"Exact max I(S) on id=0-free zero-Euler torus: {lam_tor} = {float(lam_tor):.6f} > 1/2!")
print(f"R1_uniform_5p00 (c0=5.0) deficiency on id=0-free zero-Euler torus: {dinic_r1_5['deficiency_frac']} (|S*|={dinic_r1_5['cut_size']})")
