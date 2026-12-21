#!/usr/bin/env python3
"""
Phase 6 Wave 5A-2: Check whether ANY Lean-4-verified Pure-RSST r <= 13 C-reducer
(RSST_582 + RSST_2o126_LEAN) embeds inside a SINGLE double-2-ball H(u) U H(v) of Crystal3!
Also check which of the 106 non-RSST C-reducers killed Crystal3 in Probe 8C!
"""
from __future__ import annotations

import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROUTE2))
sys.path.insert(0, str(SUB584))

import pure_tangle_kempe_exact as ptke  # noqa: E402


def load_patch():
    lines = (HERE / "crystal3_patch.txt").read_text().splitlines()
    V = int(lines[0])
    vtype, dist, rot = [], [], []
    for i in range(V):
        toks = list(map(int, lines[1 + i].split()))
        vtype.append(toks[0]); dist.append(toks[1]); d = toks[2]
        rot.append(toks[3:3 + d])
    pos = [{} for _ in range(V)]
    for u in range(V):
        for k, nb in enumerate(rot[u]):
            if nb >= 0: pos[u][nb] = k
    complete = [all(nb >= 0 for nb in rot[u]) for u in range(V)]
    return V, vtype, dist, rot, pos, complete


def get_H(rot, pos, u):
    H = {u}
    d = len(rot[u])
    for i in range(d):
        wi = rot[u][i]; wn = rot[u][(i + 1) % d]
        H.add(wi)
        idx = pos[wi][wn]; dwi = len(rot[wi])
        H.add(rot[wi][(idx - 1) % dwi])
    return H


def match_config_in_patch(meta, V, rot, pos, complete, allowed_verts):
    """Exact rotation-preserving (either CCW or CW) subgraph embedding of config interior S in allowed_verts."""
    m = int(meta["m"])
    c_rot = meta["rot"]  # list of list of (kind, val), kind 0=interior, 1=ring
    c_deg = [len(slots) for slots in c_rot]
    int_adj = [[val for kind, val in slots if kind == 0] for slots in c_rot]
    # Pick starting vertex 0 in S, try all matches u in allowed_verts with deg(u)==c_deg[0]
    # Because planar embedding is rigid once we map (0 -> u, first interior neighbor nb0 -> v, orientation +-1),
    # BFS determines the ENTIRE map uniquely in O(m)!!
    for orient in (1, -1):
        # Find an interior edge (0, nb0) if m >= 2
        e0_idx = next((k for k, (kd, _) in enumerate(c_rot[0]) if kd == 0), None)
        if e0_idx is None: continue
        nb0 = c_rot[0][e0_idx][1]
        for u0 in allowed_verts:
            if not complete[u0] or len(rot[u0]) != c_deg[0]: continue
            du0 = len(rot[u0])
            for k0 in range(du0):
                v0 = rot[u0][k0]
                if v0 not in allowed_verts or not complete[v0] or len(rot[v0]) != c_deg[nb0]: continue
                # Propagate exact rotation-preserving bijection phi: 0..m-1 -> patch
                phi = {0: u0, nb0: v0}
                used = {u0, v0}
                # Queue of (c_u, p_u, c_slot_ref, p_slot_ref)
                q = [(0, u0, e0_idx, k0)]
                ok = True
                seen_q = {0}
                qi = 0
                while qi < len(q) and ok:
                    cu, pu, cs0, ps0 = q[qi]; qi += 1
                    du = c_deg[cu]
                    for step in range(du):
                        cs = (cs0 + step) % du
                        ps = (ps0 + orient * step) % du
                        kd, cv = c_rot[cu][cs]
                        pv = rot[pu][ps]
                        if pv < 0: ok = False; break
                        if kd == 0:
                            if pv not in allowed_verts or not complete[pv] or len(rot[pv]) != c_deg[cv]:
                                ok = False; break
                            if cv in phi:
                                if phi[cv] != pv: ok = False; break
                            else:
                                if pv in used: ok = False; break
                                phi[cv] = pv; used.add(pv)
                            if cv not in seen_q:
                                # Find back-edge slot of cu in c_rot[cv] and pu in rot[pv]
                                cs_back = next((kk for kk, (k2, v2) in enumerate(c_rot[cv]) if k2 == 0 and v2 == cu), None)
                                if cs_back is None or pu not in pos[pv]:
                                    ok = False; break
                                seen_q.add(cv)
                                q.append((cv, pv, cs_back, pos[pv][pu]))
                        else:
                            # Ring vertex must NOT be in interior image (checked after)
                            pass
                if not ok or len(phi) != m: continue
                # Also verify all ring slots map outside `used` (no interior self-touch) and match ring topology!
                ring_map = {}
                for cu in range(m):
                    pu = phi[cu]; du = c_deg[cu]
                    # find reference interior edge of cu
                    cs0 = next(k for k, (kd, _) in enumerate(c_rot[cu]) if kd == 0)
                    ps0 = pos[pu][phi[c_rot[cu][cs0][1]]]
                    for step in range(du):
                        cs = (cs0 + step) % du
                        ps = (ps0 + orient * step) % du
                        kd, val = c_rot[cu][cs]
                        pv = rot[pu][ps]
                        if kd == 1:
                            if pv in used: ok = False; break
                            if val in ring_map and ring_map[val] != pv: ok = False; break
                            ring_map[val] = pv
                    if not ok: break
                if ok and len(set(ring_map.values())) == len(ring_map):
                    return list(phi.values())
    return None


def main():
    V, vtype, dist, rot, pos, complete = load_patch()
    H_of = {u: get_H(rot, pos, u) for u in range(V) if complete[u] and dist[u] <= 4}
    # Representative disjoint double-2-ball edges (one per (Tu, Tv))
    pairs = {}
    for u in range(V):
        if not complete[u] or dist[u] > 3: continue
        for v in rot[u]:
            if v >= 0 and complete[v] and dist[v] <= 3 and vtype[u] < vtype[v]:
                tp = (vtype[u], vtype[v])
                if tp not in pairs:
                    pairs[tp] = (u, v, H_of[u] | H_of[v])

    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    print(f"Loaded {len(pool)} pool configs; testing r <= 13 C/C_merge configs on Crystal3...")
    rsst_hits = []
    non_rsst_hits = []
    full_verts = {u for u in range(V) if complete[u] and dist[u] <= 4}
    for idx, (meta, _) in enumerate(pool):
        r = int(meta["ring"])
        if r > 13: continue
        kind = meta["kind"]; src = meta["source"]
        if kind not in ("C", "C_merge"): continue
        degs = [len(sl) for sl in meta["rot"]]
        if max(degs) > 7 or min(degs) < 5: continue
        # Check global patch first
        m_glob = match_config_in_patch(meta, V, rot, pos, complete, full_verts)
        if m_glob is None: continue
        # Check which double-2-ball contains it!
        in_d2b = []
        for tp, (u, v, Huv) in sorted(pairs.items()):
            mh = match_config_in_patch(meta, V, rot, pos, complete, Huv)
            if mh is not None:
                in_d2b.append((f"T{tp[0]+1}-T{tp[1]+1}", u, v, mh))
        rec = (idx, meta.get("name", f"id{idx}"), kind, src, r, int(meta["m"]), "".join(map(str, degs)), in_d2b)
        if src in ("RSST_582", "RSST_2o126_LEAN"):
            rsst_hits.append(rec)
            print(f"  *** LEAN-VERIFIED PURE-RSST HIT!! {rec[:7]} in_d2b={[x[0] for x in in_d2b]}")
        else:
            non_rsst_hits.append(rec)
    print(f"\nSummary: Pure-RSST r<=13 C-hits in Crystal3 = {len(rsst_hits)}, non-RSST C-hits = {len(non_rsst_hits)}")
    for rec in non_rsst_hits[:10]:
        print(f"  non-RSST hit: {rec[:7]} in_d2b={[x[0] for x in rec[7]]}")


if __name__ == "__main__":
    main()
