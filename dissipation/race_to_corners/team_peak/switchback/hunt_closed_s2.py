#!/usr/bin/env python3
"""Hunt for any active_pass_swaps.txt-free closed S^2 triangulation (or prove empirically/structurally why packed deg 9,10 clusters hit active_pass_swaps.txt)."""
from __future__ import annotations

import collections
import json
import math
import random
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

BEAT633_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
POOL_JSON = Path(BEAT633_DIR) / "data" / "pool_configs.json"
ACTIVE_573_PATH = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_pass_swaps.txt")
ACTIVE_587_PATH = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_587_drop619.txt")


def compile_configs(cfg_ids: Set[int], pool_all: List[dict]) -> List[dict]:
    out = []
    for c in pool_all:
        if c["id"] not in cfg_ids:
            continue
        m = c["m"]
        deg = tuple(c["deg"])
        rot_parsed = [[(0 if kd == "I" else 1, int(val)) for kd, val in c["rot"][a]] for a in range(m)]
        order = [0]
        seen = {0}
        parent_info = [(None, None)]
        dq = collections.deque([0])
        while dq:
            u = dq.popleft()
            for kd, val in rot_parsed[u]:
                if kd == 0 and val not in seen:
                    seen.add(val)
                    order.append(val)
                    pos_u = next(idx for idx, (k2, v2) in enumerate(rot_parsed[val]) if k2 == 0 and v2 == u)
                    parent_info.append((u, pos_u))
                    dq.append(val)
        out.append({
            "id": c["id"],
            "name": c["name"],
            "m": m,
            "ring": c["ring"],
            "deg": deg,
            "deg_counts": collections.Counter(deg),
            "order": order,
            "parent_info": parent_info,
            "rot": rot_parsed,
        })
    return out


def count_occ_embeddings(rot_map: Dict[int, List[int]], compiled_cfgs: Sequence[dict], stop_at_one_per_v0: bool = True) -> Tuple[int, List[int]]:
    """Count total rooted hits (v0, cfg) across the sphere."""
    deg_map = {v: len(r) for v, r in rot_map.items()}
    verts_by_deg = collections.defaultdict(list)
    for v, d in deg_map.items():
        verts_by_deg[d].append(v)
    idx_in_rot = {v: {nb: idx for idx, nb in enumerate(r)} for v, r in rot_map.items()}

    total = 0
    hit_ids = []
    for cfg in compiled_cfgs:
        if any(len(verts_by_deg[d]) < cnt for d, cnt in cfg["deg_counts"].items()):
            continue
        m = cfg["m"]
        order = cfg["order"]
        pinfo = cfg["parent_info"]
        cdeg = cfg["deg"]
        crot = cfg["rot"]
        a0 = order[0]
        d0 = cdeg[a0]

        cfg_found = False
        for v0 in verts_by_deg[d0]:
            v0_found = False
            for sg in (1, -1):
                phi = [-1] * m
                phi[a0] = v0
                used_v = {v0}
                rho = [-1] * cfg["ring"]

                def dfs(step: int) -> bool:
                    if step == m:
                        return True
                    a = order[step]
                    g = cdeg[a]
                    rc = crot[a]
                    if step == 0:
                        v = v0
                        rfa = rot_map[v]
                        cand_shifts = range(g)
                    else:
                        pa, pos_pa = pinfo[step]
                        v_pa = phi[pa]
                        v = phi[a]
                        if deg_map[v] != g:
                            return False
                        rfa = rot_map[v]
                        idx_pa = idx_in_rot[v].get(v_pa, -1)
                        if idx_pa == -1:
                            return False
                        cand_shifts = [((idx_pa - sg * pos_pa) % g)]

                    for sh in cand_shifts:
                        ok = True
                        added_phi = []
                        added_rho = []
                        for k in range(g):
                            fv = rfa[(sh + sg * k) % g]
                            kd, val = rc[k]
                            if kd == 0:
                                if phi[val] == -1:
                                    if fv in used_v or deg_map[fv] != cdeg[val]:
                                        ok = False
                                        break
                                    phi[val] = fv
                                    used_v.add(fv)
                                    added_phi.append(val)
                                elif phi[val] != fv:
                                    ok = False
                                    break
                            else:
                                if fv in used_v:
                                    ok = False
                                    break
                                if rho[val] == -1:
                                    rho[val] = fv
                                    added_rho.append(val)
                                elif rho[val] != fv:
                                    ok = False
                                    break
                        if ok:
                            for rv in rho:
                                if rv != -1 and rv in used_v:
                                    ok = False
                                    break
                        if ok and dfs(step + 1):
                            return True
                        for val in added_phi:
                            used_v.remove(phi[val])
                            phi[val] = -1
                        for val in added_rho:
                            rho[val] = -1
                    return False

                if dfs(0):
                    total += 1
                    v0_found = True
                    if not cfg_found:
                        cfg_found = True
                        hit_ids.append(cfg["id"])
                    if stop_at_one_per_v0:
                        break
    return total, hit_ids


def make_icosahedron() -> Dict[int, List[int]]:
    rot = {0: [1, 2, 3, 4, 5], 11: [6, 10, 9, 8, 7]}
    for k in range(5):
        rot[1 + k] = [1 + ((k + 1) % 5), 0, 1 + ((k - 1) % 5), 6 + ((k - 1) % 5), 6 + k]
        rot[6 + k] = [1 + k, 6 + ((k - 1) % 5), 11, 6 + ((k + 1) % 5), 1 + ((k + 1) % 5)]
    return rot


def loop_subdivide(rot: Dict[int, List[int]]) -> Dict[int, List[int]]:
    """4-to-1 Loop subdivision of a closed triangulation: old degrees unchanged, new edge midpoints have degree 6!"""
    edge_id = {}
    nxt = max(rot) + 1
    for u, ru in rot.items():
        for v in ru:
            e = (min(u, v), max(u, v))
            if e not in edge_id:
                edge_id[e] = nxt
                nxt += 1
    succ = lambda x, y: rot[x][(rot[x].index(y) + 1) % len(rot[x])]
    out = {}
    for u, ru in rot.items():
        out[u] = [edge_id[(min(u, v), max(u, v))] for v in ru]
    for (u, v), m in edge_id.items():
        # Two triangles sharing (u, v): (u, v, w1) where w1 = succ(u, v), and (v, u, w2) where w2 = succ(v, u)
        w1 = succ(u, v)
        w2 = succ(v, u)
        # Check CCW order around m: u, e(u,w2), e(v,w2), v, e(v,w1), e(u,w1)
        # Wait: if succ(u, v) = w1, then around u in CCW order, v is followed by w1!
        # That means triangle (u, v, w1) is on the LEFT of u->v (CCW: u -> v -> w1 -> u? Wait: around u, v then w1 means u->w1 is CCW from u->v, so triangle u-v-w1 has CCW order u -> v -> w1!).
        # Let's verify: around m on u-v, starting at u and going CCW:
        # From m->u, rotating CCW enters the triangle on the RIGHT of m->u = LEFT of u->m = triangle (u, v, w1)?
        # Wait: let's check on icosahedron 0: [1, 2, 3, 4, 5], succ(0, 1) = 2, succ(1, 0) = 5? Wait: 1: [2, 0, 5, ...], succ(1, 0) = 5!
        # Around 0, 1 is followed by 2 (CCW). So looking at 0, 1 is at angle 0, 2 is at angle +72, 5 is at angle -72!
        # Midpoint m of (0, 1) is at (0.5, 0). Vector m->0 points LEFT (-x). Rotating CCW from (-x) goes DOWN (-y), towards 5 = succ(1, 0)!
        # Then m->(1,5), then m->1 (+x), then m->(1,2) (+y, towards 2 = succ(0, 1)), then m->(0,2)!
        e_u_w2 = edge_id[(min(u, w2), max(u, w2))]
        e_v_w2 = edge_id[(min(v, w2), max(v, w2))]
        e_v_w1 = edge_id[(min(v, w1), max(v, w1))]
        e_u_w1 = edge_id[(min(u, w1), max(u, w1))]
        out[m] = [u, e_u_w2, e_v_w2, v, e_v_w1, e_u_w1]
    return out


def glue_icosa_cap(rot: Dict[int, List[int]], a: int, b: int, c: int) -> Dict[int, List[int]]:
    m2 = make_icosahedron()
    base = max(rot) + 1
    mp = {0: a, 2: b, 1: c, **{v: base + v - 3 for v in range(3, 12)}}
    out = {u: list(ru) for u, ru in rot.items()}
    for v in range(3, 12):
        out[mp[v]] = [mp[x] for x in m2[v]]
    for src, u, xp, xn in [(0, a, 2, 1), (2, b, 1, 0), (1, c, 0, 2)]:
        ru = out[u]
        ib = ru.index(mp[xp])
        assert ru[(ib + 1) % len(ru)] == mp[xn]
        rm = m2[src]
        t = (rm.index(xp) + 1) % len(rm)
        mid = []
        while rm[t] != xn:
            mid.append(mp[rm[t]])
            t = (t + 1) % len(rm)
        out[u] = ru[:ib + 1] + mid + ru[ib + 1:]
    return out


def verify_sphere(T: Dict[int, List[int]]) -> None:
    V = len(T)
    edges = set()
    darts = []
    for u, ru in T.items():
        assert len(ru) >= 5 and len(set(ru)) == len(ru) and u not in ru, (u, ru)
        for v in ru:
            assert u in T[v]
            edges.add((min(u, v), max(u, v)))
            darts.append((u, v))
    succ = lambda x, y: T[x][(T[x].index(y) + 1) % len(T[x])]
    seen = set()
    F = 0
    for u, v in darts:
        if (u, v) in seen:
            continue
        w = succ(u, v)
        assert succ(v, w) == u and succ(w, u) == v
        seen.update([(u, v), (v, w), (w, u)])
        F += 1
    E = len(edges)
    assert len(darts) == 2 * E and 3 * F == 2 * E and V - E + F == 2


def flip_edge_inplace(T: Dict[int, List[int]], u: int, v: int) -> Optional[Tuple[int, int]]:
    ru, rv = T[u], T[v]
    if len(ru) < 6 or len(rv) < 6:
        return None
    iu = ru.index(v)
    iv = rv.index(u)
    w = ru[(iu + 1) % len(ru)]
    z = rv[(iv + 1) % len(rv)]
    if w == z or z in T[w]:
        return None
    ru.pop(iu)
    rv.pop(iv)
    iw = T[w].index(u)
    T[w].insert(iw + 1, z)
    iz = T[z].index(v)
    T[z].insert(iz + 1, w)
    return (w, z)


def sa_search(seed_T: Dict[int, List[int]], compiled: Sequence[dict], steps: int = 4000, rng_seed: int = 0) -> Tuple[int, Dict[int, List[int]], List[int]]:
    rng = random.Random(rng_seed)
    T = {u: list(ru) for u, ru in seed_T.items()}
    verify_sphere(T)
    verts = list(T.keys())
    cur_cnt, cur_ids = count_occ_embeddings(T, compiled)
    best_cnt = cur_cnt
    best_T = {u: list(ru) for u, ru in T.items()}
    best_ids = list(cur_ids)
    if best_cnt == 0:
        return 0, best_T, best_ids

    for step in range(steps):
        temp = max(0.15, 2.0 * (1.0 - step / steps))
        u = rng.choice(verts)
        if len(T[u]) < 6:
            continue
        v = rng.choice(T[u])
        if len(T[v]) < 6:
            continue
        res = flip_edge_inplace(T, u, v)
        if res is None:
            continue
        w, z = res
        new_cnt, new_ids = count_occ_embeddings(T, compiled)
        delta = new_cnt - cur_cnt
        if delta <= 0 or rng.random() < math.exp(-delta / temp):
            cur_cnt = new_cnt
            cur_ids = new_ids
            if cur_cnt < best_cnt:
                best_cnt = cur_cnt
                best_T = {k: list(val) for k, val in T.items()}
                best_ids = list(cur_ids)
                if best_cnt == 0:
                    return 0, best_T, best_ids
        else:
            # revert: flip (w, z) back!
            rev = flip_edge_inplace(T, w, z)
            assert rev is not None and set(rev) == {u, v}, (rev, (u, v))
    return best_cnt, best_T, best_ids


def main():
    pool_all = json.loads(POOL_JSON.read_text())["configs"]
    a573 = {int(x) for x in ACTIVE_573_PATH.read_text().split()}
    compiled_573 = compile_configs(a573, pool_all)

    seeds = []
    # Seed 1: Loop subdivided icosahedron (42 verts) + caps
    s42 = loop_subdivide(make_icosahedron())
    verify_sphere(s42)
    seeds.append(("S42", s42))

    # Build spheres with various numbers of icosa_caps (creating deg 8, 9, 10 hubs + deg 5s!)
    T = make_icosahedron()
    for cap_i in range(1, 9):
        # pick a random triangle
        u = (cap_i * 3) % len(T)
        b = T[u][0]
        c = T[u][1]
        T = glue_icosa_cap(T, u, b, c)
        if cap_i in (2, 4, 6, 8):
            seeds.append((f"Caps_{cap_i}_V{len(T)}", {k: list(v) for k, v in T.items()}))

    # Also Loop-subdivided + caps (lots of 6s + 9s/10s + 5s!)
    T2 = loop_subdivide(make_icosahedron())
    for cap_i in range(1, 7):
        u = (cap_i * 5) % len(T2)
        b, c = T2[u][0], T2[u][1]
        T2 = glue_icosa_cap(T2, u, b, c)
        if cap_i in (2, 4, 6):
            seeds.append((f"S42_Caps_{cap_i}_V{len(T2)}", {k: list(v) for k, v in T2.items()}))

    for name, st in seeds:
        t0 = time.time()
        best_cnt, best_T, best_ids = sa_search(st, compiled_573, steps=2500, rng_seed=hash(name) & 0xFFFF)
        dt = time.time() - t0
        degs = collections.Counter(len(r) for r in best_T.values())
        print(f"{name:20s} V={len(best_T):3d} best_hits={best_cnt:3d} ({dt:.1f}s) hit_ids={best_ids[:8]} degs={dict(sorted(degs.items()))}")


if __name__ == "__main__":
    main()
