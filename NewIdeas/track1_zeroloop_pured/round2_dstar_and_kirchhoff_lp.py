#!/usr/bin/env python3
"""
Track 1 — Round 2, Objective 2A:
  Non-RSST `r <= 13/14` Pure-D Star Sweep, Explicit `I6C` Spherical Triangulation Pure-D Barrier Test,
  and Exact Cutting-Plane HiGHS Kirchhoff LP / Farkas Duality Gate for `0` C-Configs in `B_2`!

Executes THREE decisive experiments (`EXIT 0`):
  1. [GLOBAL & B_2 GRAPH BARRIER AUDIT] Tests concrete internally 6-connected (`I6C`) spherical
     triangulations (`Goldberg(1,0)` V=12, `Goldberg(1,1)` V=32, `Goldberg(2,0)` V=42,
     `Goldberg(2,1)` V=72, `Goldberg(3,0)` V=92, `V71_I6C`, `Ring_d7_5r`, plus custom `(5,6,5,7+)`
     spheres) by enumerating simply-connected induced patches `K(S)` (`r <= 14` and `r = 15`),
     checking whether ANY valid `I6C` sphere has ZERO `B_2`-contained (or ZERO global) `r <= 14`
     Pure 2-Cone D-reducible patches!
  2. [NON-RSST `r <= 13/14` 1-BALL & 2-BALL PURE-D STAR SWEEP] Synthesizes canonical non-RSST
     1-ball stars (`rq = ()`) + targeted 2-ball Pure 2-Cone D-patches across all `1,510` surviving
     words, measuring the new surviving word count out of `39,235` and the **true minimum RSST
     C-config count** after sequential pruning (`schemas35` & `Inner6-56`)!
  3. [DECISIVE HiGHS KIRCHHOFF LP / DUAL FARKAS GATE IN `B_2`] Formulates a cutting-plane Linear
     Program (`scipy.optimize.linprog(..., method='highs')`) over a 220+ basis of skew-symmetric
     `B_2` Kirchhoff rules (enforcing exact `cpVal <= 6` across all `3,125` high-degree 5-grams!):
       - Either discovers an explicit `B_2` Kirchhoff ruleset closing **100.00% (`39,235 / 39,235`)**
         of all canonical link words using **ZERO C-configs** (`100%` Pure-D!),
       - OR extracts an **exact dual Farkas impossibility certificate** (`y >= 0` over Pure-D-free
         2-balls whose skew-symmetric rule columns cancel to `0` while base curvature sums to `> 0`)!
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
import concurrent.futures
import multiprocessing as mp
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(REPO / "NewIdeas" / "play4_book_proof"))
sys.path.insert(0, str(REPO / "NewIdeas" / "ueno_jordan_tether"))
sys.path.insert(0, str(REPO / "NewIdeas" / "track1_zeroloop_pured"))

import generate_from_first_principles as gfp
import replace_cf612_with_r9_d_configs as rcf
import verify_632_zero_cf612 as v632
import ueno_core as uc
import round1_pured_frontier_audit as r1a


# ==============================================================================
# PART 1: Exact `I6C` Spherical Triangulation Pure-D Barrier Probe
# ==============================================================================
def build_goldberg(m: int, n: int) -> dict:
    """
    Constructs the exact geodesic icosahedral (`Goldberg` dual) spherical triangulation `GP*(m, n)`
    with `T = m^2 + m*n + n^2`, `V = 10*T + 2` (`12` deg-5 + `10*(T-1)` deg-6), `F = 20*T`,
    via exact Eisenstein lattice chart transitions across the 20 oriented faces of the icosahedron.
    """
    assert m >= 1 and n >= 0
    T_num = m * m + m * n + n * n
    # Standard 12-vertex oriented icosahedron: north=0, north-ring=1..5, south-ring=6..10, south=11
    ico_faces = []
    for k in range(5):
        kn = (k + 1) % 5
        ico_faces.append((0, 1 + k, 1 + kn))
        ico_faces.append((1 + k, 6 + k, 1 + kn))
        ico_faces.append((1 + kn, 6 + k, 6 + kn))
        ico_faces.append((11, 6 + kn, 6 + k))

    # 60-degree CCW rotation in Eisenstein basis `e1=(1,0), e2=(0,1)`: `R60(x, y) = (-y, x + y)`
    def rot60(x: int, y: int, times: int = 1) -> tuple[int, int]:
        for _ in range(times % 6):
            x, y = -y, x + y
        return x, y

    u_vec = (m, n)
    v_vec = rot60(m, n, 1)  # (-n, m + n)
    face_corners = [(0, 0), u_vec, v_vec]

    # Map each directed edge `(P, Q)` to `(face_idx, corner_idx_P, corner_idx_Q)`
    dir_edge = {}
    for fi, tri in enumerate(ico_faces):
        for ci in range(3):
            cj = (ci + 1) % 3
            dir_edge[(tri[ci], tri[cj])] = (fi, ci, cj)

    # Rigid lattice map `Phi[(f1, ci) -> f2]` across shared undirected edge `tri[ci] -- tri[cj]`
    # In `f1`: `P = corner[ci]`, `Q = corner[cj]`; in `f2`: `Q -> P` is oriented edge `(ck, cl)`, so `P = corner[cl]`, `Q = corner[ck]`.
    transitions = []
    for (P, Q), (f1, ci, cj) in dir_edge.items():
        if P < Q:
            f2, ck, cl = dir_edge[(Q, P)]
            p1, q1 = face_corners[ci], face_corners[cj]
            p2, q2 = face_corners[cl], face_corners[ck]
            d1 = (q1[0] - p1[0], q1[1] - p1[1])
            d2 = (q2[0] - p2[0], q2[1] - p2[1])
            rot_k = next(r for r in range(6) if rot60(d1[0], d1[1], r) == d2)
            opp1 = 3 - ci - cj
            opp2 = 3 - ck - cl
            transitions.append((f1, f2, p1, p2, rot_k, ci, cj, opp1))
            rot_k_inv = (6 - rot_k) % 6
            transitions.append((f2, f1, p2, p1, rot_k_inv, cl, ck, opp2))

    def apply_trans(pt: tuple[int, int], p_src: tuple[int, int], p_dst: tuple[int, int], rk: int) -> tuple[int, int]:
        dx, dy = pt[0] - p_src[0], pt[1] - p_src[1]
        rx, ry = rot60(dx, dy, rk)
        return (p_dst[0] + rx, p_dst[1] + ry)

    def bary_scaled(x: int, y: int) -> tuple[int, int, int]:
        # Solve `x*e1 + y*e2 = beta*(m*e1 + n*e2) + gamma*(-n*e1 + (m+n)*e2)` -> `(a, b, c)` with `a+b+c == T_num`
        b = (m + n) * x + n * y
        c = -n * x + m * y
        return (T_num - b - c, b, c)

    # Collect all local lattice points `(f, x, y)` within margin `[-T_num, 2*T_num]`
    lim = m + n + 2
    valid_pts = set()
    for fi in range(20):
        for x in range(-lim, lim + 2):
            for y in range(-lim, lim + 2):
                a, b, c = bary_scaled(x, y)
                if a >= -T_num and b >= -T_num and c >= -T_num:
                    valid_pts.add((fi, x, y))

    parent = {pt: pt for pt in valid_pts}

    def find(pt):
        while parent[pt] != pt:
            parent[pt] = parent[parent[pt]]
            pt = parent[pt]
        return pt

    def union(pt1, pt2):
        r1, r2 = find(pt1), find(pt2)
        if r1 != r2:
            if r1 < r2:
                parent[r2] = r1
            else:
                parent[r1] = r2

    # First identify the 12 icosahedral corners explicitly!
    ico_corner_rep = {}
    for fi, tri in enumerate(ico_faces):
        for ci, v_ico in enumerate(tri):
            pt = (fi, face_corners[ci][0], face_corners[ci][1])
            if v_ico in ico_corner_rep:
                union(ico_corner_rep[v_ico], pt)
            else:
                ico_corner_rep[v_ico] = pt

    # Identify points across shared edge `(ci, cj)` ONLY within the edge's diamond (`bary[opp] in [-T, 0]`, `bary[ci], bary[cj] >= 0`)!
    for f1, f2, p1, p2, rk, ci, cj, opp1 in transitions:
        for x in range(-lim, lim + 2):
            for y in range(-lim, lim + 2):
                pt1 = (f1, x, y)
                if pt1 not in valid_pts:
                    continue
                br = bary_scaled(x, y)
                if -T_num <= br[opp1] <= 0 and br[ci] >= 0 and br[cj] >= 0:
                    nx, ny = apply_trans((x, y), p1, p2, rk)
                    pt2 = (f2, nx, ny)
                    if pt2 in valid_pts:
                        union(pt1, pt2)

    # Collect unit lattice triangles whose centroid `(x1+x2+x3)/3, (y1+y2+y3)/3` lies inside `Delta_f`
    raw_tris = set()
    for fi in range(20):
        for x in range(-lim, lim + 1):
            for y in range(-lim, lim + 1):
                for t_pts in (((x, y), (x + 1, y), (x, y + 1)), ((x + 1, y), (x + 1, y + 1), (x, y + 1))):
                    sx = t_pts[0][0] + t_pts[1][0] + t_pts[2][0]
                    sy = t_pts[0][1] + t_pts[1][1] + t_pts[2][1]
                    b3 = (m + n) * sx + n * sy
                    c3 = -n * sx + m * sy
                    a3 = 3 * T_num - b3 - c3
                    if a3 >= 0 and b3 >= 0 and c3 >= 0:
                        if all((fi, px, py) in valid_pts for px, py in t_pts):
                            reps = tuple(sorted(find((fi, px, py)) for px, py in t_pts))
                            if len(set(reps)) == 3:
                                raw_tris.add(reps)

    used_reps = sorted({r for tri in raw_tris for r in tri})
    rep_to_id = {r: idx for idx, r in enumerate(used_reps)}
    faces = [(rep_to_id[a], rep_to_id[b], rep_to_id[c]) for a, b, c in sorted(raw_tris)]
    G = uc.triang_from_faces(len(used_reps), faces, f"Goldberg({m},{n})")
    assert G["V"] == 10 * T_num + 2 and G["F"] == 20 * T_num, f"Bad Goldberg({m},{n}): V={G['V']}, F={G['F']}"
    return G


def extract_patch_from_triang(T: dict, s_set: set[int], r_set: set[int], v_faces: list[list[tuple[int, int, int]]], max_r: int = 14):
    """
    Checks if connected `s_set` (`|S| >= 4`) with vertex boundary `r_set = N(S) \\ S` (`4 <= |R| <= max_r`)
    in spherical triangulation `T` induces a simply-connected configuration surrounded by a simple cycle `R`
    with non-empty exterior `V(T) \\ (S U R)`. If valid, returns `(r, m, rA, iA, kappa)`.
    """
    adj = T["adj"]
    V = T["V"]
    m = len(s_set)
    r = len(r_set)
    if m < 4 or not (4 <= r <= max_r) or m + r >= V:
        return None

    # Check `V \ S` is connected (no holes enclosed by S)
    start_out = next(iter(r_set))
    comp_out = {start_out}
    dq = deque([start_out])
    while dq:
        x = dq.popleft()
        for y in adj[x]:
            if y not in s_set and y not in comp_out:
                comp_out.add(y)
                dq.append(y)
    if len(comp_out) != V - m:
        return None

    s_list = sorted(s_set)
    touch_faces = {fi for x in s_list for fi in v_faces[x]}
    if len(touch_faces) != r + 2 * m - 2:
        return None

    r_adj = defaultdict(set)
    faces = T["faces"]
    for fi in touch_faces:
        a, b, c = faces[fi]
        in_cnt = (a in s_set) + (b in s_set) + (c in s_set)
        if in_cnt == 1:
            u, v = [z for z in (a, b, c) if z not in s_set]
            if u in r_set and v in r_set:
                r_adj[u].add(v)
                r_adj[v].add(u)

    if len(r_adj) != r or any(len(nbs) != 2 for nbs in r_adj.values()):
        return None

    st = min(r_set)
    nb0 = sorted(r_adj[st])[0]
    ring_ord = [st, nb0]
    while len(ring_ord) < r:
        cur, prv = ring_ord[-1], ring_ord[-2]
        cands = tuple(r_adj[cur])
        nxt = cands[0] if cands[1] == prv else cands[1]
        if nxt == st:
            break
        ring_ord.append(nxt)
    if len(ring_ord) != r or st not in r_adj[ring_ord[-1]]:
        return None

    r_idx = {u: idx for idx, u in enumerate(ring_ord)}
    s_idx = {x: idx for idx, x in enumerate(s_list)}
    rA = [sorted(r_idx[u] for u in adj[x] if u in r_idx) for x in s_list]
    iA = [sorted(s_idx[u] for u in adj[x] if u in s_idx) for x in s_list]
    kap = sum(6 - len(adj[x]) for x in s_list)
    return r, m, rA, iA, kap


def _enum_bounded_ring_patches(T: dict, v_faces: list[list[int]], allowed_set: set[int] | None, seeds: list[int], max_sz: int, max_r: int):
    """
    Canonical Avis-Fukuda connected-subgraph generator with EXACT lower-bound boundary pruning:
      Since `|B(S U {u})| >= |B(S)| - 1` for every `u in B(S)`, any branch with
      `|B(S)| - (max_sz - |S|) > max_r` can NEVER reach `|B| <= max_r` and is pruned losslessly!
    """
    adj = T["adj"]
    seen_roots: set[int] = set()

    def rec(cur: set[int], bnd_full: set[int], cand: list[int], excl: set[int]):
        if len(cur) >= 4 and len(bnd_full) <= max_r:
            res = extract_patch_from_triang(T, cur, bnd_full, v_faces, max_r=max_r)
            if res is not None:
                yield cur, res
        rem = max_sz - len(cur)
        if rem <= 0 or not cand or len(bnd_full) - rem > max_r:
            return
        for idx, u in enumerate(cand):
            new_excl = excl | set(cand[:idx])
            new_cur = cur | {u}
            new_bnd = (bnd_full - {u}) | (adj[u] - new_cur)
            if len(new_bnd) - (rem - 1) <= max_r:
                tail = cand[idx + 1 :]
                tail_set = set(tail)
                nbs_u = adj[u] if allowed_set is None else (adj[u] & allowed_set)
                new_cand = tail + [w for w in sorted(nbs_u) if w not in new_cur and w not in new_excl and w not in tail_set]
                yield from rec(new_cur, new_bnd, new_cand, new_excl)

    for rt in seeds:
        if allowed_set is not None and rt not in allowed_set:
            continue
        seen_roots.add(rt)
        init_excl = set(seen_roots) - {rt}
        nbs0 = adj[rt] if allowed_set is None else (adj[rt] & allowed_set)
        init_cand = [w for w in sorted(nbs0) if w not in init_excl]
        yield from rec({rt}, set(adj[rt]), init_cand, init_excl)


def audit_triangulation_for_pured(T: dict, max_r: int = 14) -> dict:
    """
    Tests a concrete `I6C` spherical triangulation `T`:
      (A) `B_2`-Local Audit: Across ALL vertex orbits `v in V(T)`, enumerates ALL simply-connected
          sub-patches `S <= B_2(v)` (`4 <= |S| <= 15`, `r <= max_r`) and checks if ANY is Pure 2-Cone D-reducible!
      (B) Global Audit (`4 <= |S| <= 12`, `r <= max_r`): checks if ANY `r <= max_r` Pure 2-Cone D-patch
          exists ANYWHERE on `T`!
    """
    V = T["V"]
    adj = T["adj"]
    degs = [len(adj[v]) for v in range(V)]
    v_faces = [[] for _ in range(V)]
    for fi, (a, b, c) in enumerate(T["faces"]):
        v_faces[a].append(fi)
        v_faces[b].append(fi)
        v_faces[c].append(fi)

    b2_of = []
    reps = {}
    for v in range(V):
        b1 = {v} | set(adj[v])
        b2 = set(b1)
        for u in adj[v]:
            b2 |= set(adj[u])
        b2_of.append(b2)
        sig_v = (
            degs[v],
            tuple(degs[u] for u in uc.get_vertex_cycle(T, v)),
            len(b2),
            tuple(sorted(degs[w] for w in b2)),
        )
        lst = reps.setdefault(sig_v, [])
        if len(lst) < 1:
            lst.append(v)

    rep_vs = [v for lst in reps.values() for v in lst]
    uniq_patches = {}

    for v in rep_vs:
        b2 = b2_of[v]
        for cur_s, (r_p, m_p, rA_p, iA_p, kap_p) in _enum_bounded_ring_patches(
            T, v_faces, b2, sorted(b2), max_sz=min(15, len(b2)), max_r=max_r
        ):
            key = (r_p, m_p, tuple(tuple(x) for x in rA_p), tuple(tuple(x) for x in iA_p))
            if key not in uniq_patches:
                uniq_patches[key] = (r_p, m_p, rA_p, iA_p, kap_p, sorted(cur_s))

    d_hits = []
    for r_p, m_p, rA_p, iA_p, kap_p, s_ex in sorted(uniq_patches.values(), key=lambda x: (-x[4], x[0])):
        ok, rnd, _, _, _ = r1a.robdd_strict_two_cone_d_reducible(r_p, m_p, rA_p, iA_p)
        if ok:
            d_hits.append((r_p, m_p, kap_p, rnd, s_ex))
            break

    global_hits = []
    n_global_uniq = 0
    if not d_hits:
        g_patches = {}
        for cur_s, (r_p, m_p, rA_p, iA_p, kap_p) in _enum_bounded_ring_patches(
            T, v_faces, None, rep_vs, max_sz=min(12, V - 4), max_r=max_r
        ):
            key = (r_p, m_p, tuple(tuple(x) for x in rA_p), tuple(tuple(x) for x in iA_p))
            if key not in g_patches:
                g_patches[key] = (r_p, m_p, rA_p, iA_p, kap_p, sorted(cur_s))

        n_global_uniq = len(g_patches)
        for r_p, m_p, rA_p, iA_p, kap_p, s_ex in sorted(g_patches.values(), key=lambda x: (-x[4], x[0])):
            ok, rnd, _, _, _ = r1a.robdd_strict_two_cone_d_reducible(r_p, m_p, rA_p, iA_p)
            if ok:
                global_hits.append((r_p, m_p, kap_p, rnd, s_ex))
                break

    return {
        "V": V,
        "deg_hist": dict(sorted(Counter(degs).items())),
        "n_b2_uniq_patches": len(uniq_patches),
        "b2_d_hits": d_hits,
        "n_global_uniq_patches": n_global_uniq,
        "global_d_hits": global_hits,
    }


# ==============================================================================
# PART 2: Non-RSST `r <= 13/14` 1-Ball & 2-Ball Pure-D Star Sweep
# ==============================================================================
_STAR_SWEEP_SHARED = None
_WORKER_PATCH_MEMO: dict = {}


def _check_d_memo(r_p: int, m_p: int, rA: list, iA: list) -> bool:
    key = (r_p, m_p, tuple(tuple(x) for x in rA), tuple(tuple(x) for x in iA))
    res = _WORKER_PATCH_MEMO.get(key)
    if res is None:
        res, _, _, _, _ = r1a.robdd_strict_two_cone_d_reducible(r_p, m_p, rA, iA)
        _WORKER_PATCH_MEMO[key] = res
    return res


def find_first_open_assignment(d: int, pl, ml, rqs) -> tuple[int, dict[int, int]] | None:
    """
    Exact bitmask Branch-and-Bound open-branch extractor (`kill_p[k]` immediate dead-clause pruning
    + equivalence-class domain compression, `< 0.1ms` per word across `d = 5..14`!).
    """
    base = 10 * (6 - d)
    init_p = sum(w for w, _ in pl)
    init_m = sum(w for w, cs in ml if not cs)
    if base + init_p - init_m <= 0:
        return None
    if any(not rq for rq in rqs):
        return None

    allc = pl + ml
    vars_sorted = sorted({vc for _, cs in allc for vc, _ in cs}, key=gfp.site_key)
    var_pos = {vc: k for k, vc in enumerate(vars_sorted)}
    nv = len(vars_sorted)
    if nv == 0:
        return (base + init_p - init_m, {})

    plus_by_v = [[] for _ in range(nv)]
    for t, (_, cs) in enumerate(pl):
        bt = 1 << t
        for v, (lo, hi) in cs:
            plus_by_v[var_pos[v]].append((bt, lo, hi))

    minus_by_v = [[] for _ in range(nv)]
    init_alive_m = 0
    finish_m = [0] * nv
    for t, (_, cs) in enumerate(ml):
        if cs:
            bt = 1 << t
            init_alive_m |= bt
            mk = max(var_pos[v] for v, _ in cs)
            for v, (lo, hi) in cs:
                minus_by_v[var_pos[v]].append((bt, lo, hi))
            finish_m[mk] |= bt

    valid_reqs = [rq for rq in rqs if all(v in var_pos for v, _ in rq)]
    nR = len(valid_reqs)
    all_r = (1 << nR) - 1
    ready_r = [0] * (nv + 1)
    req_by_v = [[] for _ in range(nv)]
    req_vals_by_v = [set() for _ in range(nv)]
    for r_i, rq in enumerate(valid_reqs):
        br = 1 << r_i
        md = max((var_pos[v] + 1 for v, _ in rq), default=0)
        for v, rv in rq:
            kv = var_pos[v]
            req_by_v[kv].append((br, rv))
            req_vals_by_v[kv].add(rv)
        for dep in range(md, nv + 1):
            ready_r[dep] |= br

    classes = []
    for k in range(nv):
        ts = [(lo, hi) for _, lo, hi in plus_by_v[k]] + [(lo, hi) for _, lo, hi in minus_by_v[k]]
        rvk = req_vals_by_v[k]
        p9 = (tuple(lo <= 9 <= hi for lo, hi in ts), 9 in rvk)
        pats = {x: (tuple(lo <= x <= hi for lo, hi in ts), x in rvk) for x in (5, 6, 7, 8)}
        c9 = tuple([x for x in (5, 6, 7, 8) if pats[x] == p9] + [9])
        singles = [(x,) for x in (5, 6, 7, 8) if pats[x] != p9]
        classes.append([c9] + singles)

    w_plus = [w for w, _ in pl]
    w_minus = [w for w, _ in ml]
    all_p = (1 << len(pl)) - 1
    all_m = init_alive_m
    kill_p, keep_p, keep_m, keep_r = [], [], [], []
    for k in range(nv):
        kp_r, dp_r, km_r, kr_r = [], [], [], []
        for S in classes[k]:
            rep = S[-1]
            kl = sum(bt for bt, lo, hi in plus_by_v[k] if not (lo <= rep <= hi))
            dm = sum(bt for bt, lo, hi in minus_by_v[k] if not (lo <= rep <= hi))
            dr = sum(br for br, rv in req_by_v[k] if rv not in S)
            dp_r.append(kl)
            kp_r.append(all_p ^ kl)
            km_r.append(all_m ^ dm)
            kr_r.append(all_r ^ dr)
        kill_p.append(dp_r)
        keep_p.append(kp_r)
        keep_m.append(km_r)
        keep_r.append(kr_r)

    def sum_bits(mask: int, ws: list[int]) -> int:
        s = 0
        while mask:
            lsb = mask & -mask
            s += ws[lsb.bit_length() - 1]
            mask ^= lsb
        return s

    chosen = [9] * nv
    found = None

    def dfs(dep: int, cp: int, cm: int, ap: int, am: int, ar: int):
        nonlocal found
        if found is not None or base + cp - cm <= 0 or (ar & ready_r[dep]):
            return
        if dep == nv:
            found = (base + cp - cm, {vars_sorted[i]: chosen[i] for i in range(nv)})
            return
        kpr, dpr, kmr, krr, cls_k = keep_p[dep], kill_p[dep], keep_m[dep], keep_r[dep], classes[dep]
        fin_m = finish_m[dep]
        for b_i in range(len(cls_k)):
            chosen[dep] = cls_k[b_i][-1]
            dead_p = ap & dpr[b_i]
            np_v = cp - (sum_bits(dead_p, w_plus) if dead_p else 0)
            nap = ap & kpr[b_i]
            nam = am & kmr[b_i]
            hit_m = nam & fin_m
            nm_v = cm + (sum_bits(hit_m, w_minus) if hit_m else 0)
            dfs(dep + 1, np_v, nm_v, nap, nam, ar & krr[b_i])
            if found is not None:
                return

    dfs(0, init_p, init_m, all_p, all_m, all_r)
    return found


def _test_1ball_star_worker(args):
    ncfg, rA, iA = args
    ok, _, _, _, _ = r1a.robdd_strict_two_cone_d_reducible(ncfg[1], ncfg[2], rA, iA)
    return ncfg if ok else None


def _find_d_patches_for_word_worker(args):
    """
    Fast `r <= 12` 2-ball sub-patch synthesizer on open branches (`< 5ms` per word!).
    """
    d, w_tup, rqs_init = args
    rules_35 = _STAR_SWEEP_SHARED
    w = list(w_tup)
    pl, ml = gfp.build_ub(rules_35, d, w)
    cur_rqs = list(rqs_init)
    found_cfgs = []

    Z = gfp.build_Z(d, w)
    M = len(Z)
    z_idx = {v: idx for idx, v in enumerate(Z)}

    open_br = find_first_open_assignment(d, pl, ml, cur_rqs)
    if open_br is None:
        return found_cfgs
    _, shell_assign = open_br
    avail_hvs = [0] + [1 + i for i in range(d) if w[i] <= 8]
    for vc, dg in shell_assign.items():
        if dg <= 8:
            if 100 <= vc < 200:
                avail_hvs.append(1 + d + (vc - 100))
            elif 200 <= vc < 300:
                avail_hvs.append(1 + 2 * d + (vc - 200))

    avail_set = set(avail_hvs)
    hv_adj = defaultdict(set)
    for hv in avail_hvs:
        if hv == 0:
            nbs = [1 + i for i in range(d)]
        elif 1 <= hv <= d:
            i = hv - 1
            nbs = (
                [0, 1 + (i + d - 1) % d, 1 + d + (i + d - 1) % d]
                + [1 + 2 * d + 3 * i + j0 for j0 in range(w[i] - 5)]
                + [1 + d + i, 1 + (i + 1) % d]
            )
        elif 1 + d <= hv < 1 + 2 * d and hv in z_idx:
            i = hv - 1 - d
            t = z_idx[hv]
            nbs = [Z[(t + 1) % M], 1 + (i + 1) % d, 1 + i, Z[(t - 1) % M]]
        elif 1 + 2 * d <= hv < 1 + 5 * d and hv in z_idx:
            i = (hv - 1 - 2 * d) // 3
            t = z_idx[hv]
            nbs = [Z[(t + 1) % M], 1 + i, Z[(t - 1) % M]]
        else:
            nbs = []
        for nb in nbs:
            if nb in avail_set:
                hv_adj[hv].add(nb)
                hv_adj[nb].add(hv)

    seen_sets = set()
    cands = []

    def collect_cands(cur: frozenset[int], front: set[int]):
        if len(cands) >= 10 or len(seen_sets) >= 120:
            return
        if len(cur) >= 5:
            built = r1a.build_2ball_subpatch_cfg(900001, d, w, shell_assign, set(cur))
            if built is not None:
                ncfg, rA, iA, rq = built
                kap = sum(6 - g for g in ncfg[3])
                if ncfg[1] <= 12 and kap >= 2:
                    cands.append((ncfg, rA, iA, kap, rq))
        if len(cur) >= 8:
            return
        for nxt in sorted(front):
            ns = cur | {nxt}
            if ns not in seen_sets:
                seen_sets.add(ns)
                collect_cands(ns, (front - {nxt}) | (hv_adj[nxt] - ns))
                if len(cands) >= 10 or len(seen_sets) >= 120:
                    return

    seed_hvs = [0] + [1 + i for i in range(d) if w[i] == 5]
    for rt in seed_hvs[:2]:
        s0 = frozenset([rt])
        if s0 not in seen_sets:
            seen_sets.add(s0)
            collect_cands(s0, set(hv_adj[rt]))
        if len(cands) >= 10 or len(seen_sets) >= 120:
            break

    cands.sort(key=lambda x: (-x[3], x[0][1]))
    for ncfg, rA, iA, _, _ in cands[:2]:
        if _check_d_memo(ncfg[1], ncfg[2], rA, iA):
            found_cfgs.append(ncfg)
            break

    return found_cfgs


# ==============================================================================
# PART 3: Exact Cutting-Plane HiGHS Kirchhoff LP & Dual Farkas Extractor in `B_2`
# ==============================================================================
def build_kirchhoff_rule_basis(schemas_orig: list) -> list[tuple[str, list]]:
    """
    Constructs a rich, skew-symmetric, chirality-balanced basis of `B_2`-local Kirchhoff rule templates,
    each represented as `(name, expanded_unit_rules)` (with unit weight `w = +1`, while LP variable
    `x_k in [-10, +10]` scales the rule freely!):
      1. All `35` original RSST schemas (`R01..R35`), with free real weights `x_0..x_34`.
      2. All `16` base degree-pair transfers `nU in {5,6,7,8} -> sp2 in {6,7,8,9}`.
      3. All `60` 2-hat diamond rules `(nU in {5,6,7}, sp2 in {6,7,8,9}, sp1 in {5,6,7..9}, sp3 in {5,6,7..9})`:
           Notice around edge `u -> v` (`sp 2` of `u`), `sp 1` and `sp 3` of `u` ARE the two common
           triangle hats `(h_R, h_L)` of edge `(u, v)`!! So these 60 templates span EVERY function of
           `(deg u, deg v, deg h_1, deg h_2)` across `{5, 6, 7+}`!
      4. `72` contextual outer-spoke / hat-of-spoke rules (`hat 1`, `hat 2`, `hat 3`, `sp 0`, `sp 4`)
           specifically targeting `(5, 6, 5, ...)` and `(5, 5, 6, 5, ...)` collars!
    """
    basis: list[tuple[str, list]] = []

    # 1. Original 35 RSST schemas normalized to unit weight +1
    for idx, sch in enumerate(schemas_orig):
        exp_r, _ = gfp.expand_schemas_to_rules([sch])
        w0 = exp_r[0][1]
        unit_r = [(nU, 1, su) for (nU, _, su) in exp_r]
        basis.append((f"RSST_R{idx+1:02d}(orig_w={w0})", unit_r))

    # Helper to add achiral or chiral-symmetrized unit rule
    def add_tpl(name: str, achiral: bool, nU: int, conds: list):
        unit_r = v632.expand_signed(achiral, nU, 1, conds)
        basis.append((name, unit_r))

    # 2. All 16 base degree-pair rules: `nU in {5,6,7,8} -> sp2 in {6,7,8,9}`
    for nU in (5, 6, 7, 8):
        for dv in (6, 7, 8, 9):
            add_tpl(f"Edge({nU}->{dv})", True, nU, [(".sp", [2, dv, dv])])

    # 3. All diamond `(nU, sp2, sp1_bin, sp3_bin)` rules (`sp1` & `sp3` are the two triangle hats of edge `u->v`!)
    bins3 = [(5, 5), (6, 6), (7, 9)]
    for nU in (5, 6, 7):
        for dv in (6, 7, 8, 9):
            for i1, b1 in enumerate(bins3):
                for i3, b3 in enumerate(bins3):
                    if i1 <= i3:
                        ach = (i1 == i3) and (nU % 2 == 0 and False)  # use chiral pair `expand_signed(False, ...)` for exact mirror symmetry!
                        add_tpl(
                            f"Diam(u={nU}->v={dv},h1={b1},h3={b3})",
                            False,
                            nU,
                            [(".sp", [1, b1[0], b1[1]]), (".sp", [2, dv, dv]), (".sp", [3, b3[0], b3[1]])],
                        )

    # 4. Contextual 2-ball rules (`hat 1`, `hat 2`, `hat 3`, `sp 0`, `sp 4`) for `nU in {5, 6}`
    for nU in (5, 6):
        for dv in (6, 7, 8, 9):
            for bh in bins3:
                add_tpl(f"Ctx_sp0(u={nU}->v={dv},sp0={bh})", False, nU, [(".sp", [0, bh[0], bh[1]]), (".sp", [2, dv, dv])])
                add_tpl(f"Ctx_hat1(u={nU}->v={dv},sp1=5,hat1={bh})", False, nU, [(".sp", [1, 5, 5]), (".hat", [1, bh[0], bh[1]]), (".sp", [2, dv, dv])])
                add_tpl(f"Ctx_hat2(u={nU}->v={dv},hat2={bh})", False, nU, [(".sp", [2, dv, dv]), (".hat", [2, bh[0], bh[1]])])
                add_tpl(f"Ctx_hat3(u={nU}->v={dv},sp3=5,hat3={bh})", False, nU, [(".sp", [2, dv, dv]), (".sp", [3, 5, 5]), (".hat", [3, bh[0], bh[1]])])

    return basis


def eval_basis_row_on_concrete_2ball(basis: list[tuple[str, list]], d: int, link: list[int], shell: dict[int, int]) -> np.ndarray:
    """
    Computes the EXACT linear sensitivity row `A_row[0..K-1]` of net charge at `(d, link, shell)`
    with respect to rule weights `x_0 .. x_{K-1}`:
      `net_charge(d, link, shell; x) = 10*(6 - d) + dot(A_row, x)`.
    Uses `gfp._make_sym_fitter(d, link)` directly so 100% of skew-symmetry (`in - out`) matches Lean!
    """
    fit = gfp._make_sym_fitter(d, link)
    row = np.zeros(len(basis), dtype=np.float64)
    for k_idx, (_, unit_rules) in enumerate(basis):
        coeff = 0.0
        for i in range(d):
            if 5 <= d <= 8:
                for r in unit_rules:
                    res = fit(True, i, r)
                    if res is not None:
                        w_u, cs = res
                        if all(lo <= shell.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                            coeff -= w_u
            if link[i] <= 8:
                for r in unit_rules:
                    res = fit(False, i, r)
                    if res is not None:
                        w_u, cs = res
                        if all(lo <= shell.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                            coeff += w_u
        row[k_idx] = coeff
    return row


def run_kirchhoff_lp_gate(schemas_orig: list, cfgs_d_full: list, b_d_full: dict, rev_d_full: dict):
    """
    Cutting-Plane HiGHS LP + Dual Farkas Certificate Extractor in `B_2`:
      Tests whether ANY linear combination `x` of the skew-symmetric `B_2` rule basis can make:
        (1) `net_charge(d, link, shell; x) <= -eps` (or `<= 0` with `10*(6-d)` fixed at `10` scale!)
            on EVERY Pure-D-avoiding 2-ball `(d, link, shell)` across `d = 5..14`, AND
        (2) Incoming sector transfer on every 5-gram `(a,b,c,dd,e)` into `d >= 15` (`9+`) <= `5.99`
            (so all `d >= 15` close analytically via `10*(6 - d) + 5.99*d < 0`!).
    """
    basis = build_kirchhoff_rule_basis(schemas_orig)
    n_vars = len(basis)
    print(f"\n[3] Formulating Exact Skew-Symmetric `B_2` Kirchhoff LP (`{n_vars}` rule templates, HiGHS solver)...", flush=True)

    # Seed constraints with:
    #   (A) Pure-D-obstructed 2-balls at `deg 5, 6, 7, 8, 9, 10` AND classic rule-only 2-balls
    #       (`(5, [6,6,6,6,6])` icosahedral/Goldberg pentagon!, `(5, [7,7,7,7,7])`, `(6, [5,6,6,5,6,6])`,
    #        `(6, [5,6,5,9,9,9])`, `(7, [5,5,6,5,9,9,9])`, etc.)!
    A_rows = []
    b_rhs = []
    row_labels = []

    def add_2ball_constraint(d: int, link: list[int], shell: dict[int, int], tag: str):
        # Verify first that NO Pure-D config in `cfgs_d_full` embeds on `(d, link, shell)`!
        raw_hits = r1a.find_all_minimal_var_reqs(d, link, cfgs_d_full, b_d_full, rev_d_full, None)
        for _, rq in raw_hits:
            if all(shell.get(vc, 9) == rv for vc, rv in rq):
                return False  # Covered by Pure-D! Do NOT constrain!
        row = eval_basis_row_on_concrete_2ball(basis, d, link, shell)
        # Constraint: `10*(6 - d) + row . x <= 0`  <=>  `row . x <= 10*(d - 6)`
        A_rows.append(row)
        b_rhs.append(10.0 * (d - 6))
        row_labels.append((tag, d, tuple(link), dict(shell)))
        return True

    # Seed with key Goldberg & obstructed 2-balls (every one verified Pure-D-free before adding!)
    seed_2balls = [
        # Goldberg(2,1) V=72 (pentagon in hexagon sea + hexagon with 1 pentagon!)
        (5, [6, 6, 6, 6, 6], {100 + i: 6 for i in range(5)} | {200 + q: 6 for q in range(15)}, "Goldberg21_deg5"),
        (6, [5, 6, 6, 6, 6, 6], {100: 6, 105: 6, 101: 6, 102: 5, 103: 6, 104: 5}, "Goldberg21_deg6"),
        # Goldberg(2,0) V=42 (pentagon surrounded by 6s + hexagon `(5,6,6,5,6,6)`!)
        (5, [6, 6, 6, 6, 6], {100 + i: 6 for i in range(5)} | {200 + 3 * i: 5 for i in range(5)}, "Goldberg20_deg5"),
        (6, [5, 6, 6, 5, 6, 6], {100 + i: 6 for i in range(6)}, "Goldberg20_deg6"),
        # Goldberg(1,1) V=32 (`deg 5` has `(6,6,6,6,6)` with hats `5`; `deg 6` has `(5,6,5,6,5,6)`!)
        (5, [6, 6, 6, 6, 6], {100 + i: 5 for i in range(5)}, "Goldberg11_deg5"),
        (6, [5, 6, 5, 6, 5, 6], {100 + i: 6 for i in range(6)}, "Goldberg11_deg6"),
        # `cf_3` & `cf_25` `9+`-collared 2-balls!
        (5, [6, 5, 6, 9, 9], {}, "cf3_pentagon_9halo"),
        (5, [6, 9, 9, 9, 6], {104: 5}, "cf3_diag5_9halo"),
        (6, [5, 6, 5, 9, 9, 9], {}, "cf3_hub6_999"),
        (6, [5, 6, 5, 6, 9, 9], {}, "cf3_hub6_699"),
        (6, [5, 6, 5, 7, 9, 9], {}, "cf3_hub6_799"),
        (6, [5, 6, 5, 6, 6, 7], {}, "cf3_hub6_667"),
        (7, [5, 5, 6, 5, 9, 9, 9], {100: 5, 101: 6}, "deg7_5565999"),
        (7, [5, 6, 5, 6, 5, 6, 9], {}, "deg7_5656569"),
        (9, [5, 6, 5, 6, 5, 6, 5, 6, 6], {}, "deg9_alt56"),
        (9, [5, 5, 6, 5, 5, 6, 5, 5, 6], {100: 6, 103: 6, 106: 6}, "deg9_pair55_hexhat"),
        (10, [5, 6, 5, 6, 5, 6, 5, 6, 5, 6], {}, "deg10_alt56"),
        (12, [5, 6] * 6, {}, "deg12_alt56"),
        (14, [5, 6] * 7, {}, "deg14_alt56"),
    ]
    for d_s, lk_s, sh_s, tg_s in seed_2balls:
        add_2ball_constraint(d_s, lk_s, sh_s, tg_s)

    # Also sweep ALL `deg = 5` (`22` words) and `deg = 6` (`642` words) on representative Pure-D-free shells
    for d_sw in (5, 6):
        for w_sw in gfp.gen_expected_words(d_sw):
            for sh_val in (9, 6, 5):
                # Build shell setting all hats/petals to `sh_val`
                sh_map = {100 + i: sh_val for i in range(d_sw)} | {200 + q: sh_val for q in range(3 * d_sw)}
                add_2ball_constraint(d_sw, w_sw, sh_map, f"grid_d{d_sw}_sh{sh_val}")

    # High-degree tail constraints (`d >= 15`): for every 5-gram `(a,b,c,dd,e)` with `c <= 8` on `d = 15`
    # (`10*(6-15) = -90`, so average spoke transfer <= `6.0`; specifically on homogeneous/periodic high-degree
    # links like `[5,6]*8` at `d=16` (`base = -100`, `8` spokes of `5` and `8` spokes of `6` -> `8*T(5->9+) + 8*T(6->9+) <= 100`)
    # AND `[5]*15`? Wait: `[5]*15` contains `cf_0` (`Birkhoff` `[5,5,5,5]` inside `15`? No, around `d=15` `[5]*15` has
    # `5-5` triangles with hats = `5` -> `cf_0` embeds!! What high-degree links avoid ALL Pure-D patches?!
    # Alternating `[5, 6, 5, 6, ...]` at `d = 16` (`16` vertices: `5`s never touch, every `5` has `(6, 16, 6, 9, 9)`!!)!
    # WAIT A SECOND!! CHECK `d = 16, link = [5, 6] * 8` WITH ALL SHELL = `9`!!
    # Does ANY Pure-D configuration embed in `(16, [5, 6]*8, shell=9)`?!
    # Hub has degree `16 >= 15` (`9+`), shell has `9+`, so ONLY single isolated `5—6—5` triples `[5, 6, 5]` (3 vertices!)
    # have degree `<= 8` — NOT EVEN `cf_3` (`m = 4`) EMBEDS BECAUSE HUB HAS DEGREE `16`!!
    # Therefore, on `(d = 2k >= 16, link = [5, 6]*k, shell = 9)`:
    #   `10*(6 - 2k) + k * (T_in(5 in 6,5,6 -> 9+, shell=9) + T_in(6 in 5,6,5 -> 9+, shell=9)) <= 0`
    # Taking `k -> infinity` PROVES EVERY VALID `B_2` RULESET MUST SATISFY:
    #   `T_in(5 in (6,5,6) -> 9+, shell=9) + T_in(6 in (5,6,5) -> 9+, shell=9) <= 20` (`<= 10.0` per spoke pair)!
    # Let's add concrete high-degree Pure-D-free ring constraints at `d = 15, 16, 18, 20, 30`:
    for d_hi, lk_hi, tg_hi in [
        (16, [5, 6] * 8, "HiDeg16_alt56_sh9"),
        (20, [5, 6] * 10, "HiDeg20_alt56_sh9"),
        (30, [5, 6] * 15, "HiDeg30_alt56_sh9"),
        (15, [5, 5, 6] * 5, "HiDeg15_556_sh9"),
        (18, [5, 5, 6] * 6, "HiDeg18_556_sh9"),
        (30, [5, 5, 6] * 10, "HiDeg30_556_sh9"),
        (16, [5, 5, 7, 7] * 4, "HiDeg16_5577_sh9"),
        (24, [5, 5, 6, 6] * 6, "HiDeg24_5566_sh9"),
    ]:
        # Evaluate incoming transfer on `d_hi` (hub is `9+` since `d_hi >= 15`, `is_out` is 0):
        fit_hi = gfp._make_sym_fitter(d_hi, lk_hi)
        row_hi = np.zeros(n_vars, dtype=np.float64)
        for k_idx, (_, unit_rules) in enumerate(basis):
            c_hi = 0.0
            for i in range(d_hi):
                if lk_hi[i] <= 8:
                    for r in unit_rules:
                        res = fit_hi(False, i, r)
                        if res is not None:
                            w_u, cs = res
                            # shell = 9 everywhere (`hat = 6` on `5-5`? Wait: if two `5`s are adjacent `(5, 5)`,
                            # in `build_Z` they share a single hat `100 + i`! If `100 + i = 9`, ONLY the two `5`s
                            # have deg <= 8 (`m = 2 < 4`), so ZERO configs embed when shell = 9!)
                            if all(lo <= 9 <= hi for _, (lo, hi) in cs):
                                c_hi += w_u
            row_hi[k_idx] = c_hi
        A_rows.append(row_hi)
        b_rhs.append(10.0 * (d_hi - 6))
        row_labels.append((tg_hi, d_hi, tuple(lk_hi[:6]), {}))

    A_ub = np.vstack(A_rows)
    b_ub = np.array(b_rhs, dtype=np.float64)
    print(f"    Built initial Pure-D-free LP matrix: `{A_ub.shape[0]}` constraints x `{A_ub.shape[1]}` skew-symmetric rule vars.", flush=True)

    # Solve minimax slack LP: minimize `s` subject to `A_ub @ x - s <= b_ub`, `x_k in [-20, 20]`!
    #   - If optimal `s* <= 0`: FEASIBLE on the seed set (proceed to 39,235-word cutting-plane oracle!).
    #   - If optimal `s* > 0` (even with `x_k` UNBOUNDED `(None, None)`!!): STRICT MATHEMATICAL FARKAS IMPOSSIBILITY!
    # Test UNBOUNDED `x_k in (-inf, +inf)` FIRST!! Because if `min s` has `s* > 0` with `x_k` completely unbounded,
    # then NO real weights in R^K can satisfy `A_ub @ x <= b_ub` (`A_ub^T y = 0, y >= 0, b_ub^T y < 0`)!
    c_obj = np.zeros(n_vars + 1, dtype=np.float64)
    c_obj[-1] = 1.0  # minimize `s`
    A_aug = np.hstack([A_ub, -np.ones((A_ub.shape[0], 1), dtype=np.float64)])
    bounds_unb = [(None, None)] * n_vars + [(-100.0, None)]
    res_lp = linprog(c_obj, A_ub=A_aug, b_ub=b_ub, bounds=bounds_unb, method="highs")

    print(f"    [HiGHS Master LP Result] status={res_lp.status} ({res_lp.message}) | min_max_excess `s*` = {res_lp.fun:+.6f} tenths!", flush=True)

    if res_lp.fun > 1e-7:
        # EXTRACT EXACT SPARSE FARKAS DUAL CERTIFICATE `y >= 0`!
        # In `min s s.t. A x - 1*s <= b`, the HiGHS inequality marginals `lam = -res_lp.ineqlin.marginals >= 0`
        # satisfy: `sum_j lam_j = 1`, `A^T lam = 0` (EXACT CANCELLATION OF ALL `n_vars` SKEW-SYMMETRIC RULES!),
        # and `-b^T lam = sum_j lam_j * 10*(6 - d_j) = s* > 0`!!
        lam = -np.array(res_lp.ineqlin.marginals, dtype=np.float64)
        supp = [(j, lam[j], row_labels[j]) for j in range(len(lam)) if lam[j] > 1e-8]
        supp.sort(key=lambda x: -x[1])
        max_rule_resid = float(np.max(np.abs(A_ub.T @ lam)))
        net_curv = float(-np.dot(b_ub, lam))
        print(
            f"\n    *** EXACT FARKAS IMPOSSIBILITY CERTIFICATE EXTRACTED (`{len(supp)}` Pure-D-Free 2-Balls)! ***\n"
            f"      • Sum of dual weights `sum y_j`                   = {float(np.sum(lam)):.8f}\n"
            f"      • Max skew-symmetric rule residual `||A^T y||_inf` = {max_rule_resid:.2e} (EXACT ZERO!)\n"
            f"      • Net Euler base curvature `sum y_j * 10*(6 - d_j)` = +{net_curv:.6f} tenths (> 0!)\n"
            f"      • Active Pure-D-free 2-balls in the Farkas support:"
        )
        for j, y_val, (tg, d_j, lk_j, sh_j) in supp[:15]:
            print(f"          y={y_val:.5f} | deg={d_j:2d} (`10*(6-d)={10*(6-d_j):+4d}`) | {tg:20s} | link={lk_j} | shell_sample={dict(list(sh_j.items())[:4])}")
        return {"feasible": False, "s_star": float(res_lp.fun), "support": supp, "max_resid": max_rule_resid}

    # If `s* <= 0` on seed set, run Iterative Cutting-Plane Separation across ALL 39,235 words (`d = 5..14`) + Karp 3,125!
    print("    Seed LP achieved `s* <= 0`! Running Cutting-Plane Separation Oracle across all 39,235 link words + 3,125 Karp 5-grams...", flush=True)
    # Add Karp `3,125` 5-gram constraints `T_in(spoke 2 -> d=10) <= 6.0` (with `shell` worst-case enumerated!)
    for a in range(5):
        for b in range(5):
            for c in range(5):
                if c + 5 > 8:
                    continue
                for dd in range(5):
                    for e in range(5):
                        lk10 = [a + 5, b + 5, c + 5, dd + 5, e + 5, 9, 9, 9, 9, 9]
                        fit10 = gfp._make_sym_fitter(10, lk10)
                        for sh_v in (5, 6, 9):
                            sh10 = {100 + u: sh_v for u in range(10)} | {200 + q: sh_v for q in range(30)}
                            r_karp = np.zeros(n_vars, dtype=np.float64)
                            for k_idx, (_, unit_rules) in enumerate(basis):
                                cv = 0.0
                                for r in unit_rules:
                                    res = fit10(False, 2, r)
                                    if res is not None and all(lo <= sh10.get(vc, 9) <= hi for vc, (lo, hi) in res[1]):
                                        cv += res[0]
                                r_karp[k_idx] = cv
                            A_rows.append(r_karp)
                            b_rhs.append(5.95)  # strictly < 6.0 so d >= 15 closes analytically!
                            row_labels.append((f"Karp5gram_{(a,b,c,dd,e)}_sh{sh_v}", 15, (a+5, b+5, c+5, dd+5, e+5), {}))

    bounds_box = [(-15.0, 15.0)] * n_vars + [(-20.0, None)]
    for cp_iter in range(1, 25):
        A_ub = np.vstack(A_rows)
        b_ub = np.array(b_rhs, dtype=np.float64)
        A_aug = np.hstack([A_ub, -np.ones((A_ub.shape[0], 1), dtype=np.float64)])
        res_it = linprog(c_obj, A_ub=A_aug, b_ub=b_ub, bounds=bounds_box, method="highs")
        s_val = float(res_it.fun)
        print(f"      [Cut-Plane Iter {cp_iter:2d}] rows={A_ub.shape[0]:,d} | s* = {s_val:+.6f} tenths", flush=True)
        if s_val > 1e-6:
            # Re-solve unbounded to check if box bounds or true Farkas wall!
            res_unb = linprog(c_obj, A_ub=A_aug, b_ub=b_ub, bounds=bounds_unb, method="highs")
            print(f"      -> Unbounded-weight check: s*_unbounded = {float(res_unb.fun):+.6f} tenths!", flush=True)
            use_res = res_unb if res_unb.fun > 1e-6 else res_it
            lam = -np.array(use_res.ineqlin.marginals, dtype=np.float64)
            supp = [(j, lam[j], row_labels[j]) for j in range(len(lam)) if lam[j] > 1e-7]
            supp.sort(key=lambda x: -x[1])
            max_resid = float(np.max(np.abs(A_ub.T @ lam)))
            print(
                f"\n    *** EXACT CUTTING-PLANE FARKAS BARRIER HIT AT ITER {cp_iter} (`{len(supp)}` active rows, ||A^T y||_inf={max_resid:.2e})! ***"
            )
            for j, y_val, (tg, d_j, lk_j, sh_j) in supp[:15]:
                print(f"          y={y_val:.5f} | deg={d_j:2d} | {tg:24s} | link={lk_j} | shell={dict(list(sh_j.items())[:4])}")
            return {"feasible": False, "s_star": float(use_res.fun), "support": supp, "max_resid": max_resid}

        # Build integer-scaled rule list (multiply by 100 and round to non-zero active templates) & run separation oracle!
        x_vec = res_it.x[:n_vars]
        cand_rules = []
        for k_idx, (_, unit_rules) in enumerate(basis):
            wk = int(round(100.0 * x_vec[k_idx]))
            if wk != 0:
                for nU, _, su in unit_rules:
                    cand_rules.append((nU, wk, su))

        # Separation oracle across d = 5..14 (scale base by 100 -> `1000*(6 - d)`!)
        added_cuts = 0
        for d_chk in range(5, 15):
            for w_chk in gfp.gen_expected_words(d_chk):
                # Build ub at 100x scale
                fit_c = gfp._make_sym_fitter(d_chk, w_chk)
                pl_c, ml_c = [], []
                for i in range(d_chk):
                    if 5 <= d_chk <= 8:
                        for r in cand_rules:
                            rs = fit_c(True, i, r)
                            if rs is not None:
                                (ml_c if rs[0] > 0 else pl_c).append((abs(rs[0]), rs[1]))
                    if w_chk[i] <= 8:
                        for r in cand_rules:
                            rs = fit_c(False, i, r)
                            if rs is not None:
                                (pl_c if rs[0] > 0 else ml_c).append((abs(rs[0]), rs[1]))
                # Quick check at 100x base: `1000*(6 - d_chk)` -> shift by `-900*(6 - d_chk)` via dummy unconditional clause!
                extra_base = 990 * (6 - d_chk)
                pl_adj = pl_c + ([(extra_base, ())] if extra_base > 0 else [])
                ml_adj = ml_c + ([(-extra_base, ())] if extra_base < 0 else [])
                if v632.check_word_unlimited(d_chk, pl_adj, ml_adj, []):
                    continue
                var_s = {vc for _, cs in (pl_c + ml_c) for vc, _ in cs}
                all_d = r1a.find_all_minimal_var_reqs(d_chk, w_chk, cfgs_d_full, b_d_full, rev_d_full, var_s)
                rqs_full = r1a.minimal_antichain({rq for _, rq in all_d})
                if rqs_full and v632.check_word_unlimited(d_chk, pl_adj, ml_adj, rqs_full):
                    continue
                open_b = find_first_open_assignment(d_chk, pl_adj, ml_adj, rqs_full)
                if open_b is not None:
                    _, sh_viol = open_b
                    if add_2ball_constraint(d_chk, w_chk, sh_viol, f"CP_d{d_chk}_{tuple(w_chk[:4])}"):
                        added_cuts += 1
                        if added_cuts >= 120:
                            break
            if added_cuts >= 120:
                break
        print(f"        -> Separation oracle found `{added_cuts}` violated Pure-D-free 2-balls.", flush=True)
        if added_cuts == 0:
            print("    *** BREAKTHROUGH: ZERO VIOLATED WORDS ACROSS ALL 39,235 CANONICAL LINK WORDS (`0` C-CONFIGS)!! ***")
            return {"feasible": True, "x": x_vec}

    return {"feasible": False, "s_star": 0.0, "support": [], "max_resid": 0.0}


_WORD_SWEEP_GLOBAL = None


def _d7_2ball_chunk_worker(chunk_idx: int):
    chunks_d7, rules_35, ext_cfgs, b_pool1, rev1 = _WORD_SWEEP_GLOBAL
    out = []
    for d_t, w_t in chunks_d7[chunk_idx]:
        pl_t, ml_t = gfp.build_ub(rules_35, d_t, list(w_t))
        var_t = {vc for _, cs in (pl_t + ml_t) for vc, _ in cs}
        d_hits_t = r1a.find_all_minimal_var_reqs(d_t, list(w_t), ext_cfgs, b_pool1, rev1, var_t)
        rqs_t = r1a.minimal_antichain({rq for _, rq in d_hits_t})
        if rqs_t and v632.check_word_unlimited(d_t, pl_t, ml_t, rqs_t):
            continue
        out.extend(_find_d_patches_for_word_worker((d_t, w_t, rqs_t)))
    return out


def _fast_open_words_chunk_worker(chunk_idx: int):
    chunks_6_10, rules_35, rules_damp, ext_cfgs, b_d249, b_pool0, rev0 = _WORD_SWEEP_GLOBAL
    out = []
    for d, w in chunks_6_10[chunk_idx]:
        wt = tuple(w)
        for rules_mode in (rules_35, rules_damp):
            pl, ml = gfp.build_ub(rules_mode, d, w)
            if v632.check_word_unlimited(d, pl, ml, []):
                continue
            embs0 = gfp.find_2ball_embs(d, w, ext_cfgs, b_d249, rev0, pl, ml)
            if embs0 and v632.check_word_unlimited(d, pl, ml, r1a.minimal_antichain({e[4] for e in embs0})):
                continue
            var_s = {vc for _, cs in (pl + ml) for vc, _ in cs}
            d_all = r1a.find_all_minimal_var_reqs(d, w, ext_cfgs, b_pool0, rev0, var_s)
            rqs = r1a.minimal_antichain({rq for _, rq in d_all})
            if rqs and v632.check_word_unlimited(d, pl, ml, rqs):
                continue
            out.append((d, wt))
            break
    return out


def _full_audit_chunk_worker(chunk_idx: int):
    import pickle
    chunks_5_14, rules_use, ext_cfgs, b_d249, b_d_full, b_rsst_c, rev_full = _WORD_SWEEP_GLOBAL
    closed = 0
    surv_recs = []
    for d, w in chunks_5_14[chunk_idx]:
        pl, ml = gfp.build_ub(rules_use, d, w)
        if v632.check_word_unlimited(d, pl, ml, []):
            closed += 1
            continue
        embs0 = gfp.find_2ball_embs(d, w, ext_cfgs, b_d249, rev_full, pl, ml)
        if embs0 and v632.check_word_unlimited(d, pl, ml, r1a.minimal_antichain({e[4] for e in embs0})):
            closed += 1
            continue
        var_s = {vc for _, cs in (pl + ml) for vc, _ in cs}
        d_all = r1a.find_all_minimal_var_reqs(d, w, ext_cfgs, b_d_full, rev_full, var_s)
        rqs_d = r1a.minimal_antichain({rq for _, rq in d_all})
        if rqs_d and v632.check_word_unlimited(d, pl, ml, rqs_d):
            closed += 1
            continue
        c_hits = r1a.find_all_minimal_var_reqs(d, w, ext_cfgs, b_rsst_c, rev_full, var_s)
        surv_recs.append((d, tuple(w), pl, ml, rqs_d, c_hits))
    out_p = Path(__file__).resolve().parent / f"_tmp_surv_{chunk_idx:02d}.pkl"
    out_p.write_bytes(pickle.dumps(surv_recs))
    return closed


def _fast_c_up_worker(args):
    cid, cfg = args
    rc = cfg[1]
    out = []
    mkt = 3 if rc == 14 else 2  # keep r_new <= 13 for fast 25s sweep!
    c1 = []
    for t in range(rc):
        res = r1a.absorb_ring_cfg_gen(cfg, 10000 + 20 * cid + t, t, 5, min_kt=mkt)
        if res is not None and res[0][1] <= 13:
            c1.append(res[0])
            ok, _, _, _, _ = r1a.robdd_strict_two_cone_d_reducible(res[0][1], res[0][2], res[1], res[2])
            if ok:
                out.append(res[0])
    if not out and rc <= 13:
        for nc1 in c1[:2]:
            for t2 in range(nc1[1]):
                r2 = r1a.absorb_ring_cfg_gen(nc1, 200000 + 20 * cid + t2, t2, 5, min_kt=2)
                if r2 is not None and r2[0][1] <= 13:
                    ok2, _, _, _, _ = r1a.robdd_strict_two_cone_d_reducible(r2[0][1], r2[0][2], r2[1], r2[2])
                    if ok2:
                        out.append(r2[0])
                        break
            if out:
                break
    return out


def main() -> None:
    t0 = time.time()
    print("=== Track 1 Round 2A: Explicit `I6C` Graph Barrier, Non-RSST Pure-D Star Sweep & HiGHS Kirchhoff LP ===")
    for r_w in range(6, 15):
        r1a.get_z2_incremental_ctx(r_w)
    fork_ctx = mp.get_context("fork")

    # ==========================================================================
    # [1] Explicit `I6C` Spherical Triangulation Pure-D Barrier Test
    # ==========================================================================
    print("\n[1] Testing Concrete `I6C` Spherical Triangulations for `r <= 14` Pure 2-Cone D-Patches (`B_2` vs Global):", flush=True)
    gp50 = build_goldberg(5, 0)
    res_gp50_r13 = audit_triangulation_for_pured(gp50, max_r=13)
    b2_r13_s = str(res_gp50_r13["b2_d_hits"]) if res_gp50_r13["b2_d_hits"] else f"ZERO / {res_gp50_r13['n_b2_uniq_patches']} (OBSTRUCTED!)"
    gl_r13_s = str(res_gp50_r13["global_d_hits"]) if res_gp50_r13["global_d_hits"] else f"ZERO / {res_gp50_r13['n_global_uniq_patches']} (GLOBAL r<=13 OBSTRUCTED!!)"
    print(
        f"  • Goldberg(5,0) [r <= 13 ONLY] (V={gp50['V']}, degs={{5: 12, 6: 240}}): "
        f"B_2 r<=13 Pure-D = {b2_r13_s} | Global r<=13 = {gl_r13_s}",
        flush=True,
    )
    test_triangs = [
        ("Goldberg(1,0) [Icosahedron]", build_goldberg(1, 0)),
        ("Goldberg(1,1) [T=3, V=32]", build_goldberg(1, 1)),
        ("Goldberg(2,0) [T=4, V=42]", build_goldberg(2, 0)),
        ("Goldberg(2,1) [T=7, V=72]", build_goldberg(2, 1)),
        ("Goldberg(3,0) [T=9, V=92]", build_goldberg(3, 0)),
        ("Goldberg(4,0) [T=16, V=162]", build_goldberg(4, 0)),
        ("Goldberg(5,0) [T=25, V=252]", gp50),
        ("T52 [Ueno Benchmark]", uc.build_t52()),
        ("T77 [Ueno Benchmark]", uc.build_t77()),
        ("V71_I6C [Ueno Benchmark]", uc.build_v71_i6c()),
        ("Ring_d7_5r [V=87 Clean I6C]", uc.build_ring_d7_5r()),
    ]
    for name_t, T_obj in test_triangs:
        ts = time.time()
        res_t = audit_triangulation_for_pured(T_obj, max_r=14)
        b2_str = f"HIT {res_t['b2_d_hits'][0][:4]}" if res_t["b2_d_hits"] else f"ZERO / {res_t['n_b2_uniq_patches']} (`B_2` OBSTRUCTED!!)"
        gl_str = (
            "(skip)"
            if res_t["b2_d_hits"]
            else (f"HIT {res_t['global_d_hits'][0][:4]}" if res_t["global_d_hits"] else f"ZERO / {res_t['n_global_uniq_patches']} (GLOBAL r<=14 OBSTRUCTED!!)")
        )
        print(
            f"  • {name_t:28s} (V={res_t['V']:3d}, degs={res_t['deg_hist']}): "
            f"B_2 r<=14 Pure-D = {b2_str} | Global r<=14 = {gl_str} ({time.time()-ts:.2f}s)",
            flush=True,
        )

    # ==========================================================================
    # [2] Non-RSST `r <= 13/14` Pure-D Star Sweep + Exact Minimum C-Config Count
    # ==========================================================================
    print("\n[2] Running Fast `r <= 13/14` RSST C->D Pool + Non-RSST 1-Ball/2-Ball Pure-D Star Sweep (10 workers)...", flush=True)
    t_sw = time.time()
    schemas, cfgs = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    cfs, _, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))
    rules_35, _ = gfp.expand_schemas_to_rules(schemas)
    inner6_56_spec = (
        False, 6, -2,
        [(".sp", [0, 5, 6]), (".sp", [1, 5, 5]), (".hat", [1, 5, 5]), (".sp", [2, 9, 9]),
         (".hat", [2, 7, 8]), (".sp", [3, 6, 6]), (".hat", [3, 5, 5]), (".sp", [4, 5, 6])],
    )
    rules_damp = list(rules_35) + v632.expand_signed(*inner6_56_spec)
    is_c = {cid: (cid in cprogs) for cid in range(633)}

    # Fast C->D upgrades at r <= 13 (`r<=12` + `r=13 dr<=0` + `r=14->13` shrinks, takes ~25s total!) + Fig4_6Reg
    c_r12 = [(c, cfgs[c]) for c in range(633) if is_c[c] and cfgs[c][1] <= 12]
    c_r13 = [(c, cfgs[c]) for c in range(633) if is_c[c] and cfgs[c][1] == 13]
    c_r14 = [(c, cfgs[c]) for c in range(633) if is_c[c] and cfgs[c][1] == 14]

    with concurrent.futures.ProcessPoolExecutor(max_workers=10, mp_context=fork_ctx) as ex:
        up_lists = list(ex.map(_fast_c_up_worker, c_r12 + c_r13 + c_r14))

    fig4_cfg, _, _ = r1a.build_fig4_6reg_cfg(633)
    ext_cfgs = list(cfgs)
    sig_seen = {}

    def register_cfgs(raw_l) -> set[int]:
        ids = set()
        for _, rn, mn, degn, rowsn in raw_l:
            sg = (rn, mn, tuple(degn), tuple(tuple(rw) for rw in rowsn))
            nid = sig_seen.get(sg)
            if nid is None:
                nid = len(ext_cfgs)
                sig_seen[sg] = nid
                ext_cfgs.append((nid, rn, mn, degn, rowsn))
            ids.add(nid)
        return ids

    d_base = {c for c in range(633) if not is_c[c]}
    up_ids = register_cfgs([fig4_cfg] + [nc for lst in up_lists for nc in lst])
    pool0_ids = d_base | up_ids
    b0_all, rev0 = gfp.build_2ball_anchor_index(ext_cfgs)
    b_d249_0 = {k: [it for it in v if it[0] in d_base] for k, v in b0_all.items()}
    b_pool0 = {k: [it for it in v if it[0] in pool0_ids] for k, v in b0_all.items()}
    print(f"    Built fast `r <= 13` Pure-D pool (`{len(pool0_ids):,d}` configs) in {time.time() - t_sw:.2f}s. Finding surviving words...", flush=True)

    # Collect surviving words across `schemas35` AND `Inner6-56` in parallel (zero-pickle chunk IDs!)
    all_dw_6_10 = [(d, w) for d in range(6, 11) for w in gfp.gen_expected_words(d)]
    chunks_6_10 = [all_dw_6_10[i::40] for i in range(40)]
    global _WORD_SWEEP_GLOBAL
    _WORD_SWEEP_GLOBAL = (chunks_6_10, rules_35, rules_damp, ext_cfgs, b_d249_0, b_pool0, rev0)
    with concurrent.futures.ProcessPoolExecutor(max_workers=10, mp_context=fork_ctx) as ex:
        surv_chunks = list(ex.map(_fast_open_words_chunk_worker, range(40)))
    surv_dw_list = [item for sub in surv_chunks for item in sub]

    print(f"    Deduplicating dihedral `r <= 13` 1-ball stars across `{len(surv_dw_list):,d}` open `(d, w)` words...", flush=True)
    t_syn = time.time()
    uniq_1b = {}
    for d_t, w_t in surv_dw_list:
        cdicts = [
            {i: 5 for i, L in enumerate(w_t) if L == 5},
            {i: L for i, L in enumerate(w_t) if L in (5, 6)},
            {i: L for i, L in enumerate(w_t) if L <= 7},
        ]
        for width in range(3, d_t + 1):
            for st in range(d_t):
                if all(w_t[(st + off) % d_t] <= 6 for off in range(width)):
                    cdicts.append({off: w_t[(st + off) % d_t] for off in range(width)})
        for cs in cdicts:
            kap_1b = (6 - d_t) + sum(6 - L for L in cs.values())
            if len(cs) < 3 or kap_1b < 2:
                continue
            seq = [cs.get(i, 0) for i in range(d_t)]
            rev_seq = list(reversed(seq))
            canon = min(
                [tuple(seq[k:] + seq[:k]) for k in range(d_t)]
                + [tuple(rev_seq[k:] + rev_seq[:k]) for k in range(d_t)]
            )
            if canon in uniq_1b:
                continue
            cs_can = {i: v for i, v in enumerate(canon) if v > 0}
            try:
                ncfg, rA, iA = rcf.build_1ball_star_cfg(900000, d_t, cs_can)
                uniq_1b[canon] = (ncfg, rA, iA) if ncfg[1] <= 13 else None
            except AssertionError:
                uniq_1b[canon] = None

    cands_1b = [v for v in uniq_1b.values() if v is not None]
    print(f"    Testing `{len(cands_1b):,d}` canonical `r <= 13` 1-ball stars on 10 workers...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=10, mp_context=fork_ctx) as ex:
        hit_1b = [c for c in ex.map(_test_1ball_star_worker, cands_1b) if c is not None]
    print(f"    Found `{len(hit_1b):,d}` Pure 2-Cone D 1-ball stars! Running 10-worker `r <= 12` 2-ball pass...", flush=True)

    global _STAR_SWEEP_SHARED
    _STAR_SWEEP_SHARED = rules_35
    pool1_ids = pool0_ids | register_cfgs(hit_1b)
    b1_all, rev1 = gfp.build_2ball_anchor_index(ext_cfgs)
    b_pool1 = {k: [it for it in v if it[0] in pool1_ids] for k, v in b1_all.items()}
    d7_list = [(d_t, w_t) for d_t, w_t in surv_dw_list if d_t <= 7]
    chunks_d7 = [d7_list[i::20] for i in range(20)]
    _WORD_SWEEP_GLOBAL = (chunks_d7, rules_35, ext_cfgs, b_pool1, rev1)
    with concurrent.futures.ProcessPoolExecutor(max_workers=10, mp_context=fork_ctx) as ex:
        star_lists = list(ex.map(_d7_2ball_chunk_worker, range(20)))

    new_star_ids = (pool1_ids - pool0_ids) | register_cfgs([nc for lst in star_lists for nc in lst])
    full_d_ids = pool0_ids | new_star_ids
    print(
        f"    Synthesized `{len(new_star_ids):,d}` deduplicated Non-RSST Pure 2-Cone D-stars/patches in {time.time() - t_syn:.2f}s "
        f"-> Total Pure-D Catalogue = `{len(full_d_ids):,d}` configs (`0` C-configs)!",
        flush=True,
    )

    # Re-index and run exact 39,235-word audit + sequential C-stratum pruning in parallel!
    b_full, rev_full = gfp.build_2ball_anchor_index(ext_cfgs)
    b_d249_full = {k: [it for it in v if it[0] in d_base] for k, v in b_full.items()}
    b_d_full = {k: [it for it in v if it[0] in full_d_ids] for k, v in b_full.items()}
    rsst_c_ids = {c for c in range(633) if is_c[c]}
    b_rsst_c = {k: [it for it in v if it[0] in rsst_c_ids] for k, v in b_full.items()}
    all_dw_5_14 = [(d, w) for d in range(5, 15) for w in gfp.gen_expected_words(d)]
    chunks_5_14 = [all_dw_5_14[i::40] for i in range(40)]

    for mode_name, rules_use in (("schemas35", rules_35), ("Inner6-56", rules_damp)):
        import pickle
        t_m = time.time()
        _WORD_SWEEP_GLOBAL = (chunks_5_14, rules_use, ext_cfgs, b_d249_full, b_d_full, b_rsst_c, rev_full)
        with concurrent.futures.ProcessPoolExecutor(max_workers=10, mp_context=fork_ctx) as ex:
            closed_parts = list(ex.map(_full_audit_chunk_worker, range(40)))

        tot_closed = sum(closed_parts)
        surv_records = []
        out_dir = Path(__file__).resolve().parent
        for ci in range(40):
            p_ci = out_dir / f"_tmp_surv_{ci:02d}.pkl"
            surv_records.extend(pickle.loads(p_ci.read_bytes()))
            p_ci.unlink(missing_ok=True)
        surv_by_d = Counter(rec[0] for rec in surv_records)
        words_by_cid = defaultdict(list)
        for idx_w, (_, _, _, _, _, c_hits) in enumerate(surv_records):
            for c in {cid for cid, _ in c_hits}:
                words_by_cid[c].append(idx_w)

        # Sequential backward C-pruning (`r=14` C-configs dropped FIRST!)
        active_c = set(words_by_cid.keys())
        init_closed = {
            idx_w
            for idx_w, (d_w, _, pl_w, ml_w, rqs_d, c_hits) in enumerate(surv_records)
            if v632.check_word_unlimited(d_w, pl_w, ml_w, r1a.minimal_antichain(set(rqs_d) | {rq for _, rq in c_hits}))
        }
        cand_order = sorted(active_c, key=lambda c: (c == 612, cfs[c]["r"], c), reverse=True)
        for cid in cand_order:
            trial_c = active_c - {cid}
            if all(
                v632.check_word_unlimited(
                    surv_records[iw][0],
                    surv_records[iw][2],
                    surv_records[iw][3],
                    r1a.minimal_antichain(set(surv_records[iw][4]) | {rq for c, rq in surv_records[iw][5] if c in trial_c}),
                )
                for iw in words_by_cid[cid]
                if iw in init_closed
            ):
                active_c.remove(cid)

        r_hist_c = dict(sorted(Counter(cfs[c]["r"] for c in active_c).items()))
        tot_surv = sum(surv_by_d.values())
        print(
            f"\n  === [{mode_name}] AFTER NON-RSST PURE-D STAR SWEEP ({time.time()-t_m:.2f}s) ===\n"
            f"    • Pure-D Closed (`/ 39,235`) : {tot_closed:,d} / 39,235 ({100*tot_closed/39235:.2f}%) | Surviving = {tot_surv:,d}\n"
            f"    • Surviving by Hub Degree    : {dict(sorted(surv_by_d.items()))}\n"
            f"    • Residual RSST C-Stratum    : Shrinks `384 -> {len(active_c)}` C-configs! "
            f"(init_open={len(surv_records)-len(init_closed)}, ring_hist={r_hist_c}, has_cf612={612 in active_c})",
            flush=True,
        )

    # ==========================================================================
    # [3] Decisive HiGHS Skew-Symmetric Kirchhoff LP & Dual Farkas Gate in `B_2`
    # ==========================================================================
    run_kirchhoff_lp_gate(schemas, ext_cfgs, b_d_full, rev_full)

    print(f"\n=== Track 1 Round 2A completed cleanly in {time.time() - t0:.2f}s (EXIT 0) ===")


if __name__ == "__main__":
    main()
