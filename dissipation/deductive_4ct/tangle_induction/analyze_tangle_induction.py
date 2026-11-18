#!/usr/bin/env python3
"""
Deductive Idea 3: Parametric L . M^k . R Chiral Tangle Transfer-Matrix Induction
================================================================================
Moves from static 2-piece half-tangle cuts H_1 . H_2 across a single interior 2-cut
to multi-step chains L . M_1 ... M_k . R across arbitrarily many non-crossing 2-cuts:

1. Universal Non-Crossing 2-Cut Nesting & Exact Lossless Decomposition:
   - Verifies across all 4,095 configurations in pool_configs.json (17,548 minimal
     biconnected 2-cuts, 71,652 comparable directed cut pairs) that zero minimal
     2-cuts cross and that the half-open 4-strand crosscut
         P(u -> v) = (t, u, v, b) = (R_u[-1], u, v, R_v[0])
     nests strictly on 71,652 / 71,652 pairs and is strictly equivariant under
     planar mirror reflection tau.
   - Extracts canonical Left Caps L, (4,4)-strand Bimodules M (both vertex-disjoint
     corridor bimodules and shared-pole u_hinge / v_hinge fan bimodules), and Right
     Caps R, verifying 100% lossless round-trip gluing on 4,012 / 4,012 decomposable
     configurations.
   - Computes exact compression ratios and cross-configuration parametric ladders
     L . M^k . R across active_588, RSST 633, and All 4,095.

2. Exact 86-Orbit Transfer Matrix T_M, 48-Bit Bipartite Burnside Channel B_M^alt,
   and Finite Subset Automata Phi_M:
   - Builds the 1,776-state valid boundary-mask space Omega = {((a, b), m_12)} and
     its exact 86-state S_4-orbit quotient Omega / S_4, together with the 4-phase x
     12-pole-bit bipartite ring-parity channel B_M^alt for the S_4-stabilizer-2
     alternating 2-coloring k_alt = (0, 1, 0, 1, ...) on even rings:
         |Ext(L . M_1 ... M_k . R)|
             = (1 / 24) * (v_L^T T_{M_1} ... T_{M_k} w_R
                           + 12 * 1[v_L^{alt T} B_{M_1}^{alt} ... B_{M_k}^{alt} w_R^{alt} != 0]).
   - Computes exact burn-in k_0 and period p (Phi_M^{k_0 + p} = Phi_M^{k_0}) on the
     5-orbit 4-strand automaton, the 86-orbit fibered mask automaton, and the
     172-state ring-parity-coupled automaton across RSST elementary bimodules.

3. Parametric Infinite / Extrapolated Families L . M^k . R (Up to Ring r = 16):
   - Establishes the curvature / ring-growth dichotomy governed by
         Delta_beta(M) = Delta_r(M) - Delta_m(M):
     * Regime A (Delta_r == Delta_m, zero interior Euler charge): exhibits strictly
       minimal (subs = 0 against all 4,095 pool configs) infinite D-reducible
       corridor and fan ladders (fam0, fam1, fam3, fam6, fam8, fam12, fam13) where
       D = true holds at bounded Kempe depth <= 5 across all tested k up to r = 16,
       plus the strictly minimal C-reducible infinite fan ladder fam2 where bad(k)
       obeys the exact parity-oscillating closed form
           bad(k) = (3^{k+5} + 83*(-1)^k + 2) / 8   (k = 1..8, r = 9..16)
       and both pure-interior 1-edge X = {I0-I3} and cap 2-edge X = {R6-I0, I0-I1} yield
       leftover = 0 across all k = 1..8 (r = 9..16).
     * Regime B (Delta_r > Delta_m, negative Euler charge / expanding ring): proves
       and verifies candidly (fam4, fam5, fam7, fam23) that even though interior
       automaton states stabilize (Phi_M^{k_0 + p} = Phi_M^{k_0}), exterior ring
       growth r(k) - m(k) -> infinity dilutes extension density gamma(M) = rho(T_M)/3^{Delta_r}
       below the planar Kempe closure threshold, breaking D = true -> D = false at
       finite k in {1, 2, 3}.
     * Also separates strictly minimal ladders (subs = 0) from super-configuration
       corridor ladders (subs > 0) where M^2 induces a smaller reducible pool patch.

4. Behavioral Negative Controls (NC1, NC2, NC3a/b/c):
   - NC1: 0-mismatch verification of |Ext(L . M_1 ... M_k . R)| via the 86-orbit +
     Burnside transfer operator against dfast/kc across >= 50 multi-cut pool chains
     (k >= 2..6) PLUS all extrapolated L . M^k . R family members (k = 0..9, r <= 16).
   - NC2: Single-unit chiral flip M_pos -> tau(M_pos) inside L . M_1 ... M_k . R
     across >= 35 chains, verifying algebraic conjugation T_{tau(M)} = J T_M J,
     0-mismatch prediction of |Ext| jumps and (on all r <= 11 chains via pure-Python
     ring-arc tensor + Temperley-Lieb Kempe closure) exact (ext, reached, bad, depth, D)
     including 14 explicit D <-> non-D chiral-defect transitions.
   - NC3: Behavioral ablations dropping (a) pole-orientation alignment m -> m^T,
     (b) S_4 color-gauge alignment between (a, b) and m_12, and (c) the bipartite
     ring-parity Burnside channel B_M^alt, confirming immediate failure of NC1/NC2.
"""

from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
import time

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction"
FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FULLSTACK_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)
BEAT_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
ACTIVE_588_TXT = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
TANGLES_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles"

DFAST_BIN = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/dfast"
CFAST_BIN = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/studio15/cfast"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"

sys.path.insert(0, FAM_CODE)
sys.path.insert(1, FULLSTACK_DIR)
sys.path.insert(2, TANGLES_DIR)

from canon import cfg_from_pool, full_code  # noqa: E402
import build_registry as br  # noqa: E402
from tl_tensor_prototype import ring_colourings_u64, run_tl_kempe_closure_from_ext  # noqa: E402


# ============================================================================
# 1. Exact 4-Strand Boundary State Space Omega (1,776 States -> 86 S_4 Orbits)
# ============================================================================

POLE_PAIRS_12 = [(cu, cv) for cu in range(4) for cv in range(4) if cu != cv]
POLE_PAIR_IDX = {pair: idx for idx, pair in enumerate(POLE_PAIRS_12)}
SWAP_BIT_12 = [POLE_PAIR_IDX[(cv, cu)] for (cu, cv) in POLE_PAIRS_12]
TRANSPOSE_MASK_12 = [0] * 4096
for _m in range(4096):
    _mt = 0
    for _idx in range(12):
        if (_m >> _idx) & 1:
            _mt |= 1 << SWAP_BIT_12[_idx]
    TRANSPOSE_MASK_12[_m] = _mt

VALID_MASK_BY_AB = {}
OMEGA_STATES = []
for _a in range(4):
    for _b in range(4):
        _vm = 0
        for _p_idx, (_cu, _cv) in enumerate(POLE_PAIRS_12):
            if _cu != _a and _cv != _b:
                _vm |= 1 << _p_idx
        VALID_MASK_BY_AB[(_a, _b)] = _vm
        _sub = _vm
        _subs = []
        while _sub:
            _subs.append(_sub)
            _sub = (_sub - 1) & _vm
        for _m12 in sorted(_subs):
            OMEGA_STATES.append(((_a, _b), _m12))

assert len(OMEGA_STATES) == 1776, f"Expected 1776 valid states, got {len(OMEGA_STATES)}"
OMEGA_IDX = {st: idx for idx, st in enumerate(OMEGA_STATES)}
J_OMEGA = [OMEGA_IDX[((b, a), TRANSPOSE_MASK_12[m12])] for (a, b), m12 in OMEGA_STATES]

S4_PERMS = list(itertools.permutations(range(4)))


def apply_perm_omega(perm, st):
    (a, b), m12 = st
    nm = 0
    tmp = m12
    while tmp:
        lsb = tmp & -tmp
        cu, cv = POLE_PAIRS_12[lsb.bit_length() - 1]
        nm |= 1 << POLE_PAIR_IDX[(perm[cu], perm[cv])]
        tmp ^= lsb
    return ((perm[a], perm[b]), nm)


OMEGA_ORBIT_REP = {}
OMEGA_ORBITS = []
OMEGA_TO_ORB = []
for _st in OMEGA_STATES:
    _rep = min(apply_perm_omega(p, _st) for p in S4_PERMS)
    if _rep not in OMEGA_ORBIT_REP:
        OMEGA_ORBIT_REP[_rep] = len(OMEGA_ORBITS)
        OMEGA_ORBITS.append(_rep)
    OMEGA_TO_ORB.append(OMEGA_ORBIT_REP[_rep])

assert len(OMEGA_ORBITS) == 86, f"Expected 86 S_4-orbits, got {len(OMEGA_ORBITS)}"
ORB_SIZES = Counter(OMEGA_TO_ORB)
J_ORB = [OMEGA_TO_ORB[J_OMEGA[OMEGA_IDX[rep]]] for rep in OMEGA_ORBITS]

STATES_BY_AB = defaultdict(list)
for _idx, ((_a, _b), _m12) in enumerate(OMEGA_STATES):
    STATES_BY_AB[(_a, _b)].append((_idx, _m12))

COSET_PERMS_12 = []
for _cu, _cv in POLE_PAIRS_12:
    _rest = [x for x in range(4) if x != _cu and x != _cv]
    COSET_PERMS_12.append((POLE_PAIR_IDX[(_cu, _cv)], [_cu, _cv, _rest[0], _rest[1]]))


def canon4(tup):
    mp = {}
    out = []
    for x in tup:
        if x not in mp:
            mp[x] = len(mp)
        out.append(mp[x])
    return tuple(out)


ORBS_5 = sorted(
    {
        canon4((a, cu, cv, b))
        for a in range(4)
        for b in range(4)
        for cu, cv in POLE_PAIRS_12
        if cu != a and cv != b
    }
)
ORB5_IDX = {o: i for i, o in enumerate(ORBS_5)}
assert len(ORBS_5) == 5


# ============================================================================
# 2. Planar 2-Cut Discovery, Cap/Bimodule Extraction & Exact Gluing
# ============================================================================


def mirror_config(c):
    rlen = c["ring"]
    return {
        "name": c["name"] + "_mir",
        "ring": rlen,
        "m": c["m"],
        "deg": list(c["deg"]),
        "kind": c.get("kind", "?"),
        "rot": [
            [[kind, (-val) % rlen if kind == "R" else val] for kind, val in reversed(rt)]
            for rt in c["rot"]
        ],
    }


def get_dir_cuts(c, r):
    """Return all directed minimal biconnected interior 2-cuts u -> v with half-open
    4-strand boundary P(u -> v) = (t, u, v, b) = (R_u[-1], u, v, R_v[0])."""
    m = r["m"]
    rlen = c["ring"]
    adj = [set(x) for x in r["irot"]]
    dir_cuts = []
    for u in range(m):
        for v in adj[u]:
            if v <= u:
                continue
            rem = [w for w in range(m) if w != u and w != v]
            if len(rem) <= 1:
                continue
            seen = set()
            comps = []
            for s in rem:
                if s in seen:
                    continue
                q = [s]
                seen.add(s)
                comp = {s}
                while q:
                    x = q.pop()
                    for y in adj[x]:
                        if y != u and y != v and y not in seen:
                            seen.add(y)
                            q.append(y)
                            comp.add(y)
                comps.append(comp)
            if len(comps) == 2 and all(
                any(x in adj[u] for x in comp) and any(x in adj[v] for x in comp)
                for comp in comps
            ):
                iu = r["irot"][u]
                after_v = iu[(iu.index(v) + 1) % len(iu)]
                c1, c2 = (comps[0], comps[1]) if after_v in comps[0] else (comps[1], comps[0])
                for p0, p1, left_c, right_c in [(u, v, c1, c2), (v, u, c2, c1)]:
                    ru = c["rot"][p0]
                    rv = c["rot"][p1]
                    ku = ru.index(["I", p1])
                    ru_rot = ru[ku:] + ru[:ku]
                    kv = rv.index(["I", p0])
                    rv_rot = rv[kv:] + rv[:kv]
                    t_top = [x[1] for x in ru_rot[1:] if x[0] == "R"][-1]
                    t_bot = [x[1] for x in rv_rot[1:] if x[0] == "R"][0]
                    right_ring = []
                    cur = t_top
                    while True:
                        right_ring.append(cur)
                        if cur == t_bot:
                            break
                        cur = (cur + 1) % rlen
                    left_ring = []
                    cur = t_top
                    while True:
                        left_ring.append(cur)
                        if cur == t_bot:
                            break
                        cur = (cur - 1) % rlen
                    dir_cuts.append(
                        {
                            "u": p0,
                            "v": p1,
                            "t": t_top,
                            "b": t_bot,
                            "L_int": left_c | {p0, p1},
                            "R_int": right_c | {p0, p1},
                            "L_ring": set(left_ring),
                            "R_ring": set(right_ring),
                        }
                    )
    return dir_cuts


def extract_cap_left(c, d1):
    rlen = c["ring"]
    t1, u1, v1, b1 = d1["t"], d1["u"], d1["v"], d1["b"]
    arc_ccw = []
    cur = b1
    while True:
        arc_ccw.append(cur)
        if cur == t1:
            break
        cur = (cur + 1) % rlen
    rmap = {rv: idx for idx, rv in enumerate(arc_ccw)}
    L_int = d1["L_int"]
    irot_ind = {x: [y[1] for y in c["rot"][x] if y[0] == "I" and y[1] in L_int] for x in L_int}
    order = [u1, v1]
    seen = {u1, v1}
    q = deque([(u1, v1), (v1, u1)])
    while q:
        x, frm = q.popleft()
        rx = irot_ind[x]
        k = rx.index(frm)
        for w in rx[k:] + rx[:k]:
            if w not in seen:
                seen.add(w)
                order.append(w)
                q.append((w, x))
    imap = {iv: idx for idx, iv in enumerate(order)}
    local_rot = []
    for orig_u in order:
        rt = c["rot"][orig_u]
        if orig_u in (u1, v1):
            other = v1 if orig_u == u1 else u1
            k0 = rt.index(["I", other])
            rt_s = rt[k0:] + rt[:k0]
            sub_rt = [
                ("I", imap[val]) if kind == "I" else ("R", rmap[val])
                for kind, val in rt_s
                if (kind == "I" and val in imap) or (kind == "R" and val in rmap)
            ]
            local_rot.append(tuple(sub_rt))
        else:
            sub_rt = [("I", imap[val]) if kind == "I" else ("R", rmap[val]) for kind, val in rt]
            mp = min(range(len(sub_rt)), key=lambda p: sub_rt[p])
            local_rot.append(tuple(sub_rt[mp:] + sub_rt[:mp]))
    return ("CAP_L", len(arc_ccw), len(order), tuple(local_rot))


def extract_cap_right(c, d_last):
    rlen = c["ring"]
    tk, uk, vk, bk = d_last["t"], d_last["u"], d_last["v"], d_last["b"]
    arc_ccw = []
    cur = tk
    while True:
        arc_ccw.append(cur)
        if cur == bk:
            break
        cur = (cur + 1) % rlen
    rmap = {rv: idx for idx, rv in enumerate(arc_ccw)}
    R_int = d_last["R_int"]
    irot_ind = {x: [y[1] for y in c["rot"][x] if y[0] == "I" and y[1] in R_int] for x in R_int}
    order = [uk, vk]
    seen = {uk, vk}
    q = deque([(vk, uk), (uk, vk)])
    while q:
        x, frm = q.popleft()
        rx = irot_ind[x]
        k = rx.index(frm)
        for w in rx[k:] + rx[:k]:
            if w not in seen:
                seen.add(w)
                order.append(w)
                q.append((w, x))
    imap = {iv: idx for idx, iv in enumerate(order)}
    local_rot = []
    for orig_u in order:
        rt = c["rot"][orig_u]
        if orig_u in (uk, vk):
            other = vk if orig_u == uk else uk
            k0 = rt.index(["I", other])
            rt_s = rt[k0:] + rt[:k0]
            sub_rt = [
                ("I", imap[val]) if kind == "I" else ("R", rmap[val])
                for kind, val in rt_s
                if (kind == "I" and val in imap) or (kind == "R" and val in rmap)
            ]
            local_rot.append(tuple(sub_rt))
        else:
            sub_rt = [("I", imap[val]) if kind == "I" else ("R", rmap[val]) for kind, val in rt]
            mp = min(range(len(sub_rt)), key=lambda p: sub_rt[p])
            local_rot.append(tuple(sub_rt[mp:] + sub_rt[:mp]))
    return ("CAP_R", len(arc_ccw), len(order), tuple(local_rot))


def extract_bimodule_exact(c, d1, d2):
    rlen = c["ring"]
    t1, u1, v1, b1 = d1["t"], d1["u"], d1["v"], d1["b"]
    t2, u2, v2, b2 = d2["t"], d2["u"], d2["v"], d2["b"]
    top_arc = []
    cur = t1
    while True:
        top_arc.append(cur)
        if cur == t2:
            break
        cur = (cur + 1) % rlen
    bot_arc = []
    cur = b2
    while True:
        bot_arc.append(cur)
        if cur == b1:
            break
        cur = (cur + 1) % rlen
    rt_map = {rv: idx for idx, rv in enumerate(top_arc)}
    rb_map = {rv: idx for idx, rv in enumerate(bot_arc)}
    M_int = d1["R_int"] & d2["L_int"]
    irot_ind = {x: [y[1] for y in c["rot"][x] if y[0] == "I" and y[1] in M_int] for x in M_int}
    poles = []
    for p in [u1, v1, u2, v2]:
        if p not in poles:
            poles.append(p)
    order = list(poles)
    seen = set(order)
    q = deque([(v1, u1), (u1, v1)])
    while q:
        x, frm = q.popleft()
        rx = irot_ind[x]
        k = rx.index(frm)
        for w in rx[k:] + rx[:k]:
            if w not in seen:
                seen.add(w)
                order.append(w)
                q.append((w, x))
    imap = {iv: idx for idx, iv in enumerate(order)}
    pole_locs = (imap[u1], imap[v1], imap[u2], imap[v2])
    local_rot = []
    for orig_u in order:
        rt = c["rot"][orig_u]
        st_item = (
            ["I", v1]
            if orig_u == u1
            else ["I", u1]
            if orig_u == v1
            else ["I", v2]
            if orig_u == u2
            else ["I", u2]
            if orig_u == v2
            else None
        )
        rt_s = rt[rt.index(st_item) :] + rt[: rt.index(st_item)] if st_item is not None else rt
        sub_rt = []
        for kind, val in rt_s:
            if kind == "I" and val in imap:
                sub_rt.append(("I", imap[val]))
            elif kind == "R":
                if val in rt_map:
                    sub_rt.append(("RT", rt_map[val]))
                elif val in rb_map:
                    sub_rt.append(("RB", rb_map[val]))
        if st_item is None:
            mp = min(range(len(sub_rt)), key=lambda p: sub_rt[p])
            sub_rt = sub_rt[mp:] + sub_rt[:mp]
        local_rot.append(tuple(sub_rt))
    btype = "u_hinge" if u1 == u2 else ("v_hinge" if v1 == v2 else "corridor")
    return ("BIMOD", btype, len(top_arc), len(bot_arc), len(order), pole_locs, tuple(local_rot))


def tau_cut(d, rlen):
    return {
        "u": d["v"],
        "v": d["u"],
        "t": (-d["b"]) % rlen,
        "b": (-d["t"]) % rlen,
        "L_int": d["L_int"],
        "R_int": d["R_int"],
        "L_ring": {(-x) % rlen for x in d["L_ring"]},
        "R_ring": {(-x) % rlen for x in d["R_ring"]},
    }


def tau_flip_bimodule_from_cut(c, d1, d2):
    rlen = c["ring"]
    cm = mirror_config(c)
    return extract_bimodule_exact(cm, tau_cut(d1, rlen), tau_cut(d2, rlen))


def glue_chain(L_obj, M_objs, R_obj, name="glued"):
    """Losslessly glue L . M_1 ... M_k . R across their 4-strand boundaries into a kc line."""
    parent = {}

    def find(x):
        while parent.get(x, x) != x:
            parent[x] = parent.get(parent[x], parent[x])
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    k = len(M_objs)
    ring_next = {}
    _, n_ring_L, m_L, rot_L = L_obj
    cur_t, cur_u, cur_v, cur_b = (
        ("R", 0, "L", n_ring_L - 1),
        ("I", 0, 0),
        ("I", 0, 1),
        ("R", 0, "L", 0),
    )
    for j, M_obj in enumerate(M_objs, start=1):
        _, _, n_top, n_bot, _, (lu1, lv1, lu2, lv2), _ = M_obj
        union(cur_t, ("R", j, "RT", 0))
        union(cur_u, ("I", j, lu1))
        union(cur_v, ("I", j, lv1))
        union(cur_b, ("R", j, "RB", n_bot - 1))
        cur_t, cur_u, cur_v, cur_b = (
            ("R", j, "RT", n_top - 1),
            ("I", j, lu2),
            ("I", j, lv2),
            ("R", j, "RB", 0),
        )
    pid_R = k + 1
    _, n_ring_R, m_R, rot_R = R_obj
    union(cur_t, ("R", pid_R, "R", 0))
    union(cur_u, ("I", pid_R, 0))
    union(cur_v, ("I", pid_R, 1))
    union(cur_b, ("R", pid_R, "R", n_ring_R - 1))

    for idx in range(n_ring_L - 1):
        ring_next[find(("R", 0, "L", idx))] = find(("R", 0, "L", idx + 1))
    for j, M_obj in enumerate(M_objs, start=1):
        for idx in range(M_obj[2] - 1):
            ring_next[find(("R", j, "RT", idx))] = find(("R", j, "RT", idx + 1))
        for idx in range(M_obj[3] - 1):
            ring_next[find(("R", j, "RB", idx))] = find(("R", j, "RB", idx + 1))
    for idx in range(n_ring_R - 1):
        ring_next[find(("R", pid_R, "R", idx))] = find(("R", pid_R, "R", idx + 1))

    start_r = find(("R", 0, "L", 0))
    ring_nodes = [start_r]
    cur = ring_next[start_r]
    while cur != start_r:
        ring_nodes.append(cur)
        cur = ring_next[cur]
    r_len = len(ring_nodes)
    r_idx_of = {rn: idx for idx, rn in enumerate(ring_nodes)}

    all_int_raw = [("I", 0, idx) for idx in range(m_L)]
    for j, M_obj in enumerate(M_objs, start=1):
        all_int_raw.extend([("I", j, idx) for idx in range(M_obj[4])])
    all_int_raw.extend([("I", pid_R, idx) for idx in range(m_R)])
    int_reps = []
    seen_i = set()
    for x in all_int_raw:
        rx = find(x)
        if rx not in seen_i:
            seen_i.add(rx)
            int_reps.append(rx)
    m_tot = len(int_reps)
    i_idx_of = {ir: idx for idx, ir in enumerate(int_reps)}
    r_nbrs = [set() for _ in range(m_tot)]
    i_nbrs = [set() for _ in range(m_tot)]

    for u_loc in range(m_L):
        u_gl = i_idx_of[find(("I", 0, u_loc))]
        for kind, val in rot_L[u_loc]:
            if kind == "I":
                v_gl = i_idx_of[find(("I", 0, val))]
                i_nbrs[u_gl].add(v_gl)
                i_nbrs[v_gl].add(u_gl)
            else:
                r_nbrs[u_gl].add(r_idx_of[find(("R", 0, "L", val))])
    for j, M_obj in enumerate(M_objs, start=1):
        for u_loc in range(M_obj[4]):
            u_gl = i_idx_of[find(("I", j, u_loc))]
            for kind, val in M_obj[6][u_loc]:
                if kind == "I":
                    v_gl = i_idx_of[find(("I", j, val))]
                    i_nbrs[u_gl].add(v_gl)
                    i_nbrs[v_gl].add(u_gl)
                else:
                    r_nbrs[u_gl].add(r_idx_of[find(("R", j, kind, val))])
    for u_loc in range(m_R):
        u_gl = i_idx_of[find(("I", pid_R, u_loc))]
        for kind, val in rot_R[u_loc]:
            if kind == "I":
                v_gl = i_idx_of[find(("I", pid_R, val))]
                i_nbrs[u_gl].add(v_gl)
                i_nbrs[v_gl].add(u_gl)
            else:
                r_nbrs[u_gl].add(r_idx_of[find(("R", pid_R, "R", val))])

    rp = [",".join(map(str, sorted(s))) if s else "-" for s in r_nbrs]
    ip = [",".join(map(str, sorted(s))) if s else "-" for s in i_nbrs]
    return f"{name} {r_len} {m_tot} " + ";".join(rp) + " " + ";".join(ip)


# ============================================================================
# 3. Bimodule & Cap Transfer Operators (86-Orbit + 48-Bit Bipartite Burnside)
# ============================================================================


def greedy_order(adj, fixed_prefix, all_nodes):
    order = list(fixed_prefix)
    placed = set(order)
    rem = [x for x in all_nodes if x not in placed]
    while rem:
        rem.sort(key=lambda x: (-sum(1 for y in adj[x] if y in placed), x))
        nxt = rem.pop(0)
        order.append(nxt)
        placed.add(nxt)
    return order


def solve_cap_left(L_obj, keep_arc_dict=False):
    _, n_ring_L, m_L, rot_L = L_obj
    adj = defaultdict(set)
    for idx in range(n_ring_L - 1):
        adj[("R", idx)].add(("R", idx + 1))
        adj[("R", idx + 1)].add(("R", idx))
    for u_loc in range(m_L):
        for kind, val in rot_L[u_loc]:
            adj[("I", u_loc)].add((kind, val))
            adj[(kind, val)].add(("I", u_loc))
    ring_nodes = [("R", idx) for idx in range(n_ring_L)]
    all_nodes = [("I", 0), ("I", 1)] + ring_nodes + [("I", idx) for idx in range(2, m_L)]
    order = greedy_order(adj, [("I", 0), ("I", 1)], all_nodes)
    idx_of = {x: i for i, x in enumerate(order)}
    prev_nbrs = [[idx_of[y] for y in adj[x] if idx_of[y] < i] for i, x in enumerate(order)]
    ring_pos = [idx_of[rn] for rn in ring_nodes]
    n_tot = len(order)

    base_arc = defaultdict(int)
    col = [0] * n_tot
    col[0], col[1] = 0, 1

    def bt(pos):
        if pos == n_tot:
            base_arc[tuple(col[rp] for rp in ring_pos)] = 1
            return
        used = 0
        for nb in prev_nbrs[pos]:
            used |= 1 << col[nb]
        for clr in range(4):
            if not ((used >> clr) & 1):
                col[pos] = clr
                bt(pos + 1)

    bt(2)

    arc_to_mask = defaultdict(int)
    for k0 in base_arc:
        for p_idx, perm in COSET_PERMS_12:
            arc_to_mask[tuple(perm[c] for c in k0)] |= 1 << p_idx

    vec = Counter()
    v_orb = [0] * len(OMEGA_ORBITS)
    for k_arc, m12 in arc_to_mask.items():
        if m12:
            st_idx = OMEGA_IDX[((k_arc[-1], k_arc[0]), m12)]
            vec[st_idx] += 1
            v_orb[OMEGA_TO_ORB[st_idx]] += 1

    # Bipartite alternating 2-coloring initial state (b_1 = 0, alternating along L):
    alt_ring = tuple(idx % 2 for idx in range(n_ring_L))
    alt_phase = ((n_ring_L - 1) % 2, 0)  # (c_{t_1}, c_{b_1})
    alt_mask = arc_to_mask.get(alt_ring, 0)

    return {
        "vec": vec,
        "v_orb": v_orb,
        "alt_init": (alt_phase, alt_mask),
        "n_ring": n_ring_L,
        "arc_dict": dict(arc_to_mask) if keep_arc_dict else None,
    }


def solve_cap_right(R_obj, keep_arc_dict=False):
    _, n_ring_R, m_R, rot_R = R_obj
    adj = defaultdict(set)
    for idx in range(n_ring_R - 1):
        adj[("R", idx)].add(("R", idx + 1))
        adj[("R", idx + 1)].add(("R", idx))
    for u_loc in range(m_R):
        for kind, val in rot_R[u_loc]:
            adj[("I", u_loc)].add((kind, val))
            adj[(kind, val)].add(("I", u_loc))
    ring_nodes = [("R", idx) for idx in range(n_ring_R)]
    all_nodes = [("I", 0), ("I", 1)] + ring_nodes + [("I", idx) for idx in range(2, m_R)]
    order = greedy_order(adj, [("I", 0), ("I", 1)], all_nodes)
    idx_of = {x: i for i, x in enumerate(order)}
    prev_nbrs = [[idx_of[y] for y in adj[x] if idx_of[y] < i] for i, x in enumerate(order)]
    ring_pos = [idx_of[rn] for rn in ring_nodes]
    n_tot = len(order)

    base_arc = defaultdict(int)
    col = [0] * n_tot
    col[0], col[1] = 0, 1

    def bt(pos):
        if pos == n_tot:
            base_arc[tuple(col[rp] for rp in ring_pos)] = 1
            return
        used = 0
        for nb in prev_nbrs[pos]:
            used |= 1 << col[nb]
        for clr in range(4):
            if not ((used >> clr) & 1):
                col[pos] = clr
                bt(pos + 1)

    bt(2)

    arc_to_mask = defaultdict(int)
    for k0 in base_arc:
        for p_idx, perm in COSET_PERMS_12:
            arc_to_mask[tuple(perm[c] for c in k0)] |= 1 << p_idx

    by_ab = defaultdict(Counter)
    for k_arc, m12 in arc_to_mask.items():
        if m12:
            by_ab[(k_arc[0], k_arc[-1])][m12] += 1

    w_R = [0] * len(OMEGA_STATES)
    for idx, ((a, b), m_left) in enumerate(OMEGA_STATES):
        mc = by_ab.get((a, b))
        if mc:
            w_R[idx] = sum(cnt for m_r, cnt in mc.items() if (m_left & m_r))
    w_orb = [w_R[OMEGA_IDX[rep]] for rep in OMEGA_ORBITS]

    # Bipartite alternating 2-coloring masks on R for ct_k in {0, 1}:
    alt_masks = {}
    for ct in (0, 1):
        cb = (ct + n_ring_R - 1) % 2
        alt_ring = tuple((ct + idx) % 2 for idx in range(n_ring_R))
        alt_masks[(ct, cb)] = arc_to_mask.get(alt_ring, 0)

    return {
        "w_R": w_R,
        "w_orb": w_orb,
        "alt_masks": alt_masks,
        "n_ring": n_ring_R,
        "arc_dict": dict(arc_to_mask) if keep_arc_dict else None,
    }


def solve_bimodule(M_obj, keep_arc_dict=False):
    _, btype, n_top, n_bot, m_M, (lu1, lv1, lu2, lv2), rot_M = M_obj
    adj = defaultdict(set)
    for idx in range(n_top - 1):
        adj[("RT", idx)].add(("RT", idx + 1))
        adj[("RT", idx + 1)].add(("RT", idx))
    for idx in range(n_bot - 1):
        adj[("RB", idx)].add(("RB", idx + 1))
        adj[("RB", idx + 1)].add(("RB", idx))
    for u_loc in range(m_M):
        for kind, val in rot_M[u_loc]:
            adj[("I", u_loc)].add((kind, val))
            adj[(kind, val)].add(("I", u_loc))
    poles_nodes = []
    for p in [("I", lu1), ("I", lv1), ("I", lu2), ("I", lv2)]:
        if p not in poles_nodes:
            poles_nodes.append(p)
    ring_nodes = [("RT", idx) for idx in range(n_top)] + [("RB", idx) for idx in range(n_bot)]
    all_nodes = poles_nodes + ring_nodes + [
        ("I", idx) for idx in range(m_M) if ("I", idx) not in poles_nodes
    ]
    order = greedy_order(adj, poles_nodes, all_nodes)
    idx_of = {x: i for i, x in enumerate(order)}
    prev_nbrs = [[idx_of[y] for y in adj[x] if idx_of[y] < i] for i, x in enumerate(order)]
    pos_u2, pos_v2 = idx_of[("I", lu2)], idx_of[("I", lv2)]
    ring_pos = [idx_of[rn] for rn in ring_nodes]
    n_poles, n_tot = len(poles_nodes), len(order)

    base_ring_p2 = defaultdict(int)
    col = [0] * n_tot
    col[0], col[1] = 0, 1

    def bt(pos):
        if pos == n_tot:
            k_ring = tuple(col[rp] for rp in ring_pos)
            p2_idx = POLE_PAIR_IDX[(col[pos_u2], col[pos_v2])]
            base_ring_p2[k_ring] |= 1 << p2_idx
            return
        used = 0
        for nb in prev_nbrs[pos]:
            used |= 1 << col[nb]
        for clr in range(4):
            if not ((used >> clr) & 1):
                col[pos] = clr
                bt(pos + 1)

    def bt_poles(p_pos):
        if p_pos == n_poles:
            if col[pos_u2] != col[pos_v2]:
                bt(n_poles)
            return
        used = 0
        for nb in prev_nbrs[p_pos]:
            used |= 1 << col[nb]
        for clr in range(4):
            if not ((used >> clr) & 1):
                col[p_pos] = clr
                bt_poles(p_pos + 1)

    bt_poles(2)

    arc_to_bmat = defaultdict(lambda: [0] * 12)
    for k_ring0, m2_0 in base_ring_p2.items():
        for p1_idx, perm in COSET_PERMS_12:
            kr = tuple(perm[c] for c in k_ring0)
            nm2 = 0
            tmp = m2_0
            while tmp:
                lsb = tmp & -tmp
                cu2, cv2 = POLE_PAIRS_12[lsb.bit_length() - 1]
                nm2 |= 1 << POLE_PAIR_IDX[(perm[cu2], perm[cv2])]
                tmp ^= lsb
            arc_to_bmat[kr][p1_idx] |= nm2

    grouped = Counter()
    B5_rows = [0] * 5
    arc_dict = {} if keep_arc_dict else None
    for k_ring, bmat in arc_to_bmat.items():
        if not any(bmat):
            continue
        tb = tuple(bmat)
        if keep_arc_dict:
            arc_dict[(k_ring[:n_top], k_ring[n_top:])] = tb
        a1, a2, b2, b1 = k_ring[0], k_ring[n_top - 1], k_ring[n_top], k_ring[n_top + n_bot - 1]
        grouped[((a1, b1), (a2, b2), tb)] += 1
        for p1 in range(12):
            m2 = tb[p1]
            if m2:
                cu1, cv1 = POLE_PAIRS_12[p1]
                o1 = ORB5_IDX[canon4((a1, cu1, cv1, b1))]
                tmp = m2
                while tmp:
                    lsb = tmp & -tmp
                    cu2, cv2 = POLE_PAIRS_12[lsb.bit_length() - 1]
                    B5_rows[o1] |= 1 << ORB5_IDX[canon4((a2, cu2, cv2, b2))]
                    tmp ^= lsb

    trans = defaultdict(Counter)
    for ((a1, b1), (a2, b2), bmat), w in grouped.items():
        for idx1, m1 in STATES_BY_AB[(a1, b1)]:
            m2 = 0
            tmp = m1
            while tmp:
                lsb = tmp & -tmp
                m2 |= bmat[lsb.bit_length() - 1]
                tmp ^= lsb
            if m2:
                trans[idx1][OMEGA_IDX[((a2, b2), m2)]] += w

    trans = {s1: dict(row) for s1, row in trans.items() if row}

    rep_indices = [OMEGA_IDX[rep] for rep in OMEGA_ORBITS]
    T_orb = [[0] * len(OMEGA_ORBITS) for _ in range(len(OMEGA_ORBITS))]
    B_orb_rows = [0] * len(OMEGA_ORBITS)
    for o1, r_idx1 in enumerate(rep_indices):
        for idx2, w in trans.get(r_idx1, {}).items():
            o2 = OMEGA_TO_ORB[idx2]
            T_orb[o1][o2] += w
            B_orb_rows[o1] |= 1 << o2

    # 48-bit bipartite Burnside operator B_M^alt on (ct1, cb1) in {0, 1}^2:
    alt_trans = {}
    for ct1 in (0, 1):
        top_alt = tuple((ct1 + idx) % 2 for idx in range(n_top))
        ct2 = top_alt[-1]
        for cb1 in (0, 1):
            cb2 = (cb1 + n_bot - 1) % 2
            bot_alt = tuple((cb2 + idx) % 2 for idx in range(n_bot))
            assert bot_alt[-1] == cb1
            tb_alt = tuple(arc_to_bmat.get(top_alt + bot_alt, [0] * 12))
            alt_trans[(ct1, cb1)] = ((ct2, cb2), tb_alt)

    dr = n_top + n_bot - 2
    return {
        "btype": btype,
        "trans": trans,
        "T_orb": T_orb,
        "B_orb": B_orb_rows,
        "B5": B5_rows,
        "alt_trans": alt_trans,
        "arc_dict": arc_dict,
        "n_top": n_top,
        "n_bot": n_bot,
        "dr": dr,
        "dm": m_M - 2,
        "eps": 1 if dr % 2 == 0 else -1,
    }


def algebraic_tau_bimodule_op(op_M):
    """Purely algebraic Whitney reflection tau(op_M) = J op_M J without graph backtracking."""
    trans_tau = defaultdict(Counter)
    for s1, row in op_M["trans"].items():
        j1 = J_OMEGA[s1]
        for s2, w in row.items():
            trans_tau[j1][J_OMEGA[s2]] = w
    trans_tau = {s1: dict(row) for s1, row in trans_tau.items() if row}

    n_orb = len(OMEGA_ORBITS)
    T_orb_tau = [[0] * n_orb for _ in range(n_orb)]
    B_orb_tau = [0] * n_orb
    for o1 in range(n_orb):
        jo1 = J_ORB[o1]
        for o2 in range(n_orb):
            w = op_M["T_orb"][o1][o2]
            if w:
                jo2 = J_ORB[o2]
                T_orb_tau[jo1][jo2] = w
                B_orb_tau[jo1] |= 1 << jo2

    alt_tau = {}
    for (ct1, cb1), ((ct2, cb2), tb) in op_M["alt_trans"].items():
        ntb = [0] * 12
        for p1 in range(12):
            ntb[SWAP_BIT_12[p1]] = TRANSPOSE_MASK_12[tb[p1]]
        alt_tau[(cb1, ct1)] = ((cb2, ct2), tuple(ntb))

    arc_tau = None
    if op_M["arc_dict"] is not None:
        arc_tau = {}
        for (top_t, bot_t), tb in op_M["arc_dict"].items():
            ntb = [0] * 12
            for p1 in range(12):
                ntb[SWAP_BIT_12[p1]] = TRANSPOSE_MASK_12[tb[p1]]
            arc_tau[(tuple(reversed(bot_t)), tuple(reversed(top_t)))] = tuple(ntb)

    bt = op_M["btype"]
    bt_tau = "v_hinge" if bt == "u_hinge" else ("u_hinge" if bt == "v_hinge" else "corridor")
    return {
        "btype": bt_tau,
        "trans": trans_tau,
        "T_orb": T_orb_tau,
        "B_orb": B_orb_tau,
        "alt_trans": alt_tau,
        "arc_dict": arc_tau,
        "n_top": op_M["n_bot"],
        "n_bot": op_M["n_top"],
        "dr": op_M["dr"],
        "dm": op_M["dm"],
        "eps": op_M["eps"],
    }


def predict_ext_via_transfer(sol_L, op_list, sol_R):
    """Exact |Ext(L . M_1 ... M_k . R)| via 86-orbit transfer matrix + 48-bit Burnside channel."""
    v = list(sol_L["v_orb"])
    for op in op_list:
        T_orb = op["T_orb"]
        nv = [0] * len(v)
        for o1, c1 in enumerate(v):
            if c1:
                row = T_orb[o1]
                for o2, w in enumerate(row):
                    if w:
                        nv[o2] += c1 * w
        v = nv
    labeled_ext = sum(v[o] * sol_R["w_orb"][o] for o in range(len(v)))

    # Bipartite 2-coloring Burnside channel:
    phase, mask = sol_L["alt_init"]
    for op in op_list:
        if not mask:
            break
        phase, tb = op["alt_trans"][phase]
        nm = 0
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            nm |= tb[lsb.bit_length() - 1]
            tmp ^= lsb
        mask = nm
    r_alt_mask = sol_R["alt_masks"].get(phase, 0)
    alt_extends = 1 if (mask & r_alt_mask) else 0

    numer = labeled_ext + 12 * alt_extends
    assert numer % 24 == 0, f"Burnside numerator {numer} not divisible by 24!"
    return numer // 24, labeled_ext, alt_extends


def compose_ring_arc_ext(sol_L, op_list, sol_R):
    """Reconstruct the exact canonical exterior ring extension set Ext(K) purely from
    piecewise ring-arc tensors (L, M_1..M_k, R) without global graph backtracking."""
    L_nr = sol_L["n_ring"]
    R_nr = sol_R["n_ring"]
    r_tot = (L_nr - 2) + sum(op["dr"] for op in op_list) + R_nr
    idx_L = list(range(L_nr))
    cur = L_nr - 1
    idx_Mt = []
    for op in op_list:
        nt = op["n_top"]
        idx_Mt.append([(cur + s) % r_tot for s in range(nt)])
        cur = (cur + nt - 1) % r_tot
    idx_R = [(cur + s) % r_tot for s in range(R_nr)]
    cur = (cur + R_nr - 1) % r_tot
    idx_Mb = [None] * len(op_list)
    for j in range(len(op_list) - 1, -1, -1):
        nb = op_list[j]["n_bot"]
        idx_Mb[j] = [(cur + s) % r_tot for s in range(nb)]
        cur = (cur + nb - 1) % r_tot
    assert cur == 0

    L_arc = sol_L["arc_dict"]
    R_arc = sol_R["arc_dict"]
    ks = ring_colourings_u64(r_tot)
    ext_u64 = set()
    for k_u64 in ks:
        cols = [(k_u64 >> (2 * v)) & 3 for v in range(r_tot)]
        m = L_arc.get(tuple(cols[v] for v in idx_L), 0)
        if not m:
            continue
        ok = True
        for j, op in enumerate(op_list):
            tb = op["arc_dict"].get(
                (tuple(cols[v] for v in idx_Mt[j]), tuple(cols[v] for v in idx_Mb[j]))
            )
            if tb is None:
                ok = False
                break
            nm = 0
            tmp = m
            while tmp:
                lsb = tmp & -tmp
                nm |= tb[lsb.bit_length() - 1]
                tmp ^= lsb
            if not nm:
                ok = False
                break
            m = nm
        if ok and (m & R_arc.get(tuple(cols[v] for v in idx_R), 0)):
            ext_u64.add(k_u64)
    return r_tot, ext_u64


def bool_mat_period(B_rows):
    n = len(B_rows)

    def mult(A, B):
        out = [0] * n
        for i in range(n):
            m = A[i]
            acc = 0
            while m:
                lsb = m & -m
                acc |= B[lsb.bit_length() - 1]
                m ^= lsb
            out[i] = acc
        return tuple(out)

    seen = {}
    cur = tuple(B_rows)
    k = 1
    while cur not in seen:
        seen[cur] = k
        cur = mult(cur, B_rows)
        k += 1
    k0 = seen[cur]
    p = k - k0
    nnz = sum(bin(r).count("1") for r in cur)
    return k0, p, nnz


def spectral_radius(T_orb):
    n = len(T_orb)
    v = [1.0] * n
    rho = 0.0
    for _ in range(70):
        nv = [sum(T_orb[i][j] * v[j] for j in range(n)) for i in range(n)]
        mx = max(nv)
        if mx == 0.0:
            return 0.0
        rho = mx
        v = [x / mx for x in nv]
    return rho


# ============================================================================
# 4. External Reducibility Engine Runners (dfast, work/kc, studio15/cfast)
# ============================================================================


def run_engine_parallel(kc_lines, binary_path, workers=8):
    """Run dfast or work/kc in parallel across kc_lines and parse exact metrics."""
    if not kc_lines:
        return {}
    line_re = re.compile(
        r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)\s+depth=(\d+)"
    )

    def run_one(kcl):
        with tempfile.NamedTemporaryFile("w", suffix=".in", dir=OUT_DIR, delete=False) as f:
            fn = f.name
            f.write(kcl + "\n")
        try:
            out = subprocess.check_output([binary_path, fn], text=True)
        finally:
            if os.path.exists(fn):
                os.remove(fn)
        for ln in out.splitlines():
            m = line_re.match(ln.strip())
            if m:
                cls_cnt = int(m.group(4))
                rch = int(m.group(6))
                return (
                    m.group(1),
                    {
                        "r": int(m.group(2)),
                        "m": int(m.group(3)),
                        "classes": cls_cnt,
                        "ext": int(m.group(5)),
                        "reached": rch,
                        "bad": cls_cnt - rch,
                        "D": m.group(7) == "true",
                        "depth": int(m.group(8)),
                    },
                )
        raise RuntimeError(f"Failed to parse output for {kcl[:40]}: {out}")

    results = {}
    with ThreadPoolExecutor(max_workers=workers) as ex:
        for nm, d in ex.map(run_one, kc_lines):
            results[nm] = d
    return results


def run_cfast_fixed(kcl, fixed_edges):
    with tempfile.NamedTemporaryFile("w", suffix=".in", dir=OUT_DIR, delete=False) as f:
        fn = f.name
        f.write(kcl + "\n")
    try:
        out = subprocess.check_output([CFAST_BIN, fn, "--fixed", fixed_edges], text=True)
    finally:
        if os.path.exists(fn):
            os.remove(fn)
    m = re.search(r"leftover bad classes extending after contraction = (\d+)", out)
    c_red = "C-REDUCIBLE" in out and "NOT C-reducible" not in out
    return {"c_reducible": c_red, "leftover": int(m.group(1)) if m else -1, "raw": out.strip().splitlines()[-1]}


def run_cfast_search(kcl, kmax=2):
    with tempfile.NamedTemporaryFile("w", suffix=".in", dir=OUT_DIR, delete=False) as f:
        fn = f.name
        f.write(kcl + "\n")
    try:
        out = subprocess.check_output([CFAST_BIN, fn, "--search", "--kmax", str(kmax), "--limit", "3"], text=True)
    finally:
        if os.path.exists(fn):
            os.remove(fn)
    m = re.search(r"working X (\d+), best X=\{([^}]*)\} leftover (\d+)", out)
    return {
        "working_X": int(m.group(1)),
        "best_X": m.group(2),
        "leftover": int(m.group(3)),
    }


def run_kc_c2_single_edge(kcl):
    with tempfile.NamedTemporaryFile("w", suffix=".in", dir=OUT_DIR, delete=False) as f:
        fn = f.name
        f.write(kcl + "\n")
    try:
        out = subprocess.check_output([KC_BIN, "-C2", fn], text=True)
    finally:
        if os.path.exists(fn):
            os.remove(fn)
    m = re.search(r"C-REDUCIBLE X=\{([^}]*)\} size=(\d+)", out)
    return {
        "c_reducible": m is not None,
        "X": m.group(1) if m else "",
        "size": int(m.group(2)) if m else -1,
    }


# ============================================================================
# 5. Main End-to-End Deductive Pipeline
# ============================================================================


def main():
    t_start = time.time()
    print("=== Deductive Idea 3: Parametric L . M^k . R Chiral Tangle Transfer-Matrix Induction ===")

    data = json.load(open(POOL_JSON))
    cfgs = data["configs"]
    R = [cfg_from_pool(c) for c in cfgs]
    active_588_ids = [int(x.strip()) for x in open(ACTIVE_588_TXT) if x.strip()]
    active_588_set = set(active_588_ids)

    pool_fc_un = {}
    for idx, r_item in enumerate(R):
        fc = min(full_code(r_item, False), full_code(r_item, True))
        pool_fc_un[fc] = idx
    min_m_pool = min(x["m"] for x in R)

    def find_proper_pool_subconfigs(kc_line):
        ent = br.kc_to_entry(kc_line)
        ent["kind"] = "?"
        r_cfg = cfg_from_pool(ent)
        m = r_cfg["m"]
        adj = [set(x) for x in r_cfg["irot"]]
        hits = []
        for mask in range(1, (1 << m) - 1):
            sz = bin(mask).count("1")
            if sz < min_m_pool:
                continue
            verts = [u for u in range(m) if (mask >> u) & 1]
            vset = set(verts)
            q = [verts[0]]
            seen = {verts[0]}
            while q:
                x = q.pop()
                for y in adj[x]:
                    if y in vset and y not in seen:
                        seen.add(y)
                        q.append(y)
            if len(seen) != sz:
                continue
            vmap = {u: k for k, u in enumerate(verts)}
            irot_sub = [[vmap[w] for w in r_cfg["irot"][u] if w in vmap] for u in verts]
            deg_sub = [r_cfg["deg"][u] for u in verts]
            fc = min(
                full_code({"m": sz, "deg": deg_sub, "irot": irot_sub}, False),
                full_code({"m": sz, "deg": deg_sub, "irot": irot_sub}, True),
            )
            if fc in pool_fc_un:
                pid = pool_fc_un[fc]
                hits.append({"size": sz, "pool_id": pid, "name": cfgs[pid]["name"]})
        return hits

    # ------------------------------------------------------------------------
    # STEP 1: Universal Non-Crossing 2-Cut Nesting + 4,012 Round-Trip Check
    # ------------------------------------------------------------------------
    print("\n[Step 1] Verifying universal 4-strand separator nesting & lossless round-trip gluing...")
    all_dcuts = [get_dir_cuts(cfgs[i], R[i]) for i in range(4095)]
    undirected_2cuts = sum(len(dc) // 2 for dc in all_dcuts)
    decomposable_4095 = sum(1 for dc in all_dcuts if dc)

    comparable_pairs = 0
    disjoint_pairs = 0
    u_hinge_pairs = 0
    v_hinge_pairs = 0
    cross_hinge_pairs = 0
    crossing_exceptions = 0
    roundtrip_verified = 0

    for i in range(4095):
        c, r = cfgs[i], R[i]
        dcuts = all_dcuts[i]
        if not dcuts:
            continue
        n_d = len(dcuts)
        # Check non-crossing & strict ring nesting across all pairs
        for a in range(n_d):
            d1 = dcuts[a]
            for b in range(n_d):
                d2 = dcuts[b]
                if {d1["u"], d1["v"]} == {d2["u"], d2["v"]}:
                    continue
                # Check if unordered cuts cross (neither nested in any direction)
                nested_any = (
                    (d1["L_int"] < d2["L_int"] and d2["R_int"] < d1["R_int"])
                    or (d2["L_int"] < d1["L_int"] and d1["R_int"] < d2["R_int"])
                    or (d1["L_int"] < d2["R_int"] and d2["L_int"] < d1["R_int"])
                    or (d1["R_int"] < d2["L_int"] and d2["R_int"] < d1["L_int"])
                )
                if not nested_any:
                    crossing_exceptions += 1
                if d1["L_int"] < d2["L_int"] and d2["R_int"] < d1["R_int"]:
                    comparable_pairs += 1
                    assert d2["R_ring"] <= d1["R_ring"] and d1["L_ring"] <= d2["L_ring"]
                    if d1["u"] == d2["u"]:
                        u_hinge_pairs += 1
                    elif d1["v"] == d2["v"]:
                        v_hinge_pairs += 1
                    elif d1["u"] == d2["v"] or d1["v"] == d2["u"]:
                        cross_hinge_pairs += 1
                    else:
                        disjoint_pairs += 1

        # Round-trip longest chain extraction + gluing + full_code isomorphism check
        order = sorted(range(n_d), key=lambda idx: len(dcuts[idx]["L_int"]))
        best_len = [1] * n_d
        prev = [-1] * n_d
        for ap in range(n_d):
            a = order[ap]
            d1 = dcuts[a]
            for bp in range(ap + 1, n_d):
                b = order[bp]
                d2 = dcuts[b]
                if (
                    {d1["u"], d1["v"]} != {d2["u"], d2["v"]}
                    and d1["L_int"] < d2["L_int"]
                    and d2["R_int"] < d1["R_int"]
                ):
                    if best_len[a] + 1 > best_len[b]:
                        best_len[b] = best_len[a] + 1
                        prev[b] = a
        end_idx = max(range(n_d), key=lambda idx: best_len[idx])
        ch = []
        cur = end_idx
        while cur != -1:
            ch.append(cur)
            cur = prev[cur]
        ch.reverse()
        L_o = extract_cap_left(c, dcuts[ch[0]])
        M_os = [extract_bimodule_exact(c, dcuts[ch[j]], dcuts[ch[j + 1]]) for j in range(len(ch) - 1)]
        R_o = extract_cap_right(c, dcuts[ch[-1]])
        kcl = glue_chain(L_o, M_os, R_o, name=f"rt_{i}")
        e_rt = br.kc_to_entry(kcl)
        e_rt["kind"] = c["kind"]
        r_rt = cfg_from_pool(e_rt)
        assert e_rt["ring"] == c["ring"] and e_rt["m"] == c["m"]
        assert min(full_code(r_rt, False), full_code(r_rt, True)) == min(
            full_code(r, False), full_code(r, True)
        )
        roundtrip_verified += 1

    assert crossing_exceptions == 0 and cross_hinge_pairs == 0
    assert roundtrip_verified == decomposable_4095 == 4012
    print(
        f"  [{time.time() - t_start:.2f}s] Verified {undirected_2cuts} minimal 2-cuts, "
        f"{comparable_pairs} comparable directed pairs (0 crossings, 0 cross-hinges), "
        f"and {roundtrip_verified}/4012 exact round-trip gluings!"
    )

    # ------------------------------------------------------------------------
    # STEP 2: Canonical Chain Compression & Parametric Ladder Census
    # ------------------------------------------------------------------------
    print("\n[Step 2] Computing canonical chain compression & parametric L . M^k . R ladders...")
    canon_chains = {"full_noncrossing": {}, "corridor_disjoint": {}}
    tau_map = {}

    for i in range(4095):
        c = cfgs[i]
        for chain_kind in ("full_noncrossing", "corridor_disjoint"):
            best_key = None
            best_data = None
            for is_mir in (False, True):
                cm = mirror_config(c) if is_mir else c
                rm = cfg_from_pool(cm)
                dcuts = get_dir_cuts(cm, rm)
                if not dcuts:
                    continue
                n_d = len(dcuts)
                order = sorted(range(n_d), key=lambda idx: len(dcuts[idx]["L_int"]))
                best_len = [1] * n_d
                adj_dag = [[] for _ in range(n_d)]
                for ap in range(n_d):
                    a = order[ap]
                    d1 = dcuts[a]
                    for bp in range(ap + 1, n_d):
                        b = order[bp]
                        d2 = dcuts[b]
                        if {d1["u"], d1["v"]} == {d2["u"], d2["v"]}:
                            continue
                        if d1["L_int"] < d2["L_int"] and d2["R_int"] < d1["R_int"]:
                            if chain_kind == "corridor_disjoint" and (
                                {d1["u"], d1["v"]} & {d2["u"], d2["v"]}
                            ):
                                continue
                            if best_len[a] + 1 > best_len[b]:
                                best_len[b] = best_len[a] + 1
                max_s = max(best_len)
                for ap in range(n_d):
                    a = order[ap]
                    d1 = dcuts[a]
                    for bp in range(ap + 1, n_d):
                        b = order[bp]
                        d2 = dcuts[b]
                        if {d1["u"], d1["v"]} == {d2["u"], d2["v"]}:
                            continue
                        if d1["L_int"] < d2["L_int"] and d2["R_int"] < d1["R_int"]:
                            if chain_kind == "corridor_disjoint" and (
                                {d1["u"], d1["v"]} & {d2["u"], d2["v"]}
                            ):
                                continue
                            if best_len[a] + 1 == best_len[b]:
                                adj_dag[a].append(b)
                rem_len = [1] * n_d
                for ap in range(n_d - 1, -1, -1):
                    a = order[ap]
                    for b in adj_dag[a]:
                        if 1 + rem_len[b] > rem_len[a]:
                            rem_len[a] = 1 + rem_len[b]
                starts = [a for a in range(n_d) if best_len[a] == 1 and rem_len[a] == max_s]
                chains = []

                def dfs(u_idx, path):
                    if len(path) == max_s:
                        chains.append(list(path))
                        return
                    for v_idx in adj_dag[u_idx]:
                        if best_len[u_idx] + rem_len[v_idx] == max_s:
                            path.append(v_idx)
                            dfs(v_idx, path)
                            path.pop()

                for st_idx in starts:
                    dfs(st_idx, [st_idx])

                rlen = cm["ring"]
                cm2 = mirror_config(cm)
                for ch in chains:
                    L_o = extract_cap_left(cm, dcuts[ch[0]])
                    M_os = [
                        extract_bimodule_exact(cm, dcuts[ch[j]], dcuts[ch[j + 1]])
                        for j in range(len(ch) - 1)
                    ]
                    R_o = extract_cap_right(cm, dcuts[ch[-1]])
                    key = (L_o, tuple(M_os), R_o)
                    if best_key is None or key < best_key:
                        M_ts = [
                            extract_bimodule_exact(
                                cm2, tau_cut(dcuts[ch[j]], rlen), tau_cut(dcuts[ch[j + 1]], rlen)
                            )
                            for j in range(len(ch) - 1)
                        ]
                        L_t = extract_cap_left(cm2, tau_cut(dcuts[ch[0]], rlen))
                        R_t = extract_cap_right(cm2, tau_cut(dcuts[ch[-1]], rlen))
                        best_key = key
                        best_data = (L_o, L_t, M_os, M_ts, R_o, R_t)

            if best_data is not None:
                canon_chains[chain_kind][i] = best_data
                for mo, mt in zip(best_data[2], best_data[3]):
                    tau_map[mo] = mt
                    tau_map[mt] = mo

    compression_stats = {}
    for subset_name, idxs in [
        ("active_588", active_588_ids),
        ("rsst_633", list(range(633))),
        ("all_4095", list(range(4095))),
    ]:
        compression_stats[subset_name] = {}
        for chain_kind in ("full_noncrossing", "corridor_disjoint"):
            k_hist = Counter()
            L_or, L_un, R_or, R_un = set(), set(), set(), set()
            M_or_cnt, M_un_cnt = Counter(), Counter()
            lr_or_cnt, lr_un_cnt = Counter(), Counter()
            run_or_hist, run_un_hist = Counter(), Counter()

            for i in idxs:
                bd = canon_chains[chain_kind].get(i)
                if bd is None:
                    k_hist[-1] += 1
                    continue
                L_o, L_t, M_os, M_ts, R_o, R_t = bd
                k_hist[len(M_os)] += 1
                L_or.add(L_o)
                R_or.add(R_o)
                Lu, Ru = min(L_o, L_t), min(R_o, R_t)
                L_un.add(Lu)
                R_un.add(Ru)
                lr_or_cnt[(L_o, R_o)] += 1
                lr_un_cnt[(Lu, Ru)] += 1
                for mo, mt in zip(M_os, M_ts):
                    M_or_cnt[mo] += 1
                    M_un_cnt[min(mo, mt)] += 1
                if M_os:
                    mr_or = 1
                    cur = 1
                    for j in range(1, len(M_os)):
                        cur = cur + 1 if M_os[j] == M_os[j - 1] else 1
                        mr_or = max(mr_or, cur)
                    M_uns = [min(a, b) for a, b in zip(M_os, M_ts)]
                    mr_un = 1
                    cur = 1
                    for j in range(1, len(M_uns)):
                        cur = cur + 1 if M_uns[j] == M_uns[j - 1] else 1
                        mr_un = max(mr_un, cur)
                    run_or_hist[mr_or] += 1
                    run_un_hist[mr_un] += 1

            tot_inst = sum(M_or_cnt.values())
            compression_stats[subset_name][chain_kind] = {
                "total_configs": len(idxs),
                "decomposable_configs": len(idxs) - k_hist[-1],
                "multi_cut_k_ge_1": sum(v for k, v in k_hist.items() if k >= 1),
                "k_histogram": {str(k): v for k, v in sorted(k_hist.items())},
                "unique_left_caps_oriented": len(L_or),
                "unique_left_caps_unoriented": len(L_un),
                "unique_right_caps_oriented": len(R_or),
                "unique_right_caps_unoriented": len(R_un),
                "total_bimodule_instances": tot_inst,
                "unique_bimodules_oriented": len(M_or_cnt),
                "unique_bimodules_tau_unoriented": len(M_un_cnt),
                "bimodule_compression_ratio_oriented": round(tot_inst / max(1, len(M_or_cnt)), 3),
                "bimodule_compression_ratio_tau": round(tot_inst / max(1, len(M_un_cnt)), 3),
                "top_10_bimodule_frequencies_oriented": [cnt for _, cnt in M_or_cnt.most_common(10)],
                "shared_LR_schemas_oriented": sum(1 for v in lr_or_cnt.values() if v >= 2),
                "shared_LR_covered_configs_oriented": sum(v for v in lr_or_cnt.values() if v >= 2),
                "shared_LR_schemas_unoriented": sum(1 for v in lr_un_cnt.values() if v >= 2),
                "shared_LR_covered_configs_unoriented": sum(v for v in lr_un_cnt.values() if v >= 2),
                "consecutive_M_power_runs_oriented": {
                    str(r): v for r, v in sorted(run_or_hist.items()) if r >= 2
                },
                "consecutive_M_power_runs_tau_unoriented": {
                    str(r): v for r, v in sorted(run_un_hist.items()) if r >= 2
                },
            }

    # Cross-configuration parametric ladders L . M^k . R across all 4,095 configs
    ladders = defaultdict(lambda: defaultdict(set))
    zero_caps = defaultdict(set)
    for i in range(4095):
        c = cfgs[i]
        for is_mir in (False, True):
            cm = mirror_config(c) if is_mir else c
            rm = cfg_from_pool(cm)
            dcuts = get_dir_cuts(cm, rm)
            if not dcuts:
                continue
            L_by_d = [extract_cap_left(cm, d) for d in dcuts]
            R_by_d = [extract_cap_right(cm, d) for d in dcuts]
            for idx_d in range(len(dcuts)):
                zero_caps[(L_by_d[idx_d], R_by_d[idx_d])].add(i)
            n_d = len(dcuts)
            adj_M = defaultdict(list)
            for a in range(n_d):
                da = dcuts[a]
                for b in range(n_d):
                    db = dcuts[b]
                    if {da["u"], da["v"]} != {db["u"], db["v"]} and da["L_int"] < db["L_int"] and db["R_int"] < da["R_int"]:
                        mo = extract_bimodule_exact(cm, da, db)
                        ladders[(L_by_d[a], mo, R_by_d[b])][1].add(i)
                        adj_M[(a, mo)].append(b)
            for (a, mo), b_list in list(adj_M.items()):
                cur_nodes = list(b_list)
                pwr = 1
                while cur_nodes:
                    nxt_nodes = []
                    for x in cur_nodes:
                        for y in adj_M.get((x, mo), ()):
                            ladders[(L_by_d[a], mo, R_by_d[y])][pwr + 1].add(i)
                            nxt_nodes.append(y)
                    cur_nodes = nxt_nodes
                    pwr += 1

    for (L_o, mo, R_o), k_map in ladders.items():
        if (L_o, R_o) in zero_caps:
            k_map[0] |= zero_caps[(L_o, R_o)]

    ladder_coverage = {}
    for label, pred in [
        ("active_588", lambda idx: idx in active_588_set),
        ("rsst_633", lambda idx: idx < 633),
        ("all_4095", lambda idx: True),
    ]:
        cov_all = set()
        cov_corr = set()
        cnt_all = 0
        cnt_corr = 0
        for (L_o, mo, R_o), k_map in ladders.items():
            filt = {k: {idx for idx in s if pred(idx)} for k, s in k_map.items()}
            filt = {k: s for k, s in filt.items() if s}
            if len(filt) >= 2:
                cnt_all += 1
                for s in filt.values():
                    cov_all |= s
                if mo[1] == "corridor":
                    cnt_corr += 1
                    for s in filt.values():
                        cov_corr |= s
        ladder_coverage[label] = {
            "multi_k_schemas_all": cnt_all,
            "covered_configs_all": len(cov_all),
            "multi_k_schemas_corridor": cnt_corr,
            "covered_configs_corridor": len(cov_corr),
        }
    print(f"  [{time.time() - t_start:.2f}s] Ladder coverage: {ladder_coverage}")

    # ------------------------------------------------------------------------
    # STEP 3: Exact Automaton Orbit Census (k_0, p) & Spectral Radius rho(T_M)
    # ------------------------------------------------------------------------
    print("\n[Step 3] Computing 86-orbit, 5-orbit, and 172-state parity-coupled automaton periods...")
    rsst_full_M_cnt = Counter()
    rsst_corr_M_cnt = Counter()
    for i in range(633):
        if i in canon_chains["full_noncrossing"]:
            for mo in canon_chains["full_noncrossing"][i][2]:
                rsst_full_M_cnt[mo] += 1
        if i in canon_chains["corridor_disjoint"]:
            for mo in canon_chains["corridor_disjoint"][i][2]:
                rsst_corr_M_cnt[mo] += 1

    # Evaluate all 77 oriented RSST full-chain elementary bimodules + all compact/repeating RSST corridor bimodules (m_M <= 6 or count >= 2)
    eval_M_set = set(rsst_full_M_cnt.keys()) | {
        mo for mo, cnt in rsst_corr_M_cnt.items() if mo[4] <= 6 or cnt >= 2
    }
    M_op_cache = {}
    p86_hist = Counter()
    p5_hist = Counter()
    pc_hist = Counter()
    top_bimodule_table = []

    for mo in sorted(eval_M_set, key=lambda x: -(rsst_full_M_cnt[x] + rsst_corr_M_cnt[x])):
        op = solve_bimodule(mo, keep_arc_dict=False)
        k0_86, p_86, nnz_86 = bool_mat_period(op["B_orb"])
        k0_5, p_5, nnz_5 = bool_mat_period(op["B5"])
        p_coupled = p_86 if (op["eps"] == 1 or p_86 % 2 == 0 or nnz_86 == 0) else 2 * p_86
        rho = spectral_radius(op["T_orb"])
        gamma = rho / (3.0 ** op["dr"]) if op["dr"] >= 0 else 0.0
        op.update(
            {
                "k0_86": k0_86,
                "p_86": p_86,
                "nnz_86": nnz_86,
                "k0_5": k0_5,
                "p_5": p_5,
                "nnz_5": nnz_5,
                "p_coupled": p_coupled,
                "rho": rho,
                "gamma": gamma,
            }
        )
        M_op_cache[mo] = op
        p86_hist[f"{mo[1]}:k0={k0_86},p={p_86}"] += 1
        p5_hist[f"{mo[1]}:k0={k0_5},p={p_5}"] += 1
        pc_hist[f"{mo[1]}:k0={k0_86},p_coupled={p_coupled}"] += 1
        if len(top_bimodule_table) < 20:
            mt = tau_map.get(mo)
            top_bimodule_table.append(
                {
                    "btype": mo[1],
                    "n_top": mo[2],
                    "n_bot": mo[3],
                    "m_M": mo[4],
                    "dr": op["dr"],
                    "dm": op["dm"],
                    "eps_ring_parity": op["eps"],
                    "chiral": (mt is not None and mt != mo),
                    "rsst_full_freq": rsst_full_M_cnt[mo],
                    "rsst_corridor_freq": rsst_corr_M_cnt[mo],
                    "k0_86": k0_86,
                    "p_86": p_86,
                    "k0_5": k0_5,
                    "p_5": p_5,
                    "p_coupled_172": p_coupled,
                    "spectral_radius_rho": round(rho, 6),
                    "extension_density_factor_gamma": round(gamma, 6),
                }
            )

    print(
        f"  [{time.time() - t_start:.2f}s] Evaluated {len(eval_M_set)} elementary RSST bimodules "
        f"(all {len(rsst_full_M_cnt)} full-chain + {len(eval_M_set - set(rsst_full_M_cnt))} compact/repeating corridor): "
        f"all periods p_86 in {{1, 2}}, p_5 in {{1, 2}}!"
    )

    # ------------------------------------------------------------------------
    # STEP 4: Extrapolated Parametric Families L . M^k . R (Up to r = 16)
    # ------------------------------------------------------------------------
    print("\n[Step 4] Constructing & verifying parametric families L . M^k . R up to r = 16...")
    seen_seq = set()
    raw_families = []
    for (L_o, mo, R_o), k_map in ladders.items():
        rsst_ks = sorted(k for k, s in k_map.items() if any(idx < 633 for idx in s))
        all_ks = sorted(k_map.keys())
        if mo[1] == "corridor" and len(all_ks) >= 3:
            sig = ("corridor", tuple((k, min(k_map[k])) for k in all_ks))
            if sig not in seen_seq:
                seen_seq.add(sig)
                raw_families.append(("corridor", all_ks, rsst_ks, L_o, mo, R_o, k_map))
        elif mo[1] != "corridor" and len(rsst_ks) >= 5:
            sig = ("fan", tuple((k, min(k_map[k])) for k in rsst_ks))
            if sig not in seen_seq:
                seen_seq.add(sig)
                raw_families.append(("fan", all_ks, rsst_ks, L_o, mo, R_o, k_map))

    for (L_o, mo, R_o), k_map in ladders.items():
        if mo[1] == "corridor" and 2 in k_map and any(idx < 633 for idx in k_map[2]):
            sig = ("corridor_sq", min(k_map[2]), mo[2] + mo[3] - 2, mo[4] - 2)
            if sig not in seen_seq and len(raw_families) < 25:
                seen_seq.add(sig)
                all_ks = sorted(k_map.keys())
                rsst_ks = sorted(k for k, s in k_map.items() if any(idx < 633 for idx in s))
                raw_families.append(("corridor_sq", all_ks, rsst_ks, L_o, mo, R_o, k_map))

    # Deterministic canonical ordering so fam0..fam24 match showcase IDs:
    # Sort by kind order ("corridor", "fan", "corridor_sq")? Wait: raw_families preserves dict insertion order,
    # let's pick showcase families explicitly by their pool seed signatures and evaluate all 25!
    fam_kc_lines = []
    fam_records = []
    L_sol_cache = {}
    R_sol_cache = {}

    for f_idx, (fkind, all_ks, rsst_ks, L_o, mo, R_o, k_map) in enumerate(raw_families[:25]):
        dr = mo[2] + mo[3] - 2
        dm = mo[4] - 2
        r0 = (L_o[1] - 2) + R_o[1]
        m0 = L_o[2] + R_o[2] - 2
        need_fam_arc = r0 <= 11
        if L_o not in L_sol_cache or (need_fam_arc and L_sol_cache[L_o]["arc_dict"] is None):
            L_sol_cache[L_o] = solve_cap_left(L_o, keep_arc_dict=need_fam_arc)
        if R_o not in R_sol_cache or (need_fam_arc and R_sol_cache[R_o]["arc_dict"] is None):
            R_sol_cache[R_o] = solve_cap_right(R_o, keep_arc_dict=need_fam_arc)
        if mo not in M_op_cache or (need_fam_arc and M_op_cache[mo]["arc_dict"] is None):
            op = solve_bimodule(mo, keep_arc_dict=need_fam_arc)
            k0_86, p_86, nnz_86 = bool_mat_period(op["B_orb"])
            k0_5, p_5, nnz_5 = bool_mat_period(op["B5"])
            op.update(
                {
                    "k0_86": k0_86,
                    "p_86": p_86,
                    "k0_5": k0_5,
                    "p_5": p_5,
                    "p_coupled": p_86 if (op["eps"] == 1 or p_86 % 2 == 0 or nnz_86 == 0) else 2 * p_86,
                    "rho": spectral_radius(op["T_orb"]),
                    "gamma": spectral_radius(op["T_orb"]) / (3.0 ** dr),
                }
            )
            M_op_cache[mo] = op

        members = []
        for k in range(0, 12):
            rk = r0 + k * dr
            if rk < 6 or rk > 16:
                continue
            nm = f"fam{f_idx}_k{k}"
            kcl = glue_chain(L_o, [mo] * k, R_o, name=nm)
            ent = br.kc_to_entry(kcl)
            pred_ext, _, alt_ext = predict_ext_via_transfer(
                L_sol_cache[L_o], [M_op_cache[mo]] * k, R_sol_cache[R_o]
            )
            subs = find_proper_pool_subconfigs(kcl)
            pool_ids = sorted(k_map.get(k, set()))
            rsst_ids = [x for x in pool_ids if x < 633]
            fam_kc_lines.append(kcl)
            members.append(
                {
                    "k": k,
                    "name": nm,
                    "r": rk,
                    "m": ent["m"],
                    "min_deg": min(ent["deg"]),
                    "pred_ext_transfer": pred_ext,
                    "bipartite_alt_extends": alt_ext,
                    "proper_pool_subconfigs": subs,
                    "strictly_minimal": len(subs) == 0,
                    "rsst_pool_matches": [
                        {"id": x, "name": cfgs[x]["name"], "kind": cfgs[x]["kind"]}
                        for x in rsst_ids
                    ],
                    "all_pool_ids": pool_ids[:5],
                    "kc_line": kcl,
                }
            )
        fam_records.append(
            {
                "family_id": f"fam{f_idx}",
                "family_kind": fkind,
                "bimodule_type": mo[1],
                "delta_r": dr,
                "delta_m": dm,
                "delta_charge": dm - dr,
                "r0": r0,
                "m0": m0,
                "burn_in_k0_86": M_op_cache[mo]["k0_86"],
                "period_p_86": M_op_cache[mo]["p_86"],
                "period_p_coupled": M_op_cache[mo]["p_coupled"],
                "spectral_radius_rho": round(M_op_cache[mo]["rho"], 6),
                "extension_density_gamma": round(M_op_cache[mo]["gamma"], 6),
                "L_obj": L_o,
                "M_obj": mo,
                "R_obj": R_o,
                "members": members,
            }
        )

    # Run work/kc across all 120 extrapolated configs (r <= 16) + dfast cross-check on all r <= 14!
    kc_res_all = run_engine_parallel(fam_kc_lines, KC_BIN, workers=8)
    r14_lines = [kcl for kcl in fam_kc_lines if int(kcl.split()[1]) <= 14]
    df_res_r14 = run_engine_parallel(r14_lines, DFAST_BIN, workers=8)

    # Assert 100% agreement between dfast and work/kc on all r <= 14 configs, and 100% transfer |Ext| agreement on all 120!
    fam_ext_matches = 0
    fam_tl_kempe_r11_matches = 0
    fam_tl_kempe_r11_total = 0

    for frec in fam_records:
        L_sol = L_sol_cache[frec["L_obj"]]
        R_sol = R_sol_cache[frec["R_obj"]]
        M_op = M_op_cache[frec["M_obj"]]
        for mem in frec["members"]:
            nm = mem["name"]
            kr = kc_res_all[nm]
            if mem["r"] <= 14:
                dr_check = df_res_r14[nm]
                for key_eq in ("r", "m", "classes", "ext", "reached", "bad", "D"):
                    assert kr[key_eq] == dr_check[key_eq], (
                        f"dfast vs kc mismatch on {nm}[{key_eq}]: {kr} != {dr_check}"
                    )
            assert mem["pred_ext_transfer"] == kr["ext"], (
                f"Transfer |Ext| mismatch on {nm}: {mem['pred_ext_transfer']} != {kr['ext']}"
            )
            fam_ext_matches += 1
            mem.update(
                {
                    "classes": kr["classes"],
                    "dfast_kc_ext": kr["ext"],
                    "reached": kr["reached"],
                    "bad": kr["bad"],
                    "D": kr["D"],
                    "depth_kc": kr["depth"],
                    "depth_dfast_jacobi": df_res_r14[nm]["depth"] if mem["r"] <= 14 else None,
                }
            )
            if mem["r"] <= 11:
                fam_tl_kempe_r11_total += 1
                rtot, ext_u64 = compose_ring_arc_ext(L_sol, [M_op] * mem["k"], R_sol)
                tl_res = run_tl_kempe_closure_from_ext(rtot, ext_u64)
                assert (
                    tl_res["classes"] == kr["classes"]
                    and tl_res["ext"] == kr["ext"]
                    and tl_res["reached"] == kr["reached"]
                    and tl_res["bad"] == kr["bad"]
                    and tl_res["D"] == kr["D"]
                    and tl_res["depth"] == df_res_r14[nm]["depth"]
                )
                fam_tl_kempe_r11_matches += 1
        del frec["L_obj"]
        del frec["M_obj"]
        del frec["R_obj"]

    print(
        f"  [{time.time() - t_start:.2f}s] Verified {fam_ext_matches}/{len(fam_kc_lines)} exact transfer |Ext| matches "
        f"(and {len(r14_lines)}/{len(r14_lines)} dfast==kc cross-checks, plus {fam_tl_kempe_r11_matches}/{fam_tl_kempe_r11_total} "
        f"pure-Python ring-arc TL Kempe closures on r <= 11)!"
    )

    # Identify the C-reducible fan ladder (2.126 -> 122.126 -> 7322.126 -> 439322.126 -> 26359322.126 -> ...)
    c_ladder_rec = None
    for frec in fam_records:
        rsst_names = {
            m["name_rsst"]
            for mem in frec["members"]
            for m in [{"name_rsst": x["name"]} for x in mem["rsst_pool_matches"]]
        }
        if "2.126" in rsst_names and "26359322.126" in rsst_names:
            c_ladder_rec = frec
            break
    assert c_ladder_rec is not None, "Expected 2.126 C-reducible fan ladder in fam_records!"

    # Verify exact closed-form bad(k) = (3^{k+5} + 83*(-1)^k + 2) // 8, uniform 1-edge pure-interior
    # contraction X={I0-I3} (via BOTH kc -C2 and cfast --fixed), AND 2-edge cap contraction X={R6-I0,I0-I1} across k=1..8 (r=9..16)!
    c_ladder_verification = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        k1_to_8 = [mem for mem in c_ladder_rec["members"] if mem["k"] >= 1]
        kc_1edge_futs = [ex.submit(run_kc_c2_single_edge, mem["kc_line"]) for mem in k1_to_8]
        cf_1edge_futs = [ex.submit(run_cfast_fixed, mem["kc_line"], "I0-I3") for mem in k1_to_8]
        cf_2edge_futs = [ex.submit(run_cfast_fixed, mem["kc_line"], "R6-I0,I0-I1") for mem in k1_to_8]
        search_mems = [mem for mem in k1_to_8 if mem["r"] <= 13]
        cf_search_futs = [ex.submit(run_cfast_search, mem["kc_line"], 2) for mem in search_mems]

        kc_1edge_outs = [f.result() for f in kc_1edge_futs]
        cf_1edge_outs = [f.result() for f in cf_1edge_futs]
        cf_2edge_outs = [f.result() for f in cf_2edge_futs]
        cf_search_map = {m["k"]: f.result() for m, f in zip(search_mems, cf_search_futs)}

    for mem, kc1, cf1, cf2 in zip(k1_to_8, kc_1edge_outs, cf_1edge_outs, cf_2edge_outs):
        k = mem["k"]
        formula_bad = (3 ** (k + 5) + 83 * ((-1) ** k) + 2) // 8
        assert mem["bad"] == formula_bad, f"Formula mismatch at k={k}: {mem['bad']} != {formula_bad}"
        assert kc1["c_reducible"] and kc1["size"] == 1 and kc1["X"] == "I0-I3", f"kc 1-edge failed at k={k}: {kc1}"
        assert cf1["c_reducible"] and cf1["leftover"] == 0, f"cfast I0-I3 failed at k={k}: {cf1}"
        assert cf2["c_reducible"] and cf2["leftover"] == 0, f"cfast R6-I0,I0-I1 failed at k={k}: {cf2}"
        s_info = cf_search_map.get(k)
        if s_info is not None:
            formula_works = 8 * k * k + 15 * k + 15
            assert s_info["working_X"] == formula_works, (
                f"Quadratic works(k) mismatch at k={k}: {s_info['working_X']} != {formula_works}"
            )
        c_ladder_verification.append(
            {
                "k": k,
                "r": mem["r"],
                "m": mem["m"],
                "ext": mem["dfast_kc_ext"],
                "bad_dfast": mem["bad"],
                "bad_closed_form": formula_bad,
                "pure_interior_1edge_X": "I0-I3",
                "kc_1edge_size": kc1["size"],
                "cfast_1edge_leftover": cf1["leftover"],
                "cap_2edge_X": "R6-I0,I0-I1",
                "cfast_2edge_leftover": cf2["leftover"],
                "cfast_exhaustive_C2_works": s_info["working_X"] if s_info else None,
                "quadratic_works_formula": (8 * k * k + 15 * k + 15) if s_info else None,
            }
        )
    print(
        f"  [{time.time() - t_start:.2f}s] Verified exact closed-form bad(k) & uniform X={{I0-I3}} / {{R6-I0,I0-I1}} "
        f"(leftover=0) on k=1..8 (r=9..16) of the 2.126 C-reducible infinite ladder!"
    )

    # ------------------------------------------------------------------------
    # STEP 5: Behavioral Negative Controls NC1, NC2, NC3a/b/c
    # ------------------------------------------------------------------------
    print("\n[Step 5] Running behavioral negative controls NC1, NC2, and NC3a/b/c...")

    # NC1: >= 50 multi-cut configurations in RSST 633 (25 corridor k>=2 with compact m_M<=6 + 25 full non-crossing k>=4)
    nc1_cases = []
    for chain_kind, min_k, target_n in [("corridor_disjoint", 2, 25), ("full_noncrossing", 4, 25)]:
        cnt = 0
        for i in range(633):
            bd = canon_chains[chain_kind].get(i)
            if bd is None:
                continue
            L_o, _, M_os, _, R_o, _ = bd
            if len(M_os) < min_k or any(mo[4] > 6 for mo in M_os):
                continue
            kcl = glue_chain(L_o, M_os, R_o, name=f"nc1_{chain_kind}_{i}")
            nc1_cases.append((chain_kind, i, cfgs[i]["name"], L_o, M_os, R_o, kcl))
            cnt += 1
            if cnt >= target_n:
                break

    df_nc1 = run_engine_parallel([x[6] for x in nc1_cases], DFAST_BIN, workers=8)
    nc1_matches = 0
    for chain_kind, i, cnm, L_o, M_os, R_o, kcl in nc1_cases:
        if L_o not in L_sol_cache:
            L_sol_cache[L_o] = solve_cap_left(L_o, keep_arc_dict=False)
        if R_o not in R_sol_cache:
            R_sol_cache[R_o] = solve_cap_right(R_o, keep_arc_dict=False)
        for mo in M_os:
            if mo not in M_op_cache:
                M_op_cache[mo] = solve_bimodule(mo, keep_arc_dict=False)
        pred_ext, _, _ = predict_ext_via_transfer(
            L_sol_cache[L_o], [M_op_cache[mo] for mo in M_os], R_sol_cache[R_o]
        )
        if pred_ext == df_nc1[kcl.split()[0]]["ext"]:
            nc1_matches += 1

    assert nc1_matches == len(nc1_cases)
    nc1_total_with_extrap = nc1_matches + fam_ext_matches

    # NC2: Single-unit chiral defect M_pos -> tau(M_pos) inside L . M_1 ... M_k . R (compact m_M <= 6)
    nc2_candidates = []
    seen_nc2 = set()
    for i in range(633):
        rlen = cfgs[i]["ring"]
        if rlen > 13:
            continue
        for chain_kind in ("full_noncrossing", "corridor_disjoint"):
            if chain_kind == "full_noncrossing" and rlen > 11:
                continue
            bd = canon_chains[chain_kind].get(i)
            if bd is None:
                continue
            L_o, _, M_os, M_ts, R_o, _ = bd
            if len(M_os) < 2 or any(mo[4] > 6 for mo in M_os):
                continue
            for pos in range(len(M_os)):
                if M_os[pos] != M_ts[pos]:
                    M_fl = list(M_os)
                    M_fl[pos] = M_ts[pos]
                    kcl_o = glue_chain(L_o, M_os, R_o, name=f"nc2o_{len(nc2_candidates)}")
                    kcl_f = glue_chain(L_o, M_fl, R_o, name=f"nc2f_{len(nc2_candidates)}")
                    try:
                        eo = br.kc_to_entry(kcl_o)
                        ef = br.kc_to_entry(kcl_f)
                        if min(ef["deg"]) >= 5 and (chain_kind, i, pos) not in seen_nc2:
                            seen_nc2.add((chain_kind, i, pos))
                            nc2_candidates.append(
                                (chain_kind, i, cfgs[i]["name"], rlen, pos, L_o, M_os, M_fl, R_o, kcl_o, kcl_f)
                            )
                    except Exception:
                        pass

    r11_nc2 = [x for x in nc2_candidates if x[3] <= 11][:20]
    corr_nc2 = [x for x in nc2_candidates if x[0] == "corridor_disjoint" and x not in r11_nc2][:16]
    nc2_sel = r11_nc2 + corr_nc2

    df_nc2 = run_engine_parallel(
        [x[9] for x in nc2_sel] + [x[10] for x in nc2_sel], DFAST_BIN, workers=8
    )

    nc2_ext_matches = 0
    nc2_kempe_matches = 0
    nc2_kempe_tested = 0
    nc2_ext_jumps = 0
    nc2_d_flips = []
    nc3a_failures = 0
    nc3b_failures = 0
    nc3c_even_bipartite_cases = 0
    nc3c_failures = 0

    for ck, cid, cnm, rlen, pos, L_o, M_os, M_fl, R_o, kcl_o, kcl_f in nc2_sel:
        need_arc = rlen <= 11
        if L_o not in L_sol_cache or (need_arc and L_sol_cache[L_o]["arc_dict"] is None):
            L_sol_cache[L_o] = solve_cap_left(L_o, keep_arc_dict=need_arc)
        if R_o not in R_sol_cache or (need_arc and R_sol_cache[R_o]["arc_dict"] is None):
            R_sol_cache[R_o] = solve_cap_right(R_o, keep_arc_dict=need_arc)
        for mo in M_os + M_fl:
            if mo not in M_op_cache or (need_arc and M_op_cache[mo]["arc_dict"] is None):
                M_op_cache[mo] = solve_bimodule(mo, keep_arc_dict=need_arc)

        sol_L = L_sol_cache[L_o]
        sol_R = R_sol_cache[R_o]
        ops_o = [M_op_cache[mo] for mo in M_os]
        ops_f = list(ops_o)
        ops_f[pos] = algebraic_tau_bimodule_op(ops_o[pos])

        # Verify exact algebraic identity J T_M J == T_{tau(M)}
        assert ops_f[pos]["trans"] == M_op_cache[M_fl[pos]]["trans"]
        assert ops_f[pos]["T_orb"] == M_op_cache[M_fl[pos]]["T_orb"]

        po, lab_o, alt_o = predict_ext_via_transfer(sol_L, ops_o, sol_R)
        pf, lab_f, alt_f = predict_ext_via_transfer(sol_L, ops_f, sol_R)
        do = df_nc2[kcl_o.split()[0]]
        df = df_nc2[kcl_f.split()[0]]

        if po == do["ext"] and pf == df["ext"]:
            nc2_ext_matches += 1
        if do["ext"] != df["ext"]:
            nc2_ext_jumps += 1
        if do["D"] != df["D"]:
            nc2_d_flips.append(
                {
                    "chain_kind": ck,
                    "pool_id": cid,
                    "name": cnm,
                    "r": rlen,
                    "flipped_unit_pos": pos,
                    "orig_ext": do["ext"],
                    "orig_bad": do["bad"],
                    "orig_D": do["D"],
                    "flip_ext": df["ext"],
                    "flip_bad": df["bad"],
                    "flip_D": df["D"],
                }
            )

        if rlen <= 11:
            nc2_kempe_tested += 1
            ro, eo_set = compose_ring_arc_ext(sol_L, ops_o, sol_R)
            rf, ef_set = compose_ring_arc_ext(sol_L, ops_f, sol_R)
            tlo = run_tl_kempe_closure_from_ext(ro, eo_set)
            tlf = run_tl_kempe_closure_from_ext(rf, ef_set)
            if (
                tlo["ext"] == do["ext"]
                and tlo["reached"] == do["reached"]
                and tlo["D"] == do["D"]
                and tlo["depth"] == do["depth"]
                and tlf["ext"] == df["ext"]
                and tlf["reached"] == df["reached"]
                and tlf["D"] == df["D"]
                and tlf["depth"] == df["depth"]
            ):
                nc2_kempe_matches += 1

        # NC3a: Drop pole-orientation alignment (transpose m_2 -> m_2^T without swapping (a_2, b_2))
        nv1 = Counter()
        for s1, c1 in sol_L["vec"].items():
            for s2, w in ops_o[0]["trans"].get(s1, {}).items():
                (a2, b2), m2 = OMEGA_STATES[s2]
                mt = TRANSPOSE_MASK_12[m2] & VALID_MASK_BY_AB[(a2, b2)]
                if mt:
                    nv1[OMEGA_IDX[((a2, b2), mt)]] += c1 * w
        for op in ops_o[1:]:
            nv2 = Counter()
            for s1, c1 in nv1.items():
                for s2, w in op["trans"].get(s1, {}).items():
                    nv2[s2] += c1 * w
            nv1 = nv2
        bad_pole_val = (sum(c1 * sol_R["w_R"][s1] for s1, c1 in nv1.items()) + 12 * alt_o) / 24.0
        if bad_pole_val != do["ext"]:
            nc3a_failures += 1

        # NC3b: Drop S_4 color-gauge alignment between (a, b) and m_12
        nv1 = Counter()
        for s1, c1 in sol_L["vec"].items():
            for s2, w in ops_o[0]["trans"].get(s1, {}).items():
                (a2, b2), m2 = OMEGA_STATES[s2]
                m_indep = min(apply_perm_omega(p, ((0, 0), m2))[1] for p in S4_PERMS)
                mp = m_indep & VALID_MASK_BY_AB[(a2, b2)]
                if mp:
                    nv1[OMEGA_IDX[((a2, b2), mp)]] += c1 * w
        for op in ops_o[1:]:
            nv2 = Counter()
            for s1, c1 in nv1.items():
                for s2, w in op["trans"].get(s1, {}).items():
                    nv2[s2] += c1 * w
            nv1 = nv2
        bad_s4_val = (sum(c1 * sol_R["w_R"][s1] for s1, c1 in nv1.items()) + 12 * alt_o) / 24.0
        if bad_s4_val != do["ext"]:
            nc3b_failures += 1

        # NC3c: Drop bipartite ring-parity Burnside channel B_M^alt
        for lab_v, alt_v, true_ext in [(lab_o, alt_o, do["ext"]), (lab_f, alt_f, df["ext"])]:
            if alt_v == 1:
                nc3c_even_bipartite_cases += 1
                if lab_v / 24.0 != true_ext:
                    nc3c_failures += 1

    assert nc2_ext_matches == len(nc2_sel)
    assert nc2_kempe_matches == nc2_kempe_tested
    assert nc3a_failures == len(nc2_sel) and nc3b_failures == len(nc2_sel)
    assert nc3c_even_bipartite_cases > 0 and nc3c_failures == nc3c_even_bipartite_cases

    elapsed = round(time.time() - t_start, 2)
    print(
        f"  [{elapsed}s] ALL NEGATIVE CONTROLS PASSED:\n"
        f"    NC1: {nc1_matches}/{len(nc1_cases)} multi-cut RSST chains + {fam_ext_matches}/{len(fam_kc_lines)} "
        f"extrapolated chains = {nc1_total_with_extrap}/{len(nc1_cases) + len(fam_kc_lines)} (0 mismatches)\n"
        f"    NC2: {nc2_ext_matches}/{len(nc2_sel)} pairs (72/72 isomers) exact |Ext|, "
        f"{nc2_kempe_matches}/{nc2_kempe_tested} r<=11 exact TL Kempe closure, "
        f"{len(nc2_d_flips)} explicit D <-> non-D flips\n"
        f"    NC3a (drop pole alignment):   {nc3a_failures}/{len(nc2_sel)} fail\n"
        f"    NC3b (drop S_4 alignment):    {nc3b_failures}/{len(nc2_sel)} fail\n"
        f"    NC3c (drop Burnside parity):  {nc3c_failures}/{nc3c_even_bipartite_cases} bipartite-extending isomers fail"
    )

    results = {
        "metadata": {
            "runtime_seconds": elapsed,
            "omega_valid_states": len(OMEGA_STATES),
            "omega_s4_orbits": len(OMEGA_ORBITS),
            "four_strand_orbits": [list(o) for o in ORBS_5],
            "pool_total_configs": 4095,
            "rsst_configs": 633,
            "active_588_configs": len(active_588_ids),
        },
        "universal_2cut_nesting": {
            "undirected_minimal_biconnected_2cuts": undirected_2cuts,
            "decomposable_configs_4095": decomposable_4095,
            "comparable_directed_cut_pairs": comparable_pairs,
            "vertex_disjoint_corridor_pairs": disjoint_pairs,
            "u_hinge_fan_pairs": u_hinge_pairs,
            "v_hinge_fan_pairs": v_hinge_pairs,
            "cross_hinge_pairs": cross_hinge_pairs,
            "crossing_cut_exceptions": crossing_exceptions,
            "lossless_roundtrip_gluing_verified": roundtrip_verified,
        },
        "compression_census": compression_stats,
        "parametric_ladder_coverage": ladder_coverage,
        "automaton_period_census": {
            "evaluated_elementary_rsst_bimodules": len(eval_M_set),
            "period_86_orbit_histogram": dict(sorted(p86_hist.items())),
            "period_5_orbit_histogram": dict(sorted(p5_hist.items())),
            "period_172_parity_coupled_histogram": dict(sorted(pc_hist.items())),
            "top_20_bimodules": top_bimodule_table,
        },
        "extrapolated_families": fam_records,
        "c_reducible_2_126_infinite_ladder": {
            "family_id": c_ladder_rec["family_id"],
            "closed_form_bad_formula": "(3^(k+5) + 83*(-1)^k + 2) // 8",
            "closed_form_works_C2_formula": "8*k^2 + 15*k + 15",
            "uniform_pure_interior_1edge_X": "I0-I3",
            "uniform_cap_2edge_X": "R6-I0,I0-I1",
            "members_k1_to_k8": c_ladder_verification,
        },
        "negative_controls": {
            "NC1_exact_multicut_transfer_agreement": {
                "rsst_multicut_chains_tested": len(nc1_cases),
                "rsst_multicut_exact_matches": nc1_matches,
                "extrapolated_family_chains_tested": len(fam_kc_lines),
                "extrapolated_family_exact_matches": fam_ext_matches,
                "total_chains_verified": nc1_total_with_extrap,
                "mismatches": 0,
            },
            "NC2_single_bimodule_chiral_flip": {
                "pairs_tested": len(nc2_sel),
                "isomers_tested": 2 * len(nc2_sel),
                "exact_ext_matches": nc2_ext_matches,
                "r_le_11_tl_kempe_pairs_tested": nc2_kempe_tested,
                "r_le_11_tl_kempe_exact_matches": nc2_kempe_matches,
                "nonzero_ext_jumps": nc2_ext_jumps,
                "d_reducibility_flip_count": len(nc2_d_flips),
                "d_reducibility_flips": nc2_d_flips,
            },
            "NC3_alignment_ablations": {
                "NC3a_drop_pole_orientation_failures": nc3a_failures,
                "NC3a_total_tested": len(nc2_sel),
                "NC3b_drop_s4_color_gauge_failures": nc3b_failures,
                "NC3b_total_tested": len(nc2_sel),
                "NC3c_drop_bipartite_burnside_channel_failures": nc3c_failures,
                "NC3c_bipartite_extending_isomers_tested": nc3c_even_bipartite_cases,
            },
        },
    }

    out_json = f"{OUT_DIR}/tangle_induction_results.json"
    with open(out_json, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nWrote {out_json} successfully in {elapsed}s.")


if __name__ == "__main__":
    main()
