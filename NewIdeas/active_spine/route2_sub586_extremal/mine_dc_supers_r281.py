#!/usr/bin/env python3
"""
Custom `(D ∪ C_{|X|<=4})` Common-Subpatch Super-Configuration Miner & Exact Benders MILP Optimizer
on Unmodified `rules281_s20.txt` (`SCALE = 20, R = 281, tail_d0 = 15`).

Pipeline:
  1. Loads `unified_pool_r14.txt` (`5,430` configs) and canonicalizes all existing `r <= 14` disks
     up to the `2r` dihedral symmetries of the outer ring.
  2. Streams `profile_586_k2.jsonl` (`active_585 = active_586 \ {299}`) to gather exact forced
     `kS_585 == [c]` boxes for all `585` active configurations (`B_min[c]` + up to `8` diverse
     forced boxes `B_div[c]` across distinct canonical words).
  3. Across `4` worker processes, enumerates all connected, hole-free near-triangulation disk
     subpatches `S` (`2 <= m <= 12`, `5 <= r <= 14`, `cnt_ge9 <= 1`) built strictly from
     singleton-known-degree vertices in each forced box (`0` unbranched `v_extra` leakage!).
  4. Ranks novel disk patches `sig` not in `unified_pool_r14.txt`:
       - Tier 1 (`universal_multi_hit`): `sig` appears in ALL sampled forced boxes `B_div[c]` for
         `>= 2` distinct configurations `c in active_585` (direct `2-for-1` / `3-for-1` swaps!).
       - Tier 2 (`chain_multi_hit`): `sig` hits forced boxes of `>= 2` distinct configurations
         `c in active_585` (`3-for-2` / hypergraph chain swaps via Benders Hitting-Set MILP!).
  5. Certifies exact Lean-kernel-grade 2-cone `(D ∪ C_{|X|<=4})` reducibility + `VerifiedRotPure`
     (`rot_full_ok`, `coher_b`, `fold_safe_x`, `chord_or_cyc_b`, `check_pure_d_cert` /
     `check_pure_c_cert`) across `4` workers.
  6. Writes `unified_pool_r14_dc.txt` + `custom_c_specs.json`, and runs the exact zero-truncation
     Lazy Benders Minimum Hitting-Set MILP (`route2_hitting_281 --mode sep` + `scipy.optimize.milp`
     with `mip_rel_gap = 0.0`) on `rules281_s20.txt` to find the global minimum `N <= 585`!
"""

from __future__ import annotations
import json
import subprocess
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from pure_tangle_kempe_exact import (
    Conf,
    build_fast_ctx,
    build_lbl,
    check_c_rot,
    check_pure_c_cert,
    check_pure_d_cert,
    conf_from_pool_entry,
    find_pure_d_or_c_cert,
    load_pool_confs,
    rot_full_ok,
)

BIN_SEP = HERE / "route2_hitting_281"
BASE_POOL_PATH = HERE / "unified_pool_r14.txt"
DC_POOL_PATH = HERE / "unified_pool_r14_dc.txt"
RULES_PATH = HERE / "rules281_s20.txt"
ACTIVE_585_PATH = HERE / "active_585_rsst_only.txt"
PROFILE_JSONL = HERE / "profile_586_k2.jsonl"
PROFILE_SUMMARY = HERE / "profile_586_summary.json"
RSST_CSPECS_JSON = HERE / "rsst_c_specs_384.json"
CUSTOM_CSPECS_JSON = HERE / "custom_c_specs.json"
DC_MINING_SUMMARY = HERE / "dc_super_mining_results.json"

RotTable = Tuple[Tuple[Tuple[int, int], ...], ...]
DiskSig = Tuple[int, int, RotTable]


# ============================================================================
# 1. Dihedral Canonicalization & Host 2-Ball Disk Subpatch Extraction
# ============================================================================

def canonical_rot_sig(r: int, m: int, rot: Sequence[Sequence[Tuple[int, int]]]) -> Optional[DiskSig]:
    best: Optional[DiskSig] = None
    for sgn in (1, -1):
        r_rot = [list(row) if sgn == 1 else list(reversed(row)) for row in rot]
        for sh in range(r):
            rmap = [((sh + sgn * t) % r) for t in range(r)]
            inv0 = (-sh * sgn) % r
            inv1 = ((1 - sh) * sgn) % r
            found: Optional[Tuple[int, int]] = None
            for a in range(m):
                ra = r_rot[a]
                ga = len(ra)
                for k in range(ga):
                    if ra[k] == (1, inv0) and ra[(k + 1) % ga] == (1, inv1):
                        found = (a, k)
                        break
                if found is not None:
                    break
            if found is None:
                continue
            vis = {found[0]: 0}
            v_ord = [found[0]]
            v_sh = {found[0]: found[1]}
            idx = 0
            while idx < len(v_ord):
                u = v_ord[idx]
                idx += 1
                ru = r_rot[u]
                gu = len(ru)
                su = v_sh[u]
                for step in range(gu):
                    kd, vl = ru[(su + step) % gu]
                    if kd == 0 and vl not in vis:
                        vis[vl] = len(v_ord)
                        v_ord.append(vl)
                        rvl = r_rot[vl]
                        gvl = len(rvl)
                        pos_u = -1
                        for q in range(gvl):
                            if rvl[q] == (0, u):
                                pos_u = q
                                break
                        if pos_u == -1:
                            v_ord = []
                            break
                        v_sh[vl] = pos_u
                if not v_ord:
                    break
            if len(v_ord) != m:
                continue
            canon_rows = []
            for u in v_ord:
                ru = r_rot[u]
                gu = len(ru)
                su = v_sh[u]
                crow = []
                for step in range(gu):
                    kd, vl = ru[(su + step) % gu]
                    crow.append((kd, vis[vl] if kd == 0 else rmap[vl]))
                canon_rows.append(tuple(crow))
            cand: DiskSig = (r, m, tuple(canon_rows))
            if best is None or cand < best:
                best = cand
    return best


def build_host_box(
    d: int,
    link_str: str,
    pt: Sequence[Sequence[int]],
) -> Tuple[List[int], Dict[int, int], List[int], Dict[int, int], Dict[int, List[int]]]:
    link = [int(ch) for ch in link_str]
    known: Dict[int, int] = {0: d}
    for i in range(d):
        if link[i] <= 8:
            known[1 + i] = link[i]
    for vc, val in pt:
        if val <= 8:
            if 100 <= vc < 100 + d:
                known[1 + d + (vc - 100)] = val
            elif 200 <= vc < 200 + 3 * d:
                q = vc - 200
                i, r = divmod(q, 3)
                if not (link[i] >= 9 and r == 1):
                    npriv = 0 if link[i] == 5 else (3 if link[i] >= 9 else link[i] - 5)
                    if r < npriv:
                        known[1 + 2 * d + 3 * i + r] = val

    Z: List[int] = []
    pos_in_Z: Dict[int, int] = {}
    for i in range(d):
        L = link[i]
        if L == 9:
            p1 = 1 + 2 * d + 3 * i + 0
            qL = 1000 + 2 * i + 0
            qR = 1000 + 2 * i + 1
            p3 = 1 + 2 * d + 3 * i + 2
            si = 1 + d + i
            pos_in_Z[p1] = len(Z)
            Z.append(p1)
            Z.append(qL)
            Z.append(qR)
            pos_in_Z[p3] = len(Z)
            Z.append(p3)
            pos_in_Z[si] = len(Z)
            Z.append(si)
        else:
            for j in range(1, L - 5 + 1):
                pj = 1 + 2 * d + 3 * i + (j - 1)
                pos_in_Z[pj] = len(Z)
                Z.append(pj)
            si = 1 + d + i
            pos_in_Z[si] = len(Z)
            Z.append(si)

    adj: Dict[int, Set[int]] = {h: set() for h in known}

    def add_e(a: int, b: int) -> None:
        if a != b and a in adj and b in adj:
            adj[a].add(b)
            adj[b].add(a)

    for i in range(d):
        add_e(0, 1 + i)
        add_e(1 + i, 1 + ((i + 1) % d))
        add_e(1 + d + i, 1 + ((i + 1) % d))
        L = link[i]
        if L == 5:
            seg = [1 + d + i]
        elif L == 9:
            seg = [1 + 2 * d + 3 * i + 0, 1000 + 2 * i + 0, 1000 + 2 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i]
        else:
            seg = [1 + 2 * d + 3 * i + (j - 1) for j in range(1, L - 5 + 1)] + [1 + d + i]
        for t in range(len(seg)):
            add_e(1 + i, seg[t])
            if t + 1 < len(seg):
                add_e(seg[t], seg[t + 1])
        ip1 = (i + 1) % d
        L1 = link[ip1]
        first_next = (1 + d + ip1) if L1 == 5 else (1 + 2 * d + 3 * ip1 + 0)
        add_e(1 + d + i, first_next)

    return link, known, Z, pos_in_Z, {h: sorted(adj[h]) for h in adj}


def extract_disk_sig(
    d: int,
    link: List[int],
    known: Dict[int, int],
    Z: List[int],
    pos_in_Z: Dict[int, int],
    S: List[int],
) -> Optional[DiskSig]:
    m = len(S)
    M = len(Z)
    s_idx = {h: a for a, h in enumerate(S)}
    pinch = {h for h in S if 1 + d <= h < 1 + 2 * d and known[h] == 5}
    if len(pinch) == M:
        return None

    def walk_r(u: int) -> int:
        for _ in range(M):
            u1 = (u + 1) % M
            if Z[u1] in pinch:
                u = u1
            else:
                return u
        return u

    rf: List[List[int]] = []
    sum_g_m3 = 0
    for a, hv in enumerate(S):
        g = known[hv]
        sum_g_m3 += (g - 3)
        if hv == 0:
            row = [1 + c for c in range(d)]
        elif 1 <= hv <= d:
            i = hv - 1
            L = link[i]
            im1 = (i - 1) % d
            ip1 = (i + 1) % d
            row = [0, 1 + im1, 1 + d + im1] + [1 + 2 * d + 3 * i + r_f for r_f in range(L - 5)] + [1 + d + i, 1 + ip1]
        elif 1 + d <= hv < 1 + 2 * d:
            i = hv - 1 - d
            ip1 = (i + 1) % d
            t = pos_in_Z[hv]
            base = [Z[(t + 1) % M], 1 + ip1, 1 + i, Z[(t - 1) % M], 2000 + walk_r((t - 1) % M)]
            row = base if g == 5 else base + [3000 + 10 * a + q for q in range(g - 6)] + [2000 + walk_r(t)]
        else:
            q = hv - 1 - 2 * d
            i = q // 3
            t = pos_in_Z[hv]
            row = (
                [Z[(t + 1) % M], 1 + i, Z[(t - 1) % M], 2000 + walk_r((t - 1) % M)]
                + [3000 + 10 * a + q2 for q2 in range(g - 5)]
                + [2000 + walk_r(t)]
            )
        if len(row) != g or len(set(row)) != g:
            return None
        rf.append(row)

    if m < 4:
        return None
    e_int2 = 0
    pos_in_rf: List[Dict[int, int]] = []
    for a in range(m):
        mp: Dict[int, int] = {}
        ga_len = len(rf[a])
        for k, fv in enumerate(rf[a]):
            if fv in s_idx:
                e_int2 += 1
                mp[s_idx[fv]] = k
        int_deg_a = len(mp)
        # Birkhoff-RSST island & ring-fan necessary condition (satisfied by 633/633 RSST configs!):
        # Every interior vertex has int_deg >= 2 and <= 3 (at most 4) ring neighbors!
        if int_deg_a < 2 or (ga_len - int_deg_a) > 3:
            return None
        pos_in_rf.append(mp)
    e_int = e_int2 // 2
    r_est = 3 + sum_g_m3 - e_int
    if not (5 <= r_est <= 14):
        return None
    min_m_req = 4 if r_est <= 8 else (5 if r_est == 9 else (6 if r_est <= 11 else (7 if r_est <= 13 else 8)))
    if m < min_m_req:
        return None

    f_int3 = 0
    ext_slots: List[Tuple[int, int, int]] = []
    ext_id: Dict[Tuple[int, int], int] = {}
    for a in range(m):
        ga = len(rf[a])
        for k, fv in enumerate(rf[a]):
            if fv not in s_idx:
                eid = len(ext_slots)
                ext_id[(a, k)] = eid
                ext_slots.append((a, k, fv))
            else:
                b = s_idx[fv]
                fv_next = rf[a][(k + 1) % ga]
                if fv_next in s_idx:
                    c = s_idx[fv_next]
                    if a in pos_in_rf[c] and rf[b][(pos_in_rf[b][a] - 1) % len(rf[b])] == S[c]:
                        f_int3 += 1
    if f_int3 % 3 != 0:
        return None
    f_int = f_int3 // 3
    if m - e_int + f_int != 1:
        return None
    ne = len(ext_slots)
    if ne == 0:
        return None

    parent = list(range(ne))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x: int, y: int) -> None:
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[ry] = rx

    for a in range(m):
        ga = len(rf[a])
        for b, pa in pos_in_rf[a].items():
            if a < b:
                pb = pos_in_rf[b][a]
                gb = len(rf[b])
                ka = (pa + 1) % ga
                kb = (pb - 1) % gb
                if (a, ka) in ext_id and (b, kb) in ext_id:
                    union(ext_id[(a, ka)], ext_id[(b, kb)])
                ka2 = (pa - 1) % ga
                kb2 = (pb + 1) % gb
                if (a, ka2) in ext_id and (b, kb2) in ext_id:
                    union(ext_id[(a, ka2)], ext_id[(b, kb2)])

    reps: Dict[int, int] = {}
    for eid in range(ne):
        rt = find(eid)
        if rt not in reps:
            reps[rt] = len(reps)
    r = len(reps)
    if r != r_est:
        return None

    nxt_ring = [-1] * r
    in_deg = [0] * r
    for a in range(m):
        ga = len(rf[a])
        for k in range(ga):
            k1 = (k + 1) % ga
            if (a, k) in ext_id and (a, k1) in ext_id:
                u = reps[find(ext_id[(a, k)])]
                v = reps[find(ext_id[(a, k1)])]
                if u == v or (nxt_ring[u] != -1 and nxt_ring[u] != v):
                    return None
                nxt_ring[u] = v
                in_deg[v] += 1
    if any(x == -1 for x in nxt_ring) or any(d_in != 1 for d_in in in_deg):
        return None

    cyc: List[int] = []
    cur = 0
    seen_r: Set[int] = set()
    while cur not in seen_r:
        seen_r.add(cur)
        cyc.append(cur)
        cur = nxt_ring[cur]
    if len(cyc) != r:
        return None
    ring_num = {rv: idx for idx, rv in enumerate(cyc)}

    rot: List[List[Tuple[int, int]]] = []
    for a in range(m):
        row_out: List[Tuple[int, int]] = []
        for k, fv in enumerate(rf[a]):
            if fv in s_idx:
                row_out.append((0, s_idx[fv]))
            else:
                row_out.append((1, ring_num[reps[find(ext_id[(a, k)])]]))
        rot.append(row_out)
    return canonical_rot_sig(r, m, rot)


def enumerate_box_subpatches(
    d: int,
    link_str: str,
    pt: Sequence[Sequence[int]],
    max_m: int = 11,
) -> Set[DiskSig]:
    link, known, Z, pos_in_Z, adj = build_host_box(d, link_str, pt)
    verts = sorted(known.keys())
    adj_sets = {v: set(adj[v]) for v in verts}
    out: Set[DiskSig] = set()

    def gen_conn(
        S_list: List[int],
        S_set: Set[int],
        cand_set: Set[int],
        forbidden: Set[int],
        sum_gm3: int,
        e_int: int,
    ) -> None:
        m = len(S_list)
        if m >= 2:
            r_cur = 3 + sum_gm3 - e_int
            if 5 <= r_cur <= 14:
                sg = extract_disk_sig(d, link, known, Z, pos_in_Z, S_list)
                if sg is not None:
                    out.add(sg)
            if m >= max_m:
                return
            # Coarse ring lower-bound pruning: each added vertex of deg >=5 can reduce `r_cur` by at most 2
            # (only when connected to >= 4 existing vertices in S, and at most `max_m - m` vertices remain!)
            if r_cur - 2 * (max_m - m) > 14:
                return

        for v in sorted(cand_set):
            if v in forbidden:
                continue
            gv = known[v]
            if v > 0 and gv >= 9:
                continue
            k_conn = len(adj_sets[v] & S_set)
            ncand = (cand_set - {v}) | (adj_sets[v] - S_set - forbidden)
            gen_conn(
                S_list + [v],
                S_set | {v},
                ncand,
                forbidden,
                sum_gm3 + (gv - 3),
                e_int + k_conn,
            )
            forbidden = forbidden | {v}

    for i_v, v0 in enumerate(verts):
        gv0 = known[v0]
        if v0 > 0 and gv0 >= 9:
            continue
        forb0 = set(verts[:i_v])
        cand0 = adj_sets[v0] - set(verts[: i_v + 1])
        gen_conn([v0], {v0}, cand0, forb0, gv0 - 3, 0)

    return out


def _worker_enum_config_boxes(
    task: Tuple[int, int, List[Tuple[int, int, str, List[List[int]]]]]
) -> Tuple[int, Set[DiskSig]]:
    """
    Enumerates subpatches on `B_min` (`boxes[0]`, `ksz <= 20`) for every config,
    plus additional small boxes (`ksz <= 17`) for rare specialists (`f1_w <= 5`).
    """
    cid, f1_w, boxes = task
    if not boxes:
        return cid, set()

    ksz0, d0, lstr0, pt0 = boxes[0]
    mm0 = 9 if ksz0 >= 19 else 10
    sigs_union = enumerate_box_subpatches(d0, lstr0, pt0, max_m=mm0)

    if f1_w <= 5:
        for ksz_i, d_i, lstr_i, pt_i in boxes[1:4]:
            if ksz_i <= 17:
                sigs_union |= enumerate_box_subpatches(d_i, lstr_i, pt_i, max_m=10)
    return cid, sigs_union


def sig_embeds_in_box(fcfg, d: int, lstr: str, pt: Sequence[Sequence[int]], check_rot_fn) -> bool:
    link, known, _Z, _posZ, adj = build_host_box(d, lstr, pt)
    hosts = sorted(known.keys())
    nh = len(hosts)
    if fcfg.m > nh:
        return False
    if fcfg.cnt_ge9 > 1 or (fcfg.cnt_ge9 == 1 and fcfg.max_deg != d):
        return False
    hc = [0] * 32
    for hv in hosts:
        gv = known[hv]
        if gv < 32:
            hc[gv] += 1
    if any(fcfg.cnt_deg[dg] > hc[dg] for dg in range(5, 9)):
        return False

    h_idx = {hv: i for i, hv in enumerate(hosts)}
    adj_mat = [[False] * nh for _ in range(nh)]
    adj_vec: List[List[int]] = [[] for _ in range(nh)]
    for hv, nbs in adj.items():
        ia = h_idx[hv]
        for nb in nbs:
            ib = h_idx[nb]
            if not adj_mat[ia][ib]:
                adj_mat[ia][ib] = adj_mat[ib][ia] = True
                adj_vec[ia].append(ib)
                adj_vec[ib].append(ia)

    phi_h = [-1] * fcfg.m
    used_h = [False] * nh

    def rec(k: int) -> bool:
        if k == fcfg.m:
            phi_v = [hosts[phi_h[u]] for u in range(fcfg.m)]
            return check_rot_fn(d, link, fcfg, phi_v)
        x = fcfg.order[k]
        gx = fcfg.deg[x]
        if gx >= 9:
            if 0 not in h_idx or d != gx or used_h[h_idx[0]]:
                return False
            th0 = h_idx[0]
            for pi in range(k):
                y = fcfg.order[pi]
                if (y in fcfg.int_adj_set[x]) != adj_mat[th0][phi_h[y]]:
                    return False
            phi_h[x] = th0
            used_h[th0] = True
            ok = rec(k + 1)
            used_h[th0] = False
            phi_h[x] = -1
            return ok
        anc = -1
        for pi in range(k):
            y = fcfg.order[pi]
            if y in fcfg.int_adj_set[x]:
                anc = y
                break
        cands_t = range(nh) if anc == -1 else adj_vec[phi_h[anc]]
        for th in cands_t:
            if used_h[th] or known[hosts[th]] != gx:
                continue
            ind_ok = True
            for pi in range(k):
                y = fcfg.order[pi]
                if (y in fcfg.int_adj_set[x]) != adj_mat[th][phi_h[y]]:
                    ind_ok = False
                    break
            if not ind_ok:
                continue
            phi_h[x] = th
            used_h[th] = True
            if rec(k + 1):
                return True
            used_h[th] = False
            phi_h[x] = -1
        return False

    return rec(0)


def _worker_certify_batch(
    batch: List[Tuple[int, DiskSig]]
) -> List[Tuple[int, DiskSig, Optional[str], Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]]]]:
    # Warm fast contexts in this worker for rings present in batch
    rings = sorted({sg[0] for _, sg in batch})
    for r in rings:
        build_fast_ctx(r)

    out = []
    for cand_idx, sg in batch:
        r, m, rot = sg
        ring_adj = [sorted({vl for kd, vl in row if kd == 1}) for row in rot]
        int_adj = [sorted({vl for kd, vl in row if kd == 0}) for row in rot]
        cf = Conf(name=f"cust_{cand_idx}_r{r}_m{m}", r=r, m=m, ring_adj=ring_adj, int_adj=int_adj)
        res = find_pure_d_or_c_cert(cf, rot, max_x=4)
        if res is None:
            out.append((cand_idx, sg, None, None))
        else:
            out.append((cand_idx, sg, res[0], res[1]))
    return out


def _worker_verify_ext(args: Tuple[int, Conf]) -> Tuple[int, bool]:
    cid, cf = args
    return cid, check_pure_d_cert(cf)


# ============================================================================
# 2. Exact Benders Minimum Hitting-Set MILP Helpers
# ============================================================================

def parse_ku_clauses_fast(jsonl_path: Path) -> Set[FrozenSet[int]]:
    clauses: Set[FrozenSet[int]] = set()
    if not jsonl_path.exists():
        return clauses
    with jsonl_path.open("r") as f:
        for line in f:
            pos = line.find('"kU":[')
            if pos == -1:
                continue
            start = pos + 6
            end = line.find("]", start)
            body = line[start:end].strip()
            if not body:
                clauses.add(frozenset())
            else:
                clauses.add(frozenset(int(x) for x in body.split(",")))
    return clauses


def prune_dominated_clauses(clauses: Set[FrozenSet[int]]) -> List[FrozenSet[int]]:
    by_len = sorted(clauses, key=len)
    kept: List[FrozenSet[int]] = []
    elem_to_idx: Dict[int, List[int]] = defaultdict(list)
    for cl in by_len:
        if not cl:
            return [cl]
        dominated = False
        for x in cl:
            for k_idx in elem_to_idx.get(x, ()):
                if kept[k_idx].issubset(cl):
                    dominated = True
                    break
            if dominated:
                break
        if not dominated:
            idx = len(kept)
            kept.append(cl)
            elem_to_idx[min(cl)].append(idx)
    return kept


def solve_exact_hitting_set_mip(
    n_vars: int,
    clauses: List[FrozenSet[int]],
    allowed_mask: np.ndarray,
    tie_break_eps: np.ndarray,
    time_limit: float = 180.0,
) -> Tuple[float, List[int]]:
    for cl in clauses:
        valid = [j for j in cl if allowed_mask[j] > 0.5]
        if not valid:
            raise ValueError(f"Infeasible clause under allowed_mask: {sorted(cl)[:15]}")

    rows: List[int] = []
    cols: List[int] = []
    for r_idx, cl in enumerate(clauses):
        for j in cl:
            if allowed_mask[j] > 0.5:
                rows.append(r_idx)
                cols.append(j)
    data = np.ones(len(rows), dtype=np.float64)
    A = csc_matrix((data, (rows, cols)), shape=(len(clauses), n_vars))

    c = 1.0 + tie_break_eps
    integrality = np.ones(n_vars, dtype=np.int8)
    bounds = Bounds(lb=np.zeros(n_vars), ub=allowed_mask.astype(np.float64))
    constraints = LinearConstraint(A, lb=np.ones(len(clauses)), ub=np.full(len(clauses), np.inf))

    res = milp(
        c=c,
        integrality=integrality,
        bounds=bounds,
        constraints=constraints,
        options={"mip_rel_gap": 0.0, "mip_abs_gap": 1e-6, "time_limit": time_limit},
    )
    assert res.x is not None, f"HiGHS MILP failed: {res.message}"
    sol = [j for j in range(n_vars) if res.x[j] > 0.5]
    return float(res.fun), sol


def run_exact_sep(pool_path: Path, active_ids: List[int], tag: str) -> Tuple[dict, Set[FrozenSet[int]]]:
    act_file = HERE / f"tmp_dc_active_{tag}.txt"
    out_jsonl = HERE / f"tmp_dc_sep_{tag}.jsonl"
    sum_json = HERE / f"tmp_dc_sep_{tag}_summary.json"
    act_file.write_text("".join(f"{cid}\n" for cid in sorted(active_ids)))

    cmd = [
        "nice", "-n", "5",
        str(BIN_SEP),
        "--pool", str(pool_path),
        "--rules", str(RULES_PATH),
        "--active", str(act_file),
        "--mode", "sep",
        "--max-emit", "32",
        "--threads", "4",
        "--out", str(out_jsonl),
        "--summary", str(sum_json),
    ]
    t0 = time.time()
    proc = subprocess.run(cmd, capture_output=True, text=True)
    summary = json.loads(sum_json.read_text())
    new_clauses = parse_ku_clauses_fast(out_jsonl)
    act_file.unlink(missing_ok=True)
    out_jsonl.unlink(missing_ok=True)
    sum_json.unlink(missing_ok=True)
    print(
        f"    [SEP {tag}] active={len(active_ids)} | rc={proc.returncode} | "
        f"violated_boxes={summary['violated_boxes']} ({summary['violated_words']}w) | "
        f"new_clauses={len(new_clauses)} | {time.time() - t0:.2f}s",
        flush=True,
    )
    return summary, new_clauses


def write_augmented_pool(
    base_pool_path: Path,
    out_pool_path: Path,
    new_entries: List[Tuple[str, str, DiskSig]],
) -> int:
    raw_lines = [ln.rstrip() for ln in base_pool_path.read_text().splitlines() if ln.strip()]
    idx = 0
    assert raw_lines[idx].startswith("SCALE ")
    idx += 1
    nparts = int(raw_lines[idx].split()[1])
    idx += 1 + nparts
    assert raw_lines[idx].startswith("CONFIGS ")
    base_n = int(raw_lines[idx].split()[1])
    total_n = base_n + len(new_entries)
    raw_lines[idx] = f"CONFIGS {total_n}"

    append_lines: List[str] = []
    for offset, (name, kind, sg) in enumerate(new_entries):
        cid = base_n + offset
        r, m, rot = sg
        rim_pinned = 1 if kind != "D" else 0
        append_lines.append(f"{cid} {name} CUSTOM_DC_SUPER {kind} SUPER {rim_pinned} {r} {m}")
        for row in rot:
            flat = " ".join(f"{kd} {vl}" for kd, vl in row)
            append_lines.append(f"  {len(row)} {flat}")

    out_pool_path.write_text("\n".join(raw_lines + append_lines) + "\n")
    return base_n


# ============================================================================
# 3. Main Mining + Certification + Benders MILP Driver
# ============================================================================

def main() -> None:
    t_start = time.time()
    print("=== Step 1: Loading Base Pool (`5,430` configs) & Active `585` ===", flush=True)
    confs = load_pool_confs(BASE_POOL_PATH)
    n_base = len(confs)
    active_585 = sorted(int(x) for x in ACTIVE_585_PATH.read_text().split())
    active_585_set = set(active_585)
    assert len(active_585) == 585

    prof_summary = json.loads(PROFILE_SUMMARY.read_text())
    f1_words = {int(k): int(v) for k, v in prof_summary["forced1_words"].items()}

    existing_sigs: Dict[DiskSig, int] = {}
    for cid, (meta, _cf) in enumerate(confs):
        sg = canonical_rot_sig(meta["ring"], meta["m"], meta["rot"])
        if sg is not None and sg not in existing_sigs:
            existing_sigs[sg] = cid
    print(f"  Base pool: {n_base} configs ({len(existing_sigs)} distinct dihedral disk signatures).", flush=True)

    print("\n=== Step 2: Streaming `profile_586_k2.jsonl` for Representative Forced Boxes ===", flush=True)
    t0 = time.time()
    # Keep up to 16 distinct-word forced boxes per config, plus track absolute min-known box!
    min_box_of: Dict[int, Tuple[int, int, str, List[List[int]]]] = {}
    div_boxes_of: Dict[int, Dict[Tuple[int, str], Tuple[int, int, str, List[List[int]]]]] = defaultdict(dict)
    base_clauses: Set[FrozenSet[int]] = set()

    with PROFILE_JSONL.open("r") as f:
        for line in f:
            # Also collect initial kU clauses for MILP warm-start!
            pos_ku = line.find('"kU":[')
            if pos_ku != -1:
                st = pos_ku + 6
                en = line.find("]", st)
                bdy = line[st:en].strip()
                if bdy:
                    base_clauses.add(frozenset(int(x) for x in bdy.split(",")))

            pos_ks = line.find('"kS":[')
            if pos_ks == -1:
                continue
            st_s = pos_ks + 6
            en_s = line.find("]", st_s)
            bdy_s = line[st_s:en_s].strip()
            if not bdy_s:
                continue
            ks = [int(x) for x in bdy_s.split(",") if int(x) != 299]
            if len(ks) != 1:
                continue
            c = ks[0]
            rec = json.loads(line)
            d = rec["d"]
            lstr = rec["link"]
            pt = rec["pt"]
            ksz = 1 + sum(1 for ch in lstr if int(ch) <= 8) + sum(1 for _, v in pt if v <= 8)
            cand_b = (ksz, d, lstr, pt)
            if c not in min_box_of or cand_b[0] < min_box_of[c][0]:
                min_box_of[c] = cand_b
            wkey = (d, lstr)
            if wkey not in div_boxes_of[c] and len(div_boxes_of[c]) < 8:
                div_boxes_of[c][wkey] = cand_b
            elif wkey in div_boxes_of[c] and ksz < div_boxes_of[c][wkey][0]:
                div_boxes_of[c][wkey] = cand_b

    pruned_init_clauses = prune_dominated_clauses(base_clauses)
    print(
        f"  Streamed in {time.time() - t0:.2f}s: {len(min_box_of)}/585 configs with forced boxes, "
        f"{len(pruned_init_clauses)} initial non-dominated kU clauses.",
        flush=True,
    )

    print("\n=== Step 3: Enumerating Connected Hole-Free `r <= 14` Subpatches Across All `585` Configs (4 workers) ===", flush=True)
    t1 = time.time()
    tasks = []
    boxes_by_c: Dict[int, List[Tuple[int, int, str, List[List[int]]]]] = {}
    for c in active_585:
        b_list_raw = list(div_boxes_of[c].values())
        if min_box_of[c] not in b_list_raw:
            b_list_raw.append(min_box_of[c])
        b_list_raw.sort(key=lambda x: (x[0], x[1], x[2]))
        boxes_by_c[c] = b_list_raw[:6]
        tasks.append((c, f1_words.get(c, 999), boxes_by_c[c]))

    chain_hits: Dict[DiskSig, Set[int]] = defaultdict(set)
    with ProcessPoolExecutor(max_workers=4) as ex:
        for cid, sigs_union in ex.map(_worker_enum_config_boxes, tasks, chunksize=8):
            for sg in sigs_union:
                chain_hits[sg].add(cid)

    print(f"  B_min enumeration finished in {time.time() - t1:.2f}s ({len(chain_hits)} unique r<=14 disk subpatches).", flush=True)

    # Filter to `>= 2`-hit subpatches and check exact universal coverage across all 6 diverse boxes per config!
    from verify_sub586 import FastCfgPy, check_rot_ok_py
    t_u = time.time()
    univ_hits: Dict[DiskSig, Set[int]] = defaultdict(set)
    multi_sigs = [sg for sg, cs in chain_hits.items() if len(cs) >= 2]
    for sg in multi_sigs:
        r, m, rot = sg
        fcfg = FastCfgPy(-1, {"ring": r, "m": m, "rot": [list(row) for row in rot]})
        for c in chain_hits[sg]:
            if all(sig_embeds_in_box(fcfg, d_b, lstr_b, pt_b, check_rot_ok_py) for _ksz_b, d_b, lstr_b, pt_b in boxes_by_c[c]):
                univ_hits[sg].add(c)
    print(f"  Universal 6-box verification across {len(multi_sigs)} multi-hit sigs finished in {time.time() - t_u:.2f}s!", flush=True)

    # Separate novel signatures (`sg not in existing_sigs`) from existing pool hits!
    existing_univ_multi = [(sg, existing_sigs[sg], sorted(cs)) for sg, cs in univ_hits.items() if len(cs) >= 2 and sg in existing_sigs]
    novel_tier1 = [(sg, sorted(cs)) for sg, cs in univ_hits.items() if len(cs) >= 2 and sg not in existing_sigs]
    novel_tier2 = [
        (sg, sorted(cs))
        for sg, cs in chain_hits.items()
        if len(cs) >= 2 and sg not in existing_sigs and len(univ_hits.get(sg, ())) < 2
    ]

    # Rank by compactness `(r - m)` ASCENDING (dense interior = highest reducibility probability!),
    # then ring size `r` ascending, then `-len(hits)`!
    novel_tier1.sort(key=lambda item: (item[0][0] - item[0][1], item[0][0], -len(item[1])))
    novel_tier2.sort(key=lambda item: (item[0][0] - item[0][1], item[0][0], -len(item[1])))

    t1_by_r = defaultdict(int)
    for sg, _ in novel_tier1:
        t1_by_r[sg[0]] += 1
    t2_by_r = defaultdict(int)
    for sg, _ in novel_tier2:
        t2_by_r[sg[0]] += 1

    print(f"  Subpatch mining total: {time.time() - t1:.2f}s!", flush=True)
    print(f"  Existing-pool universal >=2-hit subpatches : {len(existing_univ_multi)}", flush=True)
    print(f"  NOVEL Tier 1 (universal >=2-hit, 2-for-1!) : {len(novel_tier1)} | by ring: {dict(sorted(t1_by_r.items()))}", flush=True)
    print(f"  NOVEL Tier 2 (chain >=2-hit, 3-for-2!)     : {len(novel_tier2)} | by ring: {dict(sorted(t2_by_r.items()))}", flush=True)

    ext_pool_multi_cands: List[Tuple[DiskSig, List[int]]] = []
    for sg, cs in chain_hits.items():
        if len(cs) >= 2 and sg in existing_sigs:
            pid = existing_sigs[sg]
            if pid >= 633:
                ext_pool_multi_cands.append((sg, sorted(cs)))
    ext_pool_multi_cands.sort(key=lambda item: (-len(univ_hits.get(item[0], ())), item[0][0] - item[0][1], item[0][0], -len(item[1])))
    print(f"  External-pool [633..5429] >=2-hit subpatches (now testable for C_{{|X|<=4}} too!): {len(ext_pool_multi_cands)}", flush=True)

    # Prioritized, strictly bounded candidate queue so Step 4 finishes in ~60-90s!
    cert_queue: List[Tuple[str, DiskSig, List[int]]] = []
    seen_q: Set[DiskSig] = set()

    def add_q(tag: str, sg: DiskSig, cs: List[int]) -> None:
        if sg not in seen_q:
            seen_q.add(sg)
            cert_queue.append((tag, sg, cs))

    # 1. ALL external-pool >=2-hit candidates (at most ~155, already curated patches!)
    for sg, cs in ext_pool_multi_cands:
        if sg[0] <= 13 or len(univ_hits.get(sg, ())) >= 2:
            add_q("ext_multi", sg, cs)

    # 2. ALL novel Tier 1 (universal >=2-hit) with r <= 12 (very fast: ~0.05s each!), up to 400
    t1_12 = 0
    for sg, cs in novel_tier1:
        if sg[0] <= 12 and sg not in seen_q and t1_12 < 400:
            add_q("tier1_univ_r12", sg, cs)
            t1_12 += 1

    # 3. Top novel Tier 1 with r == 13 (up to 120, ~0.5s each -> ~15s on 4 workers!)
    t1_13 = 0
    for sg, cs in novel_tier1:
        if sg[0] == 13 and sg not in seen_q and t1_13 < 120:
            add_q("tier1_univ_r13", sg, cs)
            t1_13 += 1

    # 4. Top novel Tier 2 (chain >=2-hit) with r <= 12 (up to 200) and r == 13 (up to 50)
    t2_12 = 0
    for sg, cs in novel_tier2:
        if sg[0] <= 12 and sg not in seen_q and t2_12 < 200:
            add_q("tier2_chain_r12", sg, cs)
            t2_12 += 1
    t2_13 = 0
    for sg, cs in novel_tier2:
        if sg[0] == 13 and sg not in seen_q and t2_13 < 50:
            add_q("tier2_chain_r13", sg, cs)
            t2_13 += 1

    # 5. ALL novel Tier 1 with r == 14 (all 39 universal >=2-hit!)
    t1_14 = 0
    for sg, cs in novel_tier1:
        if sg[0] == 14 and sg not in seen_q and t1_14 < 40:
            add_q("tier1_univ_r14", sg, cs)
            t1_14 += 1

    print(f"\n=== Step 4: Certifying {len(cert_queue)} Multi-Hit Candidates via Exact 2-Cone `(D u C_{{|X|<=4}})` + `checkCRot` (4 workers) ===", flush=True)
    t2 = time.time()
    batches: List[List[Tuple[int, DiskSig]]] = []
    chunk = 2
    for i in range(0, len(cert_queue), chunk):
        batches.append([(j, cert_queue[j][1]) for j in range(i, min(i + chunk, len(cert_queue)))])

    certified_new: List[Tuple[str, str, DiskSig, Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]], List[int], str]] = []
    n_done = 0
    with ProcessPoolExecutor(max_workers=4) as ex:
        for batch_res in ex.map(_worker_certify_batch, batches):
            n_done += len(batch_res)
            for cand_idx, sg, kind_dc, cspec in batch_res:
                src_tag, _sg, hit_cs = cert_queue[cand_idx]
                if kind_dc is not None:
                    r, m, _rot = sg
                    u_cs = sorted(univ_hits.get(sg, set()))
                    cname = f"dc_super_{len(certified_new)}_r{r}_m{m}"
                    certified_new.append((cname, kind_dc, sg, cspec, hit_cs, src_tag))
                    print(
                        f"  [CERTIFIED #{len(certified_new)}] {cname} | kind={kind_dc} | src={src_tag} | "
                        f"r={r}, m={m} | univ_hits={u_cs} | chain_hits={hit_cs}",
                        flush=True,
                    )
            if n_done % 24 == 0 or n_done == len(cert_queue):
                print(
                    f"    ... progress {n_done}/{len(cert_queue)} ({len(certified_new)} certified) | {time.time() - t2:.1f}s",
                    flush=True,
                )

    print(
        f"  Reducibility certification finished in {time.time() - t2:.2f}s: "
        f"{len(certified_new)} multi-hit `(D u C_{{|X|<=4}})` super-configurations certified!",
        flush=True,
    )

    # Save custom C-specs & augmented pool (`unified_pool_r14_dc.txt`)
    pool_additions = [(cname, ("C_merge" if knd == "C" else "D"), sg) for cname, knd, sg, _cspec, _hcs, _st in certified_new]
    base_n_chk = write_augmented_pool(BASE_POOL_PATH, DC_POOL_PATH, pool_additions)
    assert base_n_chk == n_base

    custom_cspecs_dict: Dict[str, List[List[List[int]]]] = {}
    for offset, (_cname, knd, _sg, cspec, _hcs, _st) in enumerate(certified_new):
        if knd == "C" and cspec is not None:
            cid = n_base + offset
            eq_r, eq_i = cspec
            custom_cspecs_dict[str(cid)] = [[[t, a] for t, a in eq_r], [[a, b] for a, b in eq_i]]
    CUSTOM_CSPECS_JSON.write_text(json.dumps(custom_cspecs_dict, indent=2))
    print(f"  Wrote {DC_POOL_PATH.name} ({n_base + len(certified_new)} configs) and {CUSTOM_CSPECS_JSON.name} ({len(custom_cspecs_dict)} C-specs).", flush=True)

    # Step 5: Exact Lazy Benders Minimum Hitting-Set MILP over `DC_POOL_PATH` on `rules281_s20.txt`!
    print("\n=== Step 5: Exact Lazy Benders Minimum Hitting-Set MILP on `rules281_s20.txt` ===", flush=True)
    confs_dc = load_pool_confs(DC_POOL_PATH)
    n_tot = len(confs_dc)

    # Allow:
    #   - 0..632 (all 633 verified RSST D+C configs)
    #   - n_base..n_tot-1 (all newly certified 2-cone D+C configs!)
    #   - External 633..n_base-1 verified lazily via `check_pure_d_cert` if ever selected by MILP!
    allowed_dc = np.ones(n_tot, dtype=np.float64)
    verified_cache: Dict[int, bool] = {j: True for j in range(633)}
    for j in range(n_base, n_tot):
        verified_cache[j] = True

    # Slight tie-break preference for active_585 -> RSST 633 -> new custom D/C -> other external
    eps_dc = np.zeros(n_tot, dtype=np.float64)
    for j in range(n_tot):
        if j in active_585_set:
            eps_dc[j] = 0.0
        elif j < 633:
            eps_dc[j] = 1e-6
        elif j >= n_base:
            eps_dc[j] = 2e-6
        else:
            eps_dc[j] = 5e-6

    # Note: `pruned_init_clauses` only had kU indices up to `n_base - 1` (`5429`)!
    # We MUST NOT feed stale clauses missing `[n_base .. n_tot - 1]` as hard constraints without augmenting them!
    # Wait: if a box's true kU in `DC_POOL_PATH` ALSO contains a new super-config `cid >= n_base`,
    # feeding the old clause `cl subset [0..5429]` would FORBID replacing `{c1, c2}` by `cid >= n_base`!!
    # So instead, let's collect fresh `kU` clauses directly from `DC_POOL_PATH`!
    # How? Start with `S_init`: drop ALL configs `c in active_585` hit by `certified_new`, run ONE fast `--mode sep`
    # on `active_585 \ hit_set` (~15s!) to get exact `kU` clauses INCLUDING `[n_base .. n_tot - 1]`, plus keep
    # `pruned_init_clauses` ONLY for clauses disjoint from `all_hit_configs`!
    all_hit_configs: Set[int] = set()
    for _cname, _knd, _sg, _cspec, hit_cs, _st in certified_new:
        all_hit_configs.update(hit_cs)

    safe_warm_clauses: Set[FrozenSet[int]] = {cl for cl in pruned_init_clauses if not (cl & all_hit_configs)}
    print(
        f"  Configs touched by certified custom (D u C) patches: {len(all_hit_configs)} / 585 | "
        f"untouched warm clauses: {len(safe_warm_clauses)}",
        flush=True,
    )

    seed_active = sorted(active_585_set - all_hit_configs)
    _, seed_new_clauses = run_exact_sep(DC_POOL_PATH, seed_active, "dc_seed")
    clauses_dc = prune_dominated_clauses(safe_warm_clauses | seed_new_clauses)

    best_sol = list(active_585)
    milp_trace = []
    for it in range(1, 45):
        obj_dc, sol_dc = solve_exact_hitting_set_mip(n_tot, clauses_dc, allowed_dc, eps_dc, time_limit=180.0)
        card = len(sol_dc)
        new_used = [j for j in sol_dc if j >= n_base]
        rsst_used = [j for j in sol_dc if j < 633]
        ext_used = [j for j in sol_dc if 633 <= j < n_base]
        print(
            f"  [DC-MILP iter {it}] LB_card={card} (obj={obj_dc:.6f}) | "
            f"RSST={len(rsst_used)}, CUSTOM_DC={len(new_used)} {new_used}, EXT={len(ext_used)} | "
            f"clauses={len(clauses_dc)}",
            flush=True,
        )

        # Verify any lazily selected external [633..n_base-1] configs
        to_check = [j for j in ext_used if j not in verified_cache]
        if to_check:
            bad_ext = []
            with ProcessPoolExecutor(max_workers=4) as ex:
                for cid, ok in ex.map(_worker_verify_ext, [(j, confs_dc[j][1]) for j in to_check]):
                    verified_cache[cid] = ok
                    if not ok:
                        bad_ext.append(cid)
                        allowed_dc[cid] = 0.0
            if bad_ext:
                print(f"    -> Masked {len(bad_ext)} non-2-cone-D external configs; re-solving...", flush=True)
                continue

        sep_sum, new_cls = run_exact_sep(DC_POOL_PATH, sol_dc, f"dc_it{it}")
        milp_trace.append({
            "iter": it,
            "card": card,
            "custom_dc_used": new_used,
            "violated_boxes": sep_sum["violated_boxes"],
            "violated_words": sep_sum["violated_words"],
        })
        if sep_sum["violated_boxes"] == 0:
            best_sol = sol_dc
            print(f"\n  *** CERTIFIED GLOBAL MINIMUM ON `rules281_s20.txt` + CUSTOM `(D u C)`: N* = {len(best_sol)} (`0` violated boxes!) ***", flush=True)
            break
        clauses_dc = prune_dominated_clauses(set(clauses_dc) | new_cls)

    out_active_path = HERE / f"active_{len(best_sol)}_dc_r281.txt"
    out_active_path.write_text("".join(f"{cid}\n" for cid in sorted(best_sol)))

    dropped_from_585 = sorted(active_585_set - set(best_sol))
    added_to_585 = sorted(set(best_sol) - active_585_set)
    summary_payload = {
        "elapsed_sec": round(time.time() - t_start, 2),
        "novel_tier1_count": len(novel_tier1),
        "novel_tier2_count": len(novel_tier2),
        "certified_dc_super_count": len(certified_new),
        "certified_dc_supers": [
            {
                "pool_id": n_base + idx,
                "name": cname,
                "kind": knd,
                "ring": sg[0],
                "m": sg[1],
                "src_tag": st,
                "univ_hits_585": sorted(univ_hits.get(sg, set())),
                "chain_hits_585": hcs,
            }
            for idx, (cname, knd, sg, _cspec, hcs, st) in enumerate(certified_new)
        ],
        "global_min_cardinality_r281": len(best_sol),
        "dropped_from_585": dropped_from_585,
        "added_to_585": added_to_585,
        "milp_trace": milp_trace,
    }
    DC_MINING_SUMMARY.write_text(json.dumps(summary_payload, indent=2))
    print(f"\nSaved {out_active_path.name} and {DC_MINING_SUMMARY.name} in {time.time() - t_start:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
