#!/usr/bin/env python3
"""High-End Ultra-Low-R Booster & Complete Pareto Sweep (C = 613..640):
Combines:
  1. Exact Pointwise Hub MILP Refactor (overlapping +6/+12 & Closed-Kite -6 hole-punch box algebra)
  2. Subsumption-Aware Multi-Box Hull Collapse (simultaneously deleting ALL subsumed boxes k <= B
     so B never double-counts +12 at receivers; single & mirror-paired; plus excess-core & -6 overlap clamps)
  3. Signed Closed-Kite Default + MDD Hole-Punch Synthesis (replacing k >= 3 positive boxes with
     outer hull (+6, H) minus r <= k - 2 Closed-Kite (-6, E_t) false-positive exceptions)
  4. Subsumption-Enhanced VIOL_KU Hitting-Set Co-Design at C = 635..640 (over 1,037 kc-verified subs=0
     Pure-D configs, prioritizing @tangle-induction ladders) and C = 613..632 shelf compression.
  5. Zero-trust verification via official fast_compress (--mode sep) and fast_compress_3b (--allow-chiral).
"""
import collections as C
import glob
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FABLE_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code/fable"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"

sys.path.insert(0, FAM_CODE)
sys.path.insert(0, FABLE_CODE)
sys.path.insert(0, BEAT_DIR)
sys.path.insert(0, T1_DIR)

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import common, merge, rules_io  # noqa: E402
import explore_levelset as el  # noqa: E402
import test_overlap_levelset as tol  # noqa: E402
import verify_compact_4ct as v4  # noqa: E402

ROOT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/chiral_dual"
WORK_DIR = os.path.join(ROOT_DIR, "work")
PLUS_DIR = os.path.join(ROOT_DIR, "plus_s2")
BANKS_DIR = os.path.join(ROOT_DIR, "banks")
sys.path.insert(0, ROOT_DIR)

import sweep_high_c_low_r as sw  # noqa: E402

ENANT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points"


def is_closed_kite_strict(slots):
    """True iff inst.open == False identically at both sender and receiver 2-ball windows."""
    for j, (sp, hat, fans) in enumerate(slots):
        if hat != (5, 9) and j not in (1, 2, 3, 4):
            return False
        if fans and any(f != (5, 9) for f in fans):
            if j not in (1, 2, 3):
                return False
    return True


def to_closed_kite(slots, strip_fans=False):
    out = []
    for j, (sp, hat, fans) in enumerate(slots):
        hc = hat if j in (1, 2, 3, 4) else (5, 9)
        fc = () if strip_fans else (fans if j in (1, 2, 3) else ())
        out.append((sp, hc, fc))
    return rules_io.clean_slots(out)


def slot_subset(s_sub, s_sup):
    fs_sub = el.norm_slots_full(s_sub)
    fs_sup = el.norm_slots_full(s_sup)
    for (sp1, h1, f1), (sp2, h2, f2) in zip(fs_sub, fs_sup):
        if not (sp2[0] <= sp1[0] and sp1[1] <= sp2[1]):
            return False
        if not (h2[0] <= h1[0] and h1[1] <= h2[1]):
            return False
        if f2 and any(x != (5, 9) for x in f2):
            if len(f1) != len(f2):
                return False
            for a, b in zip(f1, f2):
                if not (b[0] <= a[0] and a[1] <= b[1]):
                    return False
    return True


def slot_inter(s1, s2):
    out = []
    for (sp1, h1, f1), (sp2, h2, f2) in zip(s1, s2):
        isp = (max(sp1[0], sp2[0]), min(sp1[1], sp2[1]))
        if isp[0] > isp[1]:
            return None
        ih = (max(h1[0], h2[0]), min(h1[1], h2[1]))
        if ih[0] > ih[1]:
            return None
        has_f1 = any(x != (5, 9) for x in f1)
        has_f2 = any(x != (5, 9) for x in f2)
        if not has_f1 and not has_f2:
            iff = ()
        else:
            if not (isp[0] == isp[1] and 6 <= isp[0] <= 8):
                return None
            nf = isp[0] - 5
            ef1 = f1 if len(f1) == nf else ((5, 9),) * nf
            ef2 = f2 if len(f2) == nf else ((5, 9),) * nf
            fl = []
            for a, b in zip(ef1, ef2):
                ia = (max(a[0], b[0]), min(a[1], b[1]))
                if ia[0] > ia[1]:
                    return None
                fl.append(ia)
            iff = tuple(fl)
        out.append((isp, ih, iff))
    return rules_io.clean_slots(out)


def box_hull_pair(s1, s2):
    out = []
    for (sp1, h1, f1), (sp2, h2, f2) in zip(s1, s2):
        hsp = (min(sp1[0], sp2[0]), max(sp1[1], sp2[1]))
        hh = (min(h1[0], h2[0]), max(h1[1], h2[1]))
        if hsp[0] == hsp[1] and 6 <= hsp[0] <= 8:
            nf = hsp[0] - 5
            ef1 = f1 if len(f1) == nf else ((5, 9),) * nf
            ef2 = f2 if len(f2) == nf else ((5, 9),) * nf
            hf = tuple((min(a[0], b[0]), max(a[1], b[1])) for a, b in zip(ef1, ef2))
        else:
            hf = ()
        out.append((hsp, hh, hf))
    return rules_io.clean_slots(out)


def slot_l1_width(slots):
    tot = 0
    for sp, hat, fans in slots:
        tot += (sp[1] - sp[0]) + (hat[1] - hat[0])
        for a, b in fans:
            tot += (b - a)
    return tot


def extract_pos_mdd_cubes(boxes_signed, h, max_cubes=200):
    normed = [(w, el.norm_slots_full(s)) for w, s in boxes_signed]
    root, nodes = el.build_level_mdd(normed, h)
    if nodes[root][0] == "t":
        if nodes[root][1] <= 0:
            return []
        full_s = tuple(((5, 9), (5, 9), ()) for _ in range(h))
        return [(nodes[root][1], full_s)]

    cubes = []

    def dfs(u, j, stage, spv, cur_slots):
        if len(cubes) > max_cubes:
            return
        nd = nodes[u]
        if nd[0] == "t":
            if nd[1] > 0:
                cubes.append((nd[1], rules_io.clean_slots(cur_slots)))
            return
        _, nj, nstage, ch = nd
        if (j, stage) < (nj, nstage):
            if stage == 0:
                if nj > j or nstage == 1:
                    dfs(u, j, 1, 5, cur_slots)
                else:
                    for v in range(5, 10):
                        ns = list(cur_slots)
                        ns[j] = ((v, v), ns[j][1], ns[j][2])
                        dfs(u, j, 1, v, ns)
            elif stage == 1:
                nf = spv - 5 if 6 <= spv <= 8 else 0
                if nf > 0 and nj == j and nstage >= 2:
                    ns = list(cur_slots)
                    ns[j] = (ns[j][0], ns[j][1], ((5, 9),) * nf)
                    dfs(u, j, 2, spv, ns)
                else:
                    dfs(u, j + 1, 0, 0, cur_slots)
            else:
                k = stage - 2
                nf = spv - 5
                if k + 1 < nf:
                    dfs(u, j, stage + 1, spv, cur_slots)
                else:
                    dfs(u, j + 1, 0, 0, cur_slots)
            return

        i = 0
        while i < 5:
            cid = ch[i]
            end = i
            while end + 1 < 5 and ch[end + 1] == cid:
                end += 1
            lo, hi = 5 + i, 5 + end
            if not (nodes[cid][0] == "t" and nodes[cid][1] <= 0):
                if stage == 0:
                    if lo == hi and 6 <= lo <= 8:
                        ns = list(cur_slots)
                        ns[j] = ((lo, hi), ns[j][1], ((5, 9),) * (lo - 5))
                        dfs(cid, j, 1, lo, ns)
                    elif 6 <= lo <= 8 or 6 <= hi <= 8:
                        cnd = nodes[cid]
                        has_j_fan = (cnd[0] == "n" and cnd[1] == j and cnd[2] >= 2)
                        if not has_j_fan:
                            ns = list(cur_slots)
                            ns[j] = ((lo, hi), ns[j][1], ())
                            dfs(cid, j, 1, 5, ns)
                        else:
                            for v in range(lo, hi + 1):
                                ns = list(cur_slots)
                                nf = v - 5 if 6 <= v <= 8 else 0
                                ns[j] = ((v, v), ns[j][1], ((5, 9),) * nf)
                                dfs(cid, j, 1, v, ns)
                    else:
                        ns = list(cur_slots)
                        ns[j] = ((lo, hi), ns[j][1], ())
                        dfs(cid, j, 1, lo, ns)
                elif stage == 1:
                    ns = list(cur_slots)
                    ns[j] = (ns[j][0], (lo, hi), ns[j][2])
                    nf = spv - 5 if 6 <= spv <= 8 else 0
                    if nf > 0:
                        dfs(cid, j, 2, spv, ns)
                    else:
                        dfs(cid, j + 1, 0, 0, ns)
                else:
                    k = stage - 2
                    nf = spv - 5
                    ns = list(cur_slots)
                    fl = list(ns[j][2]) if ns[j][2] else [(5, 9)] * nf
                    fl[k] = (lo, hi)
                    ns[j] = (ns[j][0], ns[j][1], tuple(fl))
                    if k + 1 < nf:
                        dfs(cid, j, stage + 1, spv, ns)
                    else:
                        dfs(cid, j + 1, 0, 0, ns)
            i = end + 1

    init_s = [((5, 9), (5, 9), ()) for _ in range(h)]
    dfs(root, 0, 0, 0, init_s)
    if len(cubes) > max_cubes or not cubes:
        return None
    P_f = []
    for idx, (w, s) in enumerate(cubes):
        raw = tuple((sp[0], sp[1], ht[0], ht[1], fn) for sp, ht, fn in s)
        P_f.append({"tag": f"H{idx}", "pre": "H", "hub": h, "w": w, "slots": raw})
    best = None
    for sd in range(16):
        _, cand = merge.reduce(P_f, sd)
        if best is None or len(cand) < len(best):
            best = cand
    return [(w, k[1]) for k, w in best.items()]


def exact_hub_milp_refactor_W(W, scale_M, srv, mode="full_s2", label=""):
    """Stage A: Fast Exact Pointwise Hub MILP Refactor (guaranteed semantically sound or tighter, verified by srv)."""
    W = dict(W)
    for h in (8, 5, 6, 7):
        hub_items = [(w, k[1]) for k, w in W.items() if k[0] == h]
        if len(hub_items) <= 2 or len(hub_items) > 45:
            continue
        cand_set = set()
        pos_s = [s for w, s in hub_items if w > 0]
        for _, s in hub_items:
            cand_set.add(s)
            cand_set.add(rules_io.mirror_slots(s))
        n = len(pos_s)
        close_hulls = []
        for i in range(n):
            for j in range(i + 1, n):
                _, _, l1c, bh = sw.box_hull_slots(h, pos_s[i], pos_s[j])
                cand_set.add(bh)
                if l1c <= 8:
                    close_hulls.append((l1c, bh, j))
                bi = slot_inter(pos_s[i], pos_s[j])
                if bi is not None:
                    cand_set.add(bi)
        close_hulls.sort(key=lambda x: x[0])
        for _, bh, j_idx in close_hulls[:80]:
            subs = [s for s in pos_s if slot_subset(s, bh)]
            if len(subs) >= 2:
                holes = extract_pos_mdd_cubes([(6, bh)] + [(-6, s) for s in subs], h, max_cubes=50)
                if holes and len(holes) <= 4:
                    for _, hs in holes:
                        if is_closed_kite_strict(hs):
                            cand_set.add(hs)
            for k in range(j_idx + 1, n):
                _, _, l1c3, bh3 = sw.box_hull_slots(h, bh, pos_s[k])
                if l1c3 <= 8:
                    cand_set.add(bh3)

        cols = []
        for s in sorted(cand_set):
            cols.append((6, s))
            cols.append((12, s))
            if is_closed_kite_strict(s):
                cols.append((-6, s))

        pts = []
        seen_sig = set()
        for p in tol.mdd_diff_witnesses(hub_items, [], h, limit=100, seed=1):
            sig = tuple(sorted(p.items()))
            if sig not in seen_sig:
                seen_sig.add(sig)
                pts.append(p)

        for it in range(1, 30):
            A = np.zeros((len(pts), len(cols)), dtype=float)
            b_vec = np.zeros(len(pts), dtype=float)
            for r_i, pt in enumerate(pts):
                b_vec[r_i] = sum(w for w, s in hub_items if tol.point_in_box(s, pt))
                for c_i, (cw, cs) in enumerate(cols):
                    if tol.point_in_box(cs, pt):
                        A[r_i, c_i] = cw
            res = milp(
                c=np.ones(len(cols), dtype=float),
                integrality=np.ones(len(cols), dtype=int),
                bounds=Bounds(0, 1),
                constraints=LinearConstraint(A, b_vec, b_vec),
                options={"time_limit": 8.0},
            )
            if not res.success:
                break
            by_s = C.Counter()
            for c_i, val in enumerate(res.x):
                if val > 0.5:
                    cw, cs = cols[c_i]
                    by_s[cs] += cw
            cand_clean = [(w, s) for s, w in by_s.items() if w != 0]
            if len(cand_clean) >= len(hub_items):
                break
            w_diff = tol.mdd_diff_witnesses(hub_items, cand_clean, h, limit=80, seed=200 + it)
            if not w_diff:
                W_try = {k: w for k, w in W.items() if k[0] != h}
                for cw, cs in cand_clean:
                    W_try[(h, cs)] = cw
                W_try = sw.fable_reduce_W(W_try, n_seeds=64)
                if len(W_try) < len(W) and srv.check_W(W_try, scale_M, mode=mode):
                    print(f"    [{label}] ExactHubMILP (h={h}): {len(W)} -> {len(W_try)} parts!", flush=True)
                    W = W_try
                break
            for p in w_diff:
                sig = tuple(sorted(p.items()))
                if sig not in seen_sig:
                    seen_sig.add(sig)
                    pts.append(p)
    return W


def prune_any_parts(W, scale_M, srv, mode="full_s2"):
    """Greedily drop any redundant positive OR negative part (and mirror pairs in full_s2)."""
    W = sw.single_part_prune(W, scale_M, srv, mode=mode)
    changed = True
    while changed:
        changed = False
        neg_keys = sorted([k for k, w in W.items() if w < 0], key=lambda k: (-W[k], -k[0]))
        for k in neg_keys:
            if k not in W:
                continue
            W_try = dict(W)
            del W_try[k]
            if srv.check_W(W_try, scale_M, mode=mode):
                W = sw.single_part_prune(sw.fable_reduce_W(W_try, n_seeds=32), scale_M, srv, mode=mode)
                changed = True
                break
        if changed:
            continue
        if mode == "full_s2":
            seen = set()
            for k in neg_keys:
                if k in seen or k not in W:
                    continue
                mk = (k[0], rules_io.mirror_slots(k[1]))
                seen.add(k)
                seen.add(mk)
                if mk != k and mk in W and W[mk] == W[k]:
                    W_try = dict(W)
                    del W_try[k]
                    del W_try[mk]
                    if srv.check_W(W_try, scale_M, mode=mode):
                        W = sw.single_part_prune(sw.fable_reduce_W(W_try, n_seeds=32), scale_M, srv, mode=mode)
                        changed = True
                        break
    return W


def cap8_non_target(slots):
    out = []
    for j, (sp, hat, fans) in enumerate(slots):
        nsp = (sp[0], 8) if (j != 2 and sp[0] <= 8 and sp[1] == 9) else sp
        nhat = (hat[0], 8) if (hat[0] <= 8 and hat[1] == 9 and hat != (5, 9)) else hat
        out.append((nsp, nhat, fans))
    return rules_io.clean_slots(out)


def generate_subsumption_candidates(W, h):
    """Generate candidate generalized Closed-Kite boxes B on hub h that subsume >= 2 existing positive boxes."""
    pos_s = [k[1] for k, w in W.items() if k[0] == h and w > 0]
    n = len(pos_s)
    if n < 2:
        return []
    box_set = set()
    # 1. Self-mirror hulls & Closed-Kite fan-stripped projections
    for s in pos_s:
        sm = box_hull_pair(s, rules_io.mirror_slots(s))
        box_set.add(sm)
        box_set.add(to_closed_kite(sm, strip_fans=True))
        box_set.add(cap8_non_target(sm))
        # Single-slot relaxations to [5,6], [6,9], [5,9]
        for j in range(h):
            sp, hat, fans = s[j]
            if hat != (5, 9):
                ns = list(s)
                ns[j] = (sp, (5, 9), fans)
                box_set.add(rules_io.clean_slots(ns))
            for targ_iv in ((5, 6), (6, 9), (7, 9), (5, 8), (5, 9)):
                if targ_iv[0] <= sp[0] and sp[1] <= targ_iv[1] and targ_iv != sp:
                    ns = list(s)
                    ns[j] = (targ_iv, hat, ())
                    box_set.add(rules_io.clean_slots(ns))

    # 2. All pairwise hulls (both with fans and stripped Closed-Kite)
    hulls2 = []
    for i in range(n):
        for j in range(i + 1, n):
            bh = box_hull_pair(pos_s[i], pos_s[j])
            box_set.add(bh)
            bh_ck = to_closed_kite(bh, strip_fans=True)
            box_set.add(bh_ck)
            box_set.add(cap8_non_target(bh))
            hulls2.append((slot_l1_width(bh), bh, j))

    # 3. Close 3-way and 4-way hulls
    hulls2.sort(key=lambda x: x[0])
    for _, bh, j_idx in hulls2[:100]:
        for k in range(j_idx + 1, n):
            # Same sp[2] target or overlapping sp[2]
            if max(bh[2][0][0], pos_s[k][2][0][0]) <= min(bh[2][0][1], pos_s[k][2][0][1]) + 1:
                bh3 = box_hull_pair(bh, pos_s[k])
                box_set.add(bh3)
                box_set.add(to_closed_kite(bh3, strip_fans=True))
                box_set.add(cap8_non_target(bh3))

    out = []
    for sb in box_set:
        subs = [(h, s) for s in pos_s if slot_subset(s, sb)]
        if len(subs) >= 2:
            out.append((sb, subs))
    # Also add explicit capped pairwise hulls (replacing {s_i, s_j} even when s_i had wildcard [5,9] capped to [5,8])
    for i in range(n):
        for j in range(i + 1, n):
            bh_cap = cap8_non_target(box_hull_pair(pos_s[i], pos_s[j]))
            subs_cap = list({(h, pos_s[i]), (h, pos_s[j])} | {(h, s) for s in pos_s if slot_subset(s, bh_cap)})
            out.append((bh_cap, subs_cap))
    return out


def boost_subsumption_and_holes(W_init, scale_M, srv, mode="full_s2", label=""):
    """Run Exact Hub MILP + Subsumption-Aware Multi-Box Collapse + Signed Closed-Kite Hole-Punching + Standard Polish."""
    W = sw.fable_reduce_W(W_init, n_seeds=64)
    assert srv.check_W(W, scale_M, mode=mode), f"[{label}] Initial W ({len(W)} parts) failed {mode}!"
    print(f"  [{label} | {mode}] Booster start: {len(W)} parts", flush=True)

    # Stage A: Exact Pointwise Hub MILP
    W = exact_hub_milp_refactor_W(W, scale_M, srv, mode=mode, label=label)

    for outer_rnd in range(1, 3):
        n_start_rnd = len(W)

        # Stage B: Subsumption-Aware Multi-Box Hull Collapse (k -> 1, 2k -> 2, Base+Core, Overlap Clamp)
        rejected_b = set()
        merged_b = True
        while merged_b:
            merged_b = False
            trial_list = []  # (prio_tuple, desc, W_candidate, sig)
            for h in (8, 7, 6, 5):
                cands_h = generate_subsumption_candidates(W, h)
                pos_keys_h = [k for k, w in W.items() if k[0] == h and w > 0]
                for sb, subs in cands_h:
                    kb = (h, sb)
                    l1w = slot_l1_width(sb)
                    subs_set = set(subs)

                    # B1: Single clamp to w=6 (deletes ALL subs!)
                    W1 = dict(W)
                    for sk in subs:
                        W1.pop(sk, None)
                    W1[kb] = 6
                    gain1 = len(W) - len(W1)
                    if gain1 >= 1:
                        sig1 = ("B1", kb)
                        if sig1 not in rejected_b:
                            trial_list.append(((-gain1, l1w, 0), f"SubHull1(h={h}, -{len(subs)}+1)", W1, sig1))

                    # B2: Paired clamp in full_s2 (deletes ALL subs U mir_subs!)
                    if mode == "full_s2":
                        msb = rules_io.mirror_slots(sb)
                        mkb = (h, msb)
                        if mkb != kb:
                            pos_h_set = set(pos_keys_h)
                            msubs = list({k for k in pos_keys_h if slot_subset(k[1], msb)} | {(h, rules_io.mirror_slots(sk[1])) for sk in subs if (h, rules_io.mirror_slots(sk[1])) in pos_h_set})
                            union_subs = set(subs) | set(msubs)
                            W2 = dict(W)
                            for sk in union_subs:
                                W2.pop(sk, None)
                            W2[kb] = 6
                            W2[mkb] = 6
                            gain2 = len(W) - len(W2)
                            if gain2 >= 1:
                                sig2 = ("B2", min(kb, mkb))
                                if sig2 not in rejected_b:
                                    trial_list.append(((-gain2, l1w, 1), f"SubHullPair(h={h}, -{len(union_subs)}+2)", W2, sig2))

                    # B3: Base w=6 on B + Excess Core w=6 on hull(pairwise intersections in subs)
                    if len(subs) >= 3:
                        inters = []
                        s_list = list(subs)
                        for i1 in range(len(s_list)):
                            for i2 in range(i1 + 1, len(s_list)):
                                bi = slot_inter(s_list[i1][1], s_list[i2][1])
                                if bi is not None:
                                    inters.append(bi)
                        if inters:
                            icore = inters[0]
                            for bi in inters[1:]:
                                icore = box_hull_pair(icore, bi)
                            kcore = (h, icore)
                            if kcore != kb:
                                W3 = dict(W)
                                for sk in subs:
                                    W3.pop(sk, None)
                                W3[kb] = 6
                                W3[kcore] = W3.get(kcore, 0) + 6
                                gain3 = len(W) - len(W3)
                                if gain3 >= 1:
                                    sig3 = ("B3", kb, kcore)
                                    if sig3 not in rejected_b:
                                        trial_list.append(((-gain3, l1w, 2), f"SubHullCore(h={h}, -{len(subs)}+2)", W3, sig3))

                    # B4: Non-subsumed neighbor overlap clamp via Closed-Kite -6!
                    if len(subs) >= 3:
                        rem_ov = []
                        ok_ov = True
                        for uk in pos_keys_h:
                            if uk in subs_set:
                                continue
                            bi = slot_inter(sb, uk[1])
                            if bi is not None:
                                if not is_closed_kite_strict(bi):
                                    ok_ov = False
                                    break
                                rem_ov.append((h, bi))
                        if ok_ov and 1 <= len(rem_ov) <= len(subs) - 2:
                            W4 = dict(W)
                            for sk in subs:
                                W4.pop(sk, None)
                            W4[kb] = 6
                            for kov in rem_ov:
                                W4[kov] = W4.get(kov, 0) - 6
                                if W4[kov] == 0:
                                    del W4[kov]
                            gain4 = len(W) - len(W4)
                            if gain4 >= 1:
                                sig4 = ("B4", kb, tuple(sorted(rem_ov)))
                                if sig4 not in rejected_b:
                                    trial_list.append(((-gain4, l1w, 3), f"SubHullClamp(h={h}, -{len(subs)}+1+{len(rem_ov)}neg)", W4, sig4))

            if not trial_list:
                break
            trial_list.sort(key=lambda x: x[0])
            # Cap trials per pass to top 220 sharpest candidates for high speed!
            for prio, desc, W_cand, sig in trial_list[:220]:
                if srv.check_W(W_cand, scale_M, mode=mode):
                    W = prune_any_parts(sw.fable_reduce_W(W_cand, n_seeds=64), scale_M, srv, mode=mode)
                    print(f"    [{label}] {desc} -> {len(W)} parts!", flush=True)
                    merged_b = True
                    break
                else:
                    rejected_b.add(sig)

        # Stage C: Signed Closed-Kite Default (+6) + MDD False-Positive Hole-Punch (-6) Synthesis!
        rejected_c = set()
        merged_c = True
        while merged_c:
            merged_c = False
            hole_trials = []
            for h in (8, 7, 6, 5):
                cands_h = generate_subsumption_candidates(W, h)
                pos_keys_h = [k for k, w in W.items() if k[0] == h and w > 0]
                for sb, subs in cands_h:
                    if len(subs) < 3 or not is_closed_kite_strict(sb):
                        continue
                    kb = (h, sb)
                    sig_c = ("C_hole", kb)
                    if sig_c in rejected_c:
                        continue
                    holes = extract_pos_mdd_cubes([(6, sb)] + [(-6, sk[1]) for sk in subs], h, max_cubes=60)
                    if not holes or len(holes) > len(subs) - 2:
                        rejected_c.add(sig_c)
                        continue
                    if not all(is_closed_kite_strict(hs) for _, hs in holes):
                        rejected_c.add(sig_c)
                        continue
                    # Single signed hole-punch
                    Wc1 = dict(W)
                    for sk in subs:
                        Wc1.pop(sk, None)
                    Wc1[kb] = Wc1.get(kb, 0) + 6
                    for hw, hs in holes:
                        hk = (h, hs)
                        Wc1[hk] = Wc1.get(hk, 0) - 6
                        if Wc1[hk] == 0:
                            del Wc1[hk]
                    gain_c1 = len(W) - len(Wc1)
                    if gain_c1 >= 1:
                        hole_trials.append(((-gain_c1, slot_l1_width(sb), 0), f"SignedHolePunch(h={h}, -{len(subs)}+1+{len(holes)}neg)", Wc1, sig_c))

                    # Mirror-paired signed hole-punch in full_s2
                    if mode == "full_s2":
                        msb = rules_io.mirror_slots(sb)
                        mkb = (h, msb)
                        if mkb != kb:
                            msubs = [k for k in pos_keys_h if slot_subset(k[1], msb)]
                            mholes = [(hw, rules_io.mirror_slots(hs)) for hw, hs in holes]
                            if all(is_closed_kite_strict(mhs) for _, mhs in mholes):
                                union_subs = set(subs) | set(msubs)
                                Wc2 = dict(W)
                                for sk in union_subs:
                                    Wc2.pop(sk, None)
                                Wc2[kb] = Wc2.get(kb, 0) + 6
                                Wc2[mkb] = Wc2.get(mkb, 0) + 6
                                for _, hs in holes + mholes:
                                    hk = (h, hs)
                                    Wc2[hk] = min(Wc2.get(hk, 0), -6) if Wc2.get(hk, 0) < 0 else (Wc2.get(hk, 0) - 6)
                                    if Wc2[hk] == 0:
                                        del Wc2[hk]
                                gain_c2 = len(W) - len(Wc2)
                                sig_c2 = ("C_hole_pair", min(kb, mkb))
                                if gain_c2 >= 1 and sig_c2 not in rejected_c:
                                    hole_trials.append(((-gain_c2, slot_l1_width(sb), 1), f"SignedHolePair(h={h}, -{len(union_subs)}+2+{len(holes)*2}neg)", Wc2, sig_c2))

            if not hole_trials:
                break
            hole_trials.sort(key=lambda x: x[0])
            for prio, desc, W_cand, sig in hole_trials[:150]:
                if srv.check_W(W_cand, scale_M, mode=mode):
                    W = prune_any_parts(sw.fable_reduce_W(W_cand, n_seeds=64), scale_M, srv, mode=mode)
                    print(f"    [{label}] {desc} -> {len(W)} parts!", flush=True)
                    merged_c = True
                    break
                else:
                    rejected_c.add(sig)

        # Stage D: Standard Chiral Consolidation + Pairwise Hull + Spoke Redirect + Literal Widening
        if len(W) < n_start_rnd or outer_rnd == 1:
            W = sw.compress_bank(W, scale_M, srv, mode=mode, label=f"{label}_polish{outer_rnd}")
            W = prune_any_parts(W, scale_M, srv, mode=mode)

        if len(W) == n_start_rnd:
            break

    print(f"  [{label} | {mode}] Booster finished: {len(W)} parts!", flush=True)
    return W


def hitting_set_expand_boosted(W_base, scale_M, base_active, allowed_ext_ids, preferred_ids, budgets, srv, mode="full_s2", label="Ext"):
    """Enhanced VIOL_KU Hitting-Set Co-Design including Multi-Box Subsumption Hulls (gain 1..6 parts per move!),
    Pairwise Receiver-Overloading Box Hulls, Mirror Consolidations, Pair Drops, and Single Drops."""
    base_apath = os.path.join(WORK_DIR, f"_{label}_base_active.txt")
    ext_apath = os.path.join(WORK_DIR, f"_{label}_allowed_ext.txt")
    srv.set_active(base_active, base_apath)
    srv.set_ext(allowed_ext_ids, ext_apath)
    assert srv.check_W(W_base, scale_M, mode=mode)

    moves = []  # (gain, move_fn_data, conflict_keys, f_kus)
    pos_keys = sorted([k for k, w in W_base.items() if w > 0])

    # 1. Single drops, pair drops, and mirror consolidations
    seen_m = set()
    for k in pos_keys:
        W_try = dict(W_base)
        del W_try[k]
        vc, kus = srv.viol_ku_W(W_try, scale_M, mode=mode, cap_viol=45)
        if 0 < vc <= 45 and len(kus) == vc:
            fk = [[c for c in ku if c in allowed_ext_ids] for ku in kus]
            if all(len(ku) > 0 for ku in fk):
                moves.append((1.0, ("replace", [k], []), {k}, fk))

        mk = (k[0], rules_io.mirror_slots(k[1]))
        if mk != k and mk in W_base and W_base[mk] == W_base[k] and k not in seen_m:
            seen_m.add(k)
            seen_m.add(mk)
            w = W_base[k]
            Wp = dict(W_base)
            del Wp[k]
            del Wp[mk]
            vp, kusp = srv.viol_ku_W(Wp, scale_M, mode=mode, cap_viol=55)
            if 0 < vp <= 55 and len(kusp) == vp:
                fk = [[c for c in ku if c in allowed_ext_ids] for ku in kusp]
                if all(len(ku) > 0 for ku in fk):
                    moves.append((2.0, ("replace", [k, mk], []), {k, mk}, fk))

            sh = box_hull_pair(k[1], mk[1])
            kh = (k[0], sh)
            for k_rep, w_rep in [(k, w), (mk, w), (k, 2 * w), (mk, 2 * w), (kh, w), (kh, 2 * w)]:
                if w_rep > 18:
                    continue
                Wc = dict(W_base)
                del Wc[k]
                del Wc[mk]
                Wc[k_rep] = max(Wc.get(k_rep, 0), w_rep)
                vcc, kusc = srv.viol_ku_W(Wc, scale_M, mode=mode, cap_viol=45)
                if 0 < vcc <= 45 and len(kusc) == vcc:
                    fk = [[c for c in ku if c in allowed_ext_ids] for ku in kusc]
                    if all(len(ku) > 0 for ku in fk):
                        moves.append((1.0, ("replace", [k, mk], [(k_rep, w_rep)]), {k, mk, k_rep}, fk))

    # 2. Subsumption-Aware Multi-Box Hulls (both single & mirror-paired!)
    for h in (8, 7, 6, 5):
        cands_h = generate_subsumption_candidates(W_base, h)
        pos_keys_h = [k for k, w in W_base.items() if k[0] == h and w > 0]
        # Sort tightest / highest-gain first, test top 160 per hub
        cands_h.sort(key=lambda x: (-(len(x[1]) - 1), slot_l1_width(x[0])))
        for sb, subs in cands_h[:160]:
            kb = (h, sb)
            W1 = dict(W_base)
            for sk in subs:
                W1.pop(sk, None)
            W1[kb] = 6
            g1 = len(W_base) - len(W1)
            if g1 >= 1:
                v1, kus1 = srv.viol_ku_W(W1, scale_M, mode=mode, cap_viol=45)
                if 0 < v1 <= 45 and len(kus1) == v1:
                    fk = [[c for c in ku if c in allowed_ext_ids] for ku in kus1]
                    if all(len(ku) > 0 for ku in fk):
                        moves.append((float(g1), ("replace", list(subs), [(kb, 6)]), set(subs) | {kb}, fk))

            if mode == "full_s2":
                msb = rules_io.mirror_slots(sb)
                mkb = (h, msb)
                if mkb != kb:
                    pos_h_set = set(pos_keys_h)
                    msubs = list({k for k in pos_keys_h if slot_subset(k[1], msb)} | {(h, rules_io.mirror_slots(sk[1])) for sk in subs if (h, rules_io.mirror_slots(sk[1])) in pos_h_set})
                    usubs = sorted(set(subs) | set(msubs))
                    W2 = dict(W_base)
                    for sk in usubs:
                        W2.pop(sk, None)
                    W2[kb] = 6
                    W2[mkb] = 6
                    g2 = len(W_base) - len(W2)
                    if g2 >= 1:
                        v2, kus2 = srv.viol_ku_W(W2, scale_M, mode=mode, cap_viol=55)
                        if 0 < v2 <= 55 and len(kus2) == v2:
                            fk = [[c for c in ku if c in allowed_ext_ids] for ku in kus2]
                            if all(len(ku) > 0 for ku in fk):
                                moves.append((float(g2), ("replace", usubs, [(kb, 6), (mkb, 6)]), set(usubs) | {kb, mkb}, fk))

    # 3. Pairwise Close Box-Hull Merges (including w = w1 + w2 <= 18 so senders never underflow, overloading only receivers!)
    seen_pair_hull = set()
    for i in range(len(pos_keys)):
        k1 = pos_keys[i]
        for j in range(i + 1, len(pos_keys)):
            k2 = pos_keys[j]
            if k2[0] != k1[0]:
                continue
            n_adj, n_diff, l1_cost, s_hull = sw.box_hull_slots(k1[0], k1[1], k2[1])
            if n_adj + n_diff == 0 or n_adj + n_diff > 4 or l1_cost > 10:
                continue
            kh = (k1[0], s_hull)
            w1, w2 = W_base[k1], W_base[k2]
            w_opts = [max(w1, w2)]
            if w1 + w2 <= 18 and (w1 + w2) != max(w1, w2):
                w_opts.append(w1 + w2)
            for wt in w_opts:
                Wh = dict(W_base)
                del Wh[k1]
                del Wh[k2]
                Wh[kh] = max(Wh.get(kh, 0), wt)
                if len(Wh) < len(W_base):
                    vh, kush = srv.viol_ku_W(Wh, scale_M, mode=mode, cap_viol=45)
                    if 0 < vh <= 45 and len(kush) == vh:
                        fk = [[c for c in ku if c in allowed_ext_ids] for ku in kush]
                        if all(len(ku) > 0 for ku in fk):
                            moves.append((float(len(W_base) - len(Wh)), ("replace", [k1, k2], [(kh, wt)]), {k1, k2, kh}, fk))
                            break
            if mode == "full_s2" and w1 == w2:
                mk1 = (k1[0], rules_io.mirror_slots(k1[1]))
                mk2 = (k2[0], rules_io.mirror_slots(k2[1]))
                mkh = (k1[0], rules_io.mirror_slots(s_hull))
                pa, pb = tuple(sorted([k1, k2])), tuple(sorted([mk1, mk2]))
                if mk1 in W_base and mk2 in W_base and W_base[mk1] == w1 and W_base[mk2] == w2 and len({k1, k2, mk1, mk2}) == 4 and kh != mkh and pa <= pb and pa not in seen_pair_hull:
                    seen_pair_hull.add(pa)
                    for wt in w_opts:
                        Whp = dict(W_base)
                        for dk in (k1, k2, mk1, mk2):
                            del Whp[dk]
                        Whp[kh] = max(Whp.get(kh, 0), wt)
                        Whp[mkh] = max(Whp.get(mkh, 0), wt)
                        if len(Whp) < len(W_base):
                            vhp, kushp = srv.viol_ku_W(Whp, scale_M, mode=mode, cap_viol=55)
                            if 0 < vhp <= 55 and len(kushp) == vhp:
                                fk = [[c for c in ku if c in allowed_ext_ids] for ku in kushp]
                                if all(len(ku) > 0 for ku in fk):
                                    moves.append((float(len(W_base) - len(Whp)), ("replace", [k1, k2, mk1, mk2], [(kh, wt), (mkh, wt)]), {k1, k2, mk1, mk2, kh, mkh}, fk))
                                    break

    print(f"  [{label} | {mode}] Collected {len(moves)} coverable VIOL_KU moves over {len(allowed_ext_ids)} subs=0 configs", flush=True)
    if not moves:
        return {}

    cand_cfgs = sorted({c for _, _, _, fk in moves for ku in fk for c in ku})
    c_idx = {c: idx for idx, c in enumerate(cand_cfgs)}
    M_n = len(moves)
    C_n = len(cand_cfgs)

    results_by_B = {}
    for B in budgets:
        costs = np.zeros(M_n + C_n)
        for m in range(M_n):
            costs[m] = -moves[m][0]
        for ci, cid in enumerate(cand_cfgs):
            costs[M_n + ci] = 0.0090 if cid in preferred_ids else 0.0100

        rows, cols, vals, lbs, ubs = [], [], [], [], []
        r_i = 0
        for m, (_, _, _, fk) in enumerate(moves):
            for ku in fk:
                rows.append(r_i)
                cols.append(m)
                vals.append(-1.0)
                for cid in ku:
                    rows.append(r_i)
                    cols.append(M_n + c_idx[cid])
                    vals.append(1.0)
                lbs.append(0.0)
                ubs.append(np.inf)
                r_i += 1

        by_key = C.defaultdict(list)
        for m, (_, _, ckeys, _) in enumerate(moves):
            for ck in ckeys:
                by_key[ck].append(m)
        for ck, mlist in by_key.items():
            if len(mlist) > 1:
                for m in mlist:
                    rows.append(r_i)
                    cols.append(m)
                    vals.append(1.0)
                lbs.append(-np.inf)
                ubs.append(1.0)
                r_i += 1

        for ci in range(C_n):
            rows.append(r_i)
            cols.append(M_n + ci)
            vals.append(1.0)
        lbs.append(-np.inf)
        ubs.append(float(B))
        r_i += 1

        A = csc_matrix((vals, (rows, cols)), shape=(r_i, M_n + C_n))
        res = milp(
            c=costs,
            integrality=np.ones(M_n + C_n, dtype=int),
            bounds=Bounds(0, 1),
            constraints=LinearConstraint(A, np.array(lbs), np.array(ubs)),
            options={"mip_rel_gap": 0.0, "time_limit": 20.0},
        )
        if not res.success:
            continue
        sel_moves = sorted([m for m in range(M_n) if res.x[m] > 0.5], key=lambda m: -moves[m][0])
        picked_ext = sorted(cand_cfgs[ci] for ci in range(C_n) if res.x[M_n + ci] > 0.5)
        if not sel_moves or not picked_ext:
            continue

        ext_ge633 = [c for c in picked_ext if c >= 633]
        if ext_ge633:
            sw.verify_kc_pure_d_and_mirror(ext_ge633)

        new_active = sorted(set(base_active) | set(picked_ext))
        new_C = len(new_active)
        if new_C in results_by_B:
            continue
        apath_new = os.path.join(BANKS_DIR, f"active_c{new_C}_{mode}.txt")
        srv.set_active(new_active, apath_new)

        W_cur = dict(W_base)
        for m in sel_moves:
            _, (_, del_keys, add_items), _, _ = moves[m]
            if not all(dk in W_cur for dk in del_keys):
                continue
            W_try = dict(W_cur)
            for dk in del_keys:
                del W_try[dk]
            for ak, aw in add_items:
                W_try[ak] = max(W_try.get(ak, 0), aw)
            if srv.check_W(W_try, scale_M, mode=mode):
                W_cur = W_try

        W_comp = boost_subsumption_and_holes(W_cur, scale_M, srv, mode=mode, label=f"C{new_C}_B{B}")
        results_by_B[new_C] = (W_comp, new_active, picked_ext)
        srv.set_active(base_active, base_apath)
        srv.set_ext(allowed_ext_ids, ext_apath)

    return results_by_B


def cleanup_superseded_files():
    """Ensure only the lowest-R verified rule file per C remains in root and plus_s2/."""
    for folder, pat in [(ROOT_DIR, r"^rules_c(\d+)_(\d+)\.txt$"), (PLUS_DIR, r"^rules_plus_s2_c(\d+)_(\d+)\.txt$")]:
        by_c = C.defaultdict(list)
        for fn in os.listdir(folder):
            m = re.match(pat, fn)
            if m:
                by_c[int(m.group(1))].append((int(m.group(2)), os.path.join(folder, fn)))
        for c_val, items in by_c.items():
            if len(items) > 1:
                items.sort(key=lambda x: x[0])
                for r_val, fpath in items[1:]:
                    os.remove(fpath)
                    print(f"  [Clean] Removed superseded {os.path.basename(fpath)} (kept R={items[0][0]})", flush=True)


def main():
    t_start = time.time()
    verified_records = []
    ckpt_path = os.path.join(WORK_DIR, "sweep_verified_points.json")
    if os.path.exists(ckpt_path):
        verified_records = json.load(open(ckpt_path))

    subs0_d_ids, tangle_subs0_ids = sw.build_subs0_pure_d_pool()
    a633 = list(range(633))
    a633_path = os.path.join(WORK_DIR, "_active_633.txt")
    with open(a633_path, "w") as f:
        for cid in a633:
            f.write(f"{cid}\n")

    srv = sw.CompressorOracle(a633_path, threads=8)
    try:
        # 1. Load already-verified Flagship C = 633 (R = 61 Full-S^2, R = 52 +S^2) directly if present!
        r633_s2_path = os.path.join(ROOT_DIR, "rules_c633_61.txt")
        r633_p_path = os.path.join(PLUS_DIR, "rules_plus_s2_c633_52.txt")
        if os.path.exists(r633_s2_path) and os.path.exists(r633_p_path):
            print("\n=== [1/4] Loaded Already-Verified Flagship C = 633 (R = 61 Full-S^2, R = 52 +S^2) ===", flush=True)
            sc633, W633_s2 = sw.load_W_from_file(r633_s2_path)
            _, W633_plus = sw.load_W_from_file(r633_p_path)
        else:
            print("\n=== [1/4] Boosting Flagship C = 633 (Full-S^2 & +S^2) ===", flush=True)
            existing_633_s2 = sorted(glob.glob(os.path.join(ROOT_DIR, "rules_c633_*.txt")))
            if existing_633_s2:
                sc633, W633_s2_init = sw.load_W_from_file(existing_633_s2[0])
            else:
                sc633, W633_s2_init = sw.load_W_from_file(os.path.join(ENANT_DIR, "regC_k45_fable_u.txt"))
            W633_s2 = boost_subsumption_and_holes(W633_s2_init, sc633, srv, mode="full_s2", label="Boost_C633_FullS2")
            sw.verify_and_emit(W633_s2, sc633, a633, "full_s2", verified_records)
            W633_plus = boost_subsumption_and_holes(W633_s2, sc633, srv, mode="plus_s2", label="Boost_C633_PlusS2")
            sw.verify_and_emit(W633_plus, sc633, a633, "plus_s2", verified_records)
            cleanup_superseded_files()

        # 2. Subsumption-Enhanced Hitting-Set Expansion to C = 635, 638, 640!
        print("\n=== [2/4] Subsumption-Enhanced Expansion to C = 635..640 (subs=0 Pure-D Ladders) ===", flush=True)
        ext_s2 = hitting_set_expand_boosted(
            W633_s2, sc633, a633, subs0_d_ids, tangle_subs0_ids, [2, 5, 7], srv, mode="full_s2", label="BoostExtS2"
        )
        for new_C, (W_ext, act_ext, picked_ext) in sorted(ext_s2.items()):
            print(f"  -> Full-S^2 C={new_C} (added subs=0 Pure-D {picked_ext}): R={len(W_ext)}", flush=True)
            sw.verify_and_emit(W_ext, sc633, act_ext, "full_s2", verified_records)

        ext_plus = hitting_set_expand_boosted(
            W633_plus, sc633, a633, subs0_d_ids, tangle_subs0_ids, [2, 5, 7], srv, mode="plus_s2", label="BoostExtPlus"
        )
        for new_C, (W_ext, act_ext, picked_ext) in sorted(ext_plus.items()):
            print(f"  -> +S^2 C={new_C} (added subs=0 Pure-D {picked_ext}): R={len(W_ext)}", flush=True)
            sw.verify_and_emit(W_ext, sc633, act_ext, "plus_s2", verified_records)
        cleanup_superseded_files()

        # 3. C = 632 (RSST \ {619})
        print("\n=== [3/4] Boosting C = 632 (RSST \\ {619}) ===", flush=True)
        sc632, W632_seed, a632 = sw.build_c632_seed(srv)
        srv.set_active(a632, os.path.join(WORK_DIR, "_active_632_drop619.txt"))
        if srv.check_W(W632_seed, sc632, mode="full_s2"):
            W632_s2 = boost_subsumption_and_holes(W632_seed, sc632, srv, mode="full_s2", label="Boost_C632_FullS2")
            sw.verify_and_emit(W632_s2, sc632, a632, "full_s2", verified_records)
            W632_plus = boost_subsumption_and_holes(W632_s2, sc632, srv, mode="plus_s2", label="Boost_C632_PlusS2")
            sw.verify_and_emit(W632_plus, sc632, a632, "plus_s2", verified_records)
        cleanup_superseded_files()

        # 4. Shelf Sweep C = 623, 628, 618, 613
        print("\n=== [4/4] Boosting Shelf C = 623, 628, 618, 613 ===", flush=True)
        for k_tag, c_target in [("k35", 623), ("k30", 618), ("k25", 613)]:
            apath_c = os.path.join(ENANT_DIR, f"regC_{k_tag}_active.txt")
            act_c = sorted(int(x) for x in open(apath_c) if x.strip())
            sc_c, W_c_init = sw.load_W_from_file(os.path.join(ENANT_DIR, f"regC_{k_tag}_fable_u.txt"))
            srv.set_active(act_c, os.path.join(WORK_DIR, f"_act_s2_{c_target}.txt"))
            W_c_s2 = boost_subsumption_and_holes(W_c_init, sc_c, srv, mode="full_s2", label=f"Boost_C{c_target}_FullS2")
            sw.verify_and_emit(W_c_s2, sc_c, act_c, "full_s2", verified_records)

            if c_target == 623:
                rem_rsst = set(range(633)) - set(act_c)
                ext628_s2 = hitting_set_expand_boosted(
                    W_c_s2, sc_c, act_c, rem_rsst, set(), [5], srv, mode="full_s2", label="Boost_C628_FullS2"
                )
                for c28, (W28, act28, _) in sorted(ext628_s2.items()):
                    sw.verify_and_emit(W28, sc_c, act28, "full_s2", verified_records)

            apath_d = os.path.join(ENANT_DIR, f"regD_{k_tag}_active.txt")
            act_d = sorted(int(x) for x in open(apath_d) if x.strip())
            sc_d, W_d_init = sw.load_W_from_file(os.path.join(ENANT_DIR, f"regD_{k_tag}_fable_u.txt"))
            srv.set_active(act_d, os.path.join(WORK_DIR, f"_act_plus_{c_target}.txt"))
            W_d_plus = boost_subsumption_and_holes(W_d_init, sc_d, srv, mode="plus_s2", label=f"Boost_C{c_target}_PlusS2")
            sw.verify_and_emit(W_d_plus, sc_d, act_d, "plus_s2", verified_records)

            if c_target == 623:
                rem_rsst_d = set(range(633)) - set(act_d)
                ext628_p = hitting_set_expand_boosted(
                    W_d_plus, sc_d, act_d, rem_rsst_d, set(), [5], srv, mode="plus_s2", label="Boost_C628_PlusS2"
                )
                for c28, (W28, act28, _) in sorted(ext628_p.items()):
                    sw.verify_and_emit(W28, sc_d, act28, "plus_s2", verified_records)
            cleanup_superseded_files()

    finally:
        srv.close()

    cleanup_superseded_files()
    # Keep only lowest-R record per (mode, cfgs) in pareto_sweep_summary.json
    best_by_mc = {}
    for rec in verified_records:
        key = (rec["mode"], rec["cfgs"])
        if key not in best_by_mc or rec["parts"] < best_by_mc[key]["parts"]:
            best_by_mc[key] = rec
    final_records = [best_by_mc[k] for k in sorted(best_by_mc.keys())]

    summary_out = os.path.join(ROOT_DIR, "pareto_sweep_summary.json")
    with open(summary_out, "w") as f:
        json.dump({
            "elapsed_s": round(time.time() - t_start, 2),
            "subs0_pure_d_pool_count": len(subs0_d_ids),
            "tangle_subs0_pool_ids": sorted(tangle_subs0_ids),
            "verified_points": final_records,
        }, f, indent=2)
    print(f"\n=== BOOSTED PARETO SWEEP COMPLETE in {time.time() - t_start:.1f}s! Saved {summary_out} ===", flush=True)


if __name__ == "__main__":
    main()
