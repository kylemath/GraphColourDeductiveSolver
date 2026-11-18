#!/usr/bin/env python3
"""Mission 2: High-End Ultra-Low-R Pareto Sweep (C = 613..640) in Full-S^2 (Enantiopure Cyclic-Sound)
and Oriented +S^2 (Dihedral Chiral) Regimes.

Combines:
  1. Closed-Kite 22-slot projection + per-part fan/hat literal stripping
  2. Unfrozen drule + extra single-part pruning, mirror-pair pruning, and weight halving (12 -> 6)
  3. Enantiopure 1w (w=6) & 2w (w=12) mirror-pair consolidation ((k, mir(k)) -> k, mir(k), or hull(k, mir(k)))
  4. Same-hub Closed-Kite Box-Hull merging (both w = max(w1, w2) and w = w1 + w2, single and mirror-coupled)
     with immediate 64-seed FABLE merge.reduce cascades + post-hull single-part pruning
  5. Spoke-target redirection (rotating sender part slots to redirect +w to an alternate spoke) +
     FABLE-guided single-literal interval widening
  6. Exact VIOL_KU Hitting-Set MILP co-design at C = 628 and C = 635..640 over kc-verified subs=0 Pure-D
     configurations (prioritizing @tangle-induction's strictly-minimal subs=0 Pure-D ladders).

Writes verified Full-S^2 cyclic-sound rule files at root:
  rules_c<C>_<R>.txt   (with SCALE 60 / PARTS <R> header)
and Oriented +S^2 dihedral chiral rule files in:
  plus_s2/rules_plus_s2_c<C>_<R>.txt
and active configuration ID lists in:
  banks/active_c<C>.txt
"""
import collections as C
import glob
import json
import os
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
import common, merge, parts as parts_mod, rules_io  # noqa: E402
import verify_compact_4ct as v4  # noqa: E402

ROOT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/chiral_dual"
WORK_DIR = os.path.join(ROOT_DIR, "work")
PLUS_DIR = os.path.join(ROOT_DIR, "plus_s2")
BANKS_DIR = os.path.join(ROOT_DIR, "banks")
os.makedirs(WORK_DIR, exist_ok=True)
os.makedirs(PLUS_DIR, exist_ok=True)
os.makedirs(BANKS_DIR, exist_ok=True)

SERVER_BIN = os.path.join(WORK_DIR, "chiral_compressor_server")
FAST_COMPRESS = os.path.join(BEAT_DIR, "bin/fast_compress")
FAST_COMPRESS_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
POOL_TXT = os.path.join(BEAT_DIR, "data/pool_input.txt")
POOL_JSON = os.path.join(BEAT_DIR, "data/pool_configs.json")
TANGLE_JSON = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction/tangle_induction_results.json"
ENANT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points"
TIER_S2_587 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_c587_306.txt"
RULES_RSST71 = os.path.join(BEAT_DIR, "data/rules_rsst71.txt")


class CompressorOracle:
    def __init__(self, active_path, threads=8):
        self.proc = subprocess.Popen(
            [SERVER_BIN, "--pool", POOL_TXT, "--active", active_path, "--threads", str(threads)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )
        ready = self.proc.stdout.readline().strip()
        if not ready.startswith("READY"):
            err = self.proc.stderr.read()
            raise RuntimeError(f"CompressorOracle failed to start: {ready} / {err}")
        self.tmp_r = os.path.join(WORK_DIR, "_srv_cand_r.txt")
        self.tmp_m = os.path.join(WORK_DIR, "_srv_cand_m.txt")
        self.tmp_ku = os.path.join(WORK_DIR, "_srv_cand_ku.json")
        self.tmp_ku_m = os.path.join(WORK_DIR, "_srv_cand_ku_m.json")
        self.calls = 0

    def set_active(self, active_ids, active_path):
        with open(active_path, "w") as f:
            for cid in sorted(set(active_ids)):
                f.write(f"{cid}\n")
        self.proc.stdin.write(f"SET_ACTIVE {active_path}\n")
        self.proc.stdin.flush()
        resp = self.proc.stdout.readline().strip()
        assert resp.startswith("OK"), f"SET_ACTIVE failed: {resp}"

    def set_ext(self, ext_ids, ext_path):
        with open(ext_path, "w") as f:
            for cid in sorted(set(ext_ids)):
                f.write(f"{cid}\n")
        self.proc.stdin.write(f"SET_EXT {ext_path}\n")
        self.proc.stdin.flush()
        resp = self.proc.stdout.readline().strip()
        assert resp.startswith("OK"), f"SET_EXT failed: {resp}"

    def check_W(self, W, scale_M, mode="full_s2"):
        self.calls += 1
        plist = rules_io.parts_dict_to_list(W, "CD")
        rules_io.export_txt(plist, scale_M, self.tmp_r)
        if mode == "full_s2":
            mparts = [(t + "_m", h, w, rules_io.mirror_slots(s)) for t, h, w, s in plist]
            rules_io.export_txt(mparts, scale_M, self.tmp_m)
            self.proc.stdin.write(f"CHECK_PAIR {self.tmp_r} {self.tmp_m}\n")
        else:
            self.proc.stdin.write(f"CHECK_PLUS {self.tmp_r}\n")
        self.proc.stdin.flush()
        resp = self.proc.stdout.readline().strip()
        return resp.startswith("PASS")

    def viol_ku_W(self, W, scale_M, mode="full_s2", cap_viol=45):
        plist = rules_io.parts_dict_to_list(W, "CD")
        rules_io.export_txt(plist, scale_M, self.tmp_r)
        self.proc.stdin.write(f"VIOL_KU {self.tmp_r} {cap_viol} {self.tmp_ku}\n")
        self.proc.stdin.flush()
        resp1 = self.proc.stdout.readline().strip()
        assert resp1.startswith("OK"), resp1
        d1 = json.load(open(self.tmp_ku))
        if d1["viol"] > cap_viol:
            return d1["viol"], []
        kus = list(d1["kus"])
        tot_v = d1["viol"]
        if mode == "full_s2":
            mparts = [(t + "_m", h, w, rules_io.mirror_slots(s)) for t, h, w, s in plist]
            rules_io.export_txt(mparts, scale_M, self.tmp_m)
            rem_cap = max(1, cap_viol - tot_v)
            self.proc.stdin.write(f"VIOL_KU {self.tmp_m} {rem_cap} {self.tmp_ku_m}\n")
            self.proc.stdin.flush()
            resp2 = self.proc.stdout.readline().strip()
            assert resp2.startswith("OK"), resp2
            d2 = json.load(open(self.tmp_ku_m))
            tot_v += d2["viol"]
            if tot_v > cap_viol:
                return tot_v, []
            kus.extend(d2["kus"])
        return tot_v, kus

    def close(self):
        try:
            self.proc.stdin.write("QUIT\n")
            self.proc.stdin.flush()
            self.proc.wait(timeout=5)
        except Exception:
            self.proc.kill()


def v4_to_fable_part(tag, h, w, subs):
    raw_slots = tuple((sp[0], sp[1], hat[0], hat[1], fans) for sp, hat, fans in subs)
    return {"tag": tag, "pre": tag[:3], "hub": h, "w": w, "slots": raw_slots}


def fable_reduce_W(W, n_seeds=64):
    plist = rules_io.parts_dict_to_list(W, "FU")
    P_f = [v4_to_fable_part(t, h, w, s) for t, h, w, s in plist]
    best = dict(W)
    for sd in range(n_seeds):
        _, cand = merge.reduce(P_f, sd)
        if len(cand) < len(best):
            best = cand
    return best


def load_W_from_file(rpath):
    scale_M, rparts = rules_io.load_rules_txt(rpath)
    W = {}
    for _, h, w, s in rparts:
        cs = rules_io.clean_slots(s)
        W[(h, cs)] = W.get((h, cs), 0) + w
    W = {k: v for k, v in W.items() if v != 0}
    return scale_M, W


def project_slots_closed_v4(subs, strip_all_fans=False):
    out = []
    for j, (sp, hat, fans) in enumerate(subs):
        hat_c = hat if j in (1, 2, 3, 4) else (5, 9)
        fans_c = () if strip_all_fans else (fans if j in (1, 2, 3) else ())
        out.append((sp, hat_c, fans_c))
    return rules_io.clean_slots(out)


def expand_fans_slot(sp, hat, fans):
    if sp[0] == sp[1] and 6 <= sp[0] <= 8 and len(fans) == 0:
        return (sp, hat, ((5, 9),) * (sp[0] - 5))
    return (sp, hat, fans)


def box_hull_slots(h, s1, s2):
    """Compute exact coordinate-wise interval hull of same-hub boxes s1 and s2, plus (n_adj, n_diff, l1_cost)."""
    n_adj = 0
    n_diff = 0
    l1_cost = 0
    hull = []
    for j in range(h):
        sp1, hat1, f1 = expand_fans_slot(*s1[j])
        sp2, hat2, f2 = expand_fans_slot(*s2[j])
        if sp1 != sp2:
            if sp1[1] + 1 == sp2[0] or sp2[1] + 1 == sp1[0]:
                n_adj += 1
            else:
                n_diff += 1
            hsp = (min(sp1[0], sp2[0]), max(sp1[1], sp2[1]))
            l1_cost += (hsp[1] - hsp[0] + 1) - max(sp1[1] - sp1[0] + 1, sp2[1] - sp2[0] + 1)
            # When spoke degree becomes a non-singleton interval, fan length varies -> drop fans on this slot
            hf = ()
            if f1 and any(x != (5, 9) for x in f1):
                l1_cost += 2
            if f2 and any(x != (5, 9) for x in f2):
                l1_cost += 2
        else:
            hsp = sp1
            if len(f1) == len(f2):
                fl = []
                for a, b in zip(f1, f2):
                    if a != b:
                        if a[1] + 1 == b[0] or b[1] + 1 == a[0]:
                            n_adj += 1
                        else:
                            n_diff += 1
                        ha = (min(a[0], b[0]), max(a[1], b[1]))
                        l1_cost += (ha[1] - ha[0] + 1) - max(a[1] - a[0] + 1, b[1] - b[0] + 1)
                        fl.append(ha)
                    else:
                        fl.append(a)
                hf = tuple(fl)
            else:
                hf = ()
                l1_cost += 2

        if hat1 != hat2:
            if hat1[1] + 1 == hat2[0] or hat2[1] + 1 == hat1[0]:
                n_adj += 1
            else:
                n_diff += 1
            hhat = (min(hat1[0], hat2[0]), max(hat1[1], hat2[1]))
            l1_cost += (hhat[1] - hhat[0] + 1) - max(hat1[1] - hat1[0] + 1, hat2[1] - hat2[0] + 1)
        else:
            hhat = hat1
        hull.append((hsp, hhat, hf))
    return n_adj, n_diff, l1_cost, rules_io.clean_slots(hull)


def single_part_prune(W, scale_M, srv, mode, allow_pair_drop=True):
    """Greedily drop any redundant positive-weight part (or mirror pair in full_s2)."""
    W = dict(W)
    changed = True
    while changed:
        changed = False
        # 1. Try single-part drops (smallest weight / largest hub first)
        keys = sorted([k for k, w in W.items() if w > 0], key=lambda k: (W[k], -k[0]))
        for k in keys:
            if k not in W:
                continue
            W_try = dict(W)
            del W_try[k]
            if srv.check_W(W_try, scale_M, mode=mode):
                W = fable_reduce_W(W_try, n_seeds=32)
                changed = True
                break
        if changed:
            continue
        # 2. In full_s2, a mirror pair (k, mk) might fail single drop (breaking symmetry) yet pass paired drop!
        if allow_pair_drop and mode == "full_s2":
            seen = set()
            for k in list(W.keys()):
                if k in seen or k not in W or W[k] <= 0:
                    continue
                mk = (k[0], rules_io.mirror_slots(k[1]))
                seen.add(k)
                seen.add(mk)
                if mk != k and mk in W and W[mk] == W[k]:
                    W_try = dict(W)
                    del W_try[k]
                    del W_try[mk]
                    if srv.check_W(W_try, scale_M, mode=mode):
                        W = fable_reduce_W(W_try, n_seeds=32)
                        changed = True
                        break
    return W


def compress_bank(W_init, scale_M, srv, mode="full_s2", label=""):
    t0 = time.time()
    W = fable_reduce_W(W_init, n_seeds=128)
    assert srv.check_W(W, scale_M, mode=mode), f"[{label}] Initial W ({len(W)} parts) failed {mode} check!"
    print(f"  [{label} | {mode}] Start: {len(W)} parts", flush=True)

    # Stage 1: Closed-Kite projection & per-part fan/outside-hat stripping
    for strip_fans in (True, False):
        for k in sorted(list(W.keys())):
            if k not in W:
                continue
            h, s = k
            ps = project_slots_closed_v4(s, strip_all_fans=strip_fans)
            if ps != s:
                W_try = dict(W)
                w = W_try.pop(k)
                W_try[(h, ps)] = W_try.get((h, ps), 0) + w
                if W_try[(h, ps)] == 0:
                    del W_try[(h, ps)]
                if srv.check_W(W_try, scale_M, mode=mode):
                    W = W_try
    W = fable_reduce_W(W, n_seeds=128)
    print(f"  [{label} | {mode}] After Closed-Kite + fan strip + FABLE: {len(W)} parts ({time.time()-t0:.1f}s)", flush=True)

    for rnd in range(1, 3):
        n_before_rnd = len(W)

        # Stage 2: Single-part & mirror-pair drop + weight halving (12 -> 6)
        W = single_part_prune(W, scale_M, srv, mode=mode)
        for k in sorted(list(W.keys())):
            if k in W and W[k] >= 12 and W[k] % 2 == 0:
                W_try = dict(W)
                W_try[k] = W[k] // 2
                if srv.check_W(W_try, scale_M, mode=mode):
                    W = single_part_prune(fable_reduce_W(W_try, n_seeds=32), scale_M, srv, mode=mode)

        # Stage 3: Enantiopure 1w / 2w Mirror-Pair Consolidation ((k, mk) -> 1 box)
        consolidated = True
        while consolidated:
            consolidated = False
            visited = set()
            for k in sorted(list(W.keys())):
                if k in visited or k not in W or W[k] <= 0:
                    continue
                h, s = k
                mk = (h, rules_io.mirror_slots(s))
                visited.add(k)
                visited.add(mk)
                if mk == k or mk not in W or W[mk] != W[k]:
                    continue
                w = W[k]
                _, _, _, s_hull = box_hull_slots(h, s, mk[1])
                kh = (h, s_hull)
                options = [
                    ("1w_a", k, w),
                    ("1w_b", mk, w),
                    ("hull_1w", kh, w),
                ]
                if 2 * w <= 18:
                    options.extend([
                        ("2w_a", k, 2 * w),
                        ("2w_b", mk, 2 * w),
                        ("hull_2w", kh, 2 * w),
                    ])
                for oname, k_rep, w_rep in options:
                    W_try = dict(W)
                    del W_try[k]
                    del W_try[mk]
                    W_try[k_rep] = W_try.get(k_rep, 0) + w_rep
                    if len(W_try) < len(W) and srv.check_W(W_try, scale_M, mode=mode):
                        W = single_part_prune(fable_reduce_W(W_try, n_seeds=64), scale_M, srv, mode=mode)
                        print(f"    [{label}] MirrorConsolidate ({oname}, h={h}) -> {len(W)} parts", flush=True)
                        consolidated = True
                        break
                if consolidated:
                    break

        # Stage 4: General Same-Hub Box-Hull Merging (w = max(w1,w2) and w = w1+w2; single & mirror-coupled)
        rejected_hull = set()
        hull_merged = True
        while hull_merged:
            hull_merged = False
            cands = []
            pos_keys = sorted([k for k, w in W.items() if w > 0])
            for i in range(len(pos_keys)):
                k1 = pos_keys[i]
                h1, s1 = k1
                w1 = W[k1]
                for j in range(i + 1, len(pos_keys)):
                    k2 = pos_keys[j]
                    if k2[0] != h1:
                        continue
                    w2 = W[k2]
                    n_adj, n_diff, l1_cost, s_hull = box_hull_slots(h1, s1, k2[1])
                    tot_changes = n_adj + n_diff
                    if tot_changes == 0 or tot_changes > 4 or l1_cost > 12:
                        continue
                    kh = (h1, s_hull)
                    w_opts = [max(w1, w2)]
                    if w1 + w2 <= 18 and (w1 + w2) != max(w1, w2):
                        w_opts.append(w1 + w2)
                    prio = (0 if (n_adj == 1 and n_diff <= 2) else 1, tot_changes, l1_cost)
                    for wt in w_opts:
                        cid = ("single", k1, k2, wt)
                        if cid not in rejected_hull:
                            cands.append((prio, "single", (k1, k2, kh, wt), cid))
                    if mode == "full_s2" and w1 == w2:
                        mk1 = (h1, rules_io.mirror_slots(s1))
                        mk2 = (h1, rules_io.mirror_slots(k2[1]))
                        mkh = (h1, rules_io.mirror_slots(s_hull))
                        if mk1 in W and mk2 in W and W[mk1] == w1 and W[mk2] == w2 and len({k1, k2, mk1, mk2}) == 4 and kh != mkh:
                            pa = tuple(sorted([k1, k2]))
                            pb = tuple(sorted([mk1, mk2]))
                            if pa <= pb:
                                for wt in w_opts:
                                    cid = ("pair", pa, wt)
                                    if cid not in rejected_hull:
                                        cands.append((prio, "pair", (k1, k2, kh, mk1, mk2, mkh, wt), cid))
            if not cands:
                break
            cands.sort(key=lambda x: x[0])
            for prio, kind, data, cid in cands[:250]:
                W_try = dict(W)
                if kind == "single":
                    k1, k2, kh, wt = data
                    del W_try[k1]
                    del W_try[k2]
                    W_try[kh] = max(W_try.get(kh, 0), wt)
                else:
                    k1, k2, kh, mk1, mk2, mkh, wt = data
                    del W_try[k1]
                    del W_try[k2]
                    del W_try[mk1]
                    del W_try[mk2]
                    W_try[kh] = max(W_try.get(kh, 0), wt)
                    W_try[mkh] = max(W_try.get(mkh, 0), wt)
                if len(W_try) < len(W) and srv.check_W(W_try, scale_M, mode=mode):
                    W = single_part_prune(fable_reduce_W(W_try, n_seeds=64), scale_M, srv, mode=mode)
                    print(f"    [{label}] HullMerge ({kind}, prio={prio}, w={wt}) -> {len(W)} parts", flush=True)
                    hull_merged = True
                    break
                else:
                    rejected_hull.add(cid)

        # Stage 5: Spoke-Target Redirection + FABLE-Guided Single-Literal Widening
        # 5a. Redirect spoke target (rotate slots by r in 1..h-1) if FABLE merges it with another box!
        for k in sorted(list(W.keys())):
            if k not in W or W[k] <= 0:
                continue
            h, s = k
            w = W[k]
            for r in range(1, h):
                s_rot = rules_io.clean_slots(s[r:] + s[:r])
                if s_rot == s:
                    continue
                W_try = dict(W)
                del W_try[k]
                W_try[(h, s_rot)] = W_try.get((h, s_rot), 0) + w
                W_red = fable_reduce_W(W_try, n_seeds=32)
                if len(W_red) < len(W) and srv.check_W(W_red, scale_M, mode=mode):
                    W = single_part_prune(W_red, scale_M, srv, mode=mode)
                    print(f"    [{label}] SpokeRedirect (h={h}, rot={r}) -> {len(W)} parts", flush=True)
                    break

        # 5b. Single-literal interval widening (lo-1 or hi+1) when FABLE strictly drops len(W)!
        widened = True
        while widened:
            widened = False
            for k in sorted(list(W.keys())):
                if k not in W or W[k] <= 0:
                    continue
                h, s = k
                w = W[k]
                s_list = list(s)
                found_w = False
                for j in range(h):
                    sp, hat, fans = s_list[j]
                    # Candidate single-step widenings on sp and hat
                    mod_slots = []
                    if sp[0] > 5 and len(fans) == 0:
                        mod_slots.append(((sp[0] - 1, sp[1]), hat, ()))
                    if sp[1] < 9 and len(fans) == 0:
                        mod_slots.append(((sp[0], sp[1] + 1), hat, ()))
                    if hat[0] > 5:
                        mod_slots.append((sp, (hat[0] - 1, hat[1]), fans))
                    if hat[1] < 9:
                        mod_slots.append((sp, (hat[0], hat[1] + 1), fans))
                    for new_slot in mod_slots:
                        ns = list(s_list)
                        ns[j] = new_slot
                        cs = rules_io.clean_slots(ns)
                        W_try = dict(W)
                        del W_try[k]
                        W_try[(h, cs)] = max(W_try.get((h, cs), 0), w)
                        W_red = fable_reduce_W(W_try, n_seeds=24)
                        if len(W_red) < len(W) and srv.check_W(W_red, scale_M, mode=mode):
                            W = single_part_prune(W_red, scale_M, srv, mode=mode)
                            print(f"    [{label}] FableGuidedWiden (h={h}, slot={j}) -> {len(W)} parts", flush=True)
                            widened = True
                            found_w = True
                            break
                    if found_w:
                        break
                if widened:
                    break

        print(f"  [{label} | {mode}] End round {rnd}: {len(W)} parts (calls={srv.calls}, dt={time.time()-t0:.1f}s)", flush=True)
        if len(W) >= n_before_rnd:
            break

    W = fable_reduce_W(W, n_seeds=256)
    assert srv.check_W(W, scale_M, mode=mode), f"[{label}] Final check failed!"
    return W


def _cfg_embeds_in_cfg(sub_c, host_c):
    """Exact check whether disk configuration sub_c embeds (with sigma in {+1, -1}) as an induced sub-disk of host_c."""
    m_s, m_h = sub_c["m"], host_c["m"]
    if m_s > m_h:
        return False
    deg_s = sub_c["deg"]
    deg_h = host_c["deg"]
    # Degree multiset screen
    cnt_s = C.Counter(deg_s)
    cnt_h = C.Counter(deg_h)
    for dg, cnt in cnt_s.items():
        if cnt_h[dg] < cnt:
            return False

    def is_int(knd):
        return knd == 0 or knd == "0" or knd == "I"

    adj_s = [set() for _ in range(m_s)]
    for u in range(m_s):
        for knd, val in sub_c["rot"][u]:
            if is_int(knd):
                adj_s[u].add(val)
    adj_h = [set() for _ in range(m_h)]
    for u in range(m_h):
        for knd, val in host_c["rot"][u]:
            if is_int(knd):
                adj_h[u].add(val)

    # Order sub_c vertices by connectivity
    order = []
    vis = [False] * m_s
    u0 = max(range(m_s), key=lambda u: (deg_s[u], len(adj_s[u])))
    order.append(u0)
    vis[u0] = True
    while len(order) < m_s:
        nxt = max((u for u in range(m_s) if not vis[u]), key=lambda u: (sum(1 for nb in adj_s[u] if vis[nb]), deg_s[u]))
        order.append(nxt)
        vis[nxt] = True

    phi = [-1] * m_s
    used = set()

    def check_rot():
        phi_set = set(phi)
        for sg in (1, -1):
            rho = {}
            ok_all = True
            for u in order:
                hu = phi[u]
                g = deg_s[u]
                rc = sub_c["rot"][u]
                rh = host_c["rot"][hu]
                ok_u = False
                for sh in range(g):
                    ok_sh = True
                    added = []
                    for k in range(g):
                        hk, hv = rh[(sh + sg * k) % g]
                        sk, sv = rc[k]
                        hk_int = is_int(hk)
                        sk_int = is_int(sk)
                        if sk_int:
                            if not hk_int or hv != phi[sv]:
                                ok_sh = False
                                break
                        else:
                            if hk_int and hv in phi_set:
                                ok_sh = False
                                break
                            h_tok = (0 if hk_int else 1, hv)
                            if sv not in rho:
                                rho[sv] = h_tok
                                added.append(sv)
                            elif rho[sv] != h_tok:
                                ok_sh = False
                                break
                    if ok_sh:
                        ok_u = True
                        break
                    for sv in added:
                        del rho[sv]
                if not ok_u:
                    ok_all = False
                    break
            if ok_all:
                return True
        return False

    def rec(step):
        if step == m_s:
            return check_rot()
        x = order[step]
        anc = None
        for p in range(step):
            y = order[p]
            if y in adj_s[x]:
                anc = y
                break
        cands = range(m_h) if anc is None else adj_h[phi[anc]]
        for t in cands:
            if t in used or deg_h[t] != deg_s[x]:
                continue
            ind_ok = True
            for p in range(step):
                y = order[p]
                if (y in adj_s[x]) != (phi[y] in adj_h[t]):
                    ind_ok = False
                    break
            if not ind_ok:
                continue
            phi[x] = t
            used.add(t)
            if rec(step + 1):
                return True
            used.remove(t)
            phi[x] = -1
        return False

    return rec(0)


def build_subs0_pure_d_pool():
    """Return (subs0_d_ids, tangle_subs0_ids) of external Pure-D configs (id >= 633) that contain NO RSST 633 subconfiguration."""
    cache_p = os.path.join(WORK_DIR, "_subs0_pure_d_pool.json")
    tj = json.load(open(TANGLE_JSON))
    tangle_ids = set()
    for fam in tj["extrapolated_families"]:
        for m in fam["members"]:
            if m.get("strictly_minimal") and not m.get("rsst_pool_matches"):
                for pid in m.get("all_pool_ids", []):
                    if pid >= 633:
                        tangle_ids.add(pid)
            elif m.get("strictly_minimal"):
                for pid in m.get("all_pool_ids", []):
                    if pid >= 633:
                        tangle_ids.add(pid)

    if os.path.exists(cache_p):
        cached = json.load(open(cache_p))
        return set(cached["subs0_d_ids"]), set(cached["tangle_subs0_ids"])

    cfgs = json.load(open(POOL_JSON))["configs"]
    rsst = cfgs[:633]
    subs0_ids = []
    for c in cfgs[633:]:
        if c["kind"] != "D":
            continue
        has_sub = False
        for r in rsst:
            if _cfg_embeds_in_cfg(r, c):
                has_sub = True
                break
        if not has_sub:
            subs0_ids.append(c["id"])

    tangle_subs0 = sorted(set(subs0_ids) & tangle_ids)
    with open(cache_p, "w") as f:
        json.dump({"subs0_d_ids": subs0_ids, "tangle_subs0_ids": tangle_subs0}, f, indent=2)
    print(f"[Subs0 Pool] Found {len(subs0_ids)} subs=0 Pure-D configs in pool_input.txt (including {len(tangle_subs0)} tangle-ladder IDs: {tangle_subs0})", flush=True)
    return set(subs0_ids), set(tangle_subs0)


def verify_kc_pure_d_and_mirror(cfg_ids):
    """Independently verify via KC_BIN that every added external config cid and its planar mirror have D=True, bad=0."""
    if not cfg_ids:
        return True
    cfgs = json.load(open(POOL_JSON))["configs"]
    lines = []
    for cid in sorted(cfg_ids):
        c = cfgs[cid]
        assert c["kind"] == "D", f"Config {cid} is not Pure-D!"
        kl = c["kc_line"].strip()
        lines.append(kl)
        # Mirror kc_line: negate vertex coordinates / reverse rotation
        # Reuse audit_chiral_census_and_orientation.mirror_cfg_disk
        import audit_chiral_census_and_orientation as acco
        mc = acco.mirror_cfg_disk(c)
        lines.append(mc["kc_line"].strip())
    with tempfile.TemporaryDirectory() as tmpd:
        inp = os.path.join(tmpd, "kc.in")
        with open(inp, "w") as f:
            f.write("\n".join(lines) + "\n")
        out = subprocess.check_output([KC_BIN, inp], text=True)
    oks = 0
    for ln in out.splitlines():
        m = re.match(r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)", ln.strip())
        if m:
            assert m.group(7) == "true" and int(m.group(4)) == int(m.group(6)), f"KC failed on added Pure-D: {ln}"
            oks += 1
    assert oks == len(lines), f"Expected {len(lines)} KC lines, got {oks}"
    return True


def hitting_set_expand(W_base, scale_M, base_active, allowed_ext_ids, preferred_ids, budgets, srv, mode="full_s2", label="C633_ext"):
    """Enumerate all low-violation 1-step drops / chiral consolidations / hull merges on W_base using VIOL_KU,
    then solve an exact MILP for each budget B in budgets to select <= B configs from allowed_ext_ids maximizing
    unlocked rule-count reduction, followed by full compress_bank!"""
    base_apath = os.path.join(WORK_DIR, f"_{label}_base_active.txt")
    srv.set_active(base_active, base_apath)
    # Warm up server caches on W_base
    assert srv.check_W(W_base, scale_M, mode=mode)

    moves = []  # (gain, move_desc, conflict_keys, kus_filtered)
    pos_keys = sorted([k for k, w in W_base.items() if w > 0])

    # 1. Candidate single drops & mirror-pair drops & mirror 1w/2w consolidations
    seen_m = set()
    for k in pos_keys:
        W_try = dict(W_base)
        del W_try[k]
        v_cnt, kus = srv.viol_ku_W(W_try, scale_M, mode=mode, cap_viol=40)
        if 0 < v_cnt <= 40 and len(kus) == v_cnt:
            f_kus = [[c for c in ku if c in allowed_ext_ids] for ku in kus]
            if all(len(ku) > 0 for ku in f_kus):
                moves.append((1.0, ("drop1", k), {k}, f_kus))

        mk = (k[0], rules_io.mirror_slots(k[1]))
        if mk != k and mk in W_base and W_base[mk] == W_base[k] and k not in seen_m:
            seen_m.add(k)
            seen_m.add(mk)
            w = W_base[k]
            # Pair drop (-2 parts!)
            W_p = dict(W_base)
            del W_p[k]
            del W_p[mk]
            vp, kusp = srv.viol_ku_W(W_p, scale_M, mode=mode, cap_viol=50)
            if 0 < vp <= 50 and len(kusp) == vp:
                f_kus = [[c for c in ku if c in allowed_ext_ids] for ku in kusp]
                if all(len(ku) > 0 for ku in f_kus):
                    moves.append((2.0, ("drop_pair", k, mk), {k, mk}, f_kus))
            # Mirror consolidations (-1 part)
            _, _, _, sh = box_hull_slots(k[0], k[1], mk[1])
            kh = (k[0], sh)
            for mtag, k_rep, w_rep in [("1w", k, w), ("2w", k, 2 * w), ("hull1w", kh, w), ("hull2w", kh, 2 * w)]:
                if w_rep > 18:
                    continue
                Wc = dict(W_base)
                del Wc[k]
                del Wc[mk]
                Wc[k_rep] = max(Wc.get(k_rep, 0), w_rep)
                vc, kusc = srv.viol_ku_W(Wc, scale_M, mode=mode, cap_viol=40)
                if 0 < vc <= 40 and len(kusc) == vc:
                    f_kus = [[c for c in ku if c in allowed_ext_ids] for ku in kusc]
                    if all(len(ku) > 0 for ku in f_kus):
                        moves.append((1.0, ("mir_cons", k, mk, k_rep, w_rep), {k, mk, k_rep}, f_kus))
                        break

    # 2. Candidate nearby Box-Hull merges (tot_changes <= 3, l1_cost <= 6)
    for i in range(len(pos_keys)):
        k1 = pos_keys[i]
        for j in range(i + 1, len(pos_keys)):
            k2 = pos_keys[j]
            if k2[0] != k1[0]:
                continue
            n_adj, n_diff, l1_cost, s_hull = box_hull_slots(k1[0], k1[1], k2[1])
            if n_adj + n_diff == 0 or n_adj + n_diff > 3 or l1_cost > 6:
                continue
            kh = (k1[0], s_hull)
            for wt in ([max(W_base[k1], W_base[k2])] + ([W_base[k1] + W_base[k2]] if W_base[k1] + W_base[k2] <= 18 else [])):
                Wh = dict(W_base)
                del Wh[k1]
                del Wh[k2]
                Wh[kh] = max(Wh.get(kh, 0), wt)
                vh, kush = srv.viol_ku_W(Wh, scale_M, mode=mode, cap_viol=30)
                if 0 < vh <= 30 and len(kush) == vh:
                    f_kus = [[c for c in ku if c in allowed_ext_ids] for ku in kush]
                    if all(len(ku) > 0 for ku in f_kus):
                        moves.append((1.0, ("hull", k1, k2, kh, wt), {k1, k2, kh}, f_kus))
                        break

    print(f"  [{label} | {mode}] Collected {len(moves)} coverable low-viol moves over {len(allowed_ext_ids)} subs=0 configs", flush=True)
    if not moves:
        return {}

    cand_cfgs = sorted({c for _, _, _, f_kus in moves for ku in f_kus for c in ku})
    c_idx = {c: idx for idx, c in enumerate(cand_cfgs)}
    M_n = len(moves)
    C_n = len(cand_cfgs)

    results_by_B = {}
    for B in budgets:
        # Variables: y_m in {0,1} (select move m, gain = -moves[m][0]), x_c in {0,1} (select config c, tiny cost +0.01 / +0.0095)
        costs = np.zeros(M_n + C_n)
        for m in range(M_n):
            costs[m] = -moves[m][0]
        for ci, cid in enumerate(cand_cfgs):
            costs[M_n + ci] = 0.0095 if cid in preferred_ids else 0.01

        rows, cols, vals, lbs, ubs = [], [], [], [], []
        r_i = 0
        # Leaf covering constraints: for each move m and each leaf ku, sum_{c in ku} x_c - y_m >= 0
        for m, (_, _, _, f_kus) in enumerate(moves):
            for ku in f_kus:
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
        # Disjoint-part packing constraints: for each key k in W_base, at most 1 selected move touches k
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
        # Budget constraint: sum_c x_c <= B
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
            options={"mip_rel_gap": 0.0},
        )
        if not res.success:
            continue
        sel_moves = [m for m in range(M_n) if res.x[m] > 0.5]
        picked_ext = sorted(cand_cfgs[ci] for ci in range(C_n) if res.x[M_n + ci] > 0.5)
        if not sel_moves or not picked_ext:
            continue

        # Verify added Pure-D configs via KC if external (>= 633)
        ext_ge633 = [c for c in picked_ext if c >= 633]
        if ext_ge633:
            verify_kc_pure_d_and_mirror(ext_ge633)

        new_active = sorted(set(base_active) | set(picked_ext))
        new_C = len(new_active)
        apath_new = os.path.join(BANKS_DIR, f"active_c{new_C}_{mode}.txt")
        srv.set_active(new_active, apath_new)

        # Apply non-conflicting moves greedily under the new active set, then run full compress_bank!
        W_cur = dict(W_base)
        for m in sel_moves:
            _, desc, _, _ = moves[m]
            W_try = dict(W_cur)
            if desc[0] == "drop1" and desc[1] in W_try:
                del W_try[desc[1]]
            elif desc[0] == "drop_pair" and desc[1] in W_try and desc[2] in W_try:
                del W_try[desc[1]]
                del W_try[desc[2]]
            elif desc[0] == "mir_cons" and desc[1] in W_try and desc[2] in W_try:
                _, k, mk, k_rep, w_rep = desc
                del W_try[k]
                del W_try[mk]
                W_try[k_rep] = max(W_try.get(k_rep, 0), w_rep)
            elif desc[0] == "hull" and desc[1] in W_try and desc[2] in W_try:
                _, k1, k2, kh, wt = desc
                del W_try[k1]
                del W_try[k2]
                W_try[kh] = max(W_try.get(kh, 0), wt)
            else:
                continue
            if srv.check_W(W_try, scale_M, mode=mode):
                W_cur = W_try

        W_comp = compress_bank(W_cur, scale_M, srv, mode=mode, label=f"C{new_C}_B{B}")
        results_by_B[new_C] = (W_comp, new_active, picked_ext)
        # Restore base_active for next budget evaluation if needed
        srv.set_active(base_active, base_apath)

    return results_by_B


def verify_and_emit(W, scale_M, active_ids, mode, out_records):
    """Run independent zero-trust verification via official fast_compress (and fast_compress_3b for full_s2)
    before emitting final rules_c<C>_<R>.txt / plus_s2/rules_plus_s2_c<C>_<R>.txt!"""
    C_cnt = len(active_ids)
    plist = rules_io.parts_dict_to_list(W, f"CD_c{C_cnt}" if mode == "full_s2" else f"CDP_c{C_cnt}")
    R_cnt = len(plist)

    if mode == "full_s2":
        apath = os.path.join(BANKS_DIR, f"active_c{C_cnt}.txt")
        rpath = os.path.join(ROOT_DIR, f"rules_c{C_cnt}_{R_cnt}.txt")
    else:
        apath = os.path.join(BANKS_DIR, f"active_plus_s2_c{C_cnt}.txt")
        rpath = os.path.join(PLUS_DIR, f"rules_plus_s2_c{C_cnt}_{R_cnt}.txt")

    with open(apath, "w") as f:
        for cid in sorted(active_ids):
            f.write(f"{cid}\n")
    rules_io.export_txt(plist, scale_M, rpath)

    # 1. Official fast_compress --mode sep on R
    with tempfile.TemporaryDirectory() as tmpd:
        sep_out = os.path.join(tmpd, "sep.jsonl")
        p1 = subprocess.run(
            [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rpath, "--active", apath, "--mode", "sep", "--out", sep_out, "--threads", "8"],
            capture_output=True, text=True
        )
        m1 = re.findall(r"violated=(\d+)\s+thin=(\d+)", p1.stdout)
        assert p1.returncode == 0 and m1 and int(m1[-1][0]) == 0, f"Official fast_compress failed on {rpath}: {p1.stdout}"

        mir_viol = None
        cyc_viol = None
        if mode == "full_s2":
            # 2. Official fast_compress --mode sep on mirror(R)
            mpath = os.path.join(tmpd, "mir.txt")
            mparts = [(t + "_m", h, w, rules_io.mirror_slots(s)) for t, h, w, s in plist]
            rules_io.export_txt(mparts, scale_M, mpath)
            msep_out = os.path.join(tmpd, "msep.jsonl")
            p2 = subprocess.run(
                [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", mpath, "--active", apath, "--mode", "sep", "--out", msep_out, "--threads", "8"],
                capture_output=True, text=True
            )
            m2 = re.findall(r"violated=(\d+)\s+thin=(\d+)", p2.stdout)
            assert p2.returncode == 0 and m2 and int(m2[-1][0]) == 0, f"Official mirror fast_compress failed on {rpath}: {p2.stdout}"
            mir_viol = 0

            # 3. Official fast_compress_3b --mode sep --allow-chiral (cyclic-necklace check!)
            csep_out = os.path.join(tmpd, "csep.jsonl")
            p3 = subprocess.run(
                [FAST_COMPRESS_3B, "--pool", POOL_TXT, "--rules", rpath, "--active", apath, "--mode", "sep", "--allow-chiral", "--out", csep_out, "--threads", "8"],
                capture_output=True, text=True
            )
            m3 = re.findall(r"violated=(\d+)", p3.stdout)
            assert p3.returncode == 0 and m3 and int(m3[-1]) == 0, f"Official fast_compress_3b --allow-chiral failed on {rpath}: {p3.stdout}"
            cyc_viol = 0
        else:
            # Record exact cyclic violation count candidly for +S^2 dihedral rules!
            csep_out = os.path.join(tmpd, "csep.jsonl")
            p3 = subprocess.run(
                [FAST_COMPRESS_3B, "--pool", POOL_TXT, "--rules", rpath, "--active", apath, "--mode", "sep", "--allow-chiral", "--out", csep_out, "--threads", "8"],
                capture_output=True, text=True
            )
            m3 = re.findall(r"violated=(\d+)", p3.stdout)
            cyc_viol = int(m3[-1]) if m3 else -1

    # 4. Exact Sphere Euler Conservation (+720 at SCALE 60) & Window Upper Bound Check
    v4_parts = [(t, w, s) for t, h, w, s in plist]
    mc_ok, _ = v4.check_weighted_mirror_closed(v4_parts)
    parts_by_n = {5: [], 6: [], 7: [], 8: []}
    for t, h, w, s in plist:
        parts_by_n[h].append((t, w, list(s)))
    v4.verify_sphere_discharging_and_windows(v4.make_icosahedron(), scale_M, parts_by_n)
    v4.verify_sphere_discharging_and_windows(v4.build_mixed_degree_sphere(), scale_M, parts_by_n)
    st = rules_io.rule_stats(plist)

    rec = {
        "mode": mode,
        "cfgs": C_cnt,
        "parts": R_cnt,
        "scale_M": scale_M,
        "rules_path": rpath,
        "active_path": apath,
        "weighted_mirror_closed": mc_ok,
        "non_wildcard_literals": st["non_wildcard_literals"],
        "dihedral_violated": 0,
        "mirror_dihedral_violated": mir_viol,
        "cyclic_allow_chiral_violated": cyc_viol,
        "sphere_euler_charge_scale60": 12 * scale_M,
    }
    out_records.append(rec)
    ckpt_path = os.path.join(WORK_DIR, "sweep_verified_points.json")
    with open(ckpt_path, "w") as f:
        json.dump(out_records, f, indent=2)
    print(f"  [VERIFIED & SAVED] mode={mode} C={C_cnt} R={R_cnt} mc={mc_ok} cyc_viol={cyc_viol} -> {os.path.basename(rpath)}", flush=True)
    return rec


def build_c632_seed(srv=None):
    """Construct a sound initial bank at C = 632 (0..632 \\ {619}):
    First tries capping sp[2] ([7,9]->[7,8] or [6,9]->[6,8]) on 1-2 sender pairs of rules_c633_61.txt;
    otherwise swaps minimal hub subsets from tier_s2_c587_306.txt (which avoids 619)."""
    a632 = [i for i in range(633) if i != 619]
    apath = os.path.join(WORK_DIR, "_active_632_drop619.txt")
    with open(apath, "w") as f:
        for cid in a632:
            f.write(f"{cid}\n")

    r633_p = os.path.join(ROOT_DIR, "rules_c633_61.txt")
    if os.path.exists(r633_p):
        sc, W_base = load_W_from_file(r633_p)
    else:
        sc, W_base = load_W_from_file(os.path.join(ENANT_DIR, "regC_k45_fable_u.txt"))
    _, W306 = load_W_from_file(TIER_S2_587)

    if srv is not None:
        srv.set_active(a632, apath)
        # 1. Try capping sp[2] hi from 9 to 8 on single parts / mirror pairs in h in (7, 6, 5)
        cap_units = []
        seen = set()
        for k in sorted(W_base.keys()):
            if k in seen or W_base[k] <= 0:
                continue
            h, s = k
            sp2, hat2, fans2 = s[2]
            if sp2[1] == 9 and sp2[0] <= 8:
                mk = (h, rules_io.mirror_slots(s))
                seen.add(k)
                seen.add(mk)
                ns = list(s)
                ns[2] = ((sp2[0], 8), hat2, ())
                nk = (h, rules_io.clean_slots(ns))
                if mk != k and mk in W_base and W_base[mk] == W_base[k]:
                    mns = rules_io.mirror_slots(nk[1])
                    cap_units.append([(k, nk), (mk, (h, mns))])
                else:
                    cap_units.append([(k, nk)])

        for u1 in cap_units:
            W_try = dict(W_base)
            for old_k, new_k in u1:
                w = W_try.pop(old_k)
                W_try[new_k] = W_try.get(new_k, 0) + w
            if srv.check_W(W_try, sc, mode="full_s2"):
                print(f"  [C632 Seed] 1-unit sp[2]->8 cap succeeded at {len(W_try)} parts!", flush=True)
                return sc, W_try, a632

        for i in range(len(cap_units)):
            for j in range(i + 1, len(cap_units)):
                W_try = dict(W_base)
                for old_k, new_k in cap_units[i] + cap_units[j]:
                    if old_k in W_try:
                        w = W_try.pop(old_k)
                        W_try[new_k] = W_try.get(new_k, 0) + w
                if srv.check_W(W_try, sc, mode="full_s2"):
                    print(f"  [C632 Seed] 2-unit sp[2]->8 cap succeeded at {len(W_try)} parts!", flush=True)
                    return sc, W_try, a632

        # 2. Swap minimal hub combinations from tier_s2_c587_306
        for h_tup in [(7,), (6,), (5,), (8,), (7, 6), (7, 5), (6, 5), (5, 6, 7), (5, 6, 7, 8)]:
            W_try = {k: w for k, w in W_base.items() if k[0] not in h_tup}
            for k, w in W306.items():
                if k[0] in h_tup:
                    W_try[k] = w
            if srv.check_W(W_try, sc, mode="full_s2"):
                print(f"  [C632 Seed] Hub swap {h_tup} from tier_s2_c587_306 succeeded at {len(W_try)} parts!", flush=True)
                return sc, W_try, a632

    return sc, dict(W306), a632


def main():
    t_start = time.time()
    verified_records = []

    subs0_d_ids, tangle_subs0_ids = build_subs0_pure_d_pool()

    a633 = list(range(633))
    a633_path = os.path.join(WORK_DIR, "_active_633.txt")
    with open(a633_path, "w") as f:
        for cid in a633:
            f.write(f"{cid}\n")

    srv = CompressorOracle(a633_path, threads=8)
    try:
        # =====================================================================
        # 1. Flagship C = 633 Compression (Full-S^2 and Oriented +S^2)
        # =====================================================================
        print("\n=== [1/4] Compressing Flagship C = 633 (RSST 633) ===", flush=True)
        sc633, W633_init = load_W_from_file(os.path.join(ENANT_DIR, "regC_k45_fable_u.txt"))
        W633_s2 = compress_bank(W633_init, sc633, srv, mode="full_s2", label="C633_FullS2")
        verify_and_emit(W633_s2, sc633, a633, "full_s2", verified_records)

        # For +S^2 at C = 633, compress starting from W633_s2 (already ultra-clean!) AND compare with regD_k45
        W633_plus_a = compress_bank(W633_s2, sc633, srv, mode="plus_s2", label="C633_PlusS2_fromS2")
        _, W633_regD = load_W_from_file(os.path.join(ENANT_DIR, "regD_k45_fable_u.txt"))
        W633_plus_b = compress_bank(W633_regD, sc633, srv, mode="plus_s2", label="C633_PlusS2_fromRegD")
        W633_plus = W633_plus_a if len(W633_plus_a) <= len(W633_plus_b) else W633_plus_b
        verify_and_emit(W633_plus, sc633, a633, "plus_s2", verified_records)

        # =====================================================================
        # 2. Push Beyond RSST: C = 634..640 via kc-verified subs=0 Pure-D Ladders
        # =====================================================================
        print("\n=== [2/4] Pushing C = 635..640 with kc-verified subs=0 Pure-D Ladders ===", flush=True)
        ext_s2 = hitting_set_expand(
            W633_s2, sc633, a633, subs0_d_ids, tangle_subs0_ids, [2, 5, 7], srv, mode="full_s2", label="ExtS2"
        )
        for new_C, (W_ext, act_ext, picked_ext) in sorted(ext_s2.items()):
            print(f"  -> Full-S^2 C={new_C} (added subs=0 Pure-D {picked_ext}): R={len(W_ext)}", flush=True)
            verify_and_emit(W_ext, sc633, act_ext, "full_s2", verified_records)

        ext_plus = hitting_set_expand(
            W633_plus, sc633, a633, subs0_d_ids, tangle_subs0_ids, [2, 5, 7], srv, mode="plus_s2", label="ExtPlus"
        )
        for new_C, (W_ext, act_ext, picked_ext) in sorted(ext_plus.items()):
            print(f"  -> +S^2 C={new_C} (added subs=0 Pure-D {picked_ext}): R={len(W_ext)}", flush=True)
            verify_and_emit(W_ext, sc633, act_ext, "plus_s2", verified_records)

        # =====================================================================
        # 3. C = 632 (Drop id=619 from RSST 633!)
        # =====================================================================
        print("\n=== [3/4] Compressing C = 632 (RSST \\ {619}) ===", flush=True)
        sc632, W632_seed, a632 = build_c632_seed()
        srv.set_active(a632, os.path.join(WORK_DIR, "_active_632_drop619.txt"))
        if srv.check_W(W632_seed, sc632, mode="full_s2"):
            W632_s2 = compress_bank(W632_seed, sc632, srv, mode="full_s2", label="C632_FullS2")
            verify_and_emit(W632_s2, sc632, a632, "full_s2", verified_records)
            W632_plus = compress_bank(W632_s2, sc632, srv, mode="plus_s2", label="C632_PlusS2")
            verify_and_emit(W632_plus, sc632, a632, "plus_s2", verified_records)

        # =====================================================================
        # 4. Shelf Sweep C = 623 (+ C = 628), C = 618, C = 613
        # =====================================================================
        print("\n=== [4/4] Compressing Shelf C = 623, 628, 618, 613 ===", flush=True)
        for k_tag, c_target in [("k35", 623), ("k30", 618), ("k25", 613)]:
            # Full-S^2
            apath_c = os.path.join(ENANT_DIR, f"regC_{k_tag}_active.txt")
            act_c = sorted(int(x) for x in open(apath_c) if x.strip())
            sc_c, W_c_init = load_W_from_file(os.path.join(ENANT_DIR, f"regC_{k_tag}_fable_u.txt"))
            srv.set_active(act_c, os.path.join(WORK_DIR, f"_act_s2_{c_target}.txt"))
            W_c_s2 = compress_bank(W_c_init, sc_c, srv, mode="full_s2", label=f"C{c_target}_FullS2")
            verify_and_emit(W_c_s2, sc_c, act_c, "full_s2", verified_records)

            # At C = 623, also generate C = 628 (+5 RSST configs from 0..632 \ act_c)!
            if c_target == 623:
                rem_rsst = set(range(633)) - set(act_c)
                ext628_s2 = hitting_set_expand(
                    W_c_s2, sc_c, act_c, rem_rsst, set(), [5], srv, mode="full_s2", label="C628_FullS2"
                )
                for c28, (W28, act28, _) in sorted(ext628_s2.items()):
                    verify_and_emit(W28, sc_c, act28, "full_s2", verified_records)

            # Oriented +S^2
            apath_d = os.path.join(ENANT_DIR, f"regD_{k_tag}_active.txt")
            act_d = sorted(int(x) for x in open(apath_d) if x.strip())
            sc_d, W_d_init = load_W_from_file(os.path.join(ENANT_DIR, f"regD_{k_tag}_fable_u.txt"))
            srv.set_active(act_d, os.path.join(WORK_DIR, f"_act_plus_{c_target}.txt"))
            W_d_plus = compress_bank(W_d_init, sc_d, srv, mode="plus_s2", label=f"C{c_target}_PlusS2")
            verify_and_emit(W_d_plus, sc_d, act_d, "plus_s2", verified_records)

            if c_target == 623:
                rem_rsst_d = set(range(633)) - set(act_d)
                ext628_p = hitting_set_expand(
                    W_d_plus, sc_d, act_d, rem_rsst_d, set(), [5], srv, mode="plus_s2", label="C628_PlusS2"
                )
                for c28, (W28, act28, _) in sorted(ext628_p.items()):
                    verify_and_emit(W28, sc_d, act28, "plus_s2", verified_records)

    finally:
        srv.close()

    # Keep only Pareto-optimal root rules_c<C>_<R>.txt if multiple runs emitted at the same C
    by_mc = C.defaultdict(list)
    for rec in verified_records:
        by_mc[(rec["mode"], rec["cfgs"])].append(rec)
    for (md, cfgs), recs in by_mc.items():
        if len(recs) > 1:
            best_r = min(recs, key=lambda r: r["parts"])
            for r in recs:
                if r["rules_path"] != best_r["rules_path"] and os.path.exists(r["rules_path"]):
                    os.remove(r["rules_path"])

    summary_out = os.path.join(ROOT_DIR, "pareto_sweep_summary.json")
    with open(summary_out, "w") as f:
        json.dump({
            "elapsed_s": round(time.time() - t_start, 2),
            "subs0_pure_d_pool_count": len(subs0_d_ids),
            "tangle_subs0_pool_ids": sorted(tangle_subs0_ids),
            "verified_points": verified_records,
        }, f, indent=2)
    print(f"\n=== ALL DONE in {time.time() - t_start:.1f}s! Saved {summary_out} ===", flush=True)


if __name__ == "__main__":
    main()
