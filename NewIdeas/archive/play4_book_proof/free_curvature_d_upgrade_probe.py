#!/usr/bin/env python3
"""
Play 4b Wave 5:
  1. Exact Planar Rotation-System Ring-Corner Absorption (`absorb_ring_cfg`):
       Absorbing a ring vertex t of ambient degree d_t adjacent to k_t >= 2 consecutive interior
       vertices changes ring size and curvature by:
           Delta r = d_t - k_t - 3,    Delta kappa = 6 - d_t,
       while preserving exact cyclic rotation-system validity (`verify_emb_pure`).
  2. Parallel Sweep of ALL C-Reducible RSST Configs at r <= 12:
       Synthesizes & verifies (strict 2-pairing theta in {1,2}, w_3 == 0) Pure 2-Cone D-reducible
       super-configurations at <= THE SAME RING SIZE (Delta r <= 0)!
  3. True Unmasked Discharging Audit Across All 39,235 Link Words (10 workers):
       Compares:
         - D-only (249)            : original 249 RSST D-configs (unmasked!)
         - D + cf_3_D (250)        : +1 r=8 Pure 2-Cone D-upgrade of cf_3 (tests 100% C-free deg 5,6,11,12,13,14!)
         - D + FreeUp<=12          : 249 D-configs + verified r<=12 Delta-r<=0 Pure 2-Cone D-upgrades (0 C-configs!)
         - r<=12 (302), r<=13 (496), no-cf612 (632) (all unmasked!)
  4. Leave-One-Out Essentiality & Greedy Set-Cover Audit of RSST-633 across all 11,764 emb words,
     plus surgical inspection of cf_612 (r=14, kappa=0) and its unmasked survivors!
"""
from __future__ import annotations

from collections import Counter
import concurrent.futures
from pathlib import Path
import sys
import time

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(REPO / "NewIdeas" / "play4_book_proof"))

import generate_from_first_principles as gfp
import verify_standalone as vs
import robdd_r15_and_d_only_probe as p4b


_RING_CTX_CACHE: dict[int, tuple] = {}


def get_ring_two_pairing_ctx(r: int):
    if r in _RING_CTX_CACHE:
        return _RING_CTX_CACHE[r]
    prop, cm, z2_ks, z2_idxs, _, _ = vs._build_ring_v4_ctx(r)
    p213_tbl = (0, 2, 1, 3)
    tm_tables: dict[int, list[int]] = {}
    for i, k in enumerate(z2_ks):
        k_213 = sum(p213_tbl[(k >> (2 * v)) & 3] << (2 * v) for v in range(r))
        for k_use in ((k,) if k_213 == k else (k, k_213)):
            tm, beta, bp = 0, 0, 0
            c_cur = k_use & 3
            for v in range(r):
                c_nxt = (k_use >> (2 * (v + 1))) & 3 if v + 1 < r else (k_use & 3)
                dv = c_cur ^ c_nxt
                c_cur = c_nxt
                if dv != 1:
                    tm |= 1 << v
                    if dv == 3:
                        beta |= 1 << bp
                    bp += 1
            if bp < 2:
                continue
            tbl = tm_tables.get(tm)
            if tbl is None:
                tbl = [-1] * (1 << (bp - 1))
                tm_tables[tm] = tbl
            tbl[beta >> 1] = i

    def ncm(vs_pts):
        if not vs_pts:
            return [[]]
        a, rest = vs_pts[0], vs_pts[1:]
        return [[(a, rest[j])] + m1 + m2 for j in range(0, len(rest), 2) for m1 in ncm(rest[:j]) for m2 in ncm(rest[j + 1 :])]

    max_p = r // 2
    tries = {}
    ops_by_p = {}
    for p in range(1, max_p + 1):
        trie = {}
        dc = set()
        for M_cat in ncm(list(range(2 * p))):
            cur = trie
            for ch in M_cat:
                dc.add(ch)
                cur = cur.setdefault(ch, {})
        tries[p] = trie
        n_idx = 1 << (2 * p - 1)
        ops_p = {}
        for sq, tq in dc:
            if sq == 0:
                bt = 1 << (tq - 1)
                m0 = sum(1 << i for i in range(n_idx) if not (i & bt))
                ops_p[(sq, tq)] = (1, m0, m0 << bt, bt)
            else:
                bs, bt = 1 << (sq - 1), 1 << (tq - 1)
                m00 = sum(1 << i for i in range(n_idx) if not (i & bs) and not (i & bt))
                m11 = sum(1 << i for i in range(n_idx) if (i & bs) and (i & bt))
                m01 = sum(1 << i for i in range(n_idx) if (i & bs) and not (i & bt))
                m10 = sum(1 << i for i in range(n_idx) if not (i & bs) and (i & bt))
                ops_p[(sq, tq)] = (2, m00, m11, bt + bs, m01, m10, bt - bs)
        ops_by_p[p] = ops_p

    ctx = (prop, cm, z2_ks, z2_idxs, tm_tables, tries, ops_by_p)
    _RING_CTX_CACHE[r] = ctx
    return ctx


def strict_two_pairing_d_reducible(r: int, m: int, rA: list[list[int]], iA: list[list[int]]) -> tuple[bool, int, int, int]:
    """Exact strict 2-pairing (theta in {1,2}, w_3 == 0) D-reducibility test via cached Z_2 trie closure."""
    ops = p4b.synth_dprog_minfill(r, m, rA, iA)
    prop, cm, z2_ks, z2_idxs, tm_tables, tries, ops_by_p = get_ring_two_pairing_ctx(r)
    mv4 = vs._eval_k3prog_mask_v4(r, prop, cm, ops)
    N = len(z2_ks)
    good = [1 if ((mv4 >> idx) & 1) else 0 for idx in z2_idxs]
    s0_cnt = sum(good)
    if s0_cnt == N:
        return True, 0, s0_cnt, N

    def eval_trie(node, gm, ops_p):
        if not node:
            return gm
        res = -1
        for ch, child in node.items():
            op = ops_p[ch]
            if op[0] == 1:
                _, m0, m1, d_sh = op
                gc = gm | ((gm & m0) << d_sh) | ((gm & m1) >> d_sh)
            else:
                _, m00, m11, d_sum, m01, m10, d_diff = op
                gc = gm | ((gm & m00) << d_sum) | ((gm & m11) >> d_sum) | ((gm & m01) << d_diff) | ((gm & m10) >> d_diff)
            sub = eval_trie(child, gc, ops_p)
            res = sub if res == -1 else (res & sub)
            if res == 0:
                return 0
        return res

    rounds = 0
    while rounds < 100:
        prog = False
        nxt = list(good)
        for tm, tbl in tm_tables.items():
            p = bin(tm).count("1") // 2
            gm = 0
            all1 = True
            for idx_h, st_i in enumerate(tbl):
                if good[st_i]:
                    gm |= 1 << idx_h
                else:
                    all1 = False
            if all1 or gm == 0:
                continue
            sat = eval_trie(tries[p], gm, ops_by_p[p])
            if sat:
                for idx_h, st_i in enumerate(tbl):
                    if ((sat >> idx_h) & 1) and not nxt[st_i]:
                        nxt[st_i] = 1
                        prog = True
        if not prog:
            break
        good = nxt
        rounds += 1
    return (sum(good) == N), rounds, s0_cnt, N


def absorb_ring_cfg(cfg: tuple, cid_new: int, t: int, deg_t: int):
    """
    Exact planar rotation-system surgery absorbing ring vertex R(t) into interior vertex I(m)
    of ambient degree deg_t >= 5.
    Returns (new_cfg, rA_new, iA_new) or None if k_t < 2, s_new < 0, r_new < 4, or fan is disconnected.
    """
    _, r, m, deg, rows = cfg
    occ = [(a, rows[a].index((True, t))) for a in range(m) if (True, t) in rows[a]]
    k_t = len(occ)
    s_new = deg_t - 2 - k_t
    if k_t < 2 or s_new < 0:
        return None
    r_new = r - 1 + s_new
    if r_new < 4:
        return None
    # Guard against multi-touch of the same interior vertex at R(t)
    if any(rows[a].count((True, t)) != 1 for a, _ in occ):
        return None

    # Orientation-independent rotation chain around t:
    # If rows[a] has x -> (True, t) -> y, then around t we have y -> (False, a) -> x!
    prev_of = {}
    next_of = {}
    for a, k in occ:
        ga = deg[a]
        y = rows[a][(k + 1) % ga]
        x = rows[a][(k - 1) % ga]
        prev_of[a] = y
        next_of[a] = x

    # Find unique start interior vertex whose prev_of[a] is a ring vertex (must be (t-1)%r or (t+1)%r)
    starts = [a for a, _ in occ if prev_of[a][0] is True]
    if len(starts) != 1:
        return None
    a_cur = starts[0]
    r_start = prev_of[a_cur]
    fan_int = [a_cur]
    while len(fan_int) < k_t:
        nxt_tok = next_of[a_cur]
        if nxt_tok[0] is not False:
            return None
        a_nxt = nxt_tok[1]
        if prev_of.get(a_nxt) != (False, a_cur):
            return None
        fan_int.append(a_nxt)
        a_cur = a_nxt
    r_end = next_of[a_cur]
    tm1, tp1 = (t - 1) % r, (t + 1) % r
    if {r_start, r_end} != {(True, tm1), (True, tp1)}:
        return None

    # Old ring indices in cyclic order starting at tp1 .. tm1 -> mapped to 0 .. r - 2,
    # followed by new external spokes r - 1 .. r - 2 + s_new (ordered from tm1 toward tp1, i.e., +1 ring order!)
    old_order = [(t + 1 + j) % r for j in range(r - 1)]
    ring_map = {old_u: j for j, old_u in enumerate(old_order)}
    # Along +1 cyclic order of old ring: tm1 -> [new_0, ..., new_{s_new-1}] -> tp1!
    new_spokes_plus = [r - 1 + j for j in range(s_new)]
    if r_end == (True, tm1) and r_start == (True, tp1):
        ext_arc = [(True, u) for u in new_spokes_plus]
    else:
        ext_arc = [(True, u) for u in reversed(new_spokes_plus)]

    row_m = [(True, ring_map[r_start[1]])] + [(False, a) for a in fan_int] + [(True, ring_map[r_end[1]])] + ext_arc
    if len(row_m) != deg_t:
        return None

    new_rows = []
    for a in range(m):
        ra = []
        for is_r, v in rows[a]:
            if is_r:
                if v == t:
                    ra.append((False, m))
                else:
                    ra.append((True, ring_map[v]))
            else:
                ra.append((False, v))
        new_rows.append(ra)
    new_rows.append(row_m)
    new_deg = list(deg) + [deg_t]
    new_cfg = (cid_new, r_new, m + 1, new_deg, new_rows)
    rA_new = [sorted({v for is_r, v in row if is_r}) for row in new_rows]
    iA_new = [sorted({v for is_r, v in row if not is_r}) for row in new_rows]
    return new_cfg, rA_new, iA_new


def _upgrade_c_worker(args):
    cid, cfg = args
    _, rc, mc, _, _ = cfg
    found_d_cfgs = []
    cands_1 = []
    found_1 = False
    found_shrink = False
    for t in range(rc):
        res1 = absorb_ring_cfg(cfg, 10000 + 100 * cid + t, t, 5)
        if res1 is not None:
            ncfg1, rA1, iA1 = res1
            rn1, mn1 = ncfg1[1], ncfg1[2]
            if rn1 <= rc:
                cands_1.append((t, ncfg1))
                ok1, rnd1, _, _ = strict_two_pairing_d_reducible(rn1, mn1, rA1, iA1)
                if ok1:
                    found_1 = True
                    if rn1 < rc:
                        found_shrink = True
                    found_d_cfgs.append((ncfg1, rnd1, 1))
    found_2 = False
    if not found_1:
        for t, ncfg1 in cands_1[:5]:
            rn1 = ncfg1[1]
            for t2 in range(rn1):
                res2 = absorb_ring_cfg(ncfg1, 100000 + 1000 * cid + 20 * t + t2, t2, 5)
                if res2 is not None:
                    ncfg2, rA2, iA2 = res2
                    rn2, mn2 = ncfg2[1], ncfg2[2]
                    if rn2 <= rc:
                        ok2, rnd2, _, _ = strict_two_pairing_d_reducible(rn2, mn2, rA2, iA2)
                        if ok2:
                            found_2 = True
                            if rn2 < rc:
                                found_shrink = True
                            found_d_cfgs.append((ncfg2, rnd2, 2))
                            break
            if found_2:
                break
    return cid, rc, found_1, found_2, found_shrink, found_d_cfgs


_WORKER_SHARED = None


def _init_disch_pool(shared_data):
    global _WORKER_SHARED
    _WORKER_SHARED = shared_data


def _unmasked_degree_worker(d: int):
    rules, all_cfgs_ext, sub_buckets, rev_ext = _WORKER_SHARED
    words = gfp.gen_expected_words(d)
    tot_w = len(words)
    imm_w = 0
    emb_w = 0
    closed = {k: 0 for k in sub_buckets}
    survivors = {k: [] for k in sub_buckets}
    # Also collect full unmasked RSST-633 per-word minimal covering cids for leave-one-out & greedy set-cover!
    b_633 = sub_buckets["All-633"]
    word_all_embs = []  # (d, plus_l, minus_l, [(cid, rq), ...])

    for w in words:
        plus_l, minus_l = gfp.build_ub(rules, d, w)
        base = 10 * (6 - d)
        init_p = sum(wt for wt, _ in plus_l)
        init_m = sum(wt for wt, cs in minus_l if not cs)
        if base + init_p - init_m <= 0 or gfp.verify_word_bnb(d, plus_l, minus_l, []):
            imm_w += 1
            continue
        emb_w += 1
        # Collect ALL valid 2-ball embeddings from RSST-633 (passing plus_l=None so NO early exit!)
        raw_embs_633 = gfp.find_2ball_embs(d, w, all_cfgs_ext, b_633, rev_ext, None, None)
        var_set = {vc for _, cs in (plus_l + minus_l) for vc, _ in cs}
        filt_633 = [(e[0], e[4]) for e in raw_embs_633 if all(v in var_set for v, _ in e[4])]
        word_all_embs.append((d, tuple(w), plus_l, minus_l, filt_633))

        for name, b_sub in sub_buckets.items():
            if name == "All-633":
                closed[name] += 1
                continue
            embs = gfp.find_2ball_embs(d, w, all_cfgs_ext, b_sub, rev_ext, plus_l, minus_l)
            if embs and gfp.verify_word_bnb(d, plus_l, minus_l, [e[4] for e in embs]):
                closed[name] += 1
            else:
                survivors[name].append(tuple(w))
    return d, tot_w, imm_w, emb_w, closed, survivors, word_all_embs


def main() -> None:
    t0 = time.time()
    print("=== Play 4b Wave 5: Rotation-Exact Delta-r <= 0 Free Curvature Upgrades & Unmasked Discharging ===")
    schemas, cfgs = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    cfs, _, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))
    rules, _ = gfp.expand_schemas_to_rules(schemas)
    is_c = {cid: (cid in cprogs) for cid in range(633)}
    kappa = {
        cid: sum(6 - (len(cfs[cid]["ringAdj"][a]) + len(cfs[cid]["intAdj"][a])) for a in range(cfs[cid]["m"]))
        for cid in range(633)
    }

    # [1] Verify rotation-exact absorb_ring_cfg on cf_3 -> test embedding on (6, [5, 5, 6, 5, 5, 9])!
    print("\n[1] Verifying Rotation-System Surgery `absorb_ring_cfg` on cf_3 (r=8 -> r=8, m=5, kappa=3):")
    cf3_upgrades = []
    for t in range(cfgs[3][1]):
        res = absorb_ring_cfg(cfgs[3], 633 + len(cf3_upgrades), t, 5)
        if res is not None:
            ncfg, rA_n, iA_n = res
            ok, rnd, _, _ = strict_two_pairing_d_reducible(ncfg[1], ncfg[2], rA_n, iA_n)
            print(f"    cf_3 absorb t={t}: new cid={ncfg[0]}, r={ncfg[1]}, m={ncfg[2]}, deg={ncfg[3]} -> Pure 2-Cone D = {ok} ({rnd}r)")
            if ok:
                cf3_upgrades.append(ncfg)
    # Sanity-check that verify_emb_pure accepts cf3_upgrades on (6, [5, 5, 6, 5, 5, 9])!
    test_cfgs_cf3 = list(cfgs) + cf3_upgrades
    b_test, rev_test = gfp.build_2ball_anchor_index(test_cfgs_cf3)
    b_only_cf3_up = {k: [it for it in v if it[0] >= 633] for k, v in b_test.items()}
    pl6, ml6 = gfp.build_ub(rules, 6, [5, 5, 6, 5, 5, 9])
    embs_6 = gfp.find_2ball_embs(6, [5, 5, 6, 5, 5, 9], test_cfgs_cf3, b_only_cf3_up, rev_test, pl6, ml6)
    print(f"    [Sanity Check] verify_emb_pure on (6, [5,5,6,5,5,9]) with cf3_upgrades: found {len(embs_6)} valid rotation embeddings -> closes word = {gfp.verify_word_bnb(6, pl6, ml6, [e[4] for e in embs_6])}!")
    assert embs_6 and gfp.verify_word_bnb(6, pl6, ml6, [e[4] for e in embs_6]), "absorb_ring_cfg rotation check failed!"

    # [2] Parallel Sweep of ALL C-reducible RSST configs with r <= 12 (10 cores)!
    c_r12 = [(c, cfgs[c]) for c in range(633) if is_c[c] and cfgs[c][1] <= 12]
    print(f"\n[2] Parallel Delta-r <= 0 Free-Curvature Upgrade Sweep Across All {len(c_r12)} C-Configs with r <= 12 (10 workers)...")
    t_sw = time.time()
    up_results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=10) as ex:
        for res in ex.map(_upgrade_c_worker, c_r12):
            up_results.append(res)

    by_r_tot = Counter()
    by_r_1 = Counter()
    by_r_all = Counter()
    shrunk_cnt = 0
    raw_d_up_pool = []
    for cid, rc, f1, f2, fsh, d_list in up_results:
        by_r_tot[rc] += 1
        if f1:
            by_r_1[rc] += 1
        if f1 or f2:
            by_r_all[rc] += 1
        if fsh:
            shrunk_cnt += 1
        for ncfg, _, _ in d_list:
            raw_d_up_pool.append(ncfg)

    print(f"    Completed r <= 12 C->D sweep in {time.time() - t_sw:.2f}s across {len(c_r12)} C-configs:")
    print(f"      • 1-step (Delta r <= 0, +1 deg-5 corner) -> Pure 2-Cone D: {sum(by_r_1.values())} / {len(c_r12)} ({100*sum(by_r_1.values())/len(c_r12):.1f}%)")
    print(f"      • <=2-step (Delta r <= 0)                -> Pure 2-Cone D: {sum(by_r_all.values())} / {len(c_r12)} ({100*sum(by_r_all.values())/len(c_r12):.1f}%)")
    print(f"      • Ring-SHRINKING (Delta r = -1) Pure 2-Cone D-upgrades   : {shrunk_cnt}")
    for r_k in sorted(by_r_tot):
        print(f"        - r = {r_k:2d}: 1-step = {by_r_1[r_k]:2d}/{by_r_tot[r_k]:2d}, <=2-step = {by_r_all[r_k]:2d}/{by_r_tot[r_k]:2d} ({100*by_r_all[r_k]/by_r_tot[r_k]:.1f}%)")

    # Also test cf_612 (r=14, kappa=0): check if ANY k_t = 3 pocket shrinks r=14 -> r=13, or test r=13/14 upgrades!
    print("\n    [cf_612 Check] Inspecting ring corners/pockets of cf_612 (r=14, m=8, kappa=0):")
    cf612 = cfgs[612]
    for t in range(14):
        occ_t = [a for a in range(cf612[2]) if (True, t) in cf612[4][a]]
        if len(occ_t) >= 2:
            res612 = absorb_ring_cfg(cf612, 99900 + t, t, 5)
            if res612 is not None and res612[0][1] <= 13:
                nc612, rA612, iA612 = res612
                ok612, rnd612, _, _ = strict_two_pairing_d_reducible(nc612[1], nc612[2], rA612, iA612)
                print(f"      cf_612 pocket t={t} (k_t={len(occ_t)}): SHRINKS to r={nc612[1]}, kappa=1 -> Pure 2-Cone D = {ok612} ({rnd612}r)")
    k_hist_612 = Counter(sum(1 for a in range(cf612[2]) if (True, t) in cf612[4][a]) for t in range(14))
    print(f"      cf_612 ring-vertex interior-incidence histogram k_t: {dict(sorted(k_hist_612.items()))}")

    # Keep all verified Upgrades (dedup only exact identical (r, m, deg, rows) tuples; ~300-450 configs total, <0.05s index!)
    dedup_up = []
    seen_up_sig = set()
    for ncfg in cf3_upgrades + raw_d_up_pool:
        _, rn, mn, degn, rowsn = ncfg
        sig = (rn, mn, tuple(degn), tuple(tuple(r) for r in rowsn))
        if sig not in seen_up_sig:
            seen_up_sig.add(sig)
            new_id = 633 + len(dedup_up)
            dedup_up.append((new_id, rn, mn, degn, rowsn))
    cf3_up_ids = set(range(633, 633 + len(cf3_upgrades)))
    all_up_ids = {c[0] for c in dedup_up}
    print(f"    Built Pure 2-Cone D-Upgrade library: {len(dedup_up)} verified r <= 12 D-configs (cids 633..{632+len(dedup_up)}; cf3_D count={len(cf3_up_ids)}).")

    # [3] Build extended anchor index & run 10-core Unmasked Discharging Audit!
    all_cfgs_ext = list(cfgs) + dedup_up
    b_ext, rev_ext = gfp.build_2ball_anchor_index(all_cfgs_ext)
    d_orig_set = {c for c in range(633) if not is_c[c]}
    subset_defs = {
        "All-633": set(range(633)),
        "D-only (249)": d_orig_set,
        "D+cf3_D": d_orig_set | cf3_up_ids,
        f"D+FreeUp12 ({249+len(dedup_up)})": d_orig_set | all_up_ids,
        "r<=12 (302)": {c for c in range(633) if cfs[c]["r"] <= 12},
        "r<=13 (496)": {c for c in range(633) if cfs[c]["r"] <= 13},
        "no-cf612 (632)": {c for c in range(633) if c != 612},
    }
    sub_buckets = {
        name: {k: [it for it in v if it[0] in allowed] for k, v in b_ext.items()}
        for name, allowed in subset_defs.items()
    }

    print(f"\n[3] Running True Unmasked Discharging Audit Across All 39,235 Link Words (10 workers)...")
    t_ab = time.time()
    by_d = {}
    with concurrent.futures.ProcessPoolExecutor(
        max_workers=10, initializer=_init_disch_pool, initargs=((rules, all_cfgs_ext, sub_buckets, rev_ext),)
    ) as ex:
        for res in ex.map(_unmasked_degree_worker, range(5, 15)):
            d = res[0]
            by_d[d] = res
            up_key = f"D+FreeUp12 ({249+len(dedup_up)})"
            print(
                f"    [deg {d:2d}] emb={res[3]:4d} | D-only={res[4]['D-only (249)']:4d} | "
                f"D+cf3_D={res[4]['D+cf3_D']:4d} | {up_key}={res[4][up_key]:4d} | "
                f"no-cf612={res[4]['no-cf612 (632)']:4d}",
                flush=True,
            )

    tot_words = sum(r[1] for r in by_d.values())
    tot_imm = sum(r[2] for r in by_d.values())
    tot_emb = sum(r[3] for r in by_d.values())
    disp_names = [k for k in subset_defs if k != "All-633"]
    print(f"\n=== TRUE UNMASKED Sub-Catalogue Coverage ({tot_words:,} words, {tot_emb:,} emb words, {time.time() - t_ab:.2f}s) ===")
    print(f"{'Sub-catalogue':22s} | {'Emb closed / 11,764':>22s} | {'Total closed / 39,235':>24s} | {'Surviving emb words':>20s}")
    print("-" * 96)
    for name in disp_names:
        cl = sum(r[4][name] for r in by_d.values())
        surv = tot_emb - cl
        tot_cl = tot_imm + cl
        print(f"{name:22s} | {cl:7,d} / {tot_emb:,d} ({100*cl/tot_emb:5.1f}%) | {tot_cl:7,d} / {tot_words:,d} ({100*tot_cl/tot_words:5.2f}%) | {surv:7,d}")

    print("\nUnmasked per-degree 2-ball embedding word closure:")
    hdr = f"{'deg':>3s} | {'emb':>5s} | " + " | ".join(f"{k:>19s}" for k in disp_names)
    print(hdr)
    print("-" * len(hdr))
    for d in range(5, 15):
        _, _, _, e, closed, _, _ = by_d[d]
        cols_s = [f"{closed[k]:4d}/{e:<4d}({100*closed[k]/e if e else 100:4.0f}%)" for k in disp_names]
        print(f"{d:3d} | {e:5d} | " + " | ".join(cols_s))

    # [4] Exact Leave-One-Out Essentiality Audit of All 633 RSST Configs!
    print(f"\n[4] Exact Leave-One-Out Essentiality Audit of All 633 RSST Configs Across All {tot_emb:,} Emb Words:")
    t_loo = time.time()
    all_word_records = [rec for d in range(5, 15) for rec in by_d[d][6]]
    # Index words by cid appearing in filt_633!
    words_by_cid: dict[int, list[int]] = {c: [] for c in range(633)}
    for w_idx, (_, _, _, _, filt_633) in enumerate(all_word_records):
        for c in {cid for cid, _ in filt_633}:
            words_by_cid[c].append(w_idx)

    essential_cids = {}
    redundant_cids = []
    for cid in range(633):
        broken = 0
        for w_idx in words_by_cid[cid]:
            d_w, _, pl_w, ml_w, filt_633 = all_word_records[w_idx]
            rem_reqs = [rq for c, rq in filt_633 if c != cid]
            # Deduplicate rem_reqs preserving order, cap at 256 if needed via select_bnb_witness_subset
            if len(rem_reqs) <= 256:
                ok_w = bool(rem_reqs) and gfp.verify_word_bnb(d_w, pl_w, ml_w, rem_reqs)
            else:
                ok_w = gfp.select_bnb_witness_subset(d_w, pl_w, ml_w, [(0, (), 1, (), rq) for rq in rem_reqs]) is not None
            if not ok_w:
                broken += 1
        if broken > 0:
            essential_cids[cid] = broken
        else:
            redundant_cids.append(cid)

    # Greedy sequential pruning of redundant_cids to find an ACTUAL verified smaller subset of RSST-633!
    active_set = set(range(633))
    pruned_cids = []
    # Sort redundant candidates by ring size DESCENDING (prune r=14 and C-configs FIRST!!)
    cand_prune = sorted(redundant_cids, key=lambda c: (is_c[c], cfs[c]["r"], c), reverse=True)
    for cid in cand_prune:
        test_set = active_set - {cid}
        all_ok = True
        for w_idx in words_by_cid[cid]:
            d_w, _, pl_w, ml_w, filt_633 = all_word_records[w_idx]
            rem_reqs = [rq for c, rq in filt_633 if c in test_set]
            if len(rem_reqs) <= 256:
                ok_w = bool(rem_reqs) and gfp.verify_word_bnb(d_w, pl_w, ml_w, rem_reqs)
            else:
                ok_w = gfp.select_bnb_witness_subset(d_w, pl_w, ml_w, [(0, (), 1, (), rq) for rq in rem_reqs]) is not None
            if not ok_w:
                all_ok = False
                break
        if all_ok:
            active_set.remove(cid)
            pruned_cids.append(cid)

    print(f"    Leave-one-out + sequential pruning completed in {time.time() - t_loo:.2f}s:")
    print(f"      • Strictly essential RSST configs (dropping breaks >=1 word) : {len(essential_cids)} / 633 "
          f"({sum(1 for c in essential_cids if not is_c[c])} D + {sum(1 for c in essential_cids if is_c[c])} C)")
    print(f"      • Individually redundant RSST configs (0 broken words!)       : {len(redundant_cids)} / 633 "
          f"({sum(1 for c in redundant_cids if not is_c[c])} D + {sum(1 for c in redundant_cids if is_c[c])} C)")
    print(f"      • SIMULTANEOUSLY PRUNABLE RSST configs (100% 39,235-word closure preserved!): {len(pruned_cids)} "
          f"-> shrinks 633 -> {len(active_set)} configs ({sum(1 for c in active_set if not is_c[c])} D + {sum(1 for c in active_set if is_c[c])} C)!")
    if pruned_cids:
        pruned_r = Counter(cfs[c]["r"] for c in pruned_cids)
        print(f"      • Pruned configs by ring size r: {dict(sorted(pruned_r.items()))} | sample cids: {pruned_cids[:20]}")

    surv_612 = [ (d, w) for d in range(5, 15) for w in by_d[d][5]["no-cf612 (632)"] ]
    print(f"\n    [cf_612 Unmasked Survivors] {len(surv_612)} words: {surv_612[:10]}")
    print(f"\n=== Play 4b Wave 5 completed in {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
