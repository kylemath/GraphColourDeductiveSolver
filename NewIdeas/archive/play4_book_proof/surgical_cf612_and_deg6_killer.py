#!/usr/bin/env python3
"""
Play 4b Wave 5 Surgical Killer Probe (<15s):
  1. Inspects all 49 surviving deg-6 words under (249 D + cf3_D):
     - Finds exact open 2-ball shell assignments where net charge > 0 and no D-config embeds.
     - Tests r = 9..10 Pure 2-Cone D-upgrades around cf_3 (absorbing deg-6 + deg-5 shell/link corners)
       to check if hub degree 6 reaches 361 / 361 (100% Pure 2-Cone D-reducible, joining deg 5, 11..14!).
  2. Inspects all 10 unmasked surviving deg-9 words when cf_612 (the 116 GiB r=14 C-shard) is removed:
     - Computes exact residual positive charge excess (in tenths) on the open shell branches without cf_612.
     - Tests 2-step & 3-step Delta-r <= 0 absorptions of cf_612 (including pocket t=8 shrinking r=14 -> r=13
       plus +1/+2 deg-5 corner absorptions -> r=13, kappa=2, 3!) for Pure 2-Cone D-reducibility!
"""
from __future__ import annotations

import time
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(REPO / "NewIdeas" / "play4_book_proof"))

import generate_from_first_principles as gfp
import free_curvature_d_upgrade_probe as fcu


def max_open_excess(d: int, plus_l, minus_l, req_list) -> tuple[int, list[dict[int, int]]]:
    """Returns (max_charge_excess > 0, sample open shell assignments) on branches not hit by req_list."""
    base = 10 * (6 - d)
    allc = plus_l + minus_l
    vars_sorted = sorted({vc for _, cs in allc for vc, _ in cs}, key=gfp.site_key)
    var_pos = {vc: k for k, vc in enumerate(vars_sorted)}
    nv = len(vars_sorted)
    valid_reqs = [rq for rq in req_list if all(v in var_pos for v, _ in rq)]

    best_exc = -999
    open_samples = []
    assign = [0] * nv

    # Pre-index clauses by max variable index for fast branch-and-bound
    p_end = [[] for _ in range(nv)]
    p_rem_after = [0] * (nv + 1)
    for wt, cs in plus_l:
        if not cs:
            base += wt
        else:
            mx = max(var_pos[v] for v, _ in cs)
            p_end[mx].append((wt, [(var_pos[v], lo, hi) for v, (lo, hi) in cs]))
    for k in range(nv - 1, -1, -1):
        p_rem_after[k] = p_rem_after[k + 1] + sum(wt for wt, _ in p_end[k])

    m_end = [[] for _ in range(nv)]
    for wt, cs in minus_l:
        if not cs:
            base -= wt
        else:
            mx = max(var_pos[v] for v, _ in cs)
            m_end[mx].append((wt, [(var_pos[v], lo, hi) for v, (lo, hi) in cs]))

    r_end = [[] for _ in range(nv)]
    r_zero = []
    for rq in valid_reqs:
        if not rq:
            r_zero.append(rq)
        else:
            mx = max(var_pos[v] for v, _ in rq)
            r_end[mx].append([(var_pos[v], val) for v, val in rq])
    if r_zero:
        return 0, []

    def dfs(k: int, cur: int):
        nonlocal best_exc
        if cur + p_rem_after[k] <= 0:
            return
        if k == nv:
            if cur > best_exc:
                best_exc = cur
            if cur > 0 and len(open_samples) < 5:
                open_samples.append((cur, {vars_sorted[i]: assign[i] for i in range(nv)}))
            return
        for val in (5, 6, 7, 8, 9):
            assign[k] = val
            # Check if any embedding fires at level k
            hit_emb = False
            for rq_k in r_end[k]:
                if all(assign[idx] == rv for idx, rv in rq_k):
                    hit_emb = True
                    break
            if hit_emb:
                continue
            nxt = cur
            for wt, conds in p_end[k]:
                if all(lo <= assign[idx] <= hi for idx, lo, hi in conds):
                    nxt += wt
            for wt, conds in m_end[k]:
                if all(lo <= assign[idx] <= hi for idx, lo, hi in conds):
                    nxt -= wt
            dfs(k + 1, nxt)

    dfs(0, base)
    return max(best_exc, 0), open_samples


def main() -> None:
    t0 = time.time()
    schemas, cfgs = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    cfs, _, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))
    rules, _ = gfp.expand_schemas_to_rules(schemas)
    is_c = {cid: (cid in cprogs) for cid in range(633)}

    # =========================================================================
    # PART A: Deg 6 — Can we close ALL 361 / 361 deg-6 words with Pure 2-Cone D-configs?
    # =========================================================================
    print("=== [Part A] Surgical Analysis of Hub Degree 6 (Eliminating cf_3 Completely) ===")
    # Generate 1-step & 2-step absorptions of cf_3 allowing deg_t in {5, 6} (r <= 10)!
    cf3_d_family = []
    seen_sig = set()

    def add_if_d(ncfg, rA_n, iA_n):
        _, rn, mn, degn, rowsn = ncfg
        sig = (rn, mn, tuple(degn), tuple(tuple(r) for r in rowsn))
        if sig in seen_sig:
            return
        ok, rnd, _, _ = fcu.strict_two_pairing_d_reducible(rn, mn, rA_n, iA_n)
        if ok:
            seen_sig.add(sig)
            cid_new = 633 + len(cf3_d_family)
            cf3_d_family.append((cid_new, rn, mn, degn, rowsn))

    cands_lv1 = []
    for t in range(cfgs[3][1]):
        for dg in (5, 6):
            res1 = fcu.absorb_ring_cfg(cfgs[3], 9000, t, dg)
            if res1 is not None and res1[0][1] <= 9:
                cands_lv1.append(res1[0])
                add_if_d(*res1)
    for ncfg1 in cands_lv1:
        for t2 in range(ncfg1[1]):
            for dg2 in (5, 6):
                res2 = fcu.absorb_ring_cfg(ncfg1, 9001, t2, dg2)
                if res2 is not None and res2[0][1] <= 10:
                    add_if_d(*res2)

    print(f"  Synthesized {len(cf3_d_family)} Pure 2-Cone D-configs around cf_3 (r <= 10): "
          f"ring histogram = { {r: sum(1 for c in cf3_d_family if c[1]==r) for r in sorted({c[1] for c in cf3_d_family})} }")

    ext_cfgs_6 = list(cfgs) + cf3_d_family
    b_ext6, rev_ext6 = gfp.build_2ball_anchor_index(ext_cfgs_6)
    d_plus_fam_ids = {c for c in range(633) if not is_c[c]} | {c[0] for c in cf3_d_family}
    b_d6 = {k: [it for it in v if it[0] in d_plus_fam_ids] for k, v in b_ext6.items()}

    words6 = gfp.gen_expected_words(6)
    emb6 = 0
    closed6 = 0
    surv6 = []
    for w in words6:
        pl, ml = gfp.build_ub(rules, 6, w)
        if gfp.verify_word_bnb(6, pl, ml, []):
            continue
        emb6 += 1
        # Collect ALL D+family embeddings (no early exit so branches combine!)
        raw_e = gfp.find_2ball_embs(6, w, ext_cfgs_6, b_d6, rev_ext6, None, None)
        vset = {vc for _, cs in (pl + ml) for vc, _ in cs}
        reqs = [e[4] for e in raw_e if all(v in vset for v, _ in e[4])]
        ok_w = (len(reqs) <= 256 and bool(reqs) and gfp.verify_word_bnb(6, pl, ml, reqs)) or (
            len(reqs) > 256 and gfp.select_bnb_witness_subset(6, pl, ml, [(0, (), 1, (), rq) for rq in reqs]) is not None
        )
        if ok_w:
            closed6 += 1
        else:
            exc, samp = max_open_excess(6, pl, ml, reqs)
            surv6.append((tuple(w), exc, samp[:2]))
    print(f"  Hub degree 6 with (249 RSST D + {len(cf3_d_family)} cf_3 D-upgrades, r<=10): "
          f"closed {closed6} / {emb6} ({100*closed6/emb6:.2f}%)! Survivors = {len(surv6)}")
    for sw, exc, smp in surv6[:6]:
        print(f"    deg-6 survivor {sw}: max_excess = +{exc} tenths | open branch sample: {smp}")

    # =========================================================================
    # PART B: cf_612 (r=14, kappa=0) — Exact Residual Charge & r=13 Pocket D-Upgrades!
    # =========================================================================
    print("\n=== [Part B] Surgical Analysis of cf_612 (r=14, kappa=0, 10 Unmasked Survivors at deg 9) ===")
    surv_words_612 = [
        [5, 5, 5, 7, 5, 6, 6, 5, 7],
        [5, 5, 5, 7, 5, 6, 6, 5, 8],
        [5, 5, 6, 6, 5, 7, 5, 5, 7],
        [5, 5, 6, 6, 5, 7, 5, 6, 6],
        [5, 5, 6, 6, 5, 7, 5, 6, 7],
        [5, 5, 6, 7, 5, 6, 6, 5, 7],
        [5, 5, 7, 5, 6, 6, 5, 6, 7],
        [5, 6, 5, 7, 5, 6, 6, 5, 7],
        [5, 6, 6, 5, 6, 6, 6, 5, 7],
        [5, 6, 6, 5, 6, 7, 6, 5, 7],
    ]
    b_632_base, rev_632 = gfp.build_2ball_anchor_index(cfgs)
    b_no612 = {k: [it for it in v if it[0] != 612] for k, v in b_632_base.items()}
    max_exc_all10 = 0
    for w in surv_words_612:
        pl, ml = gfp.build_ub(rules, 9, w)
        raw_e = gfp.find_2ball_embs(9, w, cfgs, b_no612, rev_632, None, None)
        vset = {vc for _, cs in (pl + ml) for vc, _ in cs}
        reqs = [e[4] for e in raw_e if all(v in vset for v, _ in e[4])][:256]
        # Exact residual excess via fast register-bitmask verify_word_bnb with unconditional slack -k!
        exc = 0
        for k_slack in range(1, 40):
            if gfp.verify_word_bnb(9, pl, ml + [(k_slack, ())], reqs):
                exc = k_slack
                break
        if exc > max_exc_all10:
            max_exc_all10 = exc
        print(f"  • deg-9 word {tuple(w)}: exact max open charge excess without cf_612 = +{exc} tenths", flush=True)
    print(f"  => Max open charge excess across ALL 10 cf_612 survivors: +{max_exc_all10} tenths (+{max_exc_all10/10:.1f} units)!", flush=True)

    # Now test shrinking cf_612 at pocket t=8 (r=14 -> r=13, kappa=1) + absorbing 1 more k_t>=2 deg-5 corner (-> r=12 or r=13, kappa=2)!!
    print("\n  Testing r <= 13 Pure 2-Cone D-upgrades of cf_612 (via pocket t=8 shrink r=14 -> r=13 + 1 corner):")
    res_t8 = fcu.absorb_ring_cfg(cfgs[612], 99908, 8, 5)
    assert res_t8 is not None and res_t8[0][1] == 13
    ncfg_13 = res_t8[0]
    d13_upgrades = []
    for t2 in range(13):
        res_2 = fcu.absorb_ring_cfg(ncfg_13, 99920 + t2, t2, 5)
        if res_2 is not None and res_2[0][1] <= 13:
            nc2, rA2, iA2 = res_2
            t_st = time.time()
            ok2, rnd2, s02, N2 = fcu.strict_two_pairing_d_reducible(nc2[1], nc2[2], rA2, iA2)
            print(f"    cf_612 -> t=8 (r=13) -> t2={t2:2d}: r={nc2[1]}, m={nc2[2]}, kappa=2 -> "
                  f"Pure 2-Cone D = {ok2} ({rnd2}r, |S_0|={s02}/{N2}, {time.time()-t_st:.2f}s)")
            if ok2:
                d13_upgrades.append(nc2)

    if d13_upgrades:
        ext_cfgs_9 = list(cfgs) + [(633 + i, c[1], c[2], c[3], c[4]) for i, c in enumerate(d13_upgrades)]
        b_ext9, rev_ext9 = gfp.build_2ball_anchor_index(ext_cfgs_9)
        allow_no612_plus_d13 = ({c for c in range(633) if c != 612}) | set(range(633, 633 + len(d13_upgrades)))
        b_test9 = {k: [it for it in v if it[0] in allow_no612_plus_d13] for k, v in b_ext9.items()}
        killed_by_d13 = 0
        still_open = []
        for w in surv_words_612:
            pl, ml = gfp.build_ub(rules, 9, w)
            raw_e = gfp.find_2ball_embs(9, w, ext_cfgs_9, b_test9, rev_ext9, None, None)
            vset = {vc for _, cs in (pl + ml) for vc, _ in cs}
            reqs = [e[4] for e in raw_e if all(v in vset for v, _ in e[4])]
            if reqs and gfp.verify_word_bnb(9, pl, ml, reqs[:256]):
                killed_by_d13 += 1
            else:
                still_open.append(tuple(w))
        print(f"  => Adding {len(d13_upgrades)} RING-13 Pure 2-Cone D-upgrades of cf_612 kills {killed_by_d13} / 10 cf_612 survivors! Remaining: {still_open}")

    print(f"\n=== Surgical probe completed in {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
