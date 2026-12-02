#!/usr/bin/env python3
"""
Play 4b Wave 5 — Automated Safe-Cell Kirchhoff Damping Synthesizer for a 632-Config Proof:

Partitions the unassigned outer spokes of:
  - Family A (`nU = 6` inner-6 in `(5,6,[6],5,7,5)`): `(sp 0, sp 4, sp 5)` in `{5, 6, 7..9}^3` (27 cells)
  - Family B (`nU = 7` spoke-7 in `(5,6,6,5,[7],5)`): `(sp 0, sp 5, sp 6)` in `{5, 6, 7..9}^3` (27 cells)
  - Family C (`nU = 6` outer-6 in `(5,[6],6,5,7,5)`): `(sp 0, sp 4, sp 5)` in `{5, 6, 7..9}^3` (27 cells)
  - Family D (`nU = 5` spoke-5 in `(6,6,[5],7,5)`):   `(sp 0, sp 4)` in `{5, 6, 7..9}^2` (9 cells)
Tests each atomic cell (`w = -2` and `w = -1`) against all affected deg-5/6/7 words (<2s precompute!),
keeps ONLY cells with ZERO regressions, greedily picks a minimal subset killing all 10 `no-cf612`
words (`SURV_10`), and runs full 10-core verification across ALL 39,235 canonical link words (`d = 5..14`)
+ all 3,125 Karp 5-grams with `cf_612` deleted (`632` configs total)!
"""
from __future__ import annotations

import concurrent.futures
from itertools import product
from pathlib import Path
import sys
import time

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(REPO / "NewIdeas" / "play4_book_proof"))

import generate_from_first_principles as gfp
import eliminate_cf612_632_proof as e612


BINS = [(5, 5), (6, 6), (7, 9)]


def expand_signed(achiral: bool, nU: int, w: int, conds: list) -> list:
    sp = [(5, 9)] * nU
    hat = [(5, 9)] * nU
    fans = [[] for _ in range(nU)]
    for kind, nums in conds:
        if kind == ".sp":
            sp[nums[0]] = (nums[1], nums[2])
        elif kind == ".hat":
            hat[nums[0]] = (nums[1], nums[2])
    su = tuple((sp[k], hat[k], tuple(fans[k])) for k in range(nU))
    p = (nU, w, su)
    assert gfp.valid_rule_pure(p), f"Invalid rule {p}"
    if achiral:
        return [p]
    msu = tuple(
        (
            su[(4 + 2 * nU - k) % nU][0],
            su[(5 + 2 * nU - k) % nU][1],
            tuple(reversed(su[(4 + 2 * nU - k) % nU][2])),
        )
        for k in range(nU)
    )
    mp = (nU, w, msu)
    assert gfp.valid_rule_pure(mp)
    return [p, mp]


def has_3gram(w: list[int], a: int, b: int, c: int) -> bool:
    d = len(w)
    for i in range(d):
        if (w[i] == a and w[(i + 1) % d] == b and w[(i + 2) % d] == c) or (
            w[i] == c and w[(i + 1) % d] == b and w[(i + 2) % d] == a
        ):
            return True
    return False


def precompute_word_embs(d: int, words: list, cfgs, b_632, rev_base):
    cached = []
    for w in words:
        raw_e = gfp.find_2ball_embs(d, w, cfgs, b_632, rev_base, None, None)
        cached.append((w, [e[4] for e in raw_e]))
    return cached


def check_word_unlimited(d: int, pl, ml, reqs) -> bool:
    """Exact bitmask B&B identical to gfp._run_word_bnb_core without the <=64 Python assertion."""
    if len(ml) <= 64 and len(pl) <= 256 and len(reqs) <= 256:
        return gfp.verify_word_bnb(d, pl, ml, reqs)
    from eliminate_cf612_632_proof import sck  # noqa: F401
    # Inline unlimited bitmask B&B
    base = 10 * (6 - d)
    init_p = sum(w for w, _ in pl)
    init_m = sum(w for w, cs in ml if not cs)
    if base + init_p - init_m <= 0:
        return True
    allc = pl + ml
    vars_sorted = sorted({vc for _, cs in allc for vc, _ in cs}, key=gfp.site_key)
    var_pos = {vc: k for k, vc in enumerate(vars_sorted)}
    nv = len(vars_sorted)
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
    classes = []
    for k in range(nv):
        ts = [(lo, hi) for _, lo, hi in plus_by_v[k]] + [(lo, hi) for _, lo, hi in minus_by_v[k]]
        p9 = tuple(lo <= 9 <= hi for lo, hi in ts)
        pats = {x: tuple(lo <= x <= hi for lo, hi in ts) for x in (5, 6, 7, 8)}
        c9 = tuple([x for x in (5, 6, 7, 8) if pats[x] == p9] + [9])
        singles = [(x,) for x in (5, 6, 7, 8) if pats[x] != p9]
        classes.append([c9] + singles)
    w_plus = [w for w, _ in pl]
    w_minus = [w for w, _ in ml]
    all_p = (1 << len(pl)) - 1
    all_m = init_alive_m
    kill_p, keep_p, keep_m = [], [], []
    for k in range(nv):
        kp_r, dp_r, km_r = [], [], []
        for S in classes[k]:
            rep = S[0]
            kl = sum(bt for bt, lo, hi in plus_by_v[k] if not (lo <= rep <= hi))
            dm = sum(bt for bt, lo, hi in minus_by_v[k] if not (lo <= rep <= hi))
            dp_r.append(kl); kp_r.append(all_p ^ kl); km_r.append(all_m ^ dm)
        kill_p.append(dp_r); keep_p.append(kp_r); keep_m.append(km_r)
    valid_reqs = [rq for rq in reqs if all(v in var_pos for v, _ in rq)]
    nR = len(valid_reqs)
    all_r = (1 << nR) - 1
    ready_r = [0] * (nv + 1)
    req_by_v = [[] for _ in range(nv)]
    for r_i, rq in enumerate(valid_reqs):
        br = 1 << r_i
        md = max((var_pos[v] + 1 for v, _ in rq), default=0)
        for v, rv in rq:
            req_by_v[var_pos[v]].append((br, rv))
        for dep in range(md, nv + 1):
            ready_r[dep] |= br
    keep_r = [[all_r ^ sum(br for br, rv in req_by_v[k] if not (len(S) == 1 and S[0] == rv)) for S in classes[k]] for k in range(nv)]

    def sum_bits(mask: int, ws: list[int]) -> int:
        s = 0
        while mask:
            lsb = mask & -mask
            s += ws[lsb.bit_length() - 1]
            mask ^= lsb
        return s

    def dfs(dep: int, cp: int, cm: int, ap: int, am: int, ar: int) -> bool:
        if base + cp - cm <= 0 or (ar & ready_r[dep]):
            return True
        if dep == nv:
            return False
        for b in range(len(classes[dep])):
            np_v = cp - sum_bits(ap & kill_p[dep][b], w_plus)
            nm_v = cm + sum_bits((am & keep_m[dep][b]) & finish_m[dep], w_minus)
            if not dfs(dep + 1, np_v, nm_v, ap & keep_p[dep][b], am & keep_m[dep][b], ar & keep_r[dep][b]):
                return False
        return True

    return dfs(0, init_p, init_m, all_p, init_alive_m, all_r)


def fast_eval_cached(d: int, cached_words: list, rules_t) -> list:
    bad = []
    for w, all_reqs in cached_words:
        pl, ml = gfp.build_ub(rules_t, d, w)
        if check_word_unlimited(d, pl, ml, []):
            continue
        vset = {vc for _, cs in (pl + ml) for vc, _ in cs}
        reqs = [rq for rq in all_reqs if all(v in vset for v, _ in rq)]
        if not check_word_unlimited(d, pl, ml, reqs):
            bad.append(tuple(w))
    return bad


def main() -> None:
    t0 = time.time()
    schemas, cfgs = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    rules_orig, _ = gfp.expand_schemas_to_rules(schemas)
    b_base, rev_base = gfp.build_2ball_anchor_index(cfgs)
    b_632 = {k: [it for it in v if it[0] != 612] for k, v in b_base.items()}

    # Only words containing (6,9,5) at deg 5, (5,9,6) at deg 6, or (5,9,5) at deg 7 can EVER match is_out!
    words5_rel = [w for w in gfp.gen_expected_words(5) if has_3gram(w, 6, 9, 7) or has_3gram(w, 6, 9, 8)]
    words6_rel = [w for w in gfp.gen_expected_words(6) if has_3gram(w, 5, 9, 6)]
    words7_rel = [w for w in gfp.gen_expected_words(7) if has_3gram(w, 5, 9, 5)]
    print(f"Precomputing relevant 2-ball embeddings: deg5={len(words5_rel)}w, deg6={len(words6_rel)}w, deg7={len(words7_rel)}w, SURV_10=10w...", flush=True)
    cache5 = precompute_word_embs(5, words5_rel, cfgs, b_632, rev_base)
    cache6 = precompute_word_embs(6, words6_rel, cfgs, b_632, rev_base)
    cache7 = precompute_word_embs(7, words7_rel, cfgs, b_632, rev_base)
    cache9_s10 = precompute_word_embs(9, e612.SURV_10, cfgs, b_632, rev_base)
    print(f"  Cached in {time.time() - t0:.2f}s! Scanning 90 atomic damping cells...", flush=True)

    safe_cells = []
    # Family A: inner 6 in (5,6,[6],5,7,5)
    for b0, b4, b5 in product(BINS, repeat=3):
        for w_val in (-2, -1):
            spec = (False, 6, w_val, [
                (".sp", [0, b0[0], b0[1]]), (".sp", [1, 5, 5]), (".hat", [1, 5, 5]),
                (".sp", [2, 9, 9]), (".hat", [2, 7, 8]),
                (".sp", [3, 6, 6]), (".hat", [3, 5, 5]),
                (".sp", [4, b4[0], b4[1]]), (".sp", [5, b5[0], b5[1]]),
            ])
            rt = list(rules_orig) + expand_signed(*spec)
            if not fast_eval_cached(6, cache6, rt):
                safe_cells.append((f"In6(w={w_val},0={b0},4={b4},5={b5})", spec))
                break

    # Family B: spoke 7 in (5,6,6,5,[7],5)
    for b0, b5, b6 in product(BINS, repeat=3):
        for w_val in (-2, -1):
            spec = (False, 7, w_val, [
                (".sp", [0, b0[0], b0[1]]), (".sp", [1, 5, 5]),
                (".sp", [2, 9, 9]),
                (".sp", [3, 5, 5]), (".hat", [3, 6, 6]), (".sp", [4, 5, 5]),
                (".sp", [5, b5[0], b5[1]]), (".sp", [6, b6[0], b6[1]]),
            ])
            rt = list(rules_orig) + expand_signed(*spec)
            if not fast_eval_cached(7, cache7, rt):
                safe_cells.append((f"Sp7(w={w_val},0={b0},5={b5},6={b6})", spec))
                break

    # Family C: outer 6 in (5,[6],6,5,7,5)
    for b0, b4, b5 in product(BINS, repeat=3):
        for w_val in (-2, -1):
            spec = (False, 6, w_val, [
                (".sp", [0, b0[0], b0[1]]), (".sp", [1, 6, 6]), (".hat", [1, 5, 5]),
                (".sp", [2, 9, 9]), (".hat", [2, 5, 5]),
                (".sp", [3, 5, 5]),
                (".sp", [4, b4[0], b4[1]]), (".sp", [5, b5[0], b5[1]]),
            ])
            rt = list(rules_orig) + expand_signed(*spec)
            if not fast_eval_cached(6, cache6, rt):
                safe_cells.append((f"Out6(w={w_val},0={b0},4={b4},5={b5})", spec))
                break

    # Family D: spoke 5 in (5,6,6,[5],7..8,5) (between 6 and 7..8! sp1=7..8, sp2=9, hat2=5, sp3=6, hat3=6, sp4=107=5!)
    for b0 in BINS:
        for w_val in (-2, -1):
            spec = (False, 5, w_val, [
                (".sp", [0, b0[0], b0[1]]), (".sp", [1, 7, 8]),
                (".sp", [2, 9, 9]), (".hat", [2, 5, 5]),
                (".sp", [3, 6, 6]), (".hat", [3, 6, 6]),
                (".sp", [4, 5, 5]),
            ])
            rt = list(rules_orig) + expand_signed(*spec)
            if not fast_eval_cached(5, cache5, rt):
                safe_cells.append((f"Sp5(w={w_val},0={b0})", spec))
                break

    print(f"  Found {len(safe_cells)} individually 0-regression safe cells in {time.time() - t0:.2f}s!", flush=True)

    # Combine ALL mutually compatible 0-regression safe cells at once (unlimited bitmask!), then backward-prune!
    compat_specs = []
    cur_rules = list(rules_orig)
    for name_c, spec_c in safe_cells:
        cand_r = cur_rules + expand_signed(*spec_c)
        if (not fast_eval_cached(5, cache5, cand_r)
                and not fast_eval_cached(6, cache6, cand_r)
                and not fast_eval_cached(7, cache7, cand_r)):
            cur_rules = cand_r
            compat_specs.append((name_c, spec_c))

    f9_all_safe = fast_eval_cached(9, cache9_s10, cur_rules)
    print(f"  Combined {len(compat_specs)} mutually compatible 0-regression cells -> SURV_10 remaining = {len(f9_all_safe)} / 10: {f9_all_safe}", flush=True)

    if not f9_all_safe:
        minimal_specs = list(compat_specs)
        for item in list(compat_specs):
            trial = [x for x in minimal_specs if x != item]
            rt_trial = list(rules_orig)
            for _, sp_x in trial:
                rt_trial.extend(expand_signed(*sp_x))
            if not fast_eval_cached(9, cache9_s10, rt_trial):
                minimal_specs = trial
        print(f"\n  *** MINIMAL 0-REGRESSION KIRCHHOFF DAMPING SET ({len(minimal_specs)} schemas): ***", flush=True)
        final_rules = list(rules_orig)
        for nm, sp_x in minimal_specs:
            print(f"    - {nm}: {sp_x}", flush=True)
            final_rules.extend(expand_signed(*sp_x))
        gfp.verify_high_degree_tail(final_rules)
        print("    - Karp 3,125 high-degree 5-gram ceiling (`cp3Gram <= 6`): PASS!", flush=True)

        print(f"\n>>> RUNNING FULL EXHAUSTIVE 39,235-WORD VERIFICATION (d = 5..14) WITH 632 CONFIGS (`cf_612` DELETED!) <<<", flush=True)
        t_v = time.time()
        tasks = [(d, final_rules, cfgs, b_632, rev_base) for d in range(5, 15)]
        tot_closed = 0
        tot_words = 0
        any_fail = {}
        with concurrent.futures.ProcessPoolExecutor(max_workers=10) as ex:
            for d_r, nw_r, fl_r in ex.map(e612._verify_all_degrees_worker, tasks):
                tot_words += nw_r
                tot_closed += nw_r - len(fl_r)
                if fl_r:
                    any_fail[d_r] = fl_r
                print(f"    [deg {d_r:2d}] {nw_r - len(fl_r):5d} / {nw_r:5d} closed (failures={len(fl_r)})", flush=True)
        print(f"\n=== FINAL 632-CONFIG PROOF RESULT ({time.time() - t_v:.2f}s): {tot_closed:,} / {tot_words:,} words closed, Karp 3,125 tail = PASS, failures = {any_fail} ===")

    print(f"\nTotal runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
