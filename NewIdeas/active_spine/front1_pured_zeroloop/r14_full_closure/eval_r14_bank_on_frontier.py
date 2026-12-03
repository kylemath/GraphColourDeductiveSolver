#!/usr/bin/env python3
"""
Step 1b / 2a: Exact All-Degree (`d = 5..14`) Closure Audit of the Unified Verified `r <= 14`
Pure-D Bank (`0` C-Configs!) Under:
  1. `rules_74` (`SCALE = 10`, `42,894` true canonical words across `d = 5..14`, `max_5g = 6 <= 6`),
  2. `rules281` (`SCALE = 20`, Route 1's `144` signed schemas / `281` rules, `39,629` true canonical words, `max_5g = 12 <= 12`).

Uses 100% exact `verify_emb_pure` certification (NO `128`-cap, NO BFS depth truncation, exact
minimal-antichain Branch-and-Bound) across at most `4` workers (`nice -n 5`).
Saves all surviving open canonical words + exact witness shells to `frontier_eval_results.json`.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import json
import multiprocessing as mp
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
ROUTE1 = REPO / "NewIdeas" / "active_spine" / "route1_586_kernel"
sys.path.insert(0, str(REPO / "referee_kit"))
import generate_from_first_principles as gfp  # noqa: E402

MATCHER_BIN = HERE / "b2_emb_matcher"
BANK_TXT = HERE / "unified_pured_r14_bank.txt"


def query_cpp_matcher(queries: list[tuple[int, int, list[int], list[int]]], max_cid: int = -1, n_threads: int = 4) -> dict[int, list[tuple[int, tuple]]]:
    """Run C++ exact `b2_emb_matcher` on a batch of `(wid, d, link, vs_list)` queries."""
    if not queries:
        return {}
    q_lines = [
        f"{wid} {d} " + " ".join(map(str, w)) + f" {len(vs)} " + " ".join(map(str, vs))
        for wid, d, w, vs in queries
    ]
    res = subprocess.run(
        ["nice", "-n", "5", str(MATCHER_BIN), str(BANK_TXT), str(n_threads), str(max_cid)],
        input="\n".join(q_lines) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    out: dict[int, list[tuple[int, tuple]]] = {}
    for line in res.stdout.splitlines():
        if not line.startswith("W "):
            continue
        toks = [int(x) for x in line.split()[1:]]
        wid, nembs = toks[0], toks[1]
        pos = 2
        embs = []
        for _ in range(nembs):
            cid, k = toks[pos], toks[pos + 1]
            pos += 2
            rq = tuple((toks[pos + 2 * j], toks[pos + 2 * j + 1]) for j in range(k))
            pos += 2 * k
            embs.append((cid, rq))
        out[wid] = embs
    return out


def expand_signed_schemas(schemas: list) -> list:
    """Expand signed RuleSchemas (any nonzero integer weight w) into mirror-closed Part3B tuples."""
    rules = []
    for achiral, nU, w, conds in schemas:
        assert 5 <= nU <= 8 and w != 0
        sp = [(5, 9)] * nU
        hat = [(5, 9)] * nU
        fans: list[list[tuple[int, int]]] = [[] for _ in range(nU)]
        for kind, nums in conds:
            if kind == ".sp":
                k, lo, hi = nums
                sp[k] = (lo, hi)
            elif kind == ".hat":
                k, lo, hi = nums
                hat[k] = (lo, hi)
        for kind, nums in conds:
            if kind == ".fan":
                k, fi, lo, hi = nums
                nf = sp[k][0] - 5
                if not fans[k]:
                    fans[k] = [(5, 9)] * nf
                fans[k][fi] = (lo, hi)
        su = tuple((sp[k], hat[k], tuple(fans[k])) for k in range(nU))
        p = (nU, w, su)
        assert gfp.valid_rule_pure(p), f"Expanded rule failed validRulePure: {p}"
        if achiral:
            rules.append(p)
        else:
            msu = tuple(
                (
                    su[(4 + 2 * nU - k) % nU][0],
                    su[(5 + 2 * nU - k) % nU][1],
                    tuple(reversed(su[(4 + 2 * nU - k) % nU][2])),
                )
                for k in range(nU)
            )
            rules.append(p)
            rules.append((nU, w, msu))
    return rules


def parse_rules281_from_lean() -> list:
    """Parse all 144 signed RuleSchemas from `Rules281Data.lean` and expand to 281 oriented rules."""
    src = (ROUTE1 / "Rules281Data.lean").read_text(encoding="utf-8")
    schemas = []
    for m in re.finditer(r"⟨(true|false)\s*,\s*(\d+)\s*,\s*\(?(-?\d+)\)?\s*,\s*\[([^\]]*)\]⟩", src):
        achiral = m.group(1) == "true"
        nu = int(m.group(2))
        w = int(m.group(3))
        conds = []
        for cm in re.finditer(r"\.(sp|hat|fan)\s+([0-9\s]+)", m.group(4)):
            kind = "." + cm.group(1)
            nums = [int(x) for x in cm.group(2).split()]
            conds.append((kind, nums))
        schemas.append((achiral, nu, w, conds))
    assert len(schemas) == 144, f"Expected 144 schemas in Rules281Data.lean, got {len(schemas)}"
    rules281 = expand_signed_schemas(schemas)
    assert len(rules281) == 281
    return rules281


def build_rules_74() -> list:
    schemas35, _ = gfp.parse_schemas_and_configs(
        str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean")
    )
    r1 = (False, 6, 1, [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [2, 7, 9]), (".sp", [3, 5, 9])])
    r2 = (False, 6, 1, [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [2, 7, 9]), (".sp", [3, 6, 6]), (".sp", [4, 6, 6])])
    r3 = (False, 6, 1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 9]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])])
    r4 = (False, 6, 1, [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".hat", [2, 6, 9]), (".sp", [2, 7, 9]), (".sp", [3, 5, 5])])
    rules_74, mperm = gfp.expand_schemas_to_rules(schemas35 + [r1, r2, r3, r4])
    assert len(rules_74) == 74 and len(mperm) == 74
    return rules_74


def compute_exact_cp5_and_words(rules: list, scale: int) -> tuple[dict, int, dict[int, list[list[int]]]]:
    """Exact 3,125-entry 5-gram ceiling & complete canonical positive-charge word enumeration (d = 5..14)."""
    by_nu = {5: [], 6: [], 7: [], 8: []}
    for rl in rules:
        by_nu[rl[0]].append(rl)
    cp5 = {}
    max_5g = 0
    for a, b, c, dd, e in product(range(5), repeat=5):
        mx = 0
        if c < 4:
            lk10 = [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
            fit10 = gfp._make_sym_fitter(10, lk10)
            agg = defaultdict(int)
            for rl in by_nu[c + 5]:
                rs = fit10(False, 2, rl)
                if rs is not None:
                    agg[tuple(rs[1])] += rs[0]
            b10 = agg.pop((), 0)
            vs10 = sorted({vc for cs in agg for vc, _ in cs})
            if not vs10:
                mx = max(0, b10)
            else:
                for vals in product((5, 6, 7, 8, 9), repeat=len(vs10)):
                    mp10 = dict(zip(vs10, vals))
                    sv = b10 + sum(wv for cs, wv in agg.items() if all(lo <= mp10[vc] <= hi for vc, (lo, hi) in cs))
                    if sv > mx:
                        mx = sv
        cp5[(a, b, c, dd, e)] = mx
        if mx > max_5g:
            max_5g = mx

    cp3 = {
        (b, c, dd): max(cp5[(a, b, c, dd, e)] for a, e in product(range(5), repeat=2))
        for b, c, dd in product(range(5), repeat=3)
    }
    emax = {c + 5: max(cp3[(b, c, dd)] for b, dd in product(range(5), repeat=2)) for c in range(5)}

    def is_canon(L: list[int]) -> bool:
        t = tuple(L)
        n = len(t)
        for s in range(n):
            if tuple(t[(s + j) % n] for j in range(n)) < t:
                return False
            if tuple(t[(s - j) % n] for j in range(n)) < t:
                return False
        return True

    def gen_words(d: int) -> list[list[int]]:
        if d <= 8:
            return gfp.gen_expected_words(d)
        out: list[list[int]] = []
        base_d = scale * (6 - d)

        def pbound(pref: list[int]) -> int:
            k = len(pref)
            s = base_d
            for i in range(d):
                if 2 <= i and i + 2 < k:
                    s += cp5[(pref[i - 2] - 5, pref[i - 1] - 5, pref[i] - 5, pref[i + 1] - 5, pref[i + 2] - 5)]
                elif 1 <= i and i + 1 < k:
                    s += cp3[(pref[i - 1] - 5, pref[i] - 5, pref[i + 1] - 5)]
                elif i < k:
                    s += emax[pref[i]]
                else:
                    s += max_5g
            return s

        def go(rem: int, pref: list[int]) -> None:
            if rem == 0:
                cyc = base_d + sum(
                    cp5[(pref[(i - 2) % d] - 5, pref[(i - 1) % d] - 5, pref[i] - 5, pref[(i + 1) % d] - 5, pref[(i + 2) % d] - 5)]
                    for i in range(d)
                )
                if cyc > 0 and is_canon(pref):
                    out.append(pref)
                return
            lo = pref[0] if pref else 5
            for v in range(lo, 10):
                p2 = pref + [v]
                if pbound(p2) > 0:
                    go(rem - 1, p2)

        go(d, [])
        return out

    words_by_d = {d: gen_words(d) for d in range(5, 15)}
    return cp5, max_5g, words_by_d


def aggregate_rules(plus_l: list, minus_l: list) -> tuple[int, list, list]:
    """Combine identical condition tuples and pull out unconditional constant charge."""
    agg = defaultdict(int)
    for w, cs in plus_l:
        agg[tuple(cs)] += w
    for w, cs in minus_l:
        agg[tuple(cs)] -= w
    const_shift = agg.pop((), 0)
    pl = [(v, cs) for cs, v in agg.items() if v > 0]
    ml = [(-v, cs) for cs, v in agg.items() if v < 0]
    return const_shift, pl, ml


def check_word_exact(scale: int, d: int, plus_l: list, minus_l: list, rqs: list) -> tuple[bool, dict[int, int] | None, int]:
    """
    100% exact, zero-truncation Branch-and-Bound over all 2-ball shell variables in `{5,6,7,8,9}`.
    Returns `(is_closed, witness_shell_or_None, witness_charge)`.
    """
    const_shift, pl, ml = aggregate_rules(plus_l, minus_l)
    base = scale * (6 - d) + const_shift

    # Quick unconditional checks
    for rq in rqs:
        if len(rq) == 0:
            return True, None, 0
    max_pos = base + sum(w for w, _ in pl)
    if max_pos <= 0:
        return True, None, 0

    # Collect variables
    var_set = {vc for _, cs in (pl + ml) for vc, _ in cs}
    # Filter rqs to those strictly within var_set (exact: variables outside var_set can always be set to 9!)
    filt_rqs = []
    for rq in rqs:
        if all(vc in var_set for vc, _ in rq):
            filt_rqs.append(rq)
    # Minimal antichain
    filt_rqs.sort(key=len)
    min_rqs = []
    min_sets = []
    for rq in filt_rqs:
        rs = set(rq)
        if any(s0 <= rs for s0 in min_sets):
            continue
        min_sets.append(rs)
        min_rqs.append(rq)

    vars_list = sorted(var_set)
    v2i = {v: i for i, v in enumerate(vars_list)}
    nv = len(vars_list)

    # Convert to bitmasks over {5,6,7,8,9} -> bits 0..4
    def rng_mask(lo: int, hi: int) -> int:
        m = 0
        for val in range(lo, hi + 1):
            m |= 1 << (val - 5)
        return m

    pl_c = [(w, [(v2i[vc], rng_mask(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in pl]
    ml_c = [(w, [(v2i[vc], rng_mask(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in ml]
    rq_c = [[(v2i[vc], 1 << (g - 5)) for vc, g in rq] for rq in min_rqs]

    # Variable priority: count rule weight + embedding hits
    var_imp = [0] * nv
    for w, cs in pl_c:
        for vi, _ in cs:
            var_imp[vi] += w * 2
    for w, cs in ml_c:
        for vi, _ in cs:
            var_imp[vi] += w * 2
    for rq in rq_c:
        for vi, _ in rq:
            var_imp[vi] += 3

    init_dom = [31] * nv  # all 5 values {5,6,7,8,9}
    witness_holder: list[tuple[dict[int, int], int]] = []

    def dfs(dom: list[int], cur_base: int, act_p: list, act_m: list, act_r: list) -> bool:
        # Unit propagation on 1-var forbidden embeddings (forbid val if it's the last remaining literal)
        dom = list(dom)
        while True:
            changed = False
            new_r = []
            for rq in act_r:
                # Check if already falsified or forced or unit
                sat_all = True
                falsified = False
                unforced = []
                for vi, bit in rq:
                    dmask = dom[vi]
                    if (dmask & bit) == 0:
                        falsified = True
                        break
                    if dmask != bit:
                        sat_all = False
                        unforced.append((vi, bit))
                if falsified:
                    continue
                if sat_all:
                    return True  # Embedding fires unconditionally -> pruned!
                if len(unforced) == 1:
                    # Must avoid the last remaining literal!
                    vi, bit = unforced[0]
                    dom[vi] &= ~bit
                    if dom[vi] == 0:
                        return True
                    changed = True
                    continue
                new_r.append(unforced)
            act_r = new_r
            if not changed:
                break

        # Simplify active plus & minus rules
        nxt_p = []
        pos_rem = 0
        for w, cs in act_p:
            ok = True
            unforced = []
            for vi, mask in cs:
                dmask = dom[vi]
                if (dmask & mask) == 0:
                    ok = False
                    break
                if (dmask & ~mask) != 0:
                    unforced.append((vi, mask))
            if not ok:
                continue
            if not unforced:
                cur_base += w
            else:
                nxt_p.append((w, unforced))
                pos_rem += w

        nxt_m = []
        for w, cs in act_m:
            ok = True
            unforced = []
            for vi, mask in cs:
                dmask = dom[vi]
                if (dmask & mask) == 0:
                    ok = False
                    break
                if (dmask & ~mask) != 0:
                    unforced.append((vi, mask))
            if not ok:
                continue
            if not unforced:
                cur_base -= w
            else:
                nxt_m.append((w, unforced))

        if cur_base + pos_rem <= 0:
            return True  # Charge upper bound <= 0 -> closed!

        if not nxt_p and not nxt_m:
            # All rules decided and cur_base > 0! Check if any embedding avoids all act_r
            if not act_r:
                sh = {vars_list[i]: (dom[i] & -dom[i]).bit_length() + 4 for i in range(nv)}
                # Prefer setting unconstrained vars to 9 (highest bit)
                sh = {vars_list[i]: dom[i].bit_length() + 4 for i in range(nv)}
                witness_holder.append((sh, cur_base))
                return False
            # Pick variable in shortest active embedding
            rq0 = min(act_r, key=len)
            best_v = rq0[0][0]
        else:
            # Pick unassigned variable appearing in nxt_p / nxt_m with highest score
            scores: dict[int, int] = defaultdict(int)
            for w, cs in nxt_p:
                for vi, _ in cs:
                    scores[vi] += w * 4 + 1
            for w, cs in nxt_m:
                for vi, _ in cs:
                    scores[vi] += w * 4 + 1
            for rq in act_r:
                for vi, _ in rq:
                    if vi in scores:
                        scores[vi] += 2
            best_v = max(scores.items(), key=lambda kv: (kv[1], var_imp[kv[0]]))[0]

        # Try highest degree (9 -> 5) first so open witnesses surface fast!
        dmask = dom[best_v]
        for bit_idx in (4, 3, 2, 1, 0):
            b = 1 << bit_idx
            if dmask & b:
                dom2 = list(dom)
                dom2[best_v] = b
                if not dfs(dom2, cur_base, nxt_p, nxt_m, act_r):
                    return False
        return True

    closed = dfs(init_dom, base, pl_c, ml_c, rq_c)
    if closed:
        return True, None, 0
    return False, witness_holder[0][0], witness_holder[0][1]


def find_all_minimal_embs_exact(d: int, link: list[int], cfgs: list, buckets: dict, rev_slot: dict, var_set: set[int]) -> list[tuple[int, tuple]]:
    """
    100% lossless, zero-cap finder returning ALL minimal `(cid, rq)` pairs with `rq_vars <= var_set`
    certified by `gfp.verify_emb_pure`.
    """
    Z = gfp.build_Z(d, link)
    M = len(Z)
    z_idx = {v: idx for idx, v in enumerate(Z)}
    row_memo: dict[tuple[int, int], list[int] | None] = {}

    def base_row(hv: int, g: int):
        key = (hv, g)
        if key in row_memo:
            return row_memo[key]
        res = None
        if hv == 0:
            res = [1 + i for i in range(d)] if d == g else None
        elif 1 <= hv <= d:
            i = hv - 1
            L = link[i]
            if L <= 8 and L == g:
                res = (
                    [0, 1 + (i + d - 1) % d, 1 + d + (i + d - 1) % d]
                    + [1 + 2 * d + 3 * i + j0 for j0 in range(L - 5)]
                    + [1 + d + i, 1 + (i + 1) % d]
                )
        elif 1 + d <= hv < 1 + 2 * d:
            if 5 <= g <= 8 and hv in z_idx:
                i = hv - 1 - d
                t = z_idx[hv]
                res = [Z[(t + 1) % M], 1 + (i + 1) % d, 1 + i, Z[(t - 1) % M]] + [2000] * (g - 4)
        elif 1 + 2 * d <= hv < 1 + 5 * d:
            if 5 <= g <= 8 and hv in z_idx:
                q = hv - 1 - 2 * d
                i, j = q // 3, (q % 3) + 1
                if not (link[i] >= 9 and j == 2):
                    t = z_idx[hv]
                    res = [Z[(t + 1) % M], 1 + i, Z[(t - 1) % M]] + [2000] * (g - 3)
        row_memo[key] = res
        return res

    seen_reqs: set[tuple] = set()
    min_sets: list[set] = []
    out: list[tuple[int, tuple]] = []

    for i in range(d):
        Lc = link[i]
        if Lc > 8:
            continue
        Lp, Ln = link[(i - 1) % d], link[(i + 1) % d]
        hv0 = 1 + i
        for cid, a0, sh0, sigma, req_d, extra_reqs in buckets.get((Lp, Lc, Ln), ()):
            if req_d != 0 and req_d != d:
                continue
            if extra_reqs and not all(link[(i + off) % d] == dg for off, dg in extra_reqs):
                continue
            cfg = cfgs[cid]
            _, _, m, deg, rows = cfg
            phi = [-1] * m
            shifts = [-1] * m
            phi[a0] = hv0
            shifts[a0] = sh0
            used = {hv0}
            q = [a0]
            ok = True
            head = 0
            while head < len(q):
                u = q[head]
                head += 1
                gu, shu, hvu = deg[u], shifts[u], phi[u]
                rfa = base_row(hvu, gu)
                if rfa is None:
                    ok = False
                    break
                for k, (is_r, b) in enumerate(rows[u]):
                    if is_r:
                        continue
                    fv = rfa[(shu + sigma * k) % gu]
                    if fv >= 2000:
                        ok = False
                        break
                    if req_d == 0 and fv == 0:
                        ok = False
                        break
                    if phi[b] == -1:
                        if fv in used:
                            ok = False
                            break
                        rfb = base_row(fv, deg[b])
                        if rfb is None or hvu not in rfb:
                            ok = False
                            break
                        slot_b = rfb.index(hvu)
                        kb = rev_slot[(cid, b, u)]
                        shifts[b] = (slot_b - sigma * kb) % deg[b]
                        phi[b] = fv
                        used.add(fv)
                        q.append(b)
                    elif phi[b] != fv:
                        ok = False
                        break
                if not ok:
                    break
            if ok and len(q) == m:
                rq = gfp.verify_emb_pure(d, link, cfg, tuple(phi), sigma, tuple(shifts), Z=Z, z_idx=z_idx)
                if rq is not None and rq not in seen_reqs:
                    if not all(v in var_set for v, _ in rq):
                        continue
                    if len(rq) == 0:
                        return [(cid, ())]
                    rq_s = set(rq)
                    if any(s0 <= rq_s for s0 in min_sets):
                        continue
                    seen_reqs.add(rq)
                    if any(rq_s < s0 for s0 in min_sets):
                        keep = [idx for idx, s0 in enumerate(min_sets) if not (rq_s < s0)]
                        min_sets = [min_sets[idx] for idx in keep]
                        out = [out[idx] for idx in keep]
                    min_sets.append(rq_s)
                    out.append((cid, rq))
    return out


_WSTATE: dict = {}


def _worker_rule_only(batch: list[tuple[int, int, list[int]]]):
    """Stage 0: pure rule-only closure (0 embeddings needed) + return `(wid, d, w, vs)` for survivors."""
    rules = _WSTATE["rules"]
    scale = _WSTATE["scale"]
    surv = []
    for wid, d, w in batch:
        pl, ml = gfp.build_ub(rules, d, w)
        closed0, _, _ = check_word_exact(scale, d, pl, ml, [])
        if closed0:
            continue
        vs = sorted({vc for _, cs in (pl + ml) for vc, _ in cs})
        surv.append((wid, d, w, vs))
    return surv


def _worker_bnb_with_embs(batch: list[tuple[int, int, list[int], list[tuple[int, tuple]]]]):
    """Exact Branch-and-Bound check given precomputed C++ exact `verify_emb_pure` embeddings."""
    rules = _WSTATE["rules"]
    scale = _WSTATE["scale"]
    open_list = []
    closed_list = []
    for wid, d, w, embs in batch:
        if any(len(rq) == 0 for _, rq in embs):
            closed_list.append((wid, d, w, [c for c, rq in embs if len(rq) == 0]))
            continue
        pl, ml = gfp.build_ub(rules, d, w)
        closed, wit_sh, wit_q = check_word_exact(scale, d, pl, ml, [rq for _, rq in embs])
        if closed:
            closed_list.append((wid, d, w, sorted({c for c, _ in embs})))
        else:
            open_list.append((wid, d, w, wit_sh, wit_q, len(embs)))
    return open_list, closed_list


def run_ruleset_audit(name: str, rules: list, scale: int, cfgs_meta: list[tuple[int, str, int]]) -> dict:
    t0 = time.perf_counter()
    print(f"\n=== Auditing `{name}` (scale={scale}, {len(rules)} rules) against {len(cfgs_meta)} verified r<=14 Pure-D configs ===", flush=True)
    _, max_5g, words_by_d = compute_exact_cp5_and_words(rules, scale)
    tot_words = sum(len(v) for v in words_by_d.values())
    print(f"  max_5g = {max_5g} (tail d>=15 closed: {scale * (6 - 15) + 15 * max_5g <= 0}), total canonical words d=5..14: {tot_words:,d}", flush=True)
    print(f"  words by d: { {d: len(words_by_d[d]) for d in range(5, 15)} }", flush=True)

    _WSTATE.clear()
    _WSTATE.update(rules=rules, scale=scale)
    all_jobs = [(wid, d, w) for wid, (d, w) in enumerate((d, w) for d in range(5, 15) for w in words_by_d[d])]

    fork_ctx = mp.get_context("fork")
    n_workers = 4

    # Stage 0: Rule-only closure
    t0s = time.perf_counter()
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=fork_ctx) as ex:
        need_emb = [x for sub in ex.map(_worker_rule_only, [all_jobs[i::16] for i in range(16)]) for x in sub]
    print(f"  [Stage 0: Rule-only] need_emb = {len(need_emb):,d} / {tot_words:,d} [{time.perf_counter()-t0s:.2f}s]", flush=True)

    # Stage 1: RSST-249 via C++ b2_emb_matcher
    t1 = time.perf_counter()
    embs_249 = query_cpp_matcher(need_emb, max_cid=249, n_threads=n_workers)
    stage1_in = [(wid, d, w, embs_249.get(wid, [])) for wid, d, w, _ in need_emb]
    vs_by_wid = {wid: vs for wid, _, _, vs in need_emb}
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=fork_ctx) as ex:
        rsst_open = []
        for op_b, _ in ex.map(_worker_bnb_with_embs, [stage1_in[i::16] for i in range(16)]):
            rsst_open.extend(op_b)
    rsst_by_d = Counter(d for _, d, *_ in rsst_open)
    print(f"  [Stage 1: RSST-249 only] open = {len(rsst_open):,d} ({dict(sorted(rsst_by_d.items()))}) [{time.perf_counter()-t1:.2f}s]", flush=True)

    # Stage 2: Full unified 10,063 r<=14 Pure-D bank via C++ b2_emb_matcher
    t2 = time.perf_counter()
    stage2_q = [(wid, d, w, vs_by_wid[wid]) for wid, d, w, *_ in rsst_open]
    embs_full = query_cpp_matcher(stage2_q, max_cid=-1, n_threads=n_workers)
    stage2_in = [(wid, d, w, embs_full.get(wid, [])) for wid, d, w, _ in stage2_q]
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=fork_ctx) as ex:
        open_full = []
        closed_new = []
        for op_b, cl_b in ex.map(_worker_bnb_with_embs, [stage2_in[i::16] for i in range(16)]):
            open_full.extend(op_b)
            closed_new.extend(cl_b)
    full_by_d = Counter(d for _, d, *_ in open_full)
    print(f"  [Stage 2: Unified {len(cfgs_meta)} r<=14 Pure-D] open = {len(open_full):,d} ({dict(sorted(full_by_d.items()))}) [{time.perf_counter()-t2:.2f}s]", flush=True)

    # Detailed degree breakdown
    for d_k in sorted(full_by_d):
        sub = [x for x in open_full if x[1] == d_k]
        only567 = sum(1 for _, _, w, *_ in sub if max(w) <= 7)
        has8 = sum(1 for _, _, w, *_ in sub if max(w) == 8)
        has9 = sum(1 for _, _, w, *_ in sub if max(w) >= 9)
        shell_only567 = sum(1 for _, _, w, sh, *_ in sub if max(w) <= 7 and (not sh or max(sh.values()) <= 7))
        print(f"    d={d_k:2d}: open={len(sub):4d} | link_max<=7: {only567:4d} (shell_max<=7: {shell_only567:4d}) | link_max==8: {has8:4d} | link_max==9+: {has9:4d}", flush=True)

    src_hits = Counter()
    r_hits = Counter()
    for _, _, _, cids in closed_new:
        new_cids = [c for c in cids if c >= 249]
        for s in {cfgs_meta[c][1].split(":")[0] for c in new_cids}:
            src_hits[s] += 1
        for rv in {cfgs_meta[c][2] for c in new_cids}:
            r_hits[rv] += 1
    print(f"  Newly closed by expanded bank: {len(closed_new):,d} words | source-presence: {dict(src_hits)} | ring-presence: {dict(sorted(r_hits.items()))}", flush=True)

    return {
        "name": name,
        "scale": scale,
        "n_rules": len(rules),
        "max_5g": max_5g,
        "total_words": tot_words,
        "words_by_d": {str(d): len(words_by_d[d]) for d in range(5, 15)},
        "rsst249_open_total": len(rsst_open),
        "rsst249_open_by_d": {str(k): v for k, v in sorted(rsst_by_d.items())},
        "unified_r14_open_total": len(open_full),
        "unified_r14_open_by_d": {str(k): v for k, v in sorted(full_by_d.items())},
        "newly_closed_count": len(closed_new),
        "open_words": [
            {"d": d, "link": list(w), "witness_shell": {str(k): v for k, v in sh.items()}, "witness_q": q, "n_embs": ne}
            for _, d, w, sh, q, ne in open_full
        ],
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main() -> None:
    t0 = time.perf_counter()
    bank_path = HERE / "unified_pured_r14_bank.json"
    assert bank_path.is_file() and BANK_TXT.is_file() and MATCHER_BIN.is_file()
    data = json.loads(bank_path.read_text(encoding="utf-8"))
    cfgs_meta = [(c["id"], c["tag"], c["r"]) for c in data["configs"]]
    print(f"Loaded metadata for {len(cfgs_meta)} exact-verified r<=14 Pure-D configs in {time.perf_counter()-t0:.2f}s.", flush=True)

    rules_74 = build_rules_74()
    rules281 = parse_rules281_from_lean()

    res_74 = run_ruleset_audit("rules_74", rules_74, 10, cfgs_meta)
    res_281 = run_ruleset_audit("rules281", rules281, 20, cfgs_meta)

    out_path = HERE / "frontier_eval_results.json"
    out_path.write_text(json.dumps({"rules_74": res_74, "rules281": res_281}, indent=2), encoding="utf-8")
    print(f"\nSaved exact frontier audit to {out_path} (total {time.perf_counter()-t0:.2f}s).")


if __name__ == "__main__":
    main()
