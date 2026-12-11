#!/usr/bin/env python3
"""
Fast Exact Audit of the Universal `8+ -> c0` Clamped Phase 11 Extension (`c0 in {7, 6, 5}`).

Questions answered with 100% exactness (zero approximation):
  1. Using `b2_emb_matcher` on `unified_pured_r14_bank_alldeg.txt` (11,667 verified r<=14 Pure-D
     configs, 0 C-configs) over all 329 canonical `lmax <= 7` words `(d, w)`:
     - Verify whether all 252,175 dead `{5,6,7}` 2-balls are killed purely on `1+2d` vertices
       `{u, w_0..w_{d-1}, s_0..s_{d-1}}` (no private 2-ring `f` assumptions!).
  2. For EACH clamp target `c0 in {7, 6, 5}` (mapping `deg >= 8 -> c0`):
     - Exactly how many of the 252,175 dead `{5,6,7}` 2-balls `(d, w, s_clamp)` have AT LEAST ONE
       preimage `(d, w, s_true)` with `s_true[i] in ({c0, 8, 9} if s_clamp[i]==c0 else {s_clamp[i]})`
       that is ALIVE against the 11,667-config all-degree bank (`U_reopened(c0)`)?!
     - How many TOTAL distinct `(d, w, s_true)` (`s_true in {5,6,7,8,9}^d`, at least one `>= 8`)
       survive the 11,667-config bank, and what fraction of those land on ALREADY-ALIVE `U_144k`
       clamped images vs. `U_reopened(c0)`?!
  3. For `U_reopened(c0)` (specifically `c0 = 7` and `c0 = 6`):
     - Break down by degree `d in {5, 6, 7}` and by whether all `s10`/`p12` keys ALREADY exist in
       `phase11_om0_minseam_exact_int.npz`!
     - Among `U_reopened(c0)` whose `s10`/`p12` keys exist in `phase11_om0_minseam_exact_int.npz`,
       how many ALREADY satisfy `Q_phase11(d, w, s_clamp) < 0` vs `>= 0`?!
"""
from __future__ import annotations

import itertools
import os
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

sys.path.insert(0, str(BASE))
sys.path.insert(0, str(F1))
sys.path.insert(0, str(EXP))

import solve_signed_b2_r14_lp as lp
import verify_steinberger_567_r14_exact_int as v567


def canon_w(w: tuple[int, ...]) -> tuple[int, ...]:
    d = len(w)
    best = w
    wr = w[::-1]
    for r in range(d):
        c1 = w[r:] + w[:r]
        if c1 < best:
            best = c1
        c2 = wr[r:] + wr[:r]
        if c2 < best:
            best = c2
    return best


def canon_ws(w: tuple[int, ...], s: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    d = len(w)
    best = (w, s)
    # Mirror keeping w[0] -> w[0] reverses w[1:] and s[:] (since s[i] is between w[i] and w[i+1])
    # Wait: verify exact dihedral action of mirror on (w, s)!
    # Under mirror sending w[k] -> w[(d - k) % d], edge (w[i], w[i+1]) maps to (w[d-i], w[d-i-1]),
    # which is edge index (d - 1 - i)! So wm = (w[0],) + w[1:][::-1], sm = s[::-1]!
    wm = (w[0],) + w[1:][::-1]
    sm = s[::-1]
    for ww, ss in ((w, s), (wm, sm)):
        for r in range(d):
            cand = (ww[r:] + ww[:r], ss[r:] + ss[:r])
            if cand < best:
                best = cand
    return best


def main():
    t0 = time.time()
    print("=== AUDIT: UNIVERSAL 8+ -> c0 CLAMPED PHASE 11 EXTENSION ===", flush=True)

    # 1. Load all 144,479 alive {5,6,7} tiles from `post_phase11_alive.txt`
    alive_567 = set()
    alive_by_w = defaultdict(set)
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p:
            continue
        d = int(p[1])
        w = tuple(int(c) for c in p[2])
        s = tuple(int(c) for c in p[3])
        cw, cs = canon_ws(w, s)
        alive_567.add((d, cw, cs))
    print(f"[1] Loaded {len(alive_567):,} canonical alive {{5,6,7}} 2-balls from post_phase11_alive.txt ({time.time()-t0:.2f}s)", flush=True)

    # Enumerate all 329 canonical lmax <= 7 1-ring words
    words = []
    for d in (5, 6, 7):
        seen = set()
        for w in itertools.product((5, 6, 7), repeat=d):
            cw = canon_w(w)
            if cw not in seen:
                seen.add(cw)
                words.append((d, cw))
    words.sort()
    print(f"[2] Enumerated {len(words)} canonical lmax<=7 1-ring words: {Counter(d for d, _ in words)}", flush=True)

    # Query b2_emb_matcher on unified_pured_r14_bank_alldeg.txt (11,667 configs)
    # restricting to ONLY shared 2-ring vars `100 + i` (`s[0..d-1]`), i.e., NO private 2-ring vars!
    bank_path = OUT / "unified_pured_r14_bank_alldeg.txt"
    queries = [(wid, d, list(w), [100 + i for i in range(d)]) for wid, (d, w) in enumerate(words)]
    m_all = lp.query_matcher_stage(bank_path, queries, max_cid=-1, n_threads=4)
    print(f"[3] Queried b2_emb_matcher on {bank_path.name} for all {len(words)} words ({time.time()-t0:.2f}s)", flush=True)

    # Convert matcher clauses per word into fast bitmask/tuple requirements on s[0..d-1]
    # Note: in b2_emb_matcher, `vc = 100 + i` has required exact degree `g in {5,6,7,8}` (never 9+ because interior deg <= 8!)
    word_clauses = {}
    for wid, (d, w) in enumerate(words):
        raw = m_all.get(wid, [])
        # Deduplicate & minimalize clauses
        cset = set()
        for rq in raw:
            cset.add(tuple((vc - 100, g) for vc, g in rq))
        # Sort shortest first for fast early-exit
        clauses = sorted(cset, key=len)
        word_clauses[wid] = clauses

    # Sanity check against all 396,654 {5,6,7} dihedral 2-balls!
    total_567_dih = 0
    alive_by_matcher_567 = 0
    leaked_vs_p11 = 0
    extra_killed_by_alldeg = 0

    # Also build dihedral orbit representatives of {5,6,7}^d per canonical word `w`
    # Wait: if we loop over canonical `w`, two `s` tuples can be equivalent under `Aut(w)`!
    # Let's compute `Aut(w)` (rotations & reflections preserving `w`) for each canonical word!
    def aut_w(w):
        d = len(w)
        wm = (w[0],) + w[1:][::-1]
        # action on s:
        # rot r: w'[k] = w[(k+r)%d], s'[k] = s[(k+r)%d]
        # mirror then rot r: w'[k] = wm[(k+r)%d], s'[k] = sm[(k+r)%d] where sm = s[::-1]
        ops = []
        for is_mir, ww in ((False, w), (True, wm)):
            for r in range(d):
                if ww[r:] + ww[:r] == w:
                    ops.append((is_mir, r))
        return ops

    def canon_s_under_aut(s, ops):
        best = s
        sm = s[::-1]
        for is_mir, r in ops:
            ss = sm if is_mir else s
            cand = ss[r:] + ss[:r]
            if cand < best:
                best = cand
        return best

    def is_killed(s, clauses):
        for cl in clauses:
            ok = True
            for idx, g in cl:
                if s[idx] != g:
                    ok = False
                    break
            if ok:
                return True
        return False

    # Load phase11_om0_minseam_exact_int.npz to check clamped charges immediately!
    cert = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    SCALE = int(cert["scale"].item())
    phi_map = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["s_keys"].tolist(), cert["phi"].tolist())}
    psi_map = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["p_keys"].tolist(), cert["psi"].tolist())}
    bc_Z = [int(v) for v in cert["bc"].tolist()]
    S6_mids = set(int(v) for v in cert["S6_mids"].tolist())
    S7_mids = set(int(v) for v in cert["S7_mids"].tolist())

    # Stats for c0 in {7, 6, 5}:
    reopened_tiles = {7: [], 6: [], 5: []}
    reopened_by_d = {7: Counter(), 6: Counter(), 5: Counter()}
    # Also count total alive 2-balls with s in {5,6,7,8,9}^d (at least one >= 8)
    # Wait: 9 represents "9+" (unmatched by any exact interior deg 5..8)!
    # For checking whether a clamped tile (d, w, s_clamp) has ANY alive preimage under c0:
    # We only need to iterate over combinations replacing positions where s_clamp[i] == c0 with {c0, 8, 9}
    # (Wait: if there are k positions with s_clamp[i] == c0, that's 3^k - 1 replacements, at most 3^7 - 1 = 2186,
    # and we only do it for DEAD {5,6,7} tiles, and can STOP AT THE FIRST ALIVE PREIMAGE!).
    # Wait: let's also check if `s_true` with `8` vs `9` differs! Notice `9` can NEVER satisfy `s[idx] == g`
    # for any `g in {5,6,7,8}`!
    # WHOA!! MATHEMATICAL SHORTCUT!!
    # Think about monotonicity of `9` (`9+`):
    # Every clause in `clauses` is a conjunction of `s[idx] == g` with `g in {5, 6, 7, 8}`!
    # Therefore, setting `s_true[i] = 9` (for ALL `i` where `s_clamp[i] == c0`) makes EVERY clause
    # requiring ANY of those positions FALSE simultaneously!
    # Wait: COULD setting `s_true[i] = 8` be alive while `s_true[i] = 9` is dead? NO! Because `9` satisfies
    # STRICTLY FEWER clauses than `8` (actually ZERO clauses involving position `i`), since `g in {5,6,7,8}`
    # NEVER includes `9`!!
    # WAIT A SECOND! Verify that! Can ANY config in our Pure-D bank require `deg(v) >= 9`?
    # NO! Every Pure-D config has interior vertices of EXACT degree `g in {5, 6, 7, 8}` (checked in b2_emb_matcher:
    # `if (g < 5 || g > 8) return -1;`!)!
    # THEREFORE: A clamped tile `(d, w, s_clamp)` has an ALIVE preimage under `8+ -> c0`
    # IF AND ONLY IF replacing EVERY `s_clamp[i] == c0` by `9` (`s_all9`) is ALIVE!!
    # (Wait: double-check if `s_all9` is alive => then `s_all9` itself IS an alive preimage!
    # Conversely, if `s_all9` is killed by clause `cl`, then `cl` touches NO position where `s_clamp[i] == c0`,
    # so `cl` ALSO kills EVERY preimage `s_true`!!)
    # OH!! THAT'S AN EXACT IF-AND-ONLY-IF THEOREM AND MAKES THE CHECK O(1) PER TILE (~0.5 SECONDS TOTAL)!!

    # Let's also check `8` specifically (i.e., `s_all8`) just to see how many tiles are killed at `8` vs `9+`!
    reopened_at_8_only = {7: 0, 6: 0, 5: 0}
    dead_567_count = Counter()
    alive_567_count = Counter()

    # Check how many clauses even contain `8`
    n_cl_total = sum(len(v) for v in word_clauses.values())
    n_cl_with_8 = sum(1 for v in word_clauses.values() for cl in v if any(g == 8 for _, g in cl))
    n_cl_empty = sum(1 for v in word_clauses.values() if any(len(cl) == 0 for cl in v))
    print(f"[4] Matcher clauses across 329 words: total={n_cl_total:,}, with_deg8={n_cl_with_8:,}, words_killed_at_1ring={n_cl_empty}", flush=True)

    for wid, (d, w) in enumerate(words):
        clauses = word_clauses[wid]
        ops = aut_w(w)
        seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            cs = canon_s_under_aut(s, ops)
            if cs in seen_s:
                continue
            seen_s.add(cs)
            total_567_dih += 1
            in_p11 = (d, w, cs) in alive_567
            # Check exact canonical key against alive_567
            cw_full, cs_full = canon_ws(w, cs)
            in_p11 = (d, cw_full, cs_full) in alive_567
            killed_m = is_killed(cs, clauses)
            if not killed_m:
                alive_by_matcher_567 += 1
                if not in_p11:
                    leaked_vs_p11 += 1
            else:
                if in_p11:
                    extra_killed_by_alldeg += 1

            if in_p11:
                alive_567_count[d] += 1
            else:
                dead_567_count[d] += 1
                # Test exact reopening for c0 in {7, 6, 5}!
                # Notice we must check against `clauses` (all 11,667 configs in unified bank).
                for c0 in (7, 6, 5):
                    if c0 not in cs:
                        continue
                    s9 = tuple(9 if x == c0 else x for x in cs)
                    if not is_killed(s9, clauses):
                        reopened_by_d[c0][d] += 1
                        reopened_tiles[c0].append((d, w, cs))
                        s8 = tuple(8 if x == c0 else x for x in cs)
                        if not is_killed(s8, clauses):
                            reopened_at_8_only[c0] += 1

    print(f"\n=== [5] EXACT {{5,6,7}} VERIFICATION vs post_phase11_alive.txt ===", flush=True)
    print(f"  Total {{5,6,7}} dihedral 2-balls : {total_567_dih:,} (expected 396,654)")
    print(f"  post_phase11_alive.txt count    : {sum(alive_567_count.values()):,} ({dict(alive_567_count)})")
    print(f"  post_phase11_dead count         : {sum(dead_567_count.values()):,} ({dict(dead_567_count)})")
    print(f"  Alive under b2_emb_matcher      : {alive_by_matcher_567:,}")
    print(f"  Leaked vs post_phase11_alive    : {leaked_vs_p11:,}  (0 => b2_emb_matcher kills 100% of dead tiles on 1+2d!)")
    print(f"  Extra killed by 11,667-bank     : {extra_killed_by_alldeg:,} (tiles alive in P11 killed by wider all-deg bank!)")

    print(f"\n=== [6] EXACT REOPENED COUNT U_reopened(c0) UNDER 8+ -> c0 CLAMPING ===", flush=True)
    for c0 in (7, 6, 5):
        tot = len(reopened_tiles[c0])
        print(f"  c0 = {c0}: U_reopened = {tot:,} / {sum(dead_567_count.values()):,} ({100.0*tot/sum(dead_567_count.values()):.2f}% of dead; {dict(reopened_by_d[c0])}; also alive at s=8: {reopened_at_8_only[c0]:,})", flush=True)

    # 7. For c0 in (7, 6, 5): check how many reopened tiles ALREADY have all s10/p12 keys in phase11_om0
    # and what their clamped charge Q_phase11(d, w, s_clamp) is!
    print(f"\n=== [7] CLAMPED CHARGE EVALUATION OF U_reopened(c0) UNDER phase11_om0_minseam_exact_int.npz ===", flush=True)
    for c0 in (7, 6, 5):
        n_all_keys = 0
        n_miss_s10 = 0
        n_miss_p12 = 0
        n_neg = 0
        n_pos = 0
        max_q = None
        pos_by_d = Counter()
        miss_s10_set = set()
        miss_p12_set = set()
        for d, w, s in reopened_tiles[c0]:
            s10_l = [v567.canon_s10(v567.spoke10(d, w, s, i)) for i in range(d)]
            p12_l = [v567.canon_p12(v567.corner12(d, w, s, i)) for i in range(d)]
            ms = [sk for sk in s10_l if sk not in phi_map]
            mp = [pk for pk in p12_l if pk not in psi_map]
            if ms:
                n_miss_s10 += 1
                miss_s10_set.update(ms)
            if mp:
                n_miss_p12 += 1
                miss_p12_set.update(mp)
            if not ms and not mp:
                n_all_keys += 1
                q = (6 - d) * SCALE + sum(phi_map[sk] for sk in s10_l) + sum(psi_map[pk] for pk in p12_l)
                # Note: for E_BC, check if any edge is in E_BC or REV_E_BC
                kL = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.E_BC)
                kR = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.REV_E_BC)
                if kL:
                    q += kL * bc_Z[1]
                if kR:
                    q += kR * bc_Z[3]
                if q < 0:
                    n_neg += 1
                else:
                    n_pos += 1
                    pos_by_d[d] += 1
                if max_q is None or q > max_q:
                    max_q = q
        print(f"  c0 = {c0}: total={len(reopened_tiles[c0]):,}, all_keys_in_P11={n_all_keys:,} "
              f"(Q<0: {n_neg:,}, Q>=0: {n_pos:,} {dict(pos_by_d)}, max_Q={max_q/SCALE if max_q is not None else None}), "
              f"miss_s10_tiles={n_miss_s10:,} ({len(miss_s10_set):,} uniq), miss_p12_tiles={n_miss_p12:,} ({len(miss_p12_set):,} uniq)", flush=True)

    print(f"\nDone in {time.time()-t0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
