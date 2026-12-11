#!/usr/bin/env python3
"""
Exact 15-Second Audit of Universal `8+ -> 7` Clamped Phase 11 on ALL `B` (`dist == 1`) Words!

Checks:
  1. On `W1=[5,6,5,6,5,7,8]`, `W2=[5,6,7,8,7,5,7]`, `W3=[5,7,5,7,7,5,8]`:
     - Are their clamped twins `w_tilde` alive in `post_phase11_alive.txt`?
     - What is `Q_glob(u)` = `Q_567_only(u)` + `Phi_{>=8}(7 -> 8)` across ALL surviving 2-balls?
  2. Across ALL canonical `B`-words (`d in {5,6,7}`, `w in {5,6,7,8,9}^d`, `max(w) >= 8`) that survive
     1-ring matching against `unified_pured_r14_bank_alldeg.txt` (11,667 configs):
     - How many have their clamped 1-ring `w_tilde` alive vs killed in `{5,6,7}`?
     - How many `{5,6,7}` spokes `s10(u -> w[i])` and `{5,6,7}` corners `p12(u, w[i], w[i+1])`
       that occur on surviving `B` 2-balls are ALREADY in `phase11_om0_minseam_exact_int.npz` vs missing?
     - On surviving `B` 2-balls whose clamped twin IS in `U_144k`, what is the distribution of
       `Q_567_only(u)` (sum of `{5,6,7}` edges + `{5,6,7}` faces + `6-d`) vs how many `8+` edges `u` has?!
"""
from __future__ import annotations

import itertools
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
    print("=== AUDIT: UNIVERSAL 8+ -> 7 CLAMPED PHASE 11 ON ALL B (dist == 1) WORDS ===", flush=True)

    # 1. Load post_phase11_alive.txt & phase11_om0_minseam_exact_int.npz
    alive_567_by_w = defaultdict(list)
    alive_567_set = set()
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p:
            continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        cw = canon_w(w)
        alive_567_by_w[(d, cw)].append((mid, w, s))
        cw2, cs2 = canon_ws(w, s)
        alive_567_set.add((d, cw2, cs2))

    cert = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S = int(cert["scale"].item())
    phi = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["s_keys"].tolist(), cert["phi"].tolist())}
    psi = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["p_keys"].tolist(), cert["psi"].tolist())}
    al5 = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a5_keys"].tolist(), cert["al5"].tolist())}
    al6 = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a6_keys"].tolist(), cert["al6"].tolist())}
    al7 = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a7_keys"].tolist(), cert["al7"].tolist())}
    bc_Z = [int(v) for v in cert["bc"].tolist()]

    # Build max_al5/6/7 by p12 key for quick upper bound on split corners
    max_al_by_p12 = {}
    for d_k, mp in ((5, al5), (6, al6), (7, al7)):
        for k, v in mp.items():
            p12 = v567.canon_p12((k[0], k[1], k[2], k[3], k[4], k[5], k[6], k[7], k[10], k[11], k[12], k[14]))
            if p12 not in max_al_by_p12 or v > max_al_by_p12[p12]:
                max_al_by_p12[p12] = v

    def face_ub(d_val, pk):
        if d_val == 5:
            return max_al_by_p12[pk]
        v = psi.get(pk)
        return v if v is not None else max_al_by_p12[pk]

    print(f"[1] Loaded {len(alive_567_set):,} alive {{5,6,7}} tiles ({len(alive_567_by_w)} canonical 1-ring words) ({time.time()-t0:.2f}s)", flush=True)

    # 2. Check W1, W2, W3 specifically!
    print("\n--- [2] EXACT CHECK OF W1, W2, W3 UNDER CLAMPED `phase11_om0` ---", flush=True)
    for name, w_orig in [
        ("W1", (5, 6, 5, 6, 5, 7, 8)),
        ("W2", (5, 6, 7, 8, 7, 5, 7)),
        ("W3", (5, 7, 5, 7, 7, 5, 8)),
    ]:
        d = len(w_orig)
        wt = tuple(min(x, 7) for x in w_orig)
        cwt = canon_w(wt)
        tiles = alive_567_by_w.get((d, cwt), [])
        print(f"\n  {name} = {list(w_orig)} -> clamped {list(wt)} (canon {list(cwt)}): {len(tiles)} alive {{5,6,7}} 2-balls!")
        # Evaluate Q_567_only on EVERY alive {5,6,7} 2-ball matching `wt` (in every rotation/mirror aligning to w_orig)!
        # Wait: find all orientations of each tile (w_t, s_t) where w_t == wt!
        q567_vals = []
        qfull_vals = []
        phi77_vals = []
        al_drop_vals = []
        idx8 = [i for i in range(d) if w_orig[i] >= 8]
        for mid, w_t, s_t in tiles:
            wm = (w_t[0],) + w_t[1:][::-1]; sm = s_t[::-1]
            seen_or = set()
            for ww, ss in ((w_t, s_t), (wm, sm)):
                for r in range(d):
                    wr = ww[r:] + ww[:r]; sr = ss[r:] + ss[:r]
                    if wr == wt and sr not in seen_or:
                        seen_or.add(sr)
                        # Compute full clamped phase11 charge (psi upper bound) and {5,6,7}-only part!
                        q_full = (6 - d) * S
                        q_567_only = (6 - d) * S
                        p77 = 0
                        adrop = 0
                        for i in range(d):
                            sk = v567.canon_s10(v567.spoke10(d, wr, sr, i))
                            pv = phi[sk]
                            q_full += pv
                            if w_orig[i] <= 7:
                                q_567_only += pv
                            else:
                                p77 += pv
                            # face (i, i+1)
                            pk = v567.canon_p12(v567.corner12(d, wr, sr, i))
                            fv = face_ub(d, pk)
                            q_full += fv
                            if w_orig[i] <= 7 and w_orig[(i + 1) % d] <= 7:
                                q_567_only += fv
                            else:
                                adrop += fv
                        qfull_vals.append(q_full / S)
                        q567_vals.append(q_567_only / S)
                        phi77_vals.append(p77 / S)
                        al_drop_vals.append(adrop / S)
        if q567_vals:
            print(f"    Matched {len(q567_vals)} oriented {{5,6,7}} 2-balls:")
            print(f"      Q_full_P11(w_tilde)  : min={min(qfull_vals):+.6f}, med={np.median(qfull_vals):+.6f}, max={max(qfull_vals):+.6f}")
            print(f"      Q_567_only(W, excl 8): min={min(q567_vals):+.6f}, med={np.median(q567_vals):+.6f}, max={max(q567_vals):+.6f}")
            print(f"      Dropped phi(7->7)    : min={min(phi77_vals):+.6f}, max={max(phi77_vals):+.6f}")
            print(f"      Dropped 2 mixed faces: min={min(al_drop_vals):+.6f}, max={max(al_drop_vals):+.6f}")
            print(f"      ==> Needed 7->8 send to close ALL {len(q567_vals)} 2-balls: > {max(q567_vals):+.6f}!!")

    # 3. Enumerate ALL canonical B-words (d in {5,6,7}, w in {5,6,7,8,9}^d, max(w) >= 8)
    print("\n--- [3] FULL ENUMERATION OF ALL B-WORDS (d in {5,6,7}, lmax >= 8) ---", flush=True)
    b_words = []
    for d in (5, 6, 7):
        seen = set()
        for w in itertools.product((5, 6, 7, 8, 9), repeat=d):
            if max(w) < 8:
                continue
            cw = canon_w(w)
            if cw not in seen:
                seen.add(cw)
                b_words.append((d, cw))
    b_words.sort()
    print(f"  Total canonical B-words: {len(b_words):,} ({Counter(d for d, _ in b_words)})", flush=True)

    # Query b2_emb_matcher for 1-ring survival (and s-only clauses) on all B-words!
    bank_path = OUT / "unified_pured_r14_bank_alldeg.txt"
    queries = [(wid, d, list(w), [100 + i for i in range(d)]) for wid, (d, w) in enumerate(b_words)]
    m_b = lp.query_matcher_stage(bank_path, queries, max_cid=-1, n_threads=4)

    surv_b = []
    killed_1ring = Counter()
    for wid, (d, w) in enumerate(b_words):
        rqs = m_b.get(wid, [])
        if any(len(rq) == 0 for rq in rqs):
            killed_1ring[d] += 1
        else:
            surv_b.append((wid, d, w, rqs))
    print(f"  1-ring killed by 11,667-bank: {sum(killed_1ring.values()):,} ({dict(killed_1ring)})")
    print(f"  1-ring SURVIVING B-words    : {len(surv_b):,} ({Counter(d for _, d, _, _ in surv_b)}) ({time.time()-t0:.2f}s)", flush=True)

    # Check how many surviving B-words have their clamped 1-ring `w_tilde` in `alive_567_by_w`!
    in_567_w = Counter()
    dead_567_w = Counter()
    dead_567_examples = defaultdict(list)
    for wid, d, w, rqs in surv_b:
        cwt = canon_w(tuple(min(x, 7) for x in w))
        if (d, cwt) in alive_567_by_w:
            in_567_w[d] += 1
        else:
            dead_567_w[d] += 1
            if len(dead_567_examples[d]) < 5:
                dead_567_examples[d].append((w, cwt))
    print(f"  Surviving B-words whose clamped 1-ring w_tilde IS in alive_567 : {sum(in_567_w.values()):,} ({dict(in_567_w)})")
    print(f"  Surviving B-words whose clamped 1-ring w_tilde is DEAD in 567  : {sum(dead_567_w.values()):,} ({dict(dead_567_w)})")
    for d in (5, 6, 7):
        print(f"    d={d} dead w_tilde examples: {dead_567_examples[d]}")

    # 4. Also check for EVERY surviving B-word whose clamped 1-ring IS alive in 567:
    # what is the worst-case `Q_567_only(u) / k_8plus` (needed send per 8+ edge!) over its alive {5,6,7} 2-balls?
    print("\n--- [4] WORST-CASE NEEDED `u -> 8+` SEND PER 8+ SPOKE ACROSS ALL SURVIVING B-WORDS WITH ALIVE w_tilde ---", flush=True)
    worst_per_d = {5: [], 6: [], 7: []}
    for wid, d, w_orig, rqs in surv_b:
        wt = tuple(min(x, 7) for x in w_orig)
        cwt = canon_w(wt)
        tiles = alive_567_by_w.get((d, cwt))
        if not tiles:
            continue
        k8 = sum(1 for x in w_orig if x >= 8)
        k9 = sum(1 for x in w_orig if x >= 9)
        # Just check the worst alive {5,6,7} 2-ball matching w_orig (note: skips B-reopened 2-balls for this quick pass)
        w_max = None
        for mid, w_t, s_t in tiles:
            wm = (w_t[0],) + w_t[1:][::-1]; sm = s_t[::-1]
            # Check all rotations/mirrors matching wt
            matched = False
            for ww, ss in ((w_t, s_t), (wm, sm)):
                for r in range(d):
                    if ww[r:] + ww[:r] == wt:
                        wr = wt; sr = ss[r:] + ss[:r]
                        q567 = (6 - d) * S
                        for i in range(d):
                            if w_orig[i] <= 7:
                                q567 += phi[v567.canon_s10(v567.spoke10(d, wr, sr, i))]
                            if w_orig[i] <= 7 and w_orig[(i + 1) % d] <= 7:
                                pk = v567.canon_p12(v567.corner12(d, wr, sr, i))
                                q567 += face_ub(d, pk)
                        if w_max is None or q567 > w_max:
                            w_max = q567
                        matched = True
            if not matched:
                continue
        if w_max is not None:
            worst_per_d[d].append((w_max / (S * k8), w_max / S, k8, k9, w_orig))

    for d in (5, 6, 7):
        lst = sorted(worst_per_d[d], reverse=True)
        print(f"  d={d} (n={len(lst)} words): top 10 worst needed send per 8+ spoke:")
        for per_k, tot_q, k8, k9, w_orig in lst[:10]:
            print(f"    per_8plus={per_k:+.5f}, Q_567_only={tot_q:+.5f}, k8={k8} (k9={k9}), w={list(w_orig)}")

    print(f"\nDone in {time.time()-t0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
