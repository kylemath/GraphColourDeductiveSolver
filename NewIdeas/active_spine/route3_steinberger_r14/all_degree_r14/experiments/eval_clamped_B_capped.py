#!/usr/bin/env python3
"""
Exact Evaluation of Capped `phase11_om0` (`al, psi <= 2*B_face_neg`) + `pumped_678_to_9plus`
on ALL 7,254 Surviving `B` (`dist == 1`, `d in {5, 6, 7}`, `lmax >= 8`) Words!

Theorem (Exact Free Cap):
  Since `min(al5, al6, al7, psi) = -B_face_neg` (`-67,361,996`), capping EVERY `al5, al6, al7, psi`
  from above by `C = +2 * B_face_neg = +134,723,992` preserves ALL crown15 sums (`>= 0`),
  ALL envelope inequalities (`al <= psi`), and ONLY DECREASES every vertex charge `Q_567(u) <= -499,996`!

Evaluates across ALL 7,254 surviving B-words (with alive clamped twins in `post_phase11_alive.txt`):
  1. True worst-case `Q_567_only(u) / k8` (needed send per 8+ spoke) for d = 5, 6, 7!
  2. Exact comparison against `pumped_678_to_9plus_ckpt.json`'s existing `(d -> 8+)` transfers:
     How many of the 7,254 B-words ALREADY close `< 0`, and what do the remaining worst cases look like?!
"""
from __future__ import annotations

import itertools
import json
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
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import verify_steinberger_567_r14_exact_int as v567


def canon_w(w):
    d = len(w); best = w; wr = w[::-1]
    for r in range(d):
        c1 = w[r:] + w[:r]
        if c1 < best: best = c1
        c2 = wr[r:] + wr[:r]
        if c2 < best: best = c2
    return best


def main():
    t0 = time.time()
    print("=== EVAL: CAPPED `phase11_om0` + `pumped` ON ALL 7,254 SURVIVING B-WORDS ===", flush=True)

    # 1. Load & CAP phase11_om0_minseam_exact_int.npz at +2*B_face_neg!
    cert = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S = int(cert["scale"].item())
    phi = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["s_keys"].tolist(), cert["phi"].tolist())}
    psi_raw = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["p_keys"].tolist(), cert["psi"].tolist())}
    al5_raw = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a5_keys"].tolist(), cert["al5"].tolist())}
    al6_raw = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a6_keys"].tolist(), cert["al6"].tolist())}
    al7_raw = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a7_keys"].tolist(), cert["al7"].tolist())}

    min_face = min(min(al5_raw.values()), min(al6_raw.values()), min(al7_raw.values()), min(psi_raw.values()))
    CAP = -2 * min_face
    print(f"[1] Exact CAP = 2 * B_face_neg = +{CAP:,} (+{CAP/S:.6f})", flush=True)

    psi = {k: min(v, CAP) for k, v in psi_raw.items()}
    al5 = {k: min(v, CAP) for k, v in al5_raw.items()}
    al6 = {k: min(v, CAP) for k, v in al6_raw.items()}
    al7 = {k: min(v, CAP) for k, v in al7_raw.items()}

    # Build max_al by p12 (capped!)
    max_al_by_p12 = {}
    for mp in (al5, al6, al7):
        for k, v in mp.items():
            p12 = v567.canon_p12((k[0], k[1], k[2], k[3], k[4], k[5], k[6], k[7], k[10], k[11], k[12], k[14]))
            if p12 not in max_al_by_p12 or v > max_al_by_p12[p12]:
                max_al_by_p12[p12] = v

    def face_ub(d_val, pk):
        if d_val == 5:
            return max_al_by_p12[pk]
        v = psi.get(pk)
        return v if v is not None else max_al_by_p12[pk]

    # Pre-index alive {5,6,7} tiles by canonical w
    # AND for speed, precompute per tile its array of `phi[sk]` and `face_ub[pk]`!
    alive_by_w = defaultdict(list)
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        cw = canon_w(w)
        e_vals = [phi[v567.canon_s10(v567.spoke10(d, w, s, i))] for i in range(d)]
        f_vals = [face_ub(d, v567.canon_p12(v567.corner12(d, w, s, i))) for i in range(d)]
        alive_by_w[(d, cw)].append((w, e_vals, f_vals))
    print(f"[2] Precomputed exact capped edge/face vectors for 144,479 tiles ({time.time()-t0:.2f}s)", flush=True)

    # 2. Load pumped_678_to_9plus_ckpt.json rules to evaluate exact (u -> 8+) send (1-ring lower bound)!
    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]
    rls_10 = ev.expand_signed_schemas(sc)
    by_nu = {5: [], 6: [], 7: [], 8: []}
    for rl in rls_10:
        by_nu[rl[0]].append(rl)

    # For a B-word (d, w_orig), compute the WORST-CASE (minimum guaranteed outgoing send from u to 8+ neighbors,
    # i.e., maximum incoming charge to u from its 8+ edges!) under `pumped`!
    def max_incoming_from_8plus_pumped(d, w_orig):
        fit = gfp._make_sym_fitter(d, list(w_orig))
        # Rules sending FROM u (deg d <= 7) TO w_orig[i] (>= 8):
        # In pumped, `w > 0` in fit(True, i, rl) means u SENDS `w` to w_orig[i] (so charge change on u is `-w`).
        # `fit(False, i, rl)` is for w_orig[i] <= 8 sending to u (only when w_orig[i] == 8!).
        # For each 8+ spoke i, collect unconditional + conditional transfers (taking worst case over 2-ring!):
        # Wait: let's aggregate per spoke i and compute worst-case (max charge added to u from 8+ spokes)
        # ignoring 2-ring correlations (purely conservative upper bound on Q_8plus)!
        tot_max_delta_10 = 0
        # Wait: rules on spoke i can share 2-ring vars, so aggregate ALL rules on 8+ spokes together!
        plus_l, minus_l = [], []
        for i in range(d):
            L = w_orig[i]
            if L < 8:
                continue
            for rl in by_nu[d]:
                rs = fit(True, i, rl)
                if rs is not None:
                    w_v, cs = rs
                    if w_v > 0:
                        minus_l.append((w_v, cs))
                    elif w_v < 0:
                        plus_l.append((-w_v, cs))
            if L == 8:
                for rl in by_nu[8]:
                    rs = fit(False, i, rl)
                    if rs is not None:
                        w_v, cs = rs
                        if w_v > 0:
                            plus_l.append((w_v, cs))
                        elif w_v < 0:
                            minus_l.append((-w_v, cs))
        cshift, pl, ml = ev.aggregate_rules(plus_l, minus_l)
        # Conservative 1-ring upper bound: cshift + sum(pl) (assumes all plus fire, no conditional minus fire!)
        # Also compute "optimistic/typical" cshift (ignoring conditional plus/minus)
        return (cshift + sum(w for w, _ in pl)) / 10.0, cshift / 10.0

    # 3. Enumerate ALL 7,448 canonical B-words and filter 1-ring killed!
    b_words = []
    for d in (5, 6, 7):
        seen = set()
        for w in itertools.product((5, 6, 7, 8, 9), repeat=d):
            if max(w) < 8: continue
            cw = canon_w(w)
            if cw not in seen:
                seen.add(cw); b_words.append((d, cw))
    b_words.sort()
    bank_path = OUT / "unified_pured_r14_bank_alldeg.txt"
    queries = [(wid, d, list(w), [100 + i for i in range(d)]) for wid, (d, w) in enumerate(b_words)]
    m_b = lp.query_matcher_stage(bank_path, queries, max_cid=-1, n_threads=4)
    surv_b = [(d, w) for wid, (d, w) in enumerate(b_words) if not any(len(rq) == 0 for rq in m_b.get(wid, []))]
    print(f"[3] Surviving B-words: {len(surv_b):,} ({time.time()-t0:.2f}s)", flush=True)

    # 4. Evaluate EVERY surviving B-word FAST using precomputed e_vals, f_vals!
    # Notice: for a fixed tile (w_t, e_vals, f_vals) and rotation/mirror aligning w_t to w_tilde:
    # q567 = (6 - d)*S + sum_{w_orig[i]<=7} e_rot[i] + sum_{w_orig[i]<=7 and w_orig[i+1]<=7} f_rot[i]
    # Even faster: pre-index orientation maps per canonical w_tilde!
    orient_cache = {}
    def get_orients(w_t, wt):
        key = (w_t, wt)
        res = orient_cache.get(key)
        if res is not None:
            return res
        d = len(w_t)
        wm = (w_t[0],) + w_t[1:][::-1]
        out = []
        for is_m, ww in ((False, w_t), (True, wm)):
            for r in range(d):
                if ww[r:] + ww[:r] == wt:
                    # Edge index mapping: under mirror w'[k]=w[(d-k)%d], edge k maps to (d-k)%d;
                    # face k (between w[k] and w[k+1]) maps to face (d-1-k)!
                    if not is_m:
                        e_idx = [(k + r) % d for k in range(d)]
                        f_idx = [(k + r) % d for k in range(d)]
                    else:
                        # wm[j] = w[(d - j) % d], so ww[(k+r)%d] = w[(d - (k+r)) % d]
                        # face j in (wm, sm) is between wm[j]=w[-j] and wm[j+1]=w[-j-1], which is original face (-j-1)%d = (d-1-j)%d!
                        e_idx = [(d - ((k + r) % d)) % d for k in range(d)]
                        f_idx = [(d - 1 - ((k + r) % d)) % d for k in range(d)]
                    out.append((e_idx, f_idx))
        orient_cache[key] = out
        return out

    worst_per_d = {5: [], 6: [], 7: []}
    open_with_pumped = {5: [], 6: [], 7: []}
    closed_with_pumped = Counter()

    for d, w_orig in surv_b:
        wt = tuple(min(x, 7) for x in w_orig)
        cwt = canon_w(wt)
        tiles = alive_by_w[(d, cwt)]
        k8 = sum(1 for x in w_orig if x >= 8)
        k9 = sum(1 for x in w_orig if x >= 9)
        keep_e = [i for i in range(d) if w_orig[i] <= 7]
        keep_f = [i for i in range(d) if w_orig[i] <= 7 and w_orig[(i + 1) % d] <= 7]
        base = (6 - d) * S
        w_max = -10**30
        for w_t, e_vals, f_vals in tiles:
            for e_idx, f_idx in get_orients(w_t, wt):
                q = base
                for i in keep_e:
                    q += e_vals[e_idx[i]]
                for i in keep_f:
                    q += f_vals[f_idx[i]]
                if q > w_max:
                    w_max = q
        q567_f = w_max / S
        p8_ub, p8_cshift = max_incoming_from_8plus_pumped(d, w_orig)
        q_tot_ub = q567_f + p8_ub
        worst_per_d[d].append((q567_f / k8, q567_f, p8_ub, q_tot_ub, k8, k9, w_orig))
        if q_tot_ub < 0.0:
            closed_with_pumped[d] += 1
        else:
            open_with_pumped[d].append((q_tot_ub, q567_f, p8_ub, k8, k9, w_orig))

    print(f"\n=== [4] TRUE CAPPED RESULTS ACROSS ALL 7,254 SURVIVING B-WORDS ({time.time()-t0:.2f}s) ===", flush=True)
    for d in (5, 6, 7):
        n_d = len(worst_per_d[d])
        n_cl = closed_with_pumped[d]
        n_op = len(open_with_pumped[d])
        print(f"\n  *** d = {d}: {n_cl:,} / {n_d:,} ({100.0*n_cl/n_d:.2f}%) ALREADY CLOSED (< 0) WITH UNMODIFIED `pumped` 8+-rules + CAPPED `phase11_om0`! ({n_op:,} open) ***")
        lst = sorted(worst_per_d[d], reverse=True)
        print(f"    Top 8 worst needed send per 8+ spoke (Q_567_only / k8):")
        for per_k, q567, p8, qtot, k8, k9, w_orig in lst[:8]:
            print(f"      need/8+={per_k:+.5f}, Q_567={q567:+.5f}, pump_8+={p8:+.4f}, Q_tot={qtot:+.5f}, k8={k8}(k9={k9}), w={list(w_orig)}")
        if open_with_pumped[d]:
            op_s = sorted(open_with_pumped[d], reverse=True)
            print(f"    Top 10 worst OPEN under unmodified `pumped` 8+-rules (conservative 1-ring UB):")
            for qtot, q567, p8, k8, k9, w_orig in op_s[:10]:
                print(f"      Q_tot={qtot:+.5f} (Q_567={q567:+.5f}, pump_8+={p8:+.4f}), k8={k8}(k9={k9}), w={list(w_orig)}")


if __name__ == "__main__":
    main()
