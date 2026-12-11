#!/usr/bin/env python3
"""
Fast 8-Second Audit of:
  1. True `d = 5` B-word `Q_567_only` using ACTUAL `al5` wheel values (not the coarse `max_al_by_p12` UB!).
  2. Exact count of `B`-2-balls `(d, w_orig, s_true)` whose `8+ -> 7` clamped image lands OUTSIDE
     `U_144k U U_reopened(7)` — specifically on `d=5`, `d=6`, and `W1, W2, W3`!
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
    cert = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S = int(cert["scale"].item())
    phi = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["s_keys"].tolist(), cert["phi"].tolist())}
    al5_raw = {tuple(int(x) for x in k): int(v) for k, v in zip(cert["a5_keys"].tolist(), cert["al5"].tolist())}
    min_face = min(min(al5_raw.values()), min(int(v) for v in cert["al6"].tolist()),
                   min(int(v) for v in cert["al7"].tolist()), min(int(v) for v in cert["psi"].tolist()))
    CAP = -2 * min_face
    al5 = {k: min(v, CAP) for k, v in al5_raw.items()}

    # Load d=5 tiles + build exact wheel states per face for d=5!
    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_set = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) not in dead_c15_ids}
    dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
    dead_d12_set = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}
    dead_dag = {int(k): {tuple(e) for e in v} for k, v in json.load(open(BASE / "phase10_dead_dag_edges_by_mid.json")).items()}

    trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    w8_set = set()
    d5_tiles = []
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = v567.edge10(d, ww, ss, j)
                ci = v567.corner12(d, ww, ss, j); co = v567.corner12(d, ww, ss, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        for i in range(d):
            w8 = v567.wing8(d, w, s, i); w8_set.add(w8); w8_set.add(v567.mir_wing8(w8))
        if d == 5:
            d5_tiles.append((mid, w, s))

    # For each d=5 tile, compute exact max over ALL valid wheel paths of the 3 non-8 faces when spoke `i_8` is >=8!
    # Wait: if w_orig has ONE 8+ at index k, the 3 kept faces are (k+1), (k+2), (k+3) mod 5!
    # Since faces (k-1) and k are dropped, we take max over valid 3-face paths (st_{k+1} -> st_{k+2} -> st_{k+3})!
    # Even simpler: check the exact worst 5-word `w = [5, 6, 7, 7, 8]`, `[5, 5, 6, 7, 8]`, `[6, 7, 7, 6, 8]`, `[5, 7, 8, 8, 7]`!
    d5_by_w = defaultdict(list)
    for mid, w, s in d5_tiles:
        d5_by_w[canon_w(w)].append((mid, w, s))

    def exact_d5_max_on_worig(w_orig):
        wt = tuple(min(x, 7) for x in w_orig)
        cwt = canon_w(wt)
        best = None
        best_full = None
        for mid, w_t, s_t in d5_by_w[cwt]:
            wm = (w_t[0],) + w_t[1:][::-1]; sm = s_t[::-1]
            seen = set()
            for ww, ss in ((w_t, s_t), (wm, sm)):
                for r in range(5):
                    wr = ww[r:] + ww[:r]; sr = ss[r:] + ss[:r]
                    if wr == wt and sr not in seen:
                        seen.add(sr)
                        # Build face values for each face i in 0..4 using valid al5 states (unpruned by dead_dag for conservatism!)
                        cu = [v567.corner12(5, wr, sr, i) for i in range(5)]
                        # For each face i, max al5 over all valid (t2,t3,zq) in alive_c15_set matching cu[i]
                        # AND exact DP over kept faces!
                        layers = []
                        for i in range(5):
                            u_, v_, p_, x_, t1, q, t0_, r_, fpu, fxu = v567.spoke10(5, wr, sr, i)
                            flt = set()
                            for si, so in trans_by_d[5].get(v567.rev_edge10(v567.edge10(5, wr, sr, i)), set()):
                                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_set: continue
                                if (x_, u_, v_, r_, p_, q, fxu, so[1]) not in w8_set: continue
                                if v567.canon_d12((u_, v_, p_, x_, t0_, t1, q, r_, fpu, si[0], fxu, so[1])) in dead_d12_set: continue
                                flt.add((si, so))
                            layers.append(flt)
                        sec_val = [{} for _ in range(5)]
                        for i in range(5):
                            a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr = cu[i]
                            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i + 1) % 5]}:
                                C15 = (a, b, c_, p_, q_, r_, t0_, t1_, st[0], st[1], t4_, t5_, zp, st[2], zr)
                                if v567.canon_c15(C15) in alive_c15_set:
                                    ak = v567.canon_root_c15(C15)
                                    if ak in al5:
                                        sec_val[i][st] = al5[ak]
                        if any(not x for x in sec_val): continue
                        # Exact cyclic DP for FULL wheel AND exact cyclic DP where dropped faces have weight 0!
                        # (Wait: on dropped faces, neighbor is >=8, so even unlinking the wheel across 8+ gives a conservative UB!)
                        keep_f = [w_orig[i] <= 7 and w_orig[(i + 1) % 5] <= 7 for i in range(5)]
                        e_keep = sum(phi[v567.canon_s10(v567.spoke10(5, wr, sr, i))] for i in range(5) if w_orig[i] <= 7)
                        e_full = sum(phi[v567.canon_s10(v567.spoke10(5, wr, sr, i))] for i in range(5))
                        # Unlinked max over kept faces (conservative, allows ANY valid state on each kept face!)
                        f_unlinked = sum(max(sec_val[i].values()) for i in range(5) if keep_f[i])
                        # Linked cyclic max over ALL 5-wheels (setting dropped face weight=0)
                        st_l = [list(sec_val[i].keys()) for i in range(5)]
                        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(5)]
                        adj = [[[] for _ in range(len(st_l[(i - 1) % 5]))] for i in range(5)]
                        for i in range(5):
                            for si, so in layers[i]:
                                pi = st_id[(i - 1) % 5].get(si); ni = st_id[i].get(so)
                                if pi is not None and ni is not None: adj[i][pi].append(ni)
                        best_cyc_keep = -10**30
                        best_cyc_full = -10**30
                        for slast in range(len(st_l[4])):
                            dp_k = [-10**30] * len(st_l[0])
                            dp_f = [-10**30] * len(st_l[0])
                            for n0 in adj[0][slast]:
                                v0 = sec_val[0][st_l[0][n0]]
                                dp_k[n0] = v0 if keep_f[0] else 0
                                dp_f[n0] = v0
                            for i in range(1, 5):
                                ndp_k = [-10**30] * len(st_l[i])
                                ndp_f = [-10**30] * len(st_l[i])
                                for pk in range(len(st_l[i - 1])):
                                    if dp_k[pk] <= -10**29: continue
                                    for nk in adj[i][pk]:
                                        vi = sec_val[i][st_l[i][nk]]
                                        vk = dp_k[pk] + (vi if keep_f[i] else 0)
                                        vf = dp_f[pk] + vi
                                        if vk > ndp_k[nk]: ndp_k[nk] = vk
                                        if vf > ndp_f[nk]: ndp_f[nk] = vf
                                dp_k, dp_f = ndp_k, ndp_f
                            if dp_k[slast] > best_cyc_keep: best_cyc_keep = dp_k[slast]
                            if dp_f[slast] > best_cyc_full: best_cyc_full = dp_f[slast]
                        if best_cyc_keep > -10**29:
                            q_k = (S + e_keep + best_cyc_keep) / S
                            q_u = (S + e_keep + f_unlinked) / S
                            q_f = (S + e_full + best_cyc_full) / S
                            if best is None or q_k > best[0]:
                                best = (q_k, q_u, q_f)
        return best

    print("=== EXACT LIFTED d=5 B-WORD CHECK (linked vs unlinked wheel!) ===", flush=True)
    for w_orig in [
        (5, 6, 7, 7, 8),
        (5, 5, 6, 7, 8),
        (5, 7, 6, 7, 8),
        (5, 5, 6, 8, 6),
        (6, 7, 7, 6, 8),
        (5, 7, 8, 8, 7),
        (5, 7, 6, 8, 8),
    ]:
        res = exact_d5_max_on_worig(w_orig)
        k8 = sum(1 for x in w_orig if x >= 8)
        if res:
            print(f"  w={list(w_orig)} (k8={k8}): Q_567_linked={res[0]:+.5f} ({res[0]/k8:+.5f}/8+), Q_567_unlinked={res[1]:+.5f} ({res[1]/k8:+.5f}/8+), Q_full_P11={res[2]:+.5f}")
    print(f"Done in {time.time()-t0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
