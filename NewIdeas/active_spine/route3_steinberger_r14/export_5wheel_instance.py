#!/usr/bin/env python3
"""
Export exact 12.3M 5-Wheel + Converged crown15 instance for native C++ GLPK warm-started solver.
Reuses our unit-tested indexing from phase6_stepB2_5wheel_lp.py verbatim!
"""
import json, time
from collections import defaultdict
import numpy as np

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"

def corner12(d, w, s, i):
    p = w[(i - 1) % d]; r = w[(i + 2) % d]
    return (d, w[i], w[(i + 1) % d], p, s[i], r,
            w[(i - 2) % d], s[(i - 1) % d], s[(i + 1) % d], w[(i + 3) % d],
            s[(i - 2) % d] if p == 5 else 0, s[(i + 2) % d] if r == 5 else 0)
def mir_corner12(c):
    a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = c
    return (a, c_, b, r, q, p, t5_, t4_, t1_, t0_, zr, zp)
def canon_p12(c):
    m = mir_corner12(c); return c if c <= m else m

def edge10(d, w, s, i):
    wR = w[(i - 1) % d]; wL = w[(i + 1) % d]
    return (d, w[i], wR, wL, s[(i - 1) % d], s[i], w[(i - 2) % d], w[(i + 2) % d],
            s[(i - 2) % d] if wR == 5 else 0, s[(i + 1) % d] if wL == 5 else 0)
def rev_edge10(e):
    du, dv, wR, wL, sR, sL, wRR, wLL, zR, zL = e
    return (dv, du, wL, wR, wLL, wRR, sL, sR, zL, zR)

def rot_c15(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = C
    return (b,c_,a,q,r,p,t2_,t3_,t4_,t5_,t0_,t1_,zq,zr,zp)
def mir_c15(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = C
    return (a,c_,b,r,q,p,t5_,t4_,t3_,t2_,t1_,t0_,zr,zq,zp)
def canon_c15(C):
    r1 = rot_c15(C); r2 = rot_c15(r1)
    return min(C, r1, r2, mir_c15(C), mir_c15(r1), mir_c15(r2))
def canon_root_c15(C):
    m = mir_c15(C); return C if C <= m else m

def main():
    t0 = time.time()
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p6.txt") if ln.split()}
    alive_c15_set = set(); alive_c15_list = []
    with open(f"{BASE}/all_49k_crown15.txt") as f:
        for line in f:
            p = list(map(int, line.split()))
            if p and p[0] not in dead_c15_ids:
                cc = tuple(p[1:])
                alive_c15_set.add(cc); alive_c15_list.append(cc)

    # Use post_phase6_final_alive.txt (145,836 tiles — includes all 1,340 verified Pure-D configs!)
    d5_tiles, d67_rows, d67_mids = [], [], []
    trans_by_e10 = defaultdict(set)
    p12_67_id = {}; d67_tile_p12 = []

    with open(f"{BASE}/post_phase6_final_alive.txt") as f:
        for line in f:
            p = line.split()
            if not p: continue
            mid = int(p[0]); d = int(p[1])
            w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss in [(w, s), (wm, sm)]:
                for j in range(d):
                    e_to_u = edge10(d, ww, ss, j)
                    if e_to_u[1] != 5: continue
                    c_in  = corner12(d, ww, ss, j)
                    c_out = corner12(d, ww, ss, (j - 1) % d)
                    trans_by_e10[e_to_u].add(((c_in[8], c_in[9], c_in[11]), (c_out[6], c_out[7], c_out[10])))
            if d == 5:
                d5_tiles.append((mid, w, s))
            else:
                d67_mids.append(mid); d67_rows.append((d, p[2], p[3]))
                pbs = []
                for i in range(d):
                    pb = canon_p12(corner12(d, w, s, i))
                    pid = p12_67_id.get(pb)
                    if pid is None: pid = len(p12_67_id); p12_67_id[pb] = pid
                    pbs.append(pid)
                d67_tile_p12.append(pbs)

    alpha_id = {}; crown_rows = []
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        acols = []; pcols = []; ok = True
        for cr in (r0, r1, r2):
            if cr[0] == 5:
                ak = canon_root_c15(cr)
                aid = alpha_id.get(ak)
                if aid is None: aid = len(alpha_id); alpha_id[ak] = aid
                acols.append(aid)
            else:
                a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = cr
                pk = canon_p12((a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr))
                pid = p12_67_id.get(pk)
                if pid is None: ok = False; break
                pcols.append(pid)
        if ok: crown_rows.append((acols, pcols))

    # Build 5-layer DAGs for all d=5 tiles
    d5_dags = []
    tot_5w = 0
    for mid, w, s in d5_tiles:
        cu_list = [corner12(5, w, s, i) for i in range(5)]
        layers_raw = [trans_by_e10.get(rev_edge10(edge10(5, w, s, i)), set()) for i in range(5)]
        sec_st_to_acol = [{} for _ in range(5)]
        for i in range(5):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu_list[i]
            cand = {so for _, so in layers_raw[i]} & {si for si, _ in layers_raw[(i+1)%5]}
            for st in cand:
                C15 = (a,b,c_,p,q,r,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set:
                    ak = canon_root_c15(C15)
                    if ak in alpha_id: sec_st_to_acol[i][st] = alpha_id[ak]
        st_list = [sorted(sec_st_to_acol[i].keys()) for i in range(5)]
        st_id = [{st: k for k, st in enumerate(st_list[i])} for i in range(5)]
        acols_sec = [[sec_st_to_acol[i][st] for st in st_list[i]] for i in range(5)]
        adj_l = [[] for _ in range(5)]
        ok = all(len(st_list[i]) > 0 for i in range(5))
        if ok:
            for i in range(5):
                adj_l[i] = [[] for _ in range(len(st_list[(i-1)%5]))]
                for si, so in layers_raw[i]:
                    pi = st_id[(i-1)%5].get(si); ni = st_id[i].get(so)
                    if pi is not None and ni is not None: adj_l[i][pi].append(ni)
            n_cyc = 0
            for s4 in range(len(st_list[4])):
                dp = np.zeros(len(st_list[0]), dtype=np.int64)
                for n0 in adj_l[0][s4]: dp[n0] += 1
                for i in range(1, 5):
                    ndp = np.zeros(len(st_list[i]), dtype=np.int64)
                    for pk in range(len(dp)):
                        if dp[pk]:
                            for nk in adj_l[i][pk]: ndp[nk] += dp[pk]
                    dp = ndp
                n_cyc += int(dp[s4])
            if n_cyc == 0: ok = False
            else: tot_5w += n_cyc
        if ok:
            d5_dags.append((mid, "".join(map(str, w)), "".join(map(str, s)), acols_sec, adj_l))

    # Write compact text file for C++ GLPK solver!
    out_p = f"{BASE}/phase7_5wheel_instance.txt"
    with open(out_p, "w") as f:
        f.write(f"{len(alpha_id)} {len(p12_67_id)} {len(crown_rows)} {len(d67_rows)} {len(d5_dags)}\n")
        for acols, pcols in crown_rows:
            f.write(f"{len(acols)} " + " ".join(map(str, acols)) + f" {len(pcols)} " + " ".join(map(str, pcols)) + "\n")
        for mid, (d, ws, ss), pbs in zip(d67_mids, d67_rows, d67_tile_p12):
            f.write(f"{mid} {d} {ws} {ss} " + " ".join(map(str, pbs)) + "\n")
        for mid, ws, ss, acols_sec, adj_l in d5_dags:
            f.write(f"{mid} {ws} {ss}\n")
            for i in range(5):
                f.write(f"{len(acols_sec[i])} " + " ".join(map(str, acols_sec[i])) + "\n")
            for i in range(5):
                edges = []
                for pk, nks in enumerate(adj_l[i]):
                    for nk in nks: edges.append(f"{pk} {nk}")
                f.write(f"{len(edges)} " + " ".join(edges) + "\n")

    print(f"Exported {out_p} [{time.time()-t0:.1f}s]: n_alpha={len(alpha_id)}, n_psi={len(p12_67_id)}, crowns={len(crown_rows)}, d67={len(d67_rows)}, d5={len(d5_dags)} (tot_5wheels={tot_5w:,})")

if __name__ == "__main__":
    main()
