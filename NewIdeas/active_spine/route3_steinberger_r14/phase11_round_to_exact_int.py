#!/usr/bin/env python3
"""
Phase 11: Exact-Integer (Z) Discharging Certificate Converter & Pre-Verifier.

Takes the floating-point optimal primal solution from phase11_strict_closure_primal.npz
and produces a 100% EXACT-INTEGER (Z, 0 floats!) discharging certificate:
  - phase11_exact_int_certificate.npz (int64 arrays + exact SCALE)
  - phase11_exact_int_summary.json

Uses 3 exact one-pass monotone integer repairs:
  1. E_BC 3-inequality repair (raising eR_oth / eL_oth by exact deficit >= 0)
  2. Crown15 global shift: bump_f = ceil(max_crown_deficit / 3) added to all (al5, al6, al7, psi)
     (preserves env6/env7 invariants identically while certifying EVERY crown15 sum >= 0 in Z!)
  3. Diamond12 global shift: bump_e = ceil(max_diam_deficit / 4) added to all (phi, om)
     (certifies EVERY diamond12 sum >= 0 in Z!)
  4. Upper envelope repair: psi[p] = max(psi[p], al6[a]) / max(psi[p], al7[a])
     (only increases psi, preserving EVERY crown15 >= 0 while certifying EVERY env6/env7 <= 0 in Z!)

Then evaluates the EXACT pure Python `int` (arbitrary precision, 0 floats!) maximum final
vertex charge across ALL surviving 2-balls and ALL surviving 5-, 6-, and 7-wheels.
"""
import argparse, json, sys, time
from collections import defaultdict
import numpy as np

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"
sys.path.insert(0, BASE)
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_w8, canon_d12,
)
from phase10_quintuple_wheel_lift_lp import apply_wedge2_splitting
from phase11_strict_closure_lp import B7_MID, C7_MID, E_BC, REV_E_BC, count_bc_darts


def max_wheel_dp_int(d, al_int, acols, adj):
    """100% pure Python `int` exact d-layer cyclic max-weight DP (0 floats!)."""
    wt = [[al_int[a] for a in acols[s]] for s in range(d)]
    best = None
    last = d - 1
    for slast in range(len(acols[last])):
        w_last = wt[last][slast]
        dp = {}
        for n0 in adj[0][slast]:
            v = w_last + wt[0][n0]
            cur = dp.get(n0)
            if cur is None or v > cur:
                dp[n0] = v
        for step in range(1, d):
            ndp = {}
            w_step = wt[step]
            adj_s = adj[step]
            if step < last:
                for pk, pv in dp.items():
                    for nk in adj_s[pk]:
                        nv = pv + w_step[nk]
                        cur = ndp.get(nk)
                        if cur is None or nv > cur:
                            ndp[nk] = nv
            else:
                for pk, pv in dp.items():
                    for nk in adj_s[pk]:
                        if nk == slast:
                            cur = ndp.get(slast)
                            if cur is None or pv > cur:
                                ndp[slast] = pv
            dp = ndp
        val = dp.get(slast)
        if val is not None and (best is None or val > best):
            best = val
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--in-npz", type=str, default=f"{BASE}/phase11_strict_closure_primal.npz")
    ap.add_argument("--scale", type=int, default=10**9)
    ap.add_argument("--out-npz", type=str, default=f"{BASE}/phase11_exact_int_certificate.npz")
    ap.add_argument("--out-json", type=str, default=f"{BASE}/phase11_exact_int_summary.json")
    args = ap.parse_args()

    t0 = time.time()
    SCALE = int(args.scale)
    data = np.load(args.in_npz)
    S6_mids = set(int(x) for x in data["S6_mids"].tolist())
    S7_mids = set(int(x) for x in data["S7_mids"].tolist())

    # Map canonical keys -> initial rounded exact Python `int` values!
    al5_map = {tuple(int(x) for x in k): int(round(float(v) * SCALE)) for k, v in zip(data["a5_keys"], data["al5"])}
    al6_map = {tuple(int(x) for x in k): int(round(float(v) * SCALE)) for k, v in zip(data["a6_keys"], data["al6"])}
    al7_map = {tuple(int(x) for x in k): int(round(float(v) * SCALE)) for k, v in zip(data["a7_keys"], data["al7"])}
    psi_map = {tuple(int(x) for x in k): int(round(float(v) * SCALE)) for k, v in zip(data["p_keys"], data["psi"])}
    phi_map = {tuple(int(x) for x in k): int(round(float(v) * SCALE)) for k, v in zip(data["s_keys"], data["phi"])}
    om_map  = {tuple(int(x) for x in k): int(round(float(v) * SCALE)) for k, v in zip(data["w_keys"], data["om"])}
    bc_Z    = [int(round(float(v) * SCALE)) for v in data["bc"].tolist()]  # [eL_star, eL_oth, eR_star, eR_oth]

    print(f"Loaded float primal (t_float={float(data['t']):.10f}); rounding with SCALE={SCALE:,}...", flush=True)

    # Load exact zero-archive surviving universe & certified dead sets
    alive_path = f"{BASE}/post_phase11_alive.txt"
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_set = set(); alive_c15_list = []
    for ln in open(f"{BASE}/all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if p and p[0] not in dead_c15_ids:
            cc = tuple(p[1:])
            alive_c15_set.add(cc); alive_c15_list.append(cc)

    dead_d12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_41k_diamond12_p11.txt") if ln.split()}
    dead_d12_set = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}

    dead_dag_raw = json.load(open(f"{BASE}/phase10_dead_dag_edges_by_mid.json"))
    dead_dag = {int(k): {tuple(e) for e in v} for k, v in dead_dag_raw.items()}

    d9 = json.load(open(f"{BASE}/phase9B_d6_wheel_lift_verified.json"))
    t5_list = d9["tight_5w"]; t6_list = d9["tight_6w"]
    forb_wedge2_by_mid = defaultdict(list)
    for ln in open(f"{BASE}/phase10_dead_wedge2.txt"):
        p = list(map(int, ln.split()))
        if not p: continue
        wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
        mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
        forb_wedge2_by_mid[mid_w].append((km, (a0, b0), (a1, b1), (a2, b2)))

    tiles = []
    trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    c12_set = set(); s10_set = set(); w8_set = set()
    p6_split = set(); p6_non = set(); p7_split = set(); p7_non = set()

    for ln in open(alive_path):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss in [(w, s), (wm, sm)]:
            for j in range(d):
                e_to = edge10(d, ww, ss, j)
                ci = corner12(d, ww, ss, j); co = corner12(d, ww, ss, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        p12_l = []; s10_l = []; w8_l = []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_set.add(c); c12_set.add(mc)
            p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_set.add(s10); s10_set.add(ms10)
            s10_l.append(s10 if s10 <= ms10 else ms10)
            w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
            w8_set.add(w8); w8_set.add(mw8)
            w8_l.append(w8 if w8 <= mw8 else mw8)
        if d == 6:
            (p6_split if mid in S6_mids else p6_non).update(p12_l)
        elif d == 7:
            (p7_split if mid in S7_mids else p7_non).update(p12_l)
        kL, kR = count_bc_darts(d, w, s)
        tiles.append((mid, d, w, s, p[2], p[3], p12_l, s10_l, w8_l, kL, kR))

    p6_env_needed = p6_split & p6_non
    p7_env_needed = p7_split & p7_non

    # --- STEP 1: Exact integer repair of E_BC (3 inequalities) ---
    d0 = -(bc_Z[0] + bc_Z[3])
    if d0 > 0: bc_Z[3] += d0
    d1 = -(bc_Z[1] + bc_Z[2])
    if d1 > 0: bc_Z[1] += d1
    d2 = -(bc_Z[1] + bc_Z[3])
    if d2 > 0: bc_Z[1] += d2
    assert bc_Z[0] + bc_Z[3] >= 0 and bc_Z[1] + bc_Z[2] >= 0 and bc_Z[1] + bc_Z[3] >= 0

    # --- STEP 2: Exact integer crown15 check + one-pass monotone global shift ---
    crown_keys = []
    a6_to_p12 = {}; a7_to_p12 = {}
    max_crown_def = 0
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        terms = []; ok = True
        for cr in (r0, r1, r2):
            a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = cr
            c12_v = (a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr)
            if c12_v not in c12_set: ok = False; break
            if a == 5:
                ak = canon_root_c15(cr)
                terms.append((5, ak))
            elif a == 6:
                pk = canon_p12(c12_v)
                if pk in p6_split:
                    ak = canon_root_c15(cr); a6_to_p12[ak] = pk
                    terms.append((6, ak))
                else:
                    if pk not in psi_map: ok = False; break
                    terms.append((0, pk))
            else:
                pk = canon_p12(c12_v)
                if pk in p7_split:
                    ak = canon_root_c15(cr); a7_to_p12[ak] = pk
                    terms.append((7, ak))
                else:
                    if pk not in psi_map: ok = False; break
                    terms.append((0, pk))
        if not ok: continue
        crown_keys.append(terms)
        s_val = 0
        for kind, key in terms:
            if kind == 5: s_val += al5_map[key]
            elif kind == 6: s_val += al6_map[key]
            elif kind == 7: s_val += al7_map[key]
            else: s_val += psi_map[key]
        if -s_val > max_crown_def:
            max_crown_def = -s_val

    bump_f = (max_crown_def + 2) // 3 if max_crown_def > 0 else 0
    if bump_f > 0:
        for k in al5_map: al5_map[k] += bump_f
        for k in al6_map: al6_map[k] += bump_f
        for k in al7_map: al7_map[k] += bump_f
        for k in psi_map: psi_map[k] += bump_f

    # --- STEP 3: Exact integer upper-envelope repair (monotone increase on psi_map -> preserves ALL crowns >= 0!) ---
    max_env_bump = 0
    for ak, pk in a6_to_p12.items():
        if pk in p6_env_needed and al6_map[ak] > psi_map[pk]:
            diff = al6_map[ak] - psi_map[pk]
            if diff > max_env_bump: max_env_bump = diff
            psi_map[pk] = al6_map[ak]
    for ak, pk in a7_to_p12.items():
        if pk in p7_env_needed and al7_map[ak] > psi_map[pk]:
            diff = al7_map[ak] - psi_map[pk]
            if diff > max_env_bump: max_env_bump = diff
            psi_map[pk] = al7_map[ak]

    # --- STEP 4: Exact integer diamond12 check + one-pass monotone global shift ---
    by_e8_v = defaultdict(list)
    for sv10 in s10_set: by_e8_v[sv10[:8]].append((sv10[8], sv10[9]))
    diam_keys = set()
    for su10 in s10_set:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = canon_s10(su10)
        for fxv, fpv in by_e8_v.get(rev_e8, ()):
            wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
            if wp8 not in w8_set: continue
            wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
            if wx8 not in w8_set: continue
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12_set: continue
            sb2 = canon_s10(rev_e8 + (fxv, fpv))
            wb1 = canon_w8(wp8); wb2 = canon_w8(wx8)
            diam_keys.add(((sb1, sb2) if sb1 <= sb2 else (sb2, sb1), (wb1, wb2) if wb1 <= wb2 else (wb2, wb1)))

    max_diam_def = 0
    for (sb1, sb2), (wb1, wb2) in diam_keys:
        s_val = phi_map[sb1] + phi_map[sb2] + om_map[wb1] + om_map[wb2]
        if -s_val > max_diam_def:
            max_diam_def = -s_val

    bump_e = (max_diam_def + 3) // 4 if max_diam_def > 0 else 0
    if bump_e > 0:
        for k in phi_map: phi_map[k] += bump_e
        for k in om_map:  om_map[k]  += bump_e

    print(f"Repairs applied: max_crown_def={max_crown_def} (bump_f={bump_f}), max_env_bump={max_env_bump}, max_diam_def={max_diam_def} (bump_e={bump_e}), bc_Z={bc_Z}", flush=True)

    # --- STEP 5: Re-check ALL face, envelope, diamond, E_BC constraints in EXACT Z ---
    min_crown_Z = min(
        sum(al5_map[k] if t == 5 else (al6_map[k] if t == 6 else (al7_map[k] if t == 7 else psi_map[k])) for t, k in terms)
        for terms in crown_keys
    )
    min_diam_Z = min(phi_map[s1] + phi_map[s2] + om_map[w1] + om_map[w2] for (s1, s2), (w1, w2) in diam_keys)
    max_env6_Z = max((al6_map[ak] - psi_map[pk] for ak, pk in a6_to_p12.items() if pk in p6_env_needed), default=0)
    max_env7_Z = max((al7_map[ak] - psi_map[pk] for ak, pk in a7_to_p12.items() if pk in p7_env_needed), default=0)
    min_bc_Z = min(bc_Z[0] + bc_Z[3], bc_Z[1] + bc_Z[2], bc_Z[1] + bc_Z[3])
    assert min_crown_Z >= 0 and min_diam_Z >= 0 and max_env6_Z <= 0 and max_env7_Z <= 0 and min_bc_Z >= 0

    # --- STEP 6: Evaluate EXACT Z final vertex charge on ALL 144,479 tiles & ALL ~34.8M 5/6/7-wheels! ---
    a5_keys_list = sorted(al5_map.keys()); a5_idx = {k: i for i, k in enumerate(a5_keys_list)}; al5_vec = [al5_map[k] for k in a5_keys_list]
    a6_keys_list = sorted(al6_map.keys()); a6_idx = {k: i for i, k in enumerate(a6_keys_list)}; al6_vec = [al6_map[k] for k in a6_keys_list]
    a7_keys_list = sorted(al7_map.keys()); a7_idx = {k: i for i, k in enumerate(a7_keys_list)}; al7_vec = [al7_map[k] for k in a7_keys_list]
    p_keys_list  = sorted(psi_map.keys()); psi_vec = [psi_map[k] for k in p_keys_list]
    s_keys_list  = sorted(phi_map.keys()); phi_vec = [phi_map[k] for k in s_keys_list]
    w_keys_list  = sorted(om_map.keys());  om_vec  = [om_map[k]  for k in w_keys_list]

    def eval_wheel_dag_int(mid, d, w, s, al_idx_map, al_vec):
        dd_e = dead_dag.get(mid, set())
        cu = [corner12(d, w, s, i) for i in range(d)]
        layers = []
        for i in range(d):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(d, w, s, i)
            flt = set()
            for si, so in trans_by_d[d].get(rev_edge10(edge10(d, w, s, i)), set()):
                if (i, si[0], si[1], so[0], so[1]) in dd_e: continue
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_set: continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_set: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12_set: continue
                flt.add((si, so))
            layers.append(flt)
        sec_ak = [{} for _ in range(d)]
        for i in range(d):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i+1)%d]}:
                C15 = (a,b,c_,p,q,r,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set:
                    ak = canon_root_c15(C15)
                    if ak in al_idx_map:
                        sec_ak[i][st] = al_idx_map[ak]
        st_l = [sorted(sec_ak[i].keys()) for i in range(d)]
        if any(len(x) == 0 for x in st_l): return None, 0
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(d)]
        acols = [[sec_ak[i][st] for st in st_l[i]] for i in range(d)]
        adj = [[[] for _ in range(len(st_l[(i-1)%d]))] for i in range(d)]
        for i in range(d):
            for si, so in layers[i]:
                pi = st_id[(i-1)%d].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        fw = forb_wedge2_by_mid.get(mid)
        if fw:
            acols, adj, st_l = apply_wedge2_splitting(d, acols, adj, st_l, fw)
        # Exact Python int cycle count & max weight!
        ncyc = 0
        for slast in range(len(st_l[d-1])):
            dp = [0] * len(st_l[0])
            for n0 in adj[0][slast]: dp[n0] += 1
            for i in range(1, d):
                ndp = [0] * len(st_l[i])
                for pk, cnt in enumerate(dp):
                    if cnt:
                        for nk in adj[i][pk]: ndp[nk] += cnt
                dp = ndp
            ncyc += dp[slast]
        if ncyc == 0: return None, 0
        best_sum = max_wheel_dp_int(d, al_vec, acols, adj)
        return best_sum, ncyc

    max_q_by_cat = {"d5_lifted": None, "d6_lifted": None, "d7_lifted": None, "d6_nonlifted": None, "d7_nonlifted": None}
    worst_tile = None
    tot_wheels = {5: 0, 6: 0, 7: 0}
    dead_wheels = {5: 0, 6: 0, 7: 0}
    n_pos_or_zero = 0

    for mid, d, w, s, ws, ss, p12_l, s10_l, w8_l, kL, kR in tiles:
        q0 = SCALE * (6 - d)
        edge_q = sum(phi_map[sk] for sk in s10_l) + sum(om_map[wk] for wk in w8_l)
        bc_q = kL * (bc_Z[0] if mid == B7_MID else bc_Z[1]) + kR * (bc_Z[2] if mid == C7_MID else bc_Z[3])
        if d == 5:
            best_f, ncyc = eval_wheel_dag_int(mid, 5, w, s, a5_idx, al5_vec)
            if best_f is None:
                dead_wheels[5] += 1; continue
            tot_wheels[5] += ncyc
            qf = q0 + best_f + edge_q + bc_q
            cat = "d5_lifted"
        elif d == 6 and mid in S6_mids:
            best_f, ncyc = eval_wheel_dag_int(mid, 6, w, s, a6_idx, al6_vec)
            if best_f is None:
                dead_wheels[6] += 1; continue
            tot_wheels[6] += ncyc
            qf = q0 + best_f + edge_q + bc_q
            cat = "d6_lifted"
        elif d == 7 and mid in S7_mids:
            best_f, ncyc = eval_wheel_dag_int(mid, 7, w, s, a7_idx, al7_vec)
            if best_f is None:
                dead_wheels[7] += 1; continue
            tot_wheels[7] += ncyc
            qf = q0 + best_f + edge_q + bc_q
            cat = "d7_lifted"
        else:
            qf = q0 + sum(psi_map[pk] for pk in p12_l) + edge_q + bc_q
            cat = "d6_nonlifted" if d == 6 else "d7_nonlifted"

        if max_q_by_cat[cat] is None or qf > max_q_by_cat[cat]:
            max_q_by_cat[cat] = qf
        if worst_tile is None or qf > worst_tile[0]:
            worst_tile = (qf, mid, d, ws, ss, cat)
        if qf >= 0:
            n_pos_or_zero += 1

    max_q_all = worst_tile[0]
    strict_neg = (max_q_all <= -1)
    print(
        f"\n*** EXACT-INTEGER (Z, 0 FLOATS!) DISCHARGING RESULT [{time.time()-t0:.1f}s] ***\n"
        f"  SCALE = {SCALE:,}\n"
        f"  min_crown_Z = {min_crown_Z} (>= 0), min_diam_Z = {min_diam_Z} (>= 0), min_bc_Z = {min_bc_Z} (>= 0)\n"
        f"  max_env6_Z  = {max_env6_Z} (<= 0), max_env7_Z = {max_env7_Z} (<= 0)\n"
        f"  max_q_by_cat = {max_q_by_cat}\n"
        f"  GLOBAL MAX INTEGER CHARGE = {max_q_all:,} (== {max_q_all / SCALE:.10f} * SCALE) on {worst_tile[1:]}\n"
        f"  Tiles with q_final >= 0: {n_pos_or_zero} | STRICTLY NEGATIVE IN EXACT Z: {strict_neg}\n"
        f"  Surviving wheels checked: 5W={tot_wheels[5]:,}, 6W={tot_wheels[6]:,}, 7W={tot_wheels[7]:,} (dead={dead_wheels})",
        flush=True
    )

    np.savez_compressed(
        args.out_npz,
        scale=np.int64(SCALE),
        max_q_all=np.int64(max_q_all),
        al5=np.array(al5_vec, dtype=np.int64), a5_keys=np.array(a5_keys_list, dtype=np.int16),
        al6=np.array(al6_vec, dtype=np.int64), a6_keys=np.array(a6_keys_list, dtype=np.int16),
        al7=np.array(al7_vec, dtype=np.int64), a7_keys=np.array(a7_keys_list, dtype=np.int16),
        psi=np.array(psi_vec, dtype=np.int64), p_keys=np.array(p_keys_list, dtype=np.int16),
        phi=np.array(phi_vec, dtype=np.int64), s_keys=np.array(s_keys_list, dtype=np.int16),
        om=np.array(om_vec, dtype=np.int64),   w_keys=np.array(w_keys_list, dtype=np.int16),
        bc=np.array(bc_Z, dtype=np.int64),
        S6_mids=np.array(sorted(S6_mids), dtype=np.int64),
        S7_mids=np.array(sorted(S7_mids), dtype=np.int64),
    )
    summary = {
        "scale": SCALE,
        "strictly_negative_exact_Z": bool(strict_neg),
        "max_q_all_Z": int(max_q_all),
        "max_q_all_ratio": max_q_all / SCALE,
        "worst_tile": {"q_Z": int(worst_tile[0]), "mid": int(worst_tile[1]), "d": int(worst_tile[2]), "w": worst_tile[3], "s": worst_tile[4], "cat": worst_tile[5]},
        "max_q_by_cat_Z": {k: (int(v) if v is not None else None) for k, v in max_q_by_cat.items()},
        "n_tiles_nonnegative": int(n_pos_or_zero),
        "min_crown_Z": int(min_crown_Z),
        "min_diam_Z": int(min_diam_Z),
        "min_bc_Z": int(min_bc_Z),
        "max_env6_Z": int(max_env6_Z),
        "max_env7_Z": int(max_env7_Z),
        "repairs": {"max_crown_def": int(max_crown_def), "bump_f": int(bump_f), "max_env_bump": int(max_env_bump), "max_diam_def": int(max_diam_def), "bump_e": int(bump_e)},
        "bc_Z": [int(v) for v in bc_Z],
        "n_crowns_checked": len(crown_keys),
        "n_diams_checked": len(diam_keys),
        "n_tiles_checked": len(tiles),
        "tot_wheels_checked": {str(k): int(v) for k, v in tot_wheels.items()},
        "dead_wheels_by_d": {str(k): int(v) for k, v in dead_wheels.items()},
        "wall_seconds": time.time() - t0,
    }
    with open(args.out_json, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"Saved {args.out_npz} and {args.out_json}", flush=True)
    if not strict_neg:
        sys.exit(2)


if __name__ == "__main__":
    main()
