#!/usr/bin/env python3
"""
Phase 11: Zero-Trust Strict-Closure Quintuple-Coupled + Double-2-Ball Discharging LP:
  - Zero-archive surviving 2-ball universe: post_phase11_alive.txt (144,479 tiles, LEAKED_non_p10 == 0!)
  - Standalone dred_exact certified crown15 (dead_49k_crown15_p8.txt: 539/539 certified)
  - Standalone dred_exact certified diamond12 (dead_41k_diamond12_p11.txt: 2,458/2,458 certified)
  - Standalone dred_exact certified 1-step DAG edges (phase10_dead_dag_edges_by_mid.json: 23,883)
  - Standalone dred_exact certified 2-step wedges (phase10_dead_wedge2.txt: 189)
  - Selective 1-Ring Wheel Lifts: ALL d=5 (1,496), active d=6 (~1,191), active d=7 (~1,187 incl. B7=22394 & C7=161673!)
  - NEW Exact 4-Variable, 3-Inequality Double-2-Ball E_BC Rule forbidding (B7=22394 <-> C7=161673)
    certified by standalone dred_exact r=13, m=12 Pure-D killer t57_5 + zero-chord I6C proof!
  - Bounded t >= t_min (default -0.01) so dual infeasibility produces a clean finite strictly negative primal certificate!

Summing over all V vertices of ANY finite {5,6,7} I6C sphere avoiding the 2,893 verified r<=14 Pure-D configs proves:
  12 <= t* * V.
Achieving t* < 0 (and certifying in exact Z integer arithmetic with 0 floats) proves:
  NO finite {5,6,7} I6C planar triangulation avoids the 2,893 r<=14 Pure-D configs!
"""
import argparse, json, os, random, sys, time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"
sys.path.insert(0, BASE)
from phase3_crown12_converge_and_audit import audit_ac_on_support
from phase7_5wheel_bellman_ford_ipm import build_bf_block
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, mir_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_w8, canon_d12,
    max_5w_dp_all,
)
from phase9B_d6_wheel_lift_lp import build_bf6_block, max_6w_dp_one, max_6w_dp_all
from phase10_quintuple_wheel_lift_lp import (
    apply_wedge2_splitting, build_bf7_block, max_7w_dp_one, max_7w_dp_all,
)

# Exact mirror-closed, disjoint Double-2-Ball dart classes for B7 (22394) <-> C7 (161673)
B7_MID = 22394   # d=7, w=5757777, s=5555755 (spokes 3 & 6 are in E_BC)
C7_MID = 161673  # d=7, w=5575577, s=5775777 (spokes 5 & 6 are in rev_E_BC)
E_BC = frozenset({
    (7, 7, 5, 7, 5, 5, 7, 7, 5, 0),
    (7, 7, 7, 5, 5, 5, 7, 7, 0, 5),
})
REV_E_BC = frozenset({rev_edge10(e) for e in E_BC})
assert E_BC.isdisjoint(REV_E_BC), "E_BC and REV_E_BC must be disjoint!"

# Canonical dihedral 2-ball key for matching real triangulation vertices to (B7, C7)
def canon_dihedral_ws(w, s):
    d = len(w)
    best = None
    wm = (w[0],) + w[1:][::-1]
    sm = s[::-1]
    for ww, ss in ((w, s), (wm, sm)):
        for k in range(d):
            cand = (ww[k:] + ww[:k], ss[k:] + ss[:k])
            if best is None or cand < best:
                best = cand
    return best

B7_CANON = canon_dihedral_ws((5, 7, 5, 7, 7, 7, 7), (5, 5, 5, 5, 7, 5, 5))
C7_CANON = canon_dihedral_ws((5, 5, 7, 5, 5, 7, 7), (5, 7, 7, 5, 7, 7, 7))


def count_bc_darts(d, w, s):
    """Mirror-invariant count (k_L, k_R) of darts in E_BC and REV_E_BC."""
    if d != 7:
        return 0, 0
    kL = 0
    kR = 0
    for i in range(7):
        e = edge10(7, w, s, i)
        if e in E_BC:
            kL += 1
        elif e in REV_E_BC:
            kR += 1
    return kL, kR


def run_unit_tests():
    print("=== RUNNING PHASE 11 STRICT-CLOSURE UNIT TESTS ===", flush=True)
    rng = random.Random(2026120311)

    # --- UNIT TEST 1: Real-graph zero-double-counting INCLUDING the 4-var E_BC Double-2-Ball rule! ---
    tri_files = [
        "ZERO_DEAD_SYM_G3_2_I.tri",
        "ZERO_DEAD_SYM_G3_2_T.tri",
        "ZERO_DEAD_SYM_G5_0_T.tri",
        "ZERO_DEAD_torus_8x8.tri",
    ]
    for fname in tri_files:
        path = os.path.join(BASE, fname)
        lines = [ln.strip() for ln in open(path) if ln.strip() and not ln.strip().startswith("#")]
        V = int(lines[0].split()[0])
        ft = list(map(int, lines[1].split()))
        off = 2 if (len(ft) == ft[1] + 2 and ft[0] == 0) else 1
        rot = [list(map(int, lines[1 + u].split()))[off:] for u in range(V)]
        pos = [{nb: idx for idx, nb in enumerate(rot[u])} for u in range(V)]
        deg = [len(rot[u]) for u in range(V)]

        twoballs = []
        for u in range(V):
            d = deg[u]; ru = rot[u]
            w = tuple(deg[nb] for nb in ru)
            sv = []
            for i in range(d):
                a, b = ru[i], ru[(i + 1) % d]; ia = pos[a][b]
                c1, c2 = rot[a][(ia + 1) % deg[a]], rot[a][(ia - 1) % deg[a]]
                sv.append(c1 if c1 != u else c2)
            s = tuple(deg[x] for x in sv)
            twoballs.append((d, w, s, ru, sv, canon_dihedral_ws(w, s)))

        def true_c15(u, i):
            d, w, s, ru, _, _ = twoballs[u]
            v, x = ru[i], ru[(i + 1) % d]
            c12_u = corner12(d, w, s, i)
            dv, wv, sv_d, rv, _, _ = twoballs[v]; iv_x = pos[v][x]
            if rv[(iv_x + 1) % dv] == u:
                c12_v = corner12(dv, wv, sv_d, iv_x)
            else:
                rv_m = [rv[0]] + rv[1:][::-1]; wv_m = (wv[0],) + wv[1:][::-1]; sv_m = sv_d[::-1]
                c12_v = corner12(dv, wv_m, sv_m, rv_m.index(x))
            a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = c12_u
            return (a, b, c_, p, q, r, t0_, t1_, c12_v[6], c12_v[7], t4_, t5_, zp, c12_v[10], zr)

        S_types = {}
        p_split = {6: set(), 7: set()}
        for dd in (6, 7):
            tps = sorted({(twoballs[u][1], twoballs[u][2]) for u in range(V) if deg[u] == dd})
            S_types[dd] = set(tps[::2])
            for u in range(V):
                if deg[u] == dd and (twoballs[u][1], twoballs[u][2]) in S_types[dd]:
                    for i in range(dd): p_split[dd].add(canon_p12(corner12(dd, twoballs[u][1], twoballs[u][2], i)))

        aw = {5: defaultdict(lambda: rng.uniform(-2, 2)), 6: defaultdict(lambda: rng.uniform(-2, 2)), 7: defaultdict(lambda: rng.uniform(-2, 2))}
        psi_w = defaultdict(lambda: rng.uniform(-2, 2))
        phi_w = defaultdict(lambda: rng.uniform(-2, 2))
        om_w = defaultdict(lambda: rng.uniform(-2, 2))
        psi_env = {6: defaultdict(lambda: -1e18), 7: defaultdict(lambda: -1e18)}
        eL_s, eL_o = rng.uniform(-2, 2), rng.uniform(-2, 2)
        eR_s, eR_o = rng.uniform(-2, 2), rng.uniform(-2, 2)

        seen_f = set(); f_sum = 0.0
        for u in range(V):
            d, w, s, ru, _, _ = twoballs[u]
            for i in range(d):
                fkey = tuple(sorted((u, ru[i], ru[(i + 1) % d])))
                if fkey in seen_f: continue
                seen_f.add(fkey)
                C = true_c15(u, i)
                for cr in (C, rot_c15(C), rot_c15(rot_c15(C))):
                    a = cr[0]
                    pk = canon_p12((cr[0],cr[1],cr[2],cr[3],cr[4],cr[5],cr[6],cr[7],cr[10],cr[11],cr[12],cr[14]))
                    if a == 5:
                        f_sum += aw[5][canon_root_c15(cr)]
                    elif pk in p_split[a]:
                        val = aw[a][canon_root_c15(cr)]
                        f_sum += val
                        if val > psi_env[a][pk]: psi_env[a][pk] = val
                    else:
                        f_sum += psi_w[pk]

        seen_e = set(); e_sum = 0.0; bc_e_sum = 0.0; n_bc_edges = 0
        for u in range(V):
            d, w, s, ru, _, cu_can = twoballs[u]
            for i in range(d):
                v = ru[i]; ekey = (u, v) if u < v else (v, u)
                if ekey in seen_e: continue
                seen_e.add(ekey)
                s10_u = spoke10(d, w, s, i)
                dv, wv, sv_d, rv, _, cv_can = twoballs[v]; iv_u = pos[v][u]
                if rv[(iv_u - 1) % dv] == ru[(i + 1) % d]:
                    s10_v = spoke10(dv, wv, sv_d, iv_u)
                    e10_v = edge10(dv, wv, sv_d, iv_u)
                else:
                    rv_m = [rv[0]] + rv[1:][::-1]; wv_m = (wv[0],) + wv[1:][::-1]; sv_m = sv_d[::-1]
                    iv_m = rv_m.index(u)
                    s10_v = spoke10(dv, wv_m, sv_m, iv_m)
                    e10_v = edge10(dv, wv_m, sv_m, iv_m)
                u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = s10_u
                wp8 = (p_, v_, u_, t1, x_, t0_, s10_v[9], fpu)
                wx8 = (x_, u_, v_, r, p_, q, fxu, s10_v[8])
                e_sum += phi_w[canon_s10(s10_u)] + phi_w[canon_s10(s10_v)] + om_w[canon_w8(wp8)] + om_w[canon_w8(wx8)]

                e10_u = edge10(d, w, s, i)
                if e10_u in E_BC:
                    assert e10_v in REV_E_BC
                    bc_e_sum += (eL_s if cu_can == B7_CANON else eL_o) + (eR_s if cv_can == C7_CANON else eR_o)
                    n_bc_edges += 1
                elif e10_u in REV_E_BC:
                    assert e10_v in E_BC
                    bc_e_sum += (eL_s if cv_can == B7_CANON else eL_o) + (eR_s if cu_can == C7_CANON else eR_o)
                    n_bc_edges += 1

        v_exact = 0.0; v_upper = 0.0; bc_v_sum = 0.0
        for u in range(V):
            d, w, s, ru, _, cu_can = twoballs[u]
            kL, kR = count_bc_darts(d, w, s)
            bc_u = kL * (eL_s if cu_can == B7_CANON else eL_o) + kR * (eR_s if cu_can == C7_CANON else eR_o)
            bc_v_sum += bc_u; v_exact += bc_u; v_upper += bc_u
            for i in range(d):
                C = true_c15(u, i); pk = canon_p12(corner12(d, w, s, i))
                if d == 5 or (w, s) in S_types[d]:
                    val = aw[d][canon_root_c15(C)]
                    v_exact += val; v_upper += val
                elif pk in p_split[d]:
                    v_exact += aw[d][canon_root_c15(C)]; v_upper += psi_env[d][pk]
                else:
                    v_exact += psi_w[pk]; v_upper += psi_w[pk]
                de = phi_w[canon_s10(spoke10(d, w, s, i))] + om_w[canon_w8(wing8(d, w, s, i))]
                v_exact += de; v_upper += de

        err = abs(v_exact - (f_sum + e_sum + bc_e_sum))
        bc_err = abs(bc_v_sum - bc_e_sum)
        gap = v_upper - v_exact
        assert err < 1e-11 and bc_err < 1e-11 and gap >= -1e-11
        print(f"  [PASS REAL GRAPH + E_BC] {fname:26s}: V={V:3d}, bc_edges={n_bc_edges:3d}, |v-(f+e+bc)|={err:.2e}, |bc_v-bc_e|={bc_err:.2e}", flush=True)

    # --- UNIT TEST 2: Verify E_BC hits B7<->C7 on real embedded T_{5,7} patch AND exact dart-edge bijection! ---
    lines = [ln.strip() for ln in open(f"{BASE}/t_57_patch.txt") if ln.strip() and not ln.strip().startswith("#")]
    V_p = int(lines[0].split()[0])
    rot_p = {}; deg_p = {}
    for u in range(V_p):
        toks = list(map(int, lines[1 + u].split()))
        deg_p[u] = toks[2]; rot_p[u] = toks[3:]
    # Interior vertices whose full 2-ball is complete inside the patch
    full1 = {u for u in range(V_p) if -1 not in rot_p[u]}
    interior = [u for u in full1 if all(nb in full1 for nb in rot_p[u])]
    tb_p = {}
    for u in interior:
        d = deg_p[u]; ru = rot_p[u]
        w = tuple(deg_p[nb] for nb in ru)
        sv = []
        for i in range(d):
            a, b = ru[i], ru[(i + 1) % d]
            ia = rot_p[a].index(b); da = deg_p[a]
            c1, c2 = rot_p[a][(ia + 1) % da], rot_p[a][(ia - 1) % da]
            sv.append(c1 if c1 != u else c2)
        s = tuple(deg_p[x] for x in sv)
        tb_p[u] = (d, w, s, ru, canon_dihedral_ws(w, s))
    bc_hit_pairs = 0; bc_e_int = 0.0; bc_v_int = 0.0
    for u in interior:
        d, w, s, ru, cu_can = tb_p[u]
        for i in range(d):
            v = ru[i]
            if v not in tb_p: continue
            dv, wv, sv_d, rv, cv_can = tb_p[v]
            e10_u = edge10(d, w, s, i)
            iv_u = rv.index(u)
            if rv[(iv_u - 1) % dv] == ru[(i + 1) % d]:
                e10_v = edge10(dv, wv, sv_d, iv_u)
            else:
                rv_m = [rv[0]] + rv[1:][::-1]; wv_m = (wv[0],) + wv[1:][::-1]; sv_m = sv_d[::-1]
                e10_v = edge10(dv, wv_m, sv_m, rv_m.index(u))
            if e10_u in E_BC:
                assert e10_v in REV_E_BC, f"Expected rev_E_BC on opposite dart of ({u},{v})!"
                bc_v_int += (eL_s if cu_can == B7_CANON else eL_o)
                bc_e_int += (eL_s if cu_can == B7_CANON else eL_o) + (eR_s if cv_can == C7_CANON else eR_o)
                if cu_can == B7_CANON and cv_can == C7_CANON:
                    bc_hit_pairs += 1
            elif e10_u in REV_E_BC:
                assert e10_v in E_BC, f"Expected E_BC on opposite dart of ({u},{v})!"
                bc_v_int += (eR_s if cu_can == C7_CANON else eR_o)
    assert bc_hit_pairs > 0 and abs(bc_v_int - bc_e_int) < 1e-11
    print(f"  [PASS T_{{5,7}} E_BC MATCH & BIJECTION] t_57_patch.txt (V={V_p}, interior={len(interior)}): {bc_hit_pairs} B7->C7 E_BC edges, |bc_v-bc_e|={abs(bc_v_int-bc_e_int):.2e}!", flush=True)
    print("=== ALL PHASE 11 UNIT TESTS PASSED 100%! ===\n", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--test-only", action="store_true")
    ap.add_argument("--skip-tests", action="store_true")
    ap.add_argument("--row-cap-6", type=int, default=1100)
    ap.add_argument("--row-cap-7", type=int, default=1500)
    ap.add_argument("--t-min", type=float, default=None, help="Optional lower bound on t (None = free, bounded below by bc_bound via T_{5,7} duality!)")
    ap.add_argument("--var-bound", type=float, default=None, help="Optional [-B, B] bound on discharging vars (None = free like Phase 10!)")
    ap.add_argument("--bc-bound", type=float, default=2.0, help="Exact [-B_bc, B_bc] bound on ONLY the 4 E_BC vars (guarantees finite t* in [-B_bc, 0) with 0 extra box rows!)")
    ap.add_argument("--ipm-tol", type=float, default=1e-6, help="HiGHS IPX optimality tolerance")
    ap.add_argument("--out-prefix", type=str, default="phase11_strict_closure")
    args = ap.parse_args()

    if not args.skip_tests:
        run_unit_tests()
        if args.test_only:
            return

    t0 = time.time()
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

    d8 = json.load(open(f"{BASE}/phase8_unified_c15_d12_5wheel_verified.json"))
    d9 = json.load(open(f"{BASE}/phase9B_d6_wheel_lift_verified.json"))
    t5_list = d9["tight_5w"]; t6_list = d9["tight_6w"]
    forb_wedge2_by_mid = defaultdict(list)
    for ln in open(f"{BASE}/phase10_dead_wedge2.txt"):
        p = list(map(int, ln.split()))
        if not p: continue
        wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
        mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
        forb_wedge2_by_mid[mid_w].append((km, (a0, b0), (a1, b1), (a2, b2)))

    # Candidate S6 & S7 (same as Phase 10, PLUS force-including C7=161673, B7=22394, d6_14706, d7_146980!)
    act_d6_w = {14706: 1e-6}
    for t in d8["dual_support"]:
        if t["d"] == 6 and t["weight"] > 1e-7: act_d6_w[t["mid"]] = max(act_d6_w.get(t["mid"], 0.0), t["weight"])
    for t in d9["dual_support"]:
        if t["d"] == 6 and t["weight"] > 1e-7: act_d6_w[t["mid"]] = max(act_d6_w.get(t["mid"], 0.0), t["weight"])
    p9_d7_w = {t["mid"]: t["weight"] for t in d9["dual_support"] if t["d"] == 7 and t["weight"] > 1e-7}
    for force_m in (B7_MID, C7_MID, 146980):
        if force_m not in p9_d7_w:
            p9_d7_w[force_m] = 1e-6

    # Parse ALL 144,479 zero-archive surviving 2-balls!
    d5_tiles = []; d6_tiles_all = []; d7_tiles_all = []
    trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    c12_set = set(); s10_set = set(); s10_id = {}; w8_set = set(); w8_id = {}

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
        ts_l, tw_l, p12_l = [], [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_set.add(c); c12_set.add(mc)
            p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_set.add(s10); s10_set.add(ms10)
            sb = s10 if s10 <= ms10 else ms10
            sid = s10_id.get(sb)
            if sid is None: sid = len(s10_id); s10_id[sb] = sid
            ts_l.append(sid)
            w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
            w8_set.add(w8); w8_set.add(mw8)
            wb = w8 if w8 <= mw8 else mw8
            wid = w8_id.get(wb)
            if wid is None: wid = len(w8_id); w8_id[wb] = wid
            tw_l.append(wid)
        kL, kR = count_bc_darts(d, w, s)
        if d == 5: d5_tiles.append((mid, w, s, p[2], p[3], ts_l, tw_l, kL, kR))
        elif d == 6: d6_tiles_all.append((mid, w, s, p[2], p[3], p12_l, ts_l, tw_l, kL, kR))
        else: d7_tiles_all.append((mid, w, s, p[2], p[3], p12_l, ts_l, tw_l, kL, kR))

    def build_pruned_dag(mid, d, w, s):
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
                    sec_ak[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec_ak[i].keys()) for i in range(d)]
        if any(len(x) == 0 for x in st_l): return None
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(d)]
        ak_list = [[sec_ak[i][st] for st in st_l[i]] for i in range(d)]
        adj = [[[] for _ in range(len(st_l[(i-1)%d]))] for i in range(d)]
        for i in range(d):
            for si, so in layers[i]:
                pi = st_id[(i-1)%d].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        fw = forb_wedge2_by_mid.get(mid)
        if fw:
            ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
        ncyc = 0
        for slast in range(len(st_l[d-1])):
            dp = np.zeros(len(st_l[0]), dtype=np.int64)
            for n0 in adj[0][slast]: dp[n0] += 1
            for i in range(1, d):
                ndp = np.zeros(len(st_l[i]), dtype=np.int64)
                for pk in range(len(dp)):
                    if dp[pk]:
                        for nk in adj[i][pk]: ndp[nk] += dp[pk]
                dp = ndp
            ncyc += int(dp[slast])
        if ncyc == 0: return None
        return st_l, ak_list, adj, ncyc

    S6_mids = set(); d6_dags = {}; n_d6_dead = 0
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l, kL, kR in d6_tiles_all:
        if mid not in act_d6_w: continue
        dag = build_pruned_dag(mid, 6, w, s)
        if dag is None: n_d6_dead += 1; continue
        st_l, ak_list, adj, ncyc = dag
        tmp_id = {}
        tmp_ac = [[tmp_id.setdefault(ak, len(tmp_id)) for ak in row] for row in ak_list]
        _, rows_tmp = build_bf6_block(tmp_ac, adj)
        if len(rows_tmp) <= args.row_cap_6 or mid == 14706:
            S6_mids.add(mid)
            d6_dags[mid] = (st_l, ak_list, adj, ncyc)

    S7_mids = set(); d7_dags = {}; n_d7_dead = 0
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l, kL, kR in d7_tiles_all:
        if mid not in p9_d7_w: continue
        dag = build_pruned_dag(mid, 7, w, s)
        if dag is None: n_d7_dead += 1; continue
        st_l, ak_list, adj, ncyc = dag
        tmp_id = {}
        tmp_ac = [[tmp_id.setdefault(ak, len(tmp_id)) for ak in row] for row in ak_list]
        _, rows_tmp = build_bf7_block(tmp_ac, adj)
        if len(rows_tmp) <= args.row_cap_7 or mid in (B7_MID, C7_MID, 146980):
            if mid in (B7_MID, C7_MID, 146980):
                print(f"  [Force-S7] mid={mid} ({ws}/{ss}): BF7 rows={len(rows_tmp)}, ncyc={ncyc}", flush=True)
            S7_mids.add(mid)
            d7_dags[mid] = (st_l, ak_list, adj, ncyc)

    p6_split = set(); p6_non = set()
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l, kL, kR in d6_tiles_all:
        (p6_split if mid in S6_mids else p6_non).update(p12_l)
    p6_env_needed = p6_split & p6_non

    p7_split = set(); p7_non = set()
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l, kL, kR in d7_tiles_all:
        (p7_split if mid in S7_mids else p7_non).update(p12_l)
    p7_env_needed = p7_split & p7_non

    psi_id = {}
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l, kL, kR in d6_tiles_all:
        if mid not in S6_mids:
            for pk in p12_l:
                if pk not in psi_id: psi_id[pk] = len(psi_id)
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l, kL, kR in d7_tiles_all:
        if mid not in S7_mids:
            for pk in p12_l:
                if pk not in psi_id: psi_id[pk] = len(psi_id)

    alpha5_id = {}; alpha6_id = {}; alpha7_id = {}
    a6_to_p12 = {}; a7_to_p12 = {}
    crown_rows = []
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        a5l = []; a6l = []; a7l = []; pl = []; ok = True
        for cr in (r0, r1, r2):
            a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = cr
            c12_v = (a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr)
            if c12_v not in c12_set: ok = False; break
            if a == 5:
                ak = canon_root_c15(cr)
                a5l.append(alpha5_id.setdefault(ak, len(alpha5_id)))
            elif a == 6:
                pk = canon_p12(c12_v)
                if pk in p6_split:
                    ak = canon_root_c15(cr)
                    aid = alpha6_id.get(ak)
                    if aid is None: aid = len(alpha6_id); alpha6_id[ak] = aid; a6_to_p12[aid] = pk
                    a6l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
            else:
                pk = canon_p12(c12_v)
                if pk in p7_split:
                    ak = canon_root_c15(cr)
                    aid = alpha7_id.get(ak)
                    if aid is None: aid = len(alpha7_id); alpha7_id[ak] = aid; a7_to_p12[aid] = pk
                    a7l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
        if ok:
            crown_rows.append((a5l, a6l, a7l, pl))

    env6_rows = [(aid, psi_id[pk]) for aid, pk in a6_to_p12.items() if pk in p6_env_needed]
    env7_rows = [(aid, psi_id[pk]) for aid, pk in a7_to_p12.items() if pk in p7_env_needed]

    by_e8_v = defaultdict(list)
    for sv10 in s10_set: by_e8_v[sv10[:8]].append((sv10[8], sv10[9]))
    diam_set = set()
    for su10 in s10_set:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = s10_id[canon_s10(su10)]
        for fxv, fpv in by_e8_v.get(rev_e8, ()):
            wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
            if wp8 not in w8_set: continue
            wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
            if wx8 not in w8_set: continue
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12_set: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            wb1 = w8_id[canon_w8(wp8)]; wb2 = w8_id[canon_w8(wx8)]
            diam_set.add(((sb1, sb2) if sb1 <= sb2 else (sb2, sb1), (wb1, wb2) if wb1 <= wb2 else (wb2, wb1)))
    diam_list = sorted(diam_set)

    d5_meta = []; bf5_blocks = []; tot_5w = 0; n_d5_dead = 0
    for mid, w, s, ws, ss, ts_l, tw_l, kL, kR in d5_tiles:
        dag = build_pruned_dag(mid, 5, w, s)
        if dag is None: n_d5_dead += 1; continue
        st_l, ak_list, adj, ncyc = dag
        if any(any(ak not in alpha5_id for ak in row) for row in ak_list):
            keep = [[k for k, ak in enumerate(row) if ak in alpha5_id] for row in ak_list]
            if any(not k for k in keep): n_d5_dead += 1; continue
            mp = [{old: new for new, old in enumerate(keep[i])} for i in range(5)]
            st_l = [[st_l[i][old] for old in keep[i]] for i in range(5)]
            ak_list = [[ak_list[i][old] for old in keep[i]] for i in range(5)]
            adj = [[[mp[i][nk] for nk in adj[i][old] if nk in mp[i]] for old in keep[(i-1)%5]] for i in range(5)]
        acols5 = [[alpha5_id[ak] for ak in row] for row in ak_list]
        nv, rows_bf = build_bf_block(acols5, adj)
        if not rows_bf: n_d5_dead += 1; continue
        tot_5w += ncyc
        d5_meta.append((mid, ws, ss, acols5, adj, ts_l, tw_l, st_l, kL, kR))
        bf5_blocks.append((nv, rows_bf))

    d6_meta = []; bf6_blocks = []; tot_6w = 0
    d7_meta = []; bf7_blocks = []; tot_7w = 0
    nonlifted_rows = []
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l, kL, kR in d6_tiles_all:
        if mid in d6_dags:
            st_l, ak_list, adj, ncyc = d6_dags[mid]
            acols6 = [[alpha6_id[ak] for ak in row] for row in ak_list]
            d6_meta.append((mid, ws, ss, acols6, adj, ts_l, tw_l, st_l, kL, kR))
            bf6_blocks.append(build_bf6_block(acols6, adj))
            tot_6w += ncyc
        else:
            nonlifted_rows.append((mid, 6, ws, ss, [psi_id[pk] for pk in p12_l], ts_l, tw_l, kL, kR))
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l, kL, kR in d7_tiles_all:
        if mid in d7_dags:
            st_l, ak_list, adj, ncyc = d7_dags[mid]
            acols7 = [[alpha7_id[ak] for ak in row] for row in ak_list]
            d7_meta.append((mid, ws, ss, acols7, adj, ts_l, tw_l, st_l, kL, kR))
            bf7_blocks.append(build_bf7_block(acols7, adj))
            tot_7w += ncyc
        else:
            nonlifted_rows.append((mid, 7, ws, ss, [psi_id[pk] for pk in p12_l], ts_l, tw_l, kL, kR))

    na5 = len(alpha5_id); na6 = len(alpha6_id); na7 = len(alpha7_id); npsi = len(psi_id)
    ns = len(s10_id); nw = len(w8_id)
    nc = len(crown_rows); ne6 = len(env6_rows); ne7 = len(env7_rows); nd = len(diam_list)
    n67 = len(nonlifted_rows); n5 = len(d5_meta); n6 = len(d6_meta); n7 = len(d7_meta)
    bf5_v = sum(b[0] for b in bf5_blocks); bf5_r = sum(len(b[1]) for b in bf5_blocks)
    bf6_v = sum(b[0] for b in bf6_blocks); bf6_r = sum(len(b[1]) for b in bf6_blocks)
    bf7_v = sum(b[0] for b in bf7_blocks); bf7_r = sum(len(b[1]) for b in bf7_blocks)

    print(
        f"Phase 11 Strict-Closure Zero-Archive Instance [{time.time()-t0:.1f}s]:\n"
        f"  Base vars: a5={na5:,}, a6={na6:,}, a7={na7:,}, psi={npsi:,}, phi={ns:,}, om={nw:,}, bc=4, u5={n5:,}, u6={n6:,}, u7={n7:,}\n"
        f"  Fixed rows: crowns={nc:,}, env6={ne6:,}, env7={ne7:,}, diams={nd:,}, bc=3, nonlifted={n67:,}, u_coupl={n5+n6+n7:,}\n"
        f"  BF5 (ALL {n5} d=5 tiles, {tot_5w:,} 5-W, dead={n_d5_dead}): vars={bf5_v:,}, rows={bf5_r:,}\n"
        f"  BF6 ({n6} d=6 tiles, {tot_6w:,} 6-W, dead={n_d6_dead}): vars={bf6_v:,}, rows={bf6_r:,}\n"
        f"  BF7 ({n7} d=7 tiles [incl. B7={B7_MID in S7_mids}, C7={C7_MID in S7_mids}], {tot_7w:,} 7-W, dead={n_d7_dead}): vars={bf7_v:,}, rows={bf7_r:,}",
        flush=True
    )

    # Column layout: 0=t, a5, a6, a7, psi, phi, om, bc[0..3], u5, u6, u7, BF5, BF6, BF7
    off_a6 = 1 + na5
    off_a7 = off_a6 + na6
    off_p  = off_a7 + na7
    off_s  = off_p + npsi
    off_w  = off_s + ns
    off_bc = off_w + nw   # [0]=eL_star, [1]=eL_oth, [2]=eR_star, [3]=eR_oth
    off_u5 = off_bc + 4
    off_u6 = off_u5 + n5
    off_u7 = off_u6 + n6
    base_nvars = off_u7 + n7
    nvars = base_nvars + bf5_v + bf6_v + bf7_v

    Ci, Cj, Cv = [], [], []
    for ci, (a5l, a6l, a7l, pl) in enumerate(crown_rows):
        acc = {}
        for a in a5l: acc[1 + a] = acc.get(1 + a, 0.0) - 1.0
        for a in a6l: acc[off_a6 + a] = acc.get(off_a6 + a, 0.0) - 1.0
        for a in a7l: acc[off_a7 + a] = acc.get(off_a7 + a, 0.0) - 1.0
        for p in pl:  acc[off_p + p]  = acc.get(off_p + p, 0.0)  - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)

    E6i, E6j, E6v = [], [], []
    for ei, (aid, pid) in enumerate(env6_rows):
        E6i.extend((ei, ei)); E6j.extend((off_a6 + aid, off_p + pid)); E6v.extend((1.0, -1.0))

    E7i, E7j, E7v = [], [], []
    for ei, (aid, pid) in enumerate(env7_rows):
        E7i.extend((ei, ei)); E7j.extend((off_a7 + aid, off_p + pid)); E7v.extend((1.0, -1.0))

    Di, Dj, Dv = [], [], []
    for di, ((sb1, sb2), (wb1, wb2)) in enumerate(diam_list):
        acc = {}
        for col in (off_s + sb1, off_s + sb2, off_w + wb1, off_w + wb2):
            acc[col] = acc.get(col, 0.0) - 1.0
        for col, val in acc.items(): Di.append(di); Dj.append(col); Dv.append(val)

    # 3 exact Double-2-Ball E_BC inequalities: -(eL + eR) <= 0 for all allowed pairs != (B7, C7)!
    BCi = [0, 0, 1, 1, 2, 2]
    BCj = [off_bc + 0, off_bc + 3, off_bc + 1, off_bc + 2, off_bc + 1, off_bc + 3]
    BCv = [-1.0, -1.0, -1.0, -1.0, -1.0, -1.0]
    A_bc = coo_matrix((BCv, (BCi, BCj)), shape=(3, nvars)).tocsr()

    def add_bc_terms(acc, mid, kL, kR):
        if kL:
            colL = off_bc + (0 if mid == B7_MID else 1)
            acc[colL] = acc.get(colL, 0.0) + float(kL)
        if kR:
            colR = off_bc + (2 if mid == C7_MID else 3)
            acc[colR] = acc.get(colR, 0.0) + float(kR)

    Ti, Tj, Tv = [], [], []
    b_d67 = np.empty(n67, dtype=np.float64)
    for ri, (mid, d, ws, ss, pl, sl, wl, kL, kR) in enumerate(nonlifted_rows):
        acc = {0: -1.0}
        for p in pl: acc[off_p + p] = acc.get(off_p + p, 0.0) + 1.0
        for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        for w in wl: acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
        add_bc_terms(acc, mid, kL, kR)
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        b_d67[ri] = -(6.0 - d)

    def build_u_coupl(meta, off_u):
        Ui, Uj, Uv = [], [], []
        for u, item in enumerate(meta):
            mid = item[0]; sl, wl = item[5], item[6]; kL, kR = item[8], item[9]
            acc = {0: -1.0, off_u + u: 1.0}
            for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
            for w in wl: acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
            add_bc_terms(acc, mid, kL, kR)
            for col, val in acc.items(): Ui.append(u); Uj.append(col); Uv.append(val)
        return coo_matrix((Uv, (Ui, Uj)), shape=(len(meta), nvars)).tocsr()

    A_u5 = build_u_coupl(d5_meta, off_u5)
    A_u6 = build_u_coupl(d6_meta, off_u6)
    A_u7 = build_u_coupl(d7_meta, off_u7)

    cur_col = base_nvars
    def build_bf_mat(blocks, off_u, off_al):
        nonlocal cur_col
        Bi, Bj, Bv, Bb = [], [], [], []
        br = 0
        for u, (n_lv, rows_bf) in enumerate(blocks):
            for terms, rhs, _ in rows_bf:
                acc = {}
                for kind, idx, coef in terms:
                    col = (off_u + u) if kind == 0 else ((off_al + idx) if kind == 1 else (cur_col + idx))
                    acc[col] = acc.get(col, 0.0) + coef
                for col, val in acc.items():
                    if abs(val) > 1e-15: Bi.append(br); Bj.append(col); Bv.append(val)
                Bb.append(rhs); br += 1
            cur_col += n_lv
        return coo_matrix((Bv, (Bi, Bj)), shape=(br, nvars)).tocsr(), np.array(Bb, dtype=np.float64)

    A_b5, b_b5 = build_bf_mat(bf5_blocks, off_u5, 1)
    A_b6, b_b6 = build_bf_mat(bf6_blocks, off_u6, off_a6)
    A_b7, b_b7 = build_bf_mat(bf7_blocks, off_u7, off_a7)
    assert cur_col == nvars

    A_c  = coo_matrix((Cv,  (Ci,  Cj)),  shape=(nc,  nvars)).tocsr()
    A_e6 = coo_matrix((E6v, (E6i, E6j)), shape=(ne6, nvars)).tocsr()
    A_e7 = coo_matrix((E7v, (E7i, E7j)), shape=(ne7, nvars)).tocsr()
    A_d  = coo_matrix((Dv,  (Di,  Dj)),  shape=(nd,  nvars)).tocsr()
    A_t  = coo_matrix((Tv,  (Ti,  Tj)),  shape=(n67, nvars)).tocsr()

    A = vstack([A_c, A_e6, A_e7, A_d, A_bc, A_t, A_u5, A_u6, A_u7, A_b5, A_b6, A_b7], format="csc")
    b = np.concatenate([
        np.zeros(nc), np.zeros(ne6), np.zeros(ne7), np.zeros(nd), np.zeros(3), b_d67,
        np.zeros(n5), np.zeros(n6), np.zeros(n7),
        b_b5, b_b6, b_b7,
    ])
    c_obj = np.zeros(nvars); c_obj[0] = 1.0

    # Exact duality-bounded setup: ONLY the 4 E_BC vars bounded in [-bc_bound, bc_bound];
    # ALL other 244,977 vars (incl. t) FREE (None, None) exactly like Phase 10 (45 iters, 4.44e-16 viol)!
    b_t = (args.t_min, None)
    b_dis = (-args.var_bound, args.var_bound) if args.var_bound is not None else (None, None)
    b_bc = (-args.bc_bound, args.bc_bound) if args.bc_bound is not None else (None, None)
    bounds = [b_t] + [b_dis] * (off_bc - 1) + [b_bc] * 4 + [(None, None)] * (nvars - off_u5)

    print(f"\n[ONE-SHOT PHASE 11 STRICT-CLOSURE LP] shape={A.shape}, nnz={A.nnz:,}, t_min={args.t_min}, var_bound={args.var_bound}, bc_bound=+-{args.bc_bound}, ipm_tol={args.ipm_tol} — solving highs-ipm...", flush=True)
    ts = time.time()
    res = linprog(
        c_obj, A_ub=A, b_ub=b, bounds=bounds, method="highs-ipm",
        options={
            "run_crossover": False,
            "ipm_optimality_tolerance": args.ipm_tol,
            "dual_feasibility_tolerance": 1e-5,
            "primal_feasibility_tolerance": 1e-6,
            "disp": True,
        }
    )
    dt_lp = time.time() - ts
    print(f"HiGHS finished in {dt_lp:.1f}s | status={res.status} | msg={res.message}", flush=True)
    assert res.x is not None, f"Solve failed: {res.message}"

    x = res.x
    t_val   = float(x[0])
    al5_val = x[1:off_a6]; al6_val = x[off_a6:off_a7]; al7_val = x[off_a7:off_p]
    psi_val = x[off_p:off_s]; phi_val = x[off_s:off_w]; om_val = x[off_w:off_bc]
    bc_val  = x[off_bc:off_u5]
    u5_val  = x[off_u5:off_u6]; u6_val = x[off_u6:off_u7]; u7_val = x[off_u7:base_nvars]

    vc  = float((A_c  @ x).max())
    ve6 = float((A_e6 @ x).max()) if ne6 > 0 else 0.0
    ve7 = float((A_e7 @ x).max()) if ne7 > 0 else 0.0
    vd  = float((A_d  @ x).max())
    vbc = float((A_bc @ x).max())
    v67 = float((A_t  @ x - b_d67).max())
    vu5 = float((A_u5 @ x).max())
    vu6 = float((A_u6 @ x).max())
    vu7 = float((A_u7 @ x).max())

    v5w, viol5, _ = max_5w_dp_all(al5_val, u5_val, [item[:7] for item in d5_meta])
    v6w, viol6, best6_cycs = max_6w_dp_all(al6_val, u6_val, [item[:8] for item in d6_meta])
    v7w, viol7, best7_cycs = max_7w_dp_all(al7_val, u7_val, [item[:8] for item in d7_meta])

    max_all_v = max(vc, ve6, ve7, vd, vbc, v67, vu5, vu6, vu7, v5w, v6w, v7w)
    # Effective true max vertex final charge across ALL 144,479 tiles (even before integer rounding!):
    true_max_charge = t_val + max(v67, vu5 + max(0.0, v5w), vu6 + max(0.0, v6w), vu7 + max(0.0, v7w))
    print(
        f"\n*** PHASE 11 STRICT-CLOSURE VERIFIED RESULT ({dt_lp:.1f}s) ***\n"
        f"  t*_p11 = {t_val:.10f}  |  true_max_vertex_charge = {true_max_charge:.10f}\n"
        f"  bc_val [eL*, eLo, eR*, eRo] = {[round(float(z), 6) for z in bc_val]}\n"
        f"  max_abs_discharging_var = {float(np.abs(x[1:off_u5]).max()):.6f}\n"
        f"  vc={vc:.2e} ve6={ve6:.2e} ve7={ve7:.2e} vd={vd:.2e} vbc={vbc:.2e}\n"
        f"  v67={v67:.2e} vu5={vu5:.2e} vu6={vu6:.2e} vu7={vu7:.2e}\n"
        f"  v5w={v5w:.2e} (viol={len(viol5)}) | v6w={v6w:.2e} (viol={len(viol6)}) | v7w={v7w:.2e} (viol={len(viol7)}) | max_all={max_all_v:.2e}",
        flush=True
    )

    # Dual support extraction (if finite dual exists)
    tile_supp = []
    deg_masses = {5: 0.0, 6: 0.0, 7: 0.0}
    if res.ineqlin is not None and res.ineqlin.marginals is not None:
        dual = -np.asarray(res.ineqlin.marginals)
        o = nc + ne6 + ne7 + nd + 3
        y_t = dual[o:o+n67]; o += n67
        y_u5 = dual[o:o+n5]; o += n5
        y_u6 = dual[o:o+n6]; o += n6
        y_u7 = dual[o:o+n7]; o += n7
        for ri in np.where(y_t > 1e-10)[0]:
            wgt = float(y_t[int(ri)])
            mid, d, ws, ss = nonlifted_rows[int(ri)][:4]
            deg_masses[d] += wgt
            tile_supp.append({"mid": mid, "d": d, "w": ws, "s": ss, "weight": wgt, "lifted": False})
        for d_i, y_u, meta in [(5, y_u5, d5_meta), (6, y_u6, d6_meta), (7, y_u7, d7_meta)]:
            for u in np.where(y_u > 1e-10)[0]:
                wgt = float(y_u[int(u)])
                mid, ws, ss = meta[int(u)][0], meta[int(u)][1], meta[int(u)][2]
                deg_masses[d_i] += wgt
                tile_supp.append({"mid": mid, "d": d_i, "w": ws, "s": ss, "weight": wgt, "lifted": True})
        tile_supp.sort(key=lambda z: -z["weight"])
        print(f"\nDual Summary: sum_lam={sum(deg_masses.values()):.10f}, deg_masses={deg_masses}, top5={tile_supp[:5]}", flush=True)

    # Save primal certificate + exact canonical key tables for standalone EXACT-INTEGER (Z) rounding & zero-trust verification!
    out_json = f"{BASE}/{args.out_prefix}_verified.json"
    out_npz = f"{BASE}/{args.out_prefix}_primal.npz"
    a5_keys = np.array([k for k, _ in sorted(alpha5_id.items(), key=lambda kv: kv[1])], dtype=np.int16)
    a6_keys = np.array([k for k, _ in sorted(alpha6_id.items(), key=lambda kv: kv[1])], dtype=np.int16)
    a7_keys = np.array([k for k, _ in sorted(alpha7_id.items(), key=lambda kv: kv[1])], dtype=np.int16)
    p_keys  = np.array([k for k, _ in sorted(psi_id.items(), key=lambda kv: kv[1])], dtype=np.int16)
    s_keys  = np.array([k for k, _ in sorted(s10_id.items(), key=lambda kv: kv[1])], dtype=np.int16)
    w_keys  = np.array([k for k, _ in sorted(w8_id.items(), key=lambda kv: kv[1])], dtype=np.int16)
    np.savez_compressed(
        out_npz,
        t=t_val, al5=al5_val, al6=al6_val, al7=al7_val,
        psi=psi_val, phi=phi_val, om=om_val, bc=bc_val,
        u5=u5_val, u6=u6_val, u7=u7_val,
        a5_keys=a5_keys, a6_keys=a6_keys, a7_keys=a7_keys,
        p_keys=p_keys, s_keys=s_keys, w_keys=w_keys,
        S6_mids=np.array(sorted(S6_mids), dtype=np.int64),
        S7_mids=np.array(sorted(S7_mids), dtype=np.int64),
    )
    payload = {
        "row_cap_6": args.row_cap_6, "row_cap_7": args.row_cap_7,
        "t_min": args.t_min, "var_bound": args.var_bound,
        "status": int(res.status), "message": str(res.message),
        "strictly_negative": bool(true_max_charge < -1e-6 and max_all_v <= 1e-5),
        "t_star_p11": t_val, "true_max_vertex_charge": true_max_charge,
        "bc_val": [float(z) for z in bc_val],
        "max_abs_var": float(np.abs(x[1:off_u5]).max()),
        "n_d5": n5, "n_d6_lifted": n6, "n_d7_lifted": n7,
        "n_d5_dead": n_d5_dead, "n_d6_dead": n_d6_dead, "n_d7_dead": n_d7_dead,
        "n_nonlifted": n67, "n_crowns": nc, "n_diams": nd,
        "tot_5w": tot_5w, "tot_6w_lifted": tot_6w, "tot_7w_lifted": tot_7w,
        "lp_shape": list(A.shape), "lp_nnz": int(A.nnz),
        "max_vc": vc, "max_ve6": ve6, "max_ve7": ve7, "max_vd": vd, "max_vbc": vbc,
        "max_v67": v67, "max_vu5": vu5, "max_vu6": vu6, "max_vu7": vu7,
        "max_v5w": v5w, "max_v6w": v6w, "max_v7w": v7w, "max_all_viol": max_all_v,
        "deg_masses": deg_masses,
        "top_dual_support": tile_supp[:50],
        "dt_lp_seconds": dt_lp, "wall_seconds": time.time() - t0,
    }
    with open(out_json, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved {out_json} and {out_npz} [total {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
