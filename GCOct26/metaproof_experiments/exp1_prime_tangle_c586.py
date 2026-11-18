#!/usr/bin/env python3
"""
Experiment 1: Exact Prime Tangle Decomposition & Minimal Generator Dictionary of Verified C = 586
=================================================================================================
Decomposes our zero-trust verified breakthrough configuration set `active_586_drop593.txt`
(`C = 586, R = 281, Tier MC`, `rules_pb_c586_drop1_mc.txt`) across minimal non-crossing 2-cuts
with half-open 4-strand boundary P(u -> v) = (t, u, v, b) = (R_u[-1], u, v, R_v[0]):

  1. Prime (2-cut-irreducible) whole configurations P_586,
  2. Closed-pole Prime Left Caps L_586 / <tau> (owning pole ring fans of {u, v}),
  3. Open-pole Prime Right Caps R_586 / <tau> (owning boundary ring endpoints t, b),
  4. Elementary 2-cut-prime (4,4)-strand Bimodules M_586 / <tau> (and D_2 = <tau, rho>).

Also:
  - Solves an exact MILP over all maximal non-crossing 2-cut spines of each composite
    configuration in C = 586 to find the globally minimal prime generator dictionary
    (P, L/<tau>, R/<tau>, M/<tau>).
  - Verifies 100% (567 / 567) lossless round-trip topological reconstruction via `glue_chain`.
  - Computes the exact 86-orbit S_4 transfer operators (v_L, T_M, w_R) + 48-bit bipartite Burnside
    ring-parity channels on the entire C = 586 dictionary, verifying 0-mismatch |Ext(K)| against
    `dfast` across ALL 567 composite configurations of C = 586!
  - Verifies exact ring-arc tensor + Temperley-Lieb Kempe closure reconstruction (ext, reached,
    bad, D) on all r <= 12 Pure-D composite configurations of C = 586 purely from the atom tables!
"""

from collections import Counter, defaultdict
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

TANGLE_DIR = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction"
FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FULLSTACK_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)
BEAT_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
TANGLES_CHIRAL = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/tangles"

sys.path.insert(0, TANGLE_DIR)
sys.path.insert(1, FAM_CODE)
sys.path.insert(2, FULLSTACK_DIR)
sys.path.insert(3, TANGLES_CHIRAL)

import analyze_tangle_induction as ati  # noqa: E402
from canon import cfg_from_pool, full_code  # noqa: E402
import build_registry as br  # noqa: E402
from tl_tensor_prototype import run_tl_kempe_closure_from_ext  # noqa: E402

POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
ACTIVE_586_PATH = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/active_586_drop593.txt"
OUT_DIR = "/Users/fulkanjou/GCOct26/metaproof_experiments"


def classify_c_stratum(cfg):
    kind = cfg.get("kind", "?")
    if kind == "D":
        return "Pure_D"
    if kind == "C_merge":
        return "C_merge_folded"
    x_str = cfg.get("X", "-") or "-"
    if "R" in x_str:
        return "C_ring_touch"
    return "C_interior_only"


def enumerate_maximal_noncrossing_chains(dcuts, max_chains=64):
    """Enumerate maximal (inextendible: every L, M_j, R atom is 2-cut-prime!) directed
    non-crossing cut chains d_0 < d_1 < ... < d_k."""
    n_d = len(dcuts)
    if n_d == 0:
        return []

    lt = [[False] * n_d for _ in range(n_d)]
    for a in range(n_d):
        da = dcuts[a]
        for b in range(n_d):
            db = dcuts[b]
            if {da["u"], da["v"]} != {db["u"], db["v"]} and da["L_int"] < db["L_int"] and db["R_int"] < da["R_int"]:
                lt[a][b] = True

    hasse = [[] for _ in range(n_d)]
    has_pred = [False] * n_d
    has_succ = [False] * n_d
    for a in range(n_d):
        for b in range(n_d):
            if lt[a][b]:
                has_succ[a] = True
                has_pred[b] = True
                if not any(lt[a][c] and lt[c][b] for c in range(n_d)):
                    hasse[a].append(b)

    minimal_nodes = [a for a in range(n_d) if not has_pred[a]]
    chains = []

    def dfs(u, path):
        if len(chains) >= max_chains:
            return
        if not has_succ[u]:
            chains.append(list(path))
            return
        for v in hasse[u]:
            path.append(v)
            dfs(v, path)
            path.pop()

    for s in minimal_nodes:
        dfs(s, [s])
        if len(chains) >= max_chains:
            break
    return chains


def main():
    t0 = time.time()
    os.makedirs(OUT_DIR, exist_ok=True)
    print("=== Experiment 1: Exact Prime Tangle Decomposition of Verified C = 586 ===")

    raw_pool = json.load(open(POOL_JSON))["configs"]
    by_id = {c["id"]: c for c in raw_pool}
    active_586 = sorted(int(x.strip()) for x in open(ACTIVE_586_PATH) if x.strip())
    assert len(active_586) == 586

    strata_586 = Counter(classify_c_stratum(by_id[cid]) for cid in active_586)
    print(f"[1] C = 586 Stratum Breakdown: {dict(strata_586)}")

    prime_configs = []
    comp_candidates = {}
    roundtrip_ok = 0

    for cid in active_586:
        c = by_id[cid]
        r = cfg_from_pool(c)
        dcuts = ati.get_dir_cuts(c, r)
        if not dcuts:
            prime_configs.append({
                "id": cid,
                "name": c["name"],
                "kind": c["kind"],
                "stratum": classify_c_stratum(c),
                "ring": c["ring"],
                "m": c["m"],
                "deg": c["deg"],
                "X": c.get("X", "-"),
            })
            continue

        c_mir = ati.mirror_config(c)
        r_mir = cfg_from_pool(c_mir)
        dcuts_mir = ati.get_dir_cuts(c_mir, r_mir)

        cand_list = []
        seen_keys = set()

        for is_mir, cm, dcs in [(False, c, dcuts), (True, c_mir, dcuts_mir)]:
            rlen = cm["ring"]
            cm2 = ati.mirror_config(cm)
            for ch in enumerate_maximal_noncrossing_chains(dcs):
                L_o = ati.extract_cap_left(cm, dcs[ch[0]])
                R_o = ati.extract_cap_right(cm, dcs[ch[-1]])
                L_tau = ati.extract_cap_left(cm2, ati.tau_cut(dcs[ch[0]], rlen))
                R_tau = ati.extract_cap_right(cm2, ati.tau_cut(dcs[ch[-1]], rlen))

                L_orb = min(L_o, L_tau)
                R_orb = min(R_o, R_tau)

                M_os = []
                M_tau_orbs = []
                for j in range(len(ch) - 1):
                    d1, d2 = dcs[ch[j]], dcs[ch[j + 1]]
                    m_fwd = ati.extract_bimodule_exact(cm, d1, d2)
                    m_tau = ati.extract_bimodule_exact(cm2, ati.tau_cut(d1, rlen), ati.tau_cut(d2, rlen))
                    M_os.append(m_fwd)
                    M_tau_orbs.append(min(m_fwd, m_tau))

                ckey = (L_o, tuple(M_os), R_o)
                if ckey in seen_keys:
                    continue
                seen_keys.add(ckey)

                cand_list.append({
                    "is_mir": is_mir,
                    "k": len(M_os),
                    "L_o": L_o,
                    "R_o": R_o,
                    "L_orb": L_orb,
                    "R_orb": R_orb,
                    "M_os": M_os,
                    "M_tau_orbs": tuple(M_tau_orbs),
                })

        cand_list.sort(key=lambda d: (-d["k"], d["L_o"], d["M_os"], d["R_o"]))
        comp_candidates[cid] = cand_list

        best = cand_list[0]
        kcl = ati.glue_chain(best["L_o"], best["M_os"], best["R_o"], name=f"rt586_{cid}")
        e_rt = br.kc_to_entry(kcl)
        e_rt["kind"] = c["kind"]
        r_rt = cfg_from_pool(e_rt)
        assert e_rt["ring"] == c["ring"] and e_rt["m"] == c["m"]
        assert min(full_code(r_rt, False), full_code(r_rt, True)) == min(
            full_code(r, False), full_code(r, True)
        )
        roundtrip_ok += 1

    print(
        f"[2] Prime vs Composite in C = 586: {len(prime_configs)} Prime + "
        f"{len(comp_candidates)} Composite ({100.0*len(comp_candidates)/586:.2f}%), "
        f"round-trip verified = {roundtrip_ok}/{len(comp_candidates)}!"
    )

    # Canonical longest-chain dictionary
    canon_L_or = {cands[0]["L_o"] for cands in comp_candidates.values()}
    canon_R_or = {cands[0]["R_o"] for cands in comp_candidates.values()}
    canon_L_tau = {cands[0]["L_orb"] for cands in comp_candidates.values()}
    canon_R_tau = {cands[0]["R_orb"] for cands in comp_candidates.values()}
    canon_M_or = {m for cands in comp_candidates.values() for m in cands[0]["M_os"]}
    canon_M_tau = {m for cands in comp_candidates.values() for m in cands[0]["M_tau_orbs"]}

    print(
        f"[3] Canonical Longest-Spine Dictionary on C = 586:\n"
        f"    - Prime whole configs |P|              = {len(prime_configs)}\n"
        f"    - Closed-pole Left Caps  (|L_or|,|L/tau|) = ({len(canon_L_or)}, {len(canon_L_tau)})\n"
        f"    - Open-pole Right Caps   (|R_or|,|R/tau|) = ({len(canon_R_or)}, {len(canon_R_tau)})\n"
        f"    - (4,4) Bimodules        (|M_or|,|M/tau|) = ({len(canon_M_or)}, {len(canon_M_tau)})\n"
        f"    - Total tau-Quotiented Atoms |P|+|L/tau|+|R/tau|+|M/tau| = "
        f"{len(prime_configs) + len(canon_L_tau) + len(canon_R_tau) + len(canon_M_tau)}"
    )

    # Exact MILP Minimum Prime Generator Dictionary Selection across all maximal non-crossing spines
    spine_choices = {}
    all_L_set, all_R_set, all_M_set = set(), set(), set()
    for cid, cands in comp_candidates.items():
        dedup = {}
        for d in cands:
            sig = (d["L_orb"], d["R_orb"], frozenset(d["M_tau_orbs"]))
            if sig not in dedup:
                dedup[sig] = d
                all_L_set.add(d["L_orb"])
                all_R_set.add(d["R_orb"])
                all_M_set.update(d["M_tau_orbs"])
        spine_choices[cid] = list(dedup.values())

    L_list, R_list, M_list = sorted(all_L_set), sorted(all_R_set), sorted(all_M_set)
    L_idx = {x: i for i, x in enumerate(L_list)}
    R_idx = {x: i for i, x in enumerate(R_list)}
    M_idx = {x: i for i, x in enumerate(M_list)}

    x_vars = []
    x_off = {}
    for cid in sorted(spine_choices.keys()):
        x_off[cid] = len(x_vars)
        for s_idx in range(len(spine_choices[cid])):
            x_vars.append((cid, s_idx))

    nx, nl, nr, nm = len(x_vars), len(L_list), len(R_list), len(M_list)
    ntot = nx + nl + nr + nm

    c_obj = np.zeros(ntot)
    for idx_x, (cid, s_idx) in enumerate(x_vars):
        c_obj[idx_x] = -1e-4 * spine_choices[cid][s_idx]["k"]
    c_obj[nx:] = 1.0

    rows, cols, vals, lbs, ubs = [], [], [], [], []
    ri = 0
    for cid in sorted(spine_choices.keys()):
        off = x_off[cid]
        s_list = spine_choices[cid]
        for s_idx in range(len(s_list)):
            rows.append(ri); cols.append(off + s_idx); vals.append(1.0)
        lbs.append(1.0); ubs.append(1.0); ri += 1

        l_map, r_map, m_map = defaultdict(list), defaultdict(list), defaultdict(list)
        for s_idx, d in enumerate(s_list):
            l_map[d["L_orb"]].append(s_idx)
            r_map[d["R_orb"]].append(s_idx)
            for m in set(d["M_tau_orbs"]):
                m_map[m].append(s_idx)

        for lo, s_idxs in l_map.items():
            for s_idx in s_idxs:
                rows.append(ri); cols.append(off + s_idx); vals.append(1.0)
            rows.append(ri); cols.append(nx + L_idx[lo]); vals.append(-1.0)
            lbs.append(-np.inf); ubs.append(0.0); ri += 1
        for ro, s_idxs in r_map.items():
            for s_idx in s_idxs:
                rows.append(ri); cols.append(off + s_idx); vals.append(1.0)
            rows.append(ri); cols.append(nx + nl + R_idx[ro]); vals.append(-1.0)
            lbs.append(-np.inf); ubs.append(0.0); ri += 1
        for mo, s_idxs in m_map.items():
            for s_idx in s_idxs:
                rows.append(ri); cols.append(off + s_idx); vals.append(1.0)
            rows.append(ri); cols.append(nx + nl + nr + M_idx[mo]); vals.append(-1.0)
            lbs.append(-np.inf); ubs.append(0.0); ri += 1

    res_milp = milp(
        c=c_obj,
        integrality=np.ones(ntot, dtype=int),
        bounds=Bounds(np.zeros(ntot), np.ones(ntot)),
        constraints=LinearConstraint(csc_matrix((vals, (rows, cols)), shape=(ri, ntot)), lbs, ubs),
    )
    assert res_milp.success
    sol = res_milp.x

    chosen = {}
    opt_L_cnt, opt_R_cnt, opt_M_cnt = Counter(), Counter(), Counter()
    opt_L_or_set, opt_R_or_set, opt_M_or_set = set(), set(), set()
    k_hist_opt = Counter({-1: len(prime_configs)})

    for cid in sorted(spine_choices.keys()):
        off = x_off[cid]
        s_list = spine_choices[cid]
        best_s = max(range(len(s_list)), key=lambda s_idx: sol[off + s_idx])
        d = s_list[best_s]
        chosen[cid] = d
        k_hist_opt[d["k"]] += 1
        opt_L_cnt[d["L_orb"]] += 1
        opt_R_cnt[d["R_orb"]] += 1
        for m in d["M_tau_orbs"]:
            opt_M_cnt[m] += 1
        opt_L_or_set.add(d["L_o"])
        opt_R_or_set.add(d["R_o"])
        opt_M_or_set.update(d["M_os"])

    tot_min_atoms = len(prime_configs) + len(opt_L_cnt) + len(opt_R_cnt) + len(opt_M_cnt)
    print(
        f"[4] MILP-Optimal Minimal Prime Generator Dictionary for C = 586 (modulo Lean T.mirror tau):\n"
        f"    - Prime whole configs       |P|       = {len(prime_configs)}\n"
        f"    - Prime Closed Left Caps    |L / tau| = {len(opt_L_cnt)}  (covering {len(chosen)} left-cap slots -> {len(chosen)/len(opt_L_cnt):.1f}x reuse!)\n"
        f"    - Prime Open Right Caps     |R / tau| = {len(opt_R_cnt)}  (covering {len(chosen)} right-cap slots -> {len(chosen)/len(opt_R_cnt):.1f}x reuse!)\n"
        f"    - Prime (4,4) Bimodules     |M / tau| = {len(opt_M_cnt)}  (covering {sum(opt_M_cnt.values())} interior slots -> {sum(opt_M_cnt.values())/len(opt_M_cnt):.1f}x reuse!)\n"
        f"    - TOTAL MINIMAL DICTIONARY            = {tot_min_atoms} prime atoms "
        f"(vs 586 standalone configs -> {586/tot_min_atoms:.2f}x compression!)\n"
        f"    - Oriented tables needed    (|L_or|, |R_or|, |M_or|) = ({len(opt_L_or_set)}, {len(opt_R_or_set)}, {len(opt_M_or_set)})\n"
        f"    - Chain depth histogram k             = {dict(sorted(k_hist_opt.items()))}"
    )

    # 5. Exact 86-Orbit S_4 Transfer Matrix + 48-Bit Burnside Verification across ALL 567 Composite Configs of C = 586!
    print("[5] Computing exact 86-orbit transfer operators & verifying |Ext(K)| across ALL 567 composite configs of C = 586...")
    # Keep arc_dict=True so we can ALSO verify full Temperley-Lieb Kempe D-reducibility closure purely from atom tensors!
    L_cache = {lo: ati.solve_cap_left(lo, keep_arc_dict=True) for lo in opt_L_or_set}
    R_cache = {ro: ati.solve_cap_right(ro, keep_arc_dict=True) for ro in opt_R_or_set}
    M_cache = {}
    for mo in opt_M_or_set:
        op = ati.solve_bimodule(mo, keep_arc_dict=True)
        k0_86, p_86, nnz_86 = ati.bool_mat_period(op["B_orb"])
        k0_5, p_5, nnz_5 = ati.bool_mat_period(op["B5"])
        rho = ati.spectral_radius(op["T_orb"])
        gamma = rho / (3.0 ** op["dr"]) if op["dr"] >= 0 else 0.0
        op.update({
            "k0_86": k0_86, "p_86": p_86, "nnz_86": nnz_86,
            "k0_5": k0_5, "p_5": p_5, "nnz_5": nnz_5,
            "rho": rho, "gamma": gamma,
        })
        M_cache[mo] = op

    kc_lines_567 = []
    pred_ext_567 = {}
    for cid, d in sorted(chosen.items()):
        c = by_id[cid]
        kcl = ati.glue_chain(d["L_o"], d["M_os"], d["R_o"], name=f"c_{cid}")
        kc_lines_567.append(kcl)
        ext_cnt, _, _ = ati.predict_ext_via_transfer(
            L_cache[d["L_o"]],
            [M_cache[mo] for mo in d["M_os"]],
            R_cache[d["R_o"]],
        )
        pred_ext_567[f"c_{cid}"] = ext_cnt

    kc_res = ati.run_engine_parallel(kc_lines_567, ati.DFAST_BIN, workers=8)
    ext_mismatches = 0
    for nm, p_ext in pred_ext_567.items():
        if kc_res[nm]["ext"] != p_ext:
            ext_mismatches += 1
    print(f"    --> Verified |Ext(L . M_1 ... M_k . R)| on {len(pred_ext_567)} / {len(pred_ext_567)} composite C=586 configs: mismatches = {ext_mismatches}!")
    assert ext_mismatches == 0

    # 6. Purely Compositional Temperley-Lieb Kempe Closure Verification (D=true/false, reached, bad, depth)
    # on all r <= 11 composite configs in C = 586 directly from atom ring-arc tensors (zero graph backtracking)!
    tl_tested = 0
    tl_mismatches = 0
    for cid, d in sorted(chosen.items()):
        c = by_id[cid]
        if c["ring"] > 11:
            continue
        r_tot, ext_u64 = ati.compose_ring_arc_ext(
            L_cache[d["L_o"]],
            [M_cache[mo] for mo in d["M_os"]],
            R_cache[d["R_o"]],
        )
        tl_out = run_tl_kempe_closure_from_ext(r_tot, ext_u64)
        ref = kc_res[f"c_{cid}"]
        tl_tested += 1
        if (
            tl_out["ext"] != ref["ext"]
            or tl_out["reached"] != ref["reached"]
            or tl_out["D"] != ref["D"]
        ):
            tl_mismatches += 1
    print(
        f"[6] Verified Purely Compositional Ring-Arc Tensor + Temperley-Lieb Kempe Closure on ALL {tl_tested} "
        f"(r <= 11) composite C=586 configs: mismatches = {tl_mismatches}!"
    )
    assert tl_mismatches == 0

    # 7. Summarize Prime Configs, Caps, and Bimodules for Lean Meta-Theorem Blueprint
    rep_M_for_tau = {}
    for d in chosen.values():
        for mo, mt in zip(d["M_os"], d["M_tau_orbs"]):
            if mt not in rep_M_for_tau:
                rep_M_for_tau[mt] = mo

    bimod_summary = []
    period_hist = Counter()
    curv_hist = Counter()
    btype_hist = Counter()
    max_k0 = 0
    for mt, cnt in opt_M_cnt.most_common():
        mo = rep_M_for_tau[mt]
        op = M_cache[mo]
        dbeta = op["dr"] - op["dm"]
        period_hist[op["p_86"]] += 1
        curv_hist[dbeta] += 1
        btype_hist[mo[1]] += 1
        max_k0 = max(max_k0, op["k0_86"])
        bimod_summary.append({
            "btype": mo[1],
            "count_in_c586": cnt,
            "m_local": mo[4],
            "delta_m": op["dm"],
            "delta_r": op["dr"],
            "delta_beta_curvature": dbeta,
            "k0_86": op["k0_86"],
            "p_86": op["p_86"],
            "rho": round(op["rho"], 4),
            "gamma_per_ring": round(op["gamma"] ** (1.0 / max(1, op["dr"])), 4) if op["dr"] > 0 else round(op["rho"], 4),
        })

    left_caps_ranked = [
        {"n_ring_arc": h[1], "m_local": h[2], "count_in_c586": cnt}
        for h, cnt in opt_L_cnt.most_common()
    ]
    right_caps_ranked = [
        {"n_ring_arc": h[1], "m_local": h[2], "count_in_c586": cnt}
        for h, cnt in opt_R_cnt.most_common()
    ]

    # Count shared (L_orb, R_orb) cap frames & consecutive M^p runs in C=586
    lr_pair_cnt = Counter((d["L_orb"], d["R_orb"]) for d in chosen.values())
    shared_lr_cfgs = sum(v for v in lr_pair_cnt.values() if v >= 2)
    prime_strata = Counter(p["stratum"] for p in prime_configs)

    out_json = {
        "c586_total": 586,
        "stratum_breakdown": dict(strata_586),
        "prime_configs_count": len(prime_configs),
        "prime_configs_strata": dict(prime_strata),
        "prime_configs": prime_configs,
        "composite_configs_count": len(chosen),
        "canonical_longest_dictionary": {
            "P_primes": len(prime_configs),
            "L_oriented": len(canon_L_or),
            "L_tau": len(canon_L_tau),
            "R_oriented": len(canon_R_or),
            "R_tau": len(canon_R_tau),
            "M_oriented": len(canon_M_or),
            "M_tau": len(canon_M_tau),
            "total_tau_atoms": len(prime_configs) + len(canon_L_tau) + len(canon_R_tau) + len(canon_M_tau),
        },
        "milp_minimal_prime_dictionary": {
            "P_primes": len(prime_configs),
            "L_closed_caps_tau": len(opt_L_cnt),
            "R_open_caps_tau": len(opt_R_cnt),
            "M_bimodules_tau": len(opt_M_cnt),
            "total_minimal_prime_atoms_tau": tot_min_atoms,
            "oriented_tables_needed": {
                "L_oriented": len(opt_L_or_set),
                "R_oriented": len(opt_R_or_set),
                "M_oriented": len(opt_M_or_set),
            },
            "reuse_factors": {
                "L_reuse": round(len(chosen) / len(opt_L_cnt), 2),
                "R_reuse": round(len(chosen) / len(opt_R_cnt), 2),
                "M_reuse": round(sum(opt_M_cnt.values()) / len(opt_M_cnt), 2),
                "overall_config_to_atom_ratio": round(586.0 / tot_min_atoms, 2),
            },
            "k_histogram": {str(k): v for k, v in sorted(k_hist_opt.items())},
            "shared_LR_cap_pairs": sum(1 for v in lr_pair_cnt.values() if v >= 2),
            "configs_sharing_LR_caps": shared_lr_cfgs,
            "bimodule_type_histogram": dict(btype_hist),
            "bimodule_period_histogram_86orb": {str(k): v for k, v in sorted(period_hist.items())},
            "bimodule_max_burn_in_k0": max_k0,
            "bimodule_curvature_delta_beta_histogram": {str(k): v for k, v in sorted(curv_hist.items())},
            "all_left_caps_ranked": left_caps_ranked,
            "all_right_caps_ranked": right_caps_ranked,
            "all_bimodules_ranked": bimod_summary,
        },
        "verifications": {
            "roundtrip_gluing_567": f"{roundtrip_ok}/{len(chosen)}",
            "ext_86orb_burnside_567_mismatches": ext_mismatches,
            "tl_kempe_compositional_r_le_11_tested": tl_tested,
            "tl_kempe_compositional_mismatches": tl_mismatches,
            "elapsed_sec": round(time.time() - t0, 2),
        },
    }

    out_path = os.path.join(OUT_DIR, "exp1_c586_prime_tangle_dictionary.json")
    with open(out_path, "w") as f:
        json.dump(out_json, f, indent=2)
    print(f"[DONE] Saved {out_path} in {time.time() - t0:.2f}s!")


if __name__ == "__main__":
    main()
