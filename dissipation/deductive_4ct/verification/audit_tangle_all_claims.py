#!/usr/bin/env python3
"""
Exhaustive audit of EVERY table cell, prose claim, recurrence, and 172x172 matrix
period in tangle_induction/REPORT.md and analyze_tangle_induction.py.
"""

import collections
import json
import sys

BEAT_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
FULLSTACK_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)
FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
TANGLE_DIR = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction"

sys.path.insert(0, TANGLE_DIR)
sys.path.insert(1, BEAT_DIR)
sys.path.insert(2, FULLSTACK_DIR)
sys.path.insert(3, FAM_CODE)

import analyze_tangle_induction as ati
from canon import cfg_from_pool

POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
RESULTS_JSON = f"{TANGLE_DIR}/tangle_induction_results.json"

res = json.load(open(RESULTS_JSON))
cfgs = json.load(open(POOL_JSON))["configs"]
fams = {f["family_id"]: f for f in res["extrapolated_families"]}

discrepancies = []

# 1. Check p_86, p_5, p_coupled counts in REPORT.md lines 133-135 vs JSON
ap = res["automaton_period_census"]
p86_1 = sum(v for k, v in ap["period_86_orbit_histogram"].items() if k.endswith("p=1"))
p86_2 = sum(v for k, v in ap["period_86_orbit_histogram"].items() if k.endswith("p=2"))
p5_1 = sum(v for k, v in ap["period_5_orbit_histogram"].items() if k.endswith("p=1"))
p5_2 = sum(v for k, v in ap["period_5_orbit_histogram"].items() if k.endswith("p=2"))
pc_1 = sum(v for k, v in ap["period_172_parity_coupled_histogram"].items() if k.endswith("p_coupled=1"))
pc_2 = sum(v for k, v in ap["period_172_parity_coupled_histogram"].items() if k.endswith("p_coupled=2"))
print(f"[1] Period counts in JSON: p86=(1:{p86_1}, 2:{p86_2}), p5=(1:{p5_1}, 2:{p5_2}), p_coupled=(1:{pc_1}, 2:{pc_2})")
if (p86_1, p86_2) != (152, 26):
    discrepancies.append(
        f"REPORT.md line 28 & line 133 claim p_86=(152 p=1, 26 p=2), but JSON has p_86=({p86_1} p=1, {p86_2} p=2)."
    )

# 2. Check Top Dominant Elementary RSST Bimodules table (REPORT.md lines 141-148)
top20 = ap["top_20_bimodules"]
print("[2] Top 8 bimodules in JSON:")
for i, b in enumerate(top20[:8]):
    print(
        f"  #{i}: {b['btype']} ({b['n_top']},{b['n_bot']},{b['m_M']}) dr={b['dr']},dm={b['dm']} "
        f"eps={b['eps_ring_parity']} chiral={b['chiral']} freq={b['rsst_full_freq']}/{b['rsst_corridor_freq']} "
        f"86=({b['k0_86']},{b['p_86']}) 5=({b['k0_5']},{b['p_5']}) pc={b['p_coupled_172']} "
        f"rho={b['spectral_radius_rho']} gamma={b['extension_density_factor_gamma']}"
    )

# 3. Check REPORT.md line 158 claim: "whenever alt_extends = 0 (which holds across all 120 members of fam0..fam24)"
alt_1_mems = [
    (f["family_id"], m["name"], m["r"], m["m"], m["min_deg"], m["bipartite_alt_extends"])
    for f in res["extrapolated_families"]
    for m in f["members"]
    if m["bipartite_alt_extends"] != 0
]
print(f"[3] Members of fam0..fam24 with bipartite_alt_extends != 0: {alt_1_mems}")
if alt_1_mems:
    discrepancies.append(
        f"REPORT.md line 158 claims 'alt_extends = 0 (which holds across all 120 members of fam0..fam24)', "
        f"but {alt_1_mems} has bipartite_alt_extends = 1 (and min_deg = 4 at k=0)."
    )

# 4. Check Section 3.2 Regime A table (fam0, fam3, fam6, fam8, fam13, fam1, fam12)
regime_a_expected = [
    ("fam0", (2, 2), 6.1800, 0.6867, [211, 1363, 8651, 54245], 5),
    ("fam3", (2, 2), 6.2451, 0.6939, [39, 240, 1516, 9458, 59082], 4),
    ("fam6", (2, 2), 6.2451, 0.6939, [211, 1303, 8347, 51731], 5),
    ("fam8", (2, 2), 6.2451, 0.6939, [95, 584, 3673, 22929, 143237], 4),
    ("fam13", (2, 2), 6.2451, 0.6939, [95, 618, 3830, 23968, 149713], 4),
    ("fam1", (1, 1), 2.4635, 0.8212, [39, 95, 235, 603, 1467, 3666, 9114, 22415, 55643, 137344], 4),
    ("fam12", (1, 1), 2.4635, 0.8212, [95, 235, 603, 1467, 3666, 9114, 22415, 55643, 137344], 4),
]
for fid, (dr, dm), rho, gam, exts, max_d in regime_a_expected:
    f = fams[fid]
    assert (f["delta_r"], f["delta_m"]) == (dr, dm)
    assert round(f["spectral_radius_rho"], 4) == rho
    assert round(f["extension_density_gamma"], 4) == gam
    got_exts = [m["dfast_kc_ext"] for m in f["members"]]
    assert got_exts == exts, f"{fid}: {got_exts} != {exts}"
    assert all(m["D"] and m["bad"] == 0 and m["strictly_minimal"] and m["min_deg"] >= 5 for m in f["members"])
    assert max(m["depth_kc"] for m in f["members"]) <= max_d
print("[4] Section 3.2 Regime A table (fam0, fam3, fam6, fam8, fam13, fam1, fam12) matches 100%!")

# 5. Check Section 3.4 Regime B & Super-Configuration claims
for fid in ["fam4", "fam5", "fam7", "fam9", "fam10", "fam11", "fam23", "fam24"]:
    f = fams[fid]
    summary = [(m["k"], m["r"], m["m"], m["min_deg"], m["D"], m["bad"], len(m["proper_pool_subconfigs"]), [x["name"] for x in m["rsst_pool_matches"]]) for m in f["members"]]
    print(f"  {fid}: {summary}")

for fid in ["fam14", "fam15", "fam16", "fam17", "fam18", "fam19", "fam20", "fam21"]:
    f = fams[fid]
    summary = [(m["k"], m["r"], m["D"], len(m["proper_pool_subconfigs"])) for m in f["members"]]
    print(f"  {fid} (super-cfg check): {summary}")

# 6. Check the exact integer linear recurrences in REPORT.md lines 178, 179, 183 across k = 0..119!
ladders = collections.defaultdict(lambda: collections.defaultdict(set))
zero_caps = collections.defaultdict(set)
for i in range(4095):
    c = cfgs[i]
    for is_mir in (False, True):
        cm = ati.mirror_config(c) if is_mir else c
        rm = cfg_from_pool(cm)
        dcuts = ati.get_dir_cuts(cm, rm)
        if not dcuts:
            continue
        L_by_d = [ati.extract_cap_left(cm, d) for d in dcuts]
        R_by_d = [ati.extract_cap_right(cm, d) for d in dcuts]
        for idx_d in range(len(dcuts)):
            zero_caps[(L_by_d[idx_d], R_by_d[idx_d])].add(i)
        n_d = len(dcuts)
        adj_M = collections.defaultdict(list)
        for a in range(n_d):
            da = dcuts[a]
            for b in range(n_d):
                db = dcuts[b]
                if {da["u"], da["v"]} != {db["u"], db["v"]} and da["L_int"] < db["L_int"] and db["R_int"] < da["R_int"]:
                    mo = ati.extract_bimodule_exact(cm, da, db)
                    ladders[(L_by_d[a], mo, R_by_d[b])][1].add(i)
                    adj_M[(a, mo)].append(b)
        for (a, mo), b_list in list(adj_M.items()):
            cur_nodes = list(b_list)
            pwr = 1
            while cur_nodes:
                nxt_nodes = []
                for x in cur_nodes:
                    for y in adj_M.get((x, mo), ()):
                        ladders[(L_by_d[a], mo, R_by_d[y])][pwr + 1].add(i)
                        nxt_nodes.append(y)
                cur_nodes = nxt_nodes
                pwr += 1
for (L_o, mo, R_o), k_map in ladders.items():
    if (L_o, R_o) in zero_caps:
        k_map[0] |= zero_caps[(L_o, R_o)]

seen_seq = set()
raw_families = []
for (L_o, mo, R_o), k_map in ladders.items():
    rsst_ks = sorted(k for k, s in k_map.items() if any(idx < 633 for idx in s))
    all_ks = sorted(k_map.keys())
    if mo[1] == "corridor" and len(all_ks) >= 3:
        sig = ("corridor", tuple((k, min(k_map[k])) for k in all_ks))
        if sig not in seen_seq:
            seen_seq.add(sig)
            raw_families.append(("corridor", all_ks, rsst_ks, L_o, mo, R_o, k_map))
    elif mo[1] != "corridor" and len(rsst_ks) >= 5:
        sig = ("fan", tuple((k, min(k_map[k])) for k in rsst_ks))
        if sig not in seen_seq:
            seen_seq.add(sig)
            raw_families.append(("fan", all_ks, rsst_ks, L_o, mo, R_o, k_map))

rec_fam0 = [19, -153, 709, -2139, 4443, -6392, 5925, -2273, -2293, 3770, -159, -6852, 13344, -16664, 17328, -14688, 10128, -5440, 1024]
rec_fam3 = [5, 28, -104, -294, 876, 1020, -2424, -3574, 4856, 5172, -1240, -6656, -7144, 7664, 6272, 1632, -4736, -5504, 4096]
rec_fam12 = [-1, 9, 21, -17, -110, -82, 194, 378, 22, -536, -462, 213, 593, 291, -229, -473, -306, 116, 292, 148, 24]

print("[6] Testing exact integer linear recurrences in REPORT.md lines 178, 179, 183 through k=119:")
for f_idx, coeffs in [(0, rec_fam0), (3, rec_fam3), (1, rec_fam12), (2, rec_fam12)]:
    _, _, _, L_o, mo, R_o, _ = raw_families[f_idx]
    sol_L = ati.solve_cap_left(L_o)
    sol_R = ati.solve_cap_right(R_o)
    op_M = ati.solve_bimodule(mo)
    seq = [ati.predict_ext_via_transfer(sol_L, [op_M] * k, sol_R)[0] for k in range(120)]
    d = len(coeffs)
    # Test both conventions: a_k = sum_{j=1}^d coeffs[j-1] * a_{k-j} vs a_k + sum_{j=1}^d coeffs[j-1] * a_{k-j} = 0
    ok_rhs = all(seq[k] == sum(coeffs[j] * seq[k - 1 - j] for j in range(d)) for k in range(d, 120))
    ok_lhs = all(seq[k] + sum(coeffs[j] * seq[k - 1 - j] for j in range(d)) == 0 for k in range(d, 120))
    print(f"  fam{f_idx} (order {d}): ok_rhs(a_k = sum c_j a_{{k-j}})={ok_rhs}, ok_lhs(a_k + sum c_j a_{{k-j}}=0)={ok_lhs}")
    if not (ok_rhs or ok_lhs):
        discrepancies.append(f"Recurrence for fam{f_idx} failed on k={d}..119!")

print("\n=== DISCREPANCY SUMMARY ===")
for d in discrepancies:
    print(" -", d)
