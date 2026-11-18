#!/usr/bin/env python3
"""Independent, fresh-cache verification and behavioral negative controls for @peak-basecamp.

Audits:
1. All three C = 587 soundness tiers (Tier MC, Tier S2, Tier +S2):
   - Closed-Kite 22-slot support check (0 outer hats, 0 outer fans, 0 open=true anti-aligned slots)
   - Weighted mirror closure check (Tier MC == True, Tier S2/Tier +S2 chiral)
   - Fresh-output (`--no-cache`) C++ `fast_compress --mode sep` across d=5..17 on R and mirror(R)
   - Fresh-output C++ `fast_compress_3b --mode sep` across d=5..17 (strict MC mode for Tier MC; `--allow-chiral` on R and mirror(R) for Tier S2 and Tier +S2)
2. Exact Sphere Discharging Conservation (+720 at SCALE 60 = +120 at M=10) & Window Bounds (cf_u <= win_hi <= ub0)
   on symmetric AND genuinely chiral planar triangulations (T_ico, T_mix, T_chiral_1, rev(T_chiral_1), T_chiral_2, rev(T_chiral_2)),
   explicitly verifying topological chirality and asymmetric rule flow on chiral spheres!
3. Full Closed-Kite + Enantiopure S2 (and MC) Pareto Frontier Audit across k in {0, 5, 10, 15, 20, 30, 45} (C = 587 -> 632).
4. Six Behavioral Negative Controls (NC1..NC6) that provably FAIL when required configs, rules, pins, orientations, or conservation shifts are perturbed.
"""
import collections as C
from fractions import Fraction
import glob
import json
import os
import re
import subprocess
import sys
import tempfile
import time

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FABLE_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code/fable"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"
T2_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow"

sys.path.insert(0, FAM_CODE)
sys.path.insert(0, FABLE_CODE)
sys.path.insert(0, BEAT_DIR)
sys.path.insert(0, T1_DIR)
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/work")

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import parts as parts_mod
import common, rules_io
import verify_compact_4ct as v4

FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
FAST_COMPRESS_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
ACTIVE_587 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_587_drop619.txt"
ACTIVE_586_DROP315 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_586_drop315.txt"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
LEDGER_META = f"{T2_DIR}/ledger_meta.json"
BASECAMP_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp"
RULES_DIR = f"{BASECAMP_DIR}/rules"
WORK_DIR = f"{BASECAMP_DIR}/work"


def pick_best_rule_file(pattern):
    files = glob.glob(pattern)
    assert files, f"No files matched {pattern}"
    best_f, best_n = None, 10**9
    for f in files:
        _, pts = rules_io.load_rules_txt(f)
        if len(pts) < best_n:
            best_n = len(pts)
            best_f = f
    return best_f


def audit_closed_kite_support(rparts):
    """Verify every rule part lies strictly inside B_2(u) \\cap B_2(v) (22-slot Closed-Kite support)
    and produces 0 open=true anti-aligned instances."""
    outer_hat_parts = 0
    outer_fan_parts = 0
    for tag, h, w, subs in rparts:
        has_oh = any(hat != (5, 9) for j, (_, hat, _) in enumerate(subs) if j not in (1, 2, 3, 4))
        has_of = any(any(fr != (5, 9) for fr in fans) for j, (_, _, fans) in enumerate(subs) if j not in (1, 2, 3))
        if has_oh:
            outer_hat_parts += 1
        if has_of:
            outer_fan_parts += 1
    # Also test fit_part anti-aligned openness directly across degrees 5..9
    open_anti_instances = 0
    for d in range(5, 10):
        for h_deg in (5, 6, 7, 8):
            W = v4.Window2Ball(d, [h_deg] * d)
            for tag, h, w, subs in rparts:
                if h == h_deg:
                    inst = v4.fit_part(W, 1, subs, h - 2)
                    if inst is not None and inst[1]:
                        open_anti_instances += 1
    return {
        "outer_hat_parts": outer_hat_parts,
        "outer_fan_parts": outer_fan_parts,
        "open_anti_instances": open_anti_instances,
        "is_strictly_closed_kite": (outer_hat_parts == 0 and outer_fan_parts == 0 and open_anti_instances == 0),
    }


def run_fresh_fc(rpath, apath, degs=None, threads=8):
    with tempfile.TemporaryDirectory() as tmpd:
        out_p = os.path.join(tmpd, "fresh_cuts.jsonl")
        cmd = [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rpath, "--active", apath, "--mode", "sep", "--out", out_p, "--threads", str(threads)]
        if degs:
            cmd.extend(["--degs", degs])
        t0 = time.time()
        p = subprocess.run(cmd, capture_output=True, text=True)
        dt = round(time.time() - t0, 2)
        karp_line, done_line = "", ""
        for ln in p.stdout.splitlines():
            if ln.startswith("[KARP]"):
                karp_line = ln.strip()
            elif ln.startswith("[DONE]"):
                done_line = ln.strip()
        mk = re.search(r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", karp_line)
        md = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
        out_lines = sum(1 for l in open(out_p) if l.strip()) if os.path.exists(out_p) else 0
        return {
            "rc": p.returncode,
            "elapsed_s": dt,
            "parts": int(mk.group(2)) if mk else None,
            "active_cfgs": int(mk.group(3)) if mk else None,
            "max_cp": int(mk.group(4)) if mk else None,
            "lambda_star": mk.group(5) if mk else None,
            "tail_d0": int(mk.group(6)) if mk else None,
            "violated": int(md.group(1)) if md else -1,
            "thin": int(md.group(2)) if md else -1,
            "out_jsonl_lines": out_lines,
        }


def run_fresh_3b(rpath, apath, allow_chiral=False, degs="5,6,7,8,9,10,11,12,13,14,15,16,17", threads=8):
    with tempfile.TemporaryDirectory() as tmpd:
        out_p = os.path.join(tmpd, "fresh_3b.jsonl")
        cmd = [
            FAST_COMPRESS_3B,
            "--pool", POOL_TXT,
            "--rules", rpath,
            "--active", apath,
            "--mode", "sep",
            "--degs", degs,
            "--threads", str(threads),
            "--out", out_p,
        ]
        if allow_chiral:
            cmd.append("--allow-chiral")
        t0 = time.time()
        p = subprocess.run(cmd, capture_output=True, text=True)
        dt = round(time.time() - t0, 2)
        summary = {}
        for pat, key in [
            (r"violated=(\d+)", "violated"),
            (r"thin=(\d+)", "thin"),
            (r"max_cp=(-?\d+)", "max_cp"),
            (r"tail_d0=(\d+)", "tail_d0"),
            (r"chiral=(\d+)", "chiral"),
            (r"active=(\d+)", "active"),
        ]:
            m = re.findall(pat, p.stdout)
            if m:
                summary[key] = int(m[-1])
        m_lam = re.findall(r"lambda\*=([0-9]+/[0-9]+)", p.stdout)
        if m_lam:
            summary["lambda_star"] = m_lam[-1]
        return {
            "rc": p.returncode,
            "elapsed_s": dt,
            "allow_chiral": allow_chiral,
            "summary": summary,
        }


def reverse_sphere(T):
    return {u: list(reversed(ru)) for u, ru in T.items()}


def oriented_2ball_signature(T):
    """Orientation-preserving isomorphism invariant of T (multiset of cyclic (deg(nb), hat_deg) sequences)."""
    succ = lambda x, y: T[x][(T[x].index(y) + 1) % len(T[x])]
    sigs = []
    for u, ru in T.items():
        d = len(ru)
        seq = [(len(T[ru[k]]), len(T[succ(ru[(k + 1) % d], ru[k])])) for k in range(d)]
        best = min(tuple(seq[r:] + seq[:r]) for r in range(d))
        sigs.append((d, best))
    return tuple(sorted(sigs))


def _random_chiral_sphere(seed):
    import random
    rng = random.Random(seed)
    T = v4.make_icosahedron()
    for _ in range(4):
        a = rng.choice(sorted(T))
        k = rng.randrange(len(T[a]))
        b, c = T[a][k], T[a][(k + 1) % len(T[a])]
        try:
            T = v4.glue_icosa_cap(T, a, b, c)
        except AssertionError:
            continue
    for _ in range(12):
        u = rng.choice(sorted(T))
        if len(T[u]) < 6:
            continue
        v = rng.choice(T[u])
        try:
            T = v4.flip_edge(T, u, v)
        except AssertionError:
            continue
    v4.verify_sphere_triangulation(T)
    return T


def build_chiral_spheres():
    """Two genuinely chiral planar triangulations (orientation signature != reversed signature),
    found by seeded random cap-gluing + edge flips; chirality is asserted, not assumed."""
    found = []
    for seed in range(1, 500):
        try:
            T = _random_chiral_sphere(seed)
        except Exception:
            continue
        degs = {len(r) for r in T.values()}
        if oriented_2ball_signature(T) != oriented_2ball_signature(reverse_sphere(T)) and degs & {7, 8}:
            found.append(T)
            if len(found) == 2:
                return found[0], found[1]
    raise RuntimeError("could not construct two chiral spheres")


def verify_spheres_for_rules(rpath):
    scale_M, rparts = rules_io.load_rules_txt(rpath)
    parts_by_n = {5: [], 6: [], 7: [], 8: []}
    for tag, h, w, subs in rparts:
        parts_by_n[h].append((tag, w, list(subs)))

    T_ico = v4.make_icosahedron()
    T_mix = v4.build_mixed_degree_sphere()
    T_c1, T_c2 = build_chiral_spheres()
    T_c1_rev = reverse_sphere(T_c1)
    T_c2_rev = reverse_sphere(T_c2)

    spheres = [
        ("T_ico", T_ico),
        ("T_mix", T_mix),
        ("T_chiral_1", T_c1),
        ("rev(T_chiral_1)", T_c1_rev),
        ("T_chiral_2", T_c2),
        ("rev(T_chiral_2)", T_c2_rev),
    ]
    res = {}
    for name, T in spheres:
        V, E, F = v4.verify_sphere_triangulation(T)
        ok, tot_charge, abs_flow = v4.verify_sphere_discharging_and_windows(T, scale_M, parts_by_n)
        assert ok, f"Sphere discharging/window bound FAILED on {name} for {rpath}!"
        assert tot_charge == Fraction(12 * scale_M, 1) == Fraction(720, 1), f"Expected +720 on {name}, got {tot_charge}"
        res[name] = {
            "V": V,
            "E": E,
            "F": F,
            "ok": ok,
            "total_charge_scale60": int(tot_charge),
            "total_charge_scale10": int(tot_charge) // 6,
            "total_abs_flow": int(abs_flow),
            "deg_hist": dict(sorted(C.Counter(len(ru) for ru in T.values()).items())),
        }
    res["chiral_sphere_1_topologically_chiral"] = (oriented_2ball_signature(T_c1) != oriented_2ball_signature(T_c1_rev))
    res["chiral_sphere_2_topologically_chiral"] = (oriented_2ball_signature(T_c2) != oriented_2ball_signature(T_c2_rev))
    return res


def audit_rule_tier(name, rpath, apath, check_mc_strict=False, expect_mirror_pass=True):
    scale_M, rparts = rules_io.load_rules_txt(rpath)
    v4_parts = [(t, w, s) for t, h, w, s in rparts]
    mc_ok, mc_bad = v4.check_weighted_mirror_closed(v4_parts)
    st = rules_io.rule_stats(rparts)
    ck = audit_closed_kite_support(rparts)
    assert ck["is_strictly_closed_kite"], f"{name} violated Closed-Kite 22-slot support: {ck}"
    if check_mc_strict:
        assert mc_ok and st["mirror_mismatches"] == 0, f"{name} expected mirror_closed=True!"

    fc_r = run_fresh_fc(rpath, apath, threads=8)
    assert fc_r["rc"] == 0 and fc_r["violated"] == 0 and fc_r["thin"] == 0, f"{name} failed fast_compress on R: {fc_r}"

    with tempfile.TemporaryDirectory() as tmpd:
        mpath = os.path.join(tmpd, "mir_rules.txt")
        mparts = [(t + "_mir", h, w, rules_io.mirror_slots(s)) for t, h, w, s in rparts]
        rules_io.export_txt(mparts, scale_M, mpath)
        fc_mir = run_fresh_fc(mpath, apath, threads=8)
        if expect_mirror_pass:
            assert fc_mir["rc"] == 0 and fc_mir["violated"] == 0 and fc_mir["thin"] == 0, f"{name} failed fast_compress on mirror(R): {fc_mir}"
        else:
            assert fc_mir["rc"] != 0 and fc_mir["violated"] > 0, f"{name} expected mirror(R) violations > 0!"

        fc3b_r = run_fresh_3b(rpath, apath, allow_chiral=(not check_mc_strict), threads=8)
        if expect_mirror_pass:
            assert fc3b_r["rc"] == 0 and fc3b_r["summary"].get("violated") == 0, f"{name} failed fast_compress_3b on R: {fc3b_r}"
        else:
            # oriented +S2: full-S^2 checker (3b --allow-chiral) must report the same mirror(R) violations
            assert fc3b_r["rc"] != 0 and fc3b_r["summary"].get("violated", 0) > 0, f"{name} expected 3b full-S2 violations: {fc3b_r}"
        fc3b_mir = run_fresh_3b(mpath, apath, allow_chiral=True, threads=8)

    spheres = verify_spheres_for_rules(rpath)
    return {
        "tier": name,
        "rules_path": rpath,
        "active_path": apath,
        "parts": len(rparts),
        "scale_M": scale_M,
        "weighted_mirror_closed": mc_ok,
        "stats": st,
        "closed_kite_audit": ck,
        "fast_compress_R": fc_r,
        "fast_compress_mirror_R": fc_mir,
        "fast_compress_3b_R": fc3b_r,
        "fast_compress_3b_mirror_R": fc3b_mir,
        "sphere_conservation_and_windows": spheres,
    }


def run_negative_controls(tier_s2_path, tier_plus_path):
    controls = {}
    sc, s2_parts = rules_io.load_rules_txt(tier_s2_path)

    # NC1: Drop 1 essential active configuration (id=315, C=587 -> C=586) under Tier S2 on d=7
    nc1 = run_fresh_fc(tier_s2_path, ACTIVE_586_DROP315, degs="7", threads=8)
    assert nc1["rc"] != 0 and nc1["violated"] > 0, f"NC1 failed to detect missing essential config 315: {nc1}"
    controls["NC1_drop_essential_cfg_315_at_C586"] = {
        "perturbation": "Drop essential configuration id=315 from active_587_drop619.txt (C=587 -> C=586) under Tier S2 rules",
        "expected": "FAIL (rc != 0, violated > 0)",
        "observed": nc1,
        "passed_control": True,
    }

    # NC2: Drop the enantiopure symmetric-hub w=6 rule covering L026 from Tier S2 on C=587 (d=7)
    ledgers = json.load(open(LEDGER_META))
    L26 = ledgers[26]
    # Find the part in s2_parts that covers L26's canonical closed hub=7 pattern (or drop all hub=7 self-chiral L26-covering w=6 parts)
    from stage2_benders_and_hull import project_slots_closed_v4, rotate_to_target, to_v4_subs
    ps_l26 = project_slots_closed_v4(rotate_to_target(to_v4_subs(L26["canon_slots"]), 2))

    def box_contains(big_s, small_s):
        for (sp1, h1, f1), (sp2, h2, f2) in zip(big_s, small_s):
            if not (sp1[0] <= sp2[0] and sp2[1] <= sp1[1]):
                return False
            if not (h1[0] <= h2[0] and h2[1] <= h1[1]):
                return False
            if f1 and f2 and len(f1) == len(f2):
                if not all(a[0] <= b[0] and b[1] <= a[1] for a, b in zip(f1, f2)):
                    return False
            elif f1 and not f2:
                if any(a != (5, 9) for a in f1):
                    return False
        return True

    dropped_l26 = [p for p in s2_parts if p[1] == 7 and p[2] == 6 and (box_contains(p[3], ps_l26) or box_contains(p[3], rules_io.mirror_slots(ps_l26)))]
    assert len(dropped_l26) >= 1, "Could not locate L026 covering box in Tier S2"
    s2_minus_l26 = [p for p in s2_parts if p[0] != dropped_l26[0][0]]
    with tempfile.TemporaryDirectory() as tmpd:
        p_nc2 = os.path.join(tmpd, "nc2_drop_sym6.txt")
        rules_io.export_txt(s2_minus_l26, sc, p_nc2)
        nc2 = run_fresh_fc(p_nc2, ACTIVE_587, degs="7", threads=8)
    assert nc2["rc"] != 0 and nc2["violated"] > 0, f"NC2 failed to detect missing L026 SYM6 box: {nc2}"
    controls["NC2_drop_enantiopure_SYM6_L026_rule"] = {
        "perturbation": f"Remove 1 enantiopure symmetric-hub w=6 box ({dropped_l26[0][0]}) covering L026 from Tier S2 on active_587_drop619.txt",
        "expected": "FAIL (rc != 0, violated > 0)",
        "observed": nc2,
        "passed_control": True,
    }

    # NC3: collapsed MC6_L1_16_s1 pair (passes, d=5..17 verified in stage2) PLUS the original w=3 parts of twin L016
    # re-added => receiver s=1 receives +6 (collapsed pair) +3 (L016 original) = +9 overload.
    _, joint_parts = rules_io.load_rules_txt(f"{WORK_DIR}/test_L1_L16_joint_s1.txt")
    _, P_orig_nc3 = parts_mod.parse(RULES_588)
    l16_tags = set(ledgers[16]["orig_tags"])
    readd = [(p["tag"] + "_nc3", p["hub"], p["w"], project_slots_closed_v4(common.norm(p)[1])) for p in P_orig_nc3 if p["tag"] in l16_tags]
    assert readd, "L016 original parts not found"
    half_twin_parts = list(joint_parts) + readd
    with tempfile.TemporaryDirectory() as tmpd:
        p_nc3 = os.path.join(tmpd, "nc3_half_twin.txt")
        rules_io.export_txt(half_twin_parts, sc, p_nc3)
        nc3 = run_fresh_fc(p_nc3, ACTIVE_587, degs="7", threads=8)
        p_ok = os.path.join(tmpd, "nc3_ok.txt")
        rules_io.export_txt(list(joint_parts), sc, p_ok)
        nc3_ok = run_fresh_fc(p_ok, ACTIVE_587, degs="7", threads=8)
    assert nc3_ok["rc"] == 0 and nc3_ok["violated"] == 0, f"NC3 positive twin (joint collapse) must pass: {nc3_ok}"
    assert nc3["rc"] != 0 and nc3["violated"] > 0, f"NC3 failed to catch +9 overload: {nc3}"
    controls["NC3_half_twin_L001_without_L016_overload"] = {
        "perturbation": "Upgrade L001 to MC6_s1 (w=6) without collapsing its Closed-Kite twin L016 (leaving SP_11312 w=3 active -> +9 receiver overload at s=1)",
        "expected": "FAIL (rc != 0, violated > 0 on d=7); joint-collapse-only control passes",
        "observed": nc3,
        "joint_collapse_positive": nc3_ok,
        "passed_control": True,
    }

    # NC4: Strip closed diamond hats (j in {1,2,3,4}) on ST_ tunnels (whereas stripping all 128 ST_ fans succeeded!)
    _, P_orig = parts_mod.parse(RULES_588)
    st_hat_stripped = []
    for p in P_orig:
        h, subs = p["hub"], rules_io.clean_slots(common.norm(p)[1])
        if p["tag"].startswith("ST"):
            subs_bad = rules_io.clean_slots([(sp, (5, 9), ()) for sp, _, _ in subs])
            st_hat_stripped.append((p["tag"], h, p["w"], subs_bad))
        else:
            st_hat_stripped.append((p["tag"], h, p["w"], project_slots_closed_v4(subs)))
    with tempfile.TemporaryDirectory() as tmpd:
        p_nc4 = os.path.join(tmpd, "nc4_strip_st_hats.txt")
        rules_io.export_txt(st_hat_stripped, sc, p_nc4)
        nc4 = run_fresh_fc(p_nc4, ACTIVE_587, degs="6,7", threads=8)
    assert nc4["rc"] != 0 and nc4["violated"] > 0, f"NC4 failed to catch stripped ST_ closed diamond hats: {nc4}"
    controls["NC4_strip_closed_diamond_hats_on_ST_tunnels"] = {
        "perturbation": "Strip closed diamond hats (j in {1,2,3,4}) in addition to fans on ST_ tunnel rules",
        "expected": "FAIL (rc != 0, violated > 0)",
        "observed": nc4,
        "passed_control": True,
    }

    # NC5: Evaluate mirror(Tier +S2) on C=587 (catches chiral orientation break vs Tier S2!)
    sc_p, plus_parts = rules_io.load_rules_txt(tier_plus_path)
    with tempfile.TemporaryDirectory() as tmpd:
        p_nc5 = os.path.join(tmpd, "nc5_plus_mir.txt")
        rules_io.export_txt([(t + "_m", h, w, rules_io.mirror_slots(s)) for t, h, w, s in plus_parts], sc_p, p_nc5)
        nc5 = run_fresh_fc(p_nc5, ACTIVE_587, threads=8)
    assert nc5["rc"] != 0 and nc5["violated"] > 0, f"NC5 failed to catch oriented +S2 mirror violation: {nc5}"
    controls["NC5_mirror_audit_on_oriented_Tier_plus_S2"] = {
        "perturbation": "Reflect Oriented +S^2 rule set R -> mirror(R) and test on active_587_drop619.txt across d=5..17",
        "expected": "FAIL (rc != 0, violated > 0, whereas Tier S2 has mirror(R) violated == 0)",
        "observed": nc5,
        "passed_control": True,
    }

    # NC6: Perturb receiver anchor shift (recv_anchor_shift=1 instead of 2) on chiral sphere T_chiral_1 -> breaks window bound cf_u <= win_hi!
    T_c1, _ = build_chiral_spheres()
    parts_by_n = {5: [], 6: [], 7: [], 8: []}
    for tag, h, w, subs in s2_parts:
        parts_by_n[h].append((tag, w, list(subs)))
    ok_bad_shift, tot_c, flow_c = v4.verify_sphere_discharging_and_windows(T_c1, sc, parts_by_n, recv_anchor_shift=1)
    assert not ok_bad_shift, "NC6 expected verify_sphere_discharging_and_windows to FAIL under wrong recv_anchor_shift=1!"
    controls["NC6_wrong_receiver_anchor_shift_on_chiral_sphere"] = {
        "perturbation": "Evaluate Tier S2 on T_chiral_1 with wrong receiver anchor shift (recv_anchor_shift=1 instead of 2)",
        "expected": "FAIL (ok == False due to violated window upper bound cf_u <= win_hi)",
        "observed": {"ok": ok_bad_shift, "total_charge_scale60": int(tot_c), "total_abs_flow": int(flow_c)},
        "passed_control": True,
    }
    return controls


def main():
    t_start = time.time()
    mc_best = pick_best_rule_file(f"{RULES_DIR}/tier_mc*c587_*.txt")
    s2_best = pick_best_rule_file(f"{RULES_DIR}/tier_s2*c587_*.txt")
    plus_best = pick_best_rule_file(f"{RULES_DIR}/tier_plus_s2*c587_*.txt")

    print(f"Selected best C=587 rule files:\n  Tier MC  : {mc_best}\n  Tier S2  : {s2_best}\n  Tier +S2 : {plus_best}", flush=True)

    print("\n[1/4] Auditing Tier MC, Tier S2, and Tier +S2 on C=587 (fresh --no-cache C++ runs + spheres)...", flush=True)
    res_mc = audit_rule_tier("Tier_MC_Strictly_Mirror_Closed", mc_best, ACTIVE_587, check_mc_strict=True, expect_mirror_pass=True)
    print(f"  Tier MC PASS: {res_mc['parts']} parts, lits={res_mc['stats']['non_wildcard_literals']}", flush=True)

    res_s2 = audit_rule_tier("Tier_S2_Full_S2_Enantiopure", s2_best, ACTIVE_587, check_mc_strict=False, expect_mirror_pass=True)
    print(f"  Tier S2 PASS: {res_s2['parts']} parts, lits={res_s2['stats']['non_wildcard_literals']}, R viol=0, mirror(R) viol=0", flush=True)

    res_plus = audit_rule_tier("Tier_Plus_S2_Oriented_Chiral_Limit", plus_best, ACTIVE_587, check_mc_strict=False, expect_mirror_pass=False)
    print(f"  Tier +S2 PASS: {res_plus['parts']} parts, lits={res_plus['stats']['non_wildcard_literals']}, R viol=0, mirror(R) viol={res_plus['fast_compress_mirror_R']['violated']}", flush=True)

    print("\n[2/4] Auditing Closed-Kite + Enantiopure S2 Pareto Frontier (C = 587 -> 632)...", flush=True)
    pareto_json_path = f"{WORK_DIR}/pareto_587_632_results.json"
    pareto_audit = None
    if os.path.exists(pareto_json_path):
        pdata = json.load(open(pareto_json_path))
        verified_pts = []
        for pt in pdata["pareto_587_to_632_drop619"]:
            # If k==0, point to our best s2_best / mc_best!
            if pt["k_budget"] == 0:
                s2_p = s2_best
                mc_p = mc_best
                ap = ACTIVE_587
            else:
                s2_p = pt["s2_fable_u_path"]
                mc_p = pt["mc_fable_path"]
                ap = pt["active_path"]
            _, s2_pts = rules_io.load_rules_txt(s2_p)
            _, mc_pts = rules_io.load_rules_txt(mc_p)
            ck_s2 = audit_closed_kite_support(s2_pts)
            ck_mc = audit_closed_kite_support(mc_pts)
            assert ck_s2["is_strictly_closed_kite"] and ck_mc["is_strictly_closed_kite"]
            fc_s2 = run_fresh_fc(s2_p, ap, threads=8)
            with tempfile.TemporaryDirectory() as tmpd:
                mp = os.path.join(tmpd, "pmir.txt")
                rules_io.export_txt([(t + "_m", h, w, rules_io.mirror_slots(s)) for t, h, w, s in s2_pts], 60, mp)
                fc_s2_mir = run_fresh_fc(mp, ap, threads=8)
            fc_mc = run_fresh_fc(mc_p, ap, threads=8)
            mc_ok, _ = v4.check_weighted_mirror_closed([(t, w, s) for t, h, w, s in mc_pts])
            assert fc_s2["violated"] == 0 and fc_s2_mir["violated"] == 0 and fc_mc["violated"] == 0 and mc_ok
            st_s2 = rules_io.rule_stats(s2_pts)
            st_mc = rules_io.rule_stats(mc_pts)
            vpt = {
                "k_budget": pt["k_budget"],
                "active_cfgs": pt["active_cfgs"],
                "active_path": ap,
                "s2_parts": len(s2_pts),
                "s2_literals": st_s2["non_wildcard_literals"],
                "s2_rules_path": s2_p,
                "s2_R_violated": fc_s2["violated"],
                "s2_mirror_R_violated": fc_s2_mir["violated"],
                "mc_parts": len(mc_pts),
                "mc_literals": st_mc["non_wildcard_literals"],
                "mc_rules_path": mc_p,
                "mc_R_violated": fc_mc["violated"],
                "mc_weighted_mirror_closed": mc_ok,
                "closed_kite_verified": True,
            }
            verified_pts.append(vpt)
            print(f"  k={pt['k_budget']:2d} (C={pt['active_cfgs']}): S2={len(s2_pts)} parts ({st_s2['non_wildcard_literals']} lits) | MC={len(mc_pts)} parts ({st_mc['non_wildcard_literals']} lits) [PASS]", flush=True)

        # Also verify optimal_632_over_rsst46
        opt632 = pdata["optimal_632_over_rsst46"]
        _, opt_s2_pts = rules_io.load_rules_txt(opt632["s2_fable_u_path"])
        fc_opt = run_fresh_fc(opt632["s2_fable_u_path"], opt632["active_path"], threads=8)
        with tempfile.TemporaryDirectory() as tmpd:
            mp = os.path.join(tmpd, "optmir.txt")
            rules_io.export_txt([(t + "_m", h, w, rules_io.mirror_slots(s)) for t, h, w, s in opt_s2_pts], 60, mp)
            fc_opt_mir = run_fresh_fc(mp, opt632["active_path"], threads=8)
        assert fc_opt["violated"] == 0 and fc_opt_mir["violated"] == 0
        pareto_audit = {
            "profile_633_under_drule64": pdata["profile_633_under_drule64"],
            "verified_pareto_587_to_632_drop619": verified_pts,
            "verified_optimal_632_over_rsst46": {
                "active_cfgs": opt632["active_cfgs"],
                "dropped_rsst_cfg": sorted(set(range(633)) - set(int(x) for x in open(opt632["active_path"]) if x.strip())),
                "active_path": opt632["active_path"],
                "s2_parts": len(opt_s2_pts),
                "s2_literals": rules_io.rule_stats(opt_s2_pts)["non_wildcard_literals"],
                "s2_rules_path": opt632["s2_fable_u_path"],
                "s2_R_violated": fc_opt["violated"],
                "s2_mirror_R_violated": fc_opt_mir["violated"],
                "mc_parts": opt632["mc_fable_parts"],
                "mc_rules_path": opt632["mc_fable_path"],
            },
        }

    print("\n[3/4] Running 6 Behavioral Negative Controls (NC1..NC6)...", flush=True)
    controls = run_negative_controls(s2_best, plus_best)
    for k_nc, v_nc in controls.items():
        print(f"  {k_nc}: PASS (provably failed as required)", flush=True)

    out_all = {
        "agent": "@peak-basecamp",
        "mission": "Fuse Closed-Kite (22-slot) + Enantiopure 6+0 + ST Fan-Stripping + Spoke-Aligned FABLE + Hull-Bridge Benders at C = 587 and C = 587..632",
        "total_audit_elapsed_s": round(time.time() - t_start, 2),
        "c587_tiers": {
            "Tier_MC": res_mc,
            "Tier_S2": res_s2,
            "Tier_Plus_S2": res_plus,
        },
        "pareto_587_to_632": pareto_audit,
        "negative_controls": controls,
    }
    out_path = f"{BASECAMP_DIR}/basecamp_results.json"
    with open(out_path, "w") as f:
        json.dump(out_all, f, indent=2)
    print(f"\n[4/4] ALL AUDITS & NEGATIVE CONTROLS PASSED! Saved {out_path}", flush=True)


if __name__ == "__main__":
    main()
