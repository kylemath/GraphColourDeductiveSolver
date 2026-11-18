#!/usr/bin/env python3
"""Independent Zero-Trust Verification for A1 (@peak-basecamp)."""
import json
import os
import re
import subprocess
import sys
import tempfile
import time

BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
BIN_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
ACTIVE_587 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_587_drop619.txt"

A1_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp"
VER_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/verification"

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine")
import verify_3ball as v3b


def write_mirror_rules(rules_path, out_path):
    scale_M, parts = v3b.load_rules_3b(rules_path, allow_chiral=True)
    with open(out_path, "w") as f:
        f.write(f"SCALE {scale_M}\nPARTS {len(parts)}\n")
        for tag, n_u, n_v, w, subs_u, subs_v in parts:
            assert n_v == 0
            ms = v3b.mirror_subs_u(subs_u)
            toks = [f"{tag}_mir", str(n_u), str(w)]
            for (sp_lo, sp_hi), (hat_lo, hat_hi), fans in ms:
                toks.extend([str(sp_lo), str(sp_hi), str(hat_lo), str(hat_hi), str(len(fans))])
                for fl, fh in fans:
                    toks.extend([str(fl), str(fh)])
            f.write(" ".join(toks) + "\n")


def run_sep(binary, rules_path, active_path, label, allow_chiral=False):
    t0 = time.time()
    out_path = os.path.join(VER_DIR, f"a1_sep_{label}.jsonl")
    cmd = [binary, "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path,
           "--mode", "sep", "--out", out_path, "--threads", "10"]
    if allow_chiral and binary == BIN_3B:
        cmd.append("--allow-chiral")
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    mk = re.search(r"parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(-?\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", p.stdout)
    md = re.search(r"violated=(\d+)\s+thin=(\d+)", p.stdout)
    res = {
        "label": label,
        "rc": p.returncode,
        "elapsed_s": dt,
        "parts": int(mk.group(1)) if mk else None,
        "active_cfgs": int(mk.group(2)) if mk else None,
        "max_cp": int(mk.group(3)) if mk else None,
        "lambda_star": mk.group(4) if mk else None,
        "tail_d0": int(mk.group(5)) if mk else None,
        "violated": int(md.group(1)) if md else None,
        "thin": int(md.group(2)) if md else None,
    }
    print(f"[SEP] {label}: {res}", flush=True)
    return res


def check_rules_and_spheres(rules_path, label):
    scale_M, parts = v3b.load_rules_3b(rules_path, allow_chiral=True)
    closed, bad = v3b.check_weighted_mirror_closed_3b(parts)
    by_nu = {}
    for p in parts:
        by_nu.setdefault(p[1], []).append(p)
    spheres = {}
    for name, fn in [("ico", v3b.make_icosahedron), ("mixed", v3b.build_mixed_degree_sphere), ("deg9", v3b.build_deg9_sphere)]:
        T = fn()
        v3b.verify_sphere_discharging_and_windows_3b(T, scale_M, by_nu)
        spheres[name] = f"PASS (+{12 * scale_M})"
    # Also test mirror reversal of deg9 sphere
    T_deg9 = v3b.build_deg9_sphere()
    T_deg9_rev = {u: list(reversed(nbrs)) for u, nbrs in T_deg9.items()}
    v3b.verify_sphere_discharging_and_windows_3b(T_deg9_rev, scale_M, by_nu)
    spheres["deg9_rev"] = f"PASS (+{12 * scale_M})"
    res = {"label": label, "scale_M": scale_M, "parts": len(parts), "mirror_closed": closed, "spheres": spheres}
    print(f"[RULES] {res}", flush=True)
    return res


def main():
    active_ids = [int(l.strip()) for l in open(ACTIVE_587) if l.strip()]
    assert len(active_ids) == 587 and all(0 <= i < 633 for i in active_ids)
    print(f"[ACTIVE] Verified {len(active_ids)} RSST-subset configs in active_587_drop619.txt", flush=True)

    mc_rules = os.path.join(A1_DIR, "rules/tier_mc_hull_c587_259.txt")
    s2_rules = os.path.join(A1_DIR, "rules/tier_s2_hull_c587_254.txt")
    ps2_rules = os.path.join(A1_DIR, "rules/tier_plus_s2_hull_c587_191.txt")

    mc_mir = os.path.join(VER_DIR, "a1_mc_mir.txt")
    s2_mir = os.path.join(VER_DIR, "a1_s2_mir.txt")
    ps2_mir = os.path.join(VER_DIR, "a1_ps2_mir.txt")
    write_mirror_rules(mc_rules, mc_mir)
    write_mirror_rules(s2_rules, s2_mir)
    write_mirror_rules(ps2_rules, ps2_mir)

    summary = {"rules": [], "sep": []}
    summary["rules"].append(check_rules_and_spheres(mc_rules, "Tier_MC_259"))
    summary["rules"].append(check_rules_and_spheres(s2_rules, "Tier_S2_254"))
    summary["rules"].append(check_rules_and_spheres(ps2_rules, "Tier_PlusS2_191"))

    summary["sep"].append(run_sep(FAST_COMPRESS, mc_rules, ACTIVE_587, "mc_2b_R"))
    summary["sep"].append(run_sep(BIN_3B, mc_rules, ACTIVE_587, "mc_3b_R", allow_chiral=False))
    summary["sep"].append(run_sep(FAST_COMPRESS, s2_rules, ACTIVE_587, "s2_2b_R"))
    summary["sep"].append(run_sep(FAST_COMPRESS, s2_mir, ACTIVE_587, "s2_2b_mirR"))
    summary["sep"].append(run_sep(BIN_3B, s2_rules, ACTIVE_587, "s2_3b_R", allow_chiral=True))
    summary["sep"].append(run_sep(FAST_COMPRESS, ps2_rules, ACTIVE_587, "ps2_2b_R"))
    summary["sep"].append(run_sep(FAST_COMPRESS, ps2_mir, ACTIVE_587, "ps2_2b_mirR"))

    # Spot-check k=45 Pareto point (C=627, R=94)
    p45_dir = os.path.join(A1_DIR, "pareto_points")
    p45_rules = [f for f in os.listdir(p45_dir) if "k45" in f and "s2" in f.lower() and f.endswith(".txt")]
    p45_act = [f for f in os.listdir(p45_dir) if "k45" in f and "active" in f.lower() and f.endswith(".txt")]
    if p45_rules and p45_act:
        r_p = os.path.join(p45_dir, p45_rules[0])
        a_p = os.path.join(p45_dir, p45_act[0])
        r_mir = os.path.join(VER_DIR, "a1_p45_mir.txt")
        write_mirror_rules(r_p, r_mir)
        summary["sep"].append(run_sep(FAST_COMPRESS, r_p, a_p, "pareto_k45_R"))
        summary["sep"].append(run_sep(FAST_COMPRESS, r_mir, a_p, "pareto_k45_mirR"))

    with open(os.path.join(VER_DIR, "a1_verification.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print("[DONE] Wrote a1_verification.json", flush=True)


if __name__ == "__main__":
    main()
