#!/usr/bin/env python3
"""Independent Zero-Trust Verification for D2 (@south-east-crossover)."""
import json
import os
import re
import subprocess
import sys
import tempfile
import time

BIN_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
POOL_JSON = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"

D2_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/east_crossover"
VER_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/verification"

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine")
import verify_3ball as v3b


def run_sep_all_degs(rules_path, active_path, label):
    t0 = time.time()
    out_path = os.path.join(VER_DIR, f"d2_sep_{label}.jsonl")
    cmd = [
        BIN_3B, "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path,
        "--mode", "sep", "--out", out_path, "--threads", "10",
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    karp_line, done_line = "", ""
    for line in p.stdout.splitlines():
        if line.startswith("[KARP-3B]"):
            karp_line = line.strip()
        elif line.startswith("[DONE]"):
            done_line = line.strip()
    mk = re.search(r"parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(-?\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", karp_line)
    mdone = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
    res = {
        "label": label,
        "rc": p.returncode,
        "elapsed_s": dt,
        "parts": int(mk.group(1)) if mk else None,
        "active_cfgs": int(mk.group(2)) if mk else None,
        "max_cp": int(mk.group(3)) if mk else None,
        "lambda_star": mk.group(4) if mk else None,
        "tail_d0": int(mk.group(5)) if mk else None,
        "violated": int(mdone.group(1)) if mdone else None,
        "thin": int(mdone.group(2)) if mdone else None,
    }
    print(f"[SEP d=5..17] {label}: {res}", flush=True)
    return res


def check_kc_all_non_rsst(active_path):
    ids = [int(l.strip()) for l in open(active_path) if l.strip()]
    non_rsst = [i for i in ids if i >= 633]
    with open(POOL_JSON) as f:
        cfgs = {c["id"]: c for c in json.load(f)["configs"]}
    missing = [i for i in non_rsst if i not in cfgs]
    assert not missing, f"Missing config ids: {missing}"

    batch_size = 50
    verified = set()
    for start in range(0, len(non_rsst), batch_size):
        batch = non_rsst[start:start + batch_size]
        with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
            name_to_id = {}
            for cid in batch:
                line = cfgs[cid]["kc_line"]
                tf.write(line + "\n")
                name_to_id[line.split()[0]] = cid
            tmp = tf.name
        try:
            p = subprocess.run([KC_BIN, tmp], capture_output=True, text=True)
            for out_line in p.stdout.splitlines():
                if "D=true" in out_line:
                    name = out_line.split()[0]
                    if name in name_to_id:
                        verified.add(name_to_id[name])
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)
    print(f"[KC] Verified {len(verified)}/{len(non_rsst)} non-RSST configs in {os.path.basename(active_path)} (D=true)", flush=True)
    return len(verified), len(non_rsst)


def check_sphere_and_mirror(rules_path):
    scale_M, parts = v3b.load_rules_3b(rules_path, allow_chiral=True)
    closed, bad = v3b.check_weighted_mirror_closed_3b(parts)
    print(f"[RULES] scale={scale_M} parts={len(parts)} mirror_closed={closed} (bad={bad})", flush=True)
    by_nu = {}
    for p in parts:
        by_nu.setdefault(p[1], []).append(p)
    spheres = {}
    for name, fn in [
        ("ico", v3b.make_icosahedron),
        ("mixed", v3b.build_mixed_degree_sphere),
        ("deg9", v3b.build_deg9_sphere),
    ]:
        T = fn()
        v3b.verify_sphere_discharging_and_windows_3b(T, scale_M, by_nu)
        spheres[name] = f"PASS (+{12 * scale_M})"
    print(f"[SPHERE] {spheres}", flush=True)
    return {"scale_M": scale_M, "parts": len(parts), "mirror_closed": closed, "spheres": spheres}


def main():
    summary = {}
    rules_1200 = os.path.join(D2_DIR, "rules_c1200_604.txt")
    summary["rules_check"] = check_sphere_and_mirror(rules_1200)
    summary["kc_active_1400"] = check_kc_all_non_rsst(os.path.join(D2_DIR, "active_1400.txt"))

    milestones = [
        ("1400", os.path.join(D2_DIR, "active_1400.txt"), rules_1200),
        ("1200", os.path.join(D2_DIR, "descent_r604/active_1200.txt"), os.path.join(D2_DIR, "rules_c1200_604.txt")),
        ("1000", os.path.join(D2_DIR, "descent_r604/active_1000.txt"), os.path.join(D2_DIR, "rules_c1000_604.txt")),
        ("900", os.path.join(D2_DIR, "descent_r604/active_900.txt"), os.path.join(D2_DIR, "rules_c900_604.txt")),
        ("750", os.path.join(D2_DIR, "descent_r604/active_750.txt"), os.path.join(D2_DIR, "rules_c750_604.txt")),
        ("700", os.path.join(D2_DIR, "descent_r604/active_700.txt"), os.path.join(D2_DIR, "rules_c700_604.txt")),
        ("633", os.path.join(D2_DIR, "descent_r604/active_633.txt"), os.path.join(D2_DIR, "rules_c633_604.txt")),
        ("588_neg", os.path.join(D2_DIR, "descent_r604/active_588.txt"), rules_1200),
    ]
    summary["sep_all_degs"] = [run_sep_all_degs(r, a, lbl) for lbl, a, r in milestones]
    with open(os.path.join(VER_DIR, "d2_verification.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print("[DONE] Wrote d2_verification.json", flush=True)


if __name__ == "__main__":
    main()
