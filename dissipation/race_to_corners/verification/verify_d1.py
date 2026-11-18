#!/usr/bin/env python3
"""Independent Zero-Trust Verification for D1 (@south-ah-ridge)."""
import collections
import json
import os
import re
import subprocess
import sys
import tempfile
import time

BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"

D1_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge"
VER_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/verification"

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine")
import verify_3ball as v3b


def run_sep(rules_path, active_path, label):
    t0 = time.time()
    out_path = os.path.join(VER_DIR, f"d1_sep_{label}.jsonl")
    cmd = [
        FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path,
        "--mode", "sep", "--out", out_path, "--threads", "10",
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    mk = re.search(r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(-?\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", p.stdout)
    md = re.search(r"violated=(\d+)\s+thin=(\d+)", p.stdout)
    res = {
        "label": label,
        "rc": p.returncode,
        "elapsed_s": dt,
        "scale_M": int(mk.group(1)) if mk else None,
        "parts": int(mk.group(2)) if mk else None,
        "active_cfgs": int(mk.group(3)) if mk else None,
        "max_cp": int(mk.group(4)) if mk else None,
        "lambda_star": mk.group(5) if mk else None,
        "tail_d0": int(mk.group(6)) if mk else None,
        "violated": int(md.group(1)) if md else None,
        "thin": int(md.group(2)) if md else None,
    }
    print(f"[SEP 2B d=5..17] {label}: {res}", flush=True)
    return res


def check_rules(rules_path, label):
    scale_M, parts = v3b.load_rules_3b(rules_path, allow_chiral=True)
    closed, bad = v3b.check_weighted_mirror_closed_3b(parts)
    by_nu = {}
    for p in parts:
        by_nu.setdefault(p[1], []).append(p)
    spheres = {}
    for name, fn in [("ico", v3b.make_icosahedron), ("mixed", v3b.build_mixed_degree_sphere), ("deg9", v3b.build_deg9_sphere)]:
        T = fn()
        v3b.verify_sphere_discharging_and_windows_3b(T, scale_M, by_nu, win_cls=v3b.Window2Ball if hasattr(v3b, "Window2Ball") else v3b.Window3Ball)
        spheres[name] = f"PASS (+{12 * scale_M})"
    res = {"label": label, "scale_M": scale_M, "parts": len(parts), "mirror_closed": closed, "bad": bad, "spheres": spheres}
    print(f"[RULES] {res}", flush=True)
    return res


def check_kc_union(paths):
    ids = set()
    for p in paths:
        for l in open(p):
            if l.strip():
                cid = int(l.strip())
                if cid >= 633:
                    ids.add(cid)
    non_rsst = sorted(ids)
    with open(POOL_JSON) as f:
        cfgs = {c["id"]: c for c in json.load(f)["configs"]}
    verified = set()
    for start in range(0, len(non_rsst), 50):
        batch = non_rsst[start:start + 50]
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
    print(f"[KC] Verified {len(verified)}/{len(non_rsst)} unique non-RSST configs across D1 banks (D=true)", flush=True)
    return len(verified), len(non_rsst)


def main():
    summary = {}
    summary["rules"] = [
        check_rules(os.path.join(D1_DIR, "rules_c1476_487.txt"), "c1476_487"),
        check_rules(os.path.join(D1_DIR, "rules_c1936_487.txt"), "c1936_487"),
        check_rules(os.path.join(D1_DIR, "rules_c1100_604.txt"), "c1100_604"),
    ]
    summary["kc"] = check_kc_union([
        os.path.join(D1_DIR, "active_c1100.txt"),
        os.path.join(D1_DIR, "active_c1476.txt"),
        os.path.join(D1_DIR, "active_c1936.txt"),
        os.path.join(D1_DIR, "active_c2400.txt"),
    ])
    summary["sep"] = [
        run_sep(os.path.join(D1_DIR, "rules_c1476_487.txt"), os.path.join(D1_DIR, "active_c1476.txt"), "c1476_487"),
        run_sep(os.path.join(D1_DIR, "rules_c1936_487.txt"), os.path.join(D1_DIR, "active_c1936.txt"), "c1936_487"),
        run_sep(os.path.join(D1_DIR, "rules_c1100_604.txt"), os.path.join(D1_DIR, "active_c1100.txt"), "c1100_604"),
        run_sep(os.path.join(D1_DIR, "rules_c2400_604.txt"), os.path.join(D1_DIR, "active_c2400.txt"), "c2400_604"),
        run_sep(os.path.join(D1_DIR, "rules_c1100_604.txt"), os.path.join(D1_DIR, "active_pured_3463.txt"), "nc1_pured_3463"),
    ]
    with open(os.path.join(VER_DIR, "d1_verification.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print("[DONE] Wrote d1_verification.json", flush=True)


if __name__ == "__main__":
    main()
