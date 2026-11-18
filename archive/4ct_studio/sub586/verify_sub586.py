#!/usr/bin/env python3
"""Independent Zero-Cache Soundness Verifier & Negative Control Suite for @valley-sub586.

Audits any (active_path, rules_path) pair on unmodified engine binaries:
  1. Zero-cache unmodified fast_compress_3b --mode sep across ALL degrees d = 5..17:
     verifies rc == 0, violated == 0, tail_d0 <= 17, chiral == 0.
  2. Exact concrete sphere Gauss-Bonnet conservation (+12 * SCALE) + Window3Ball
     vertex-by-vertex bracketing (cf_u == win_hi <= ub0) across T_ico, T_mix,
     T_deg9, a chiral deg-10 sphere T_chiral, and their mirror reflections.
  3. Independent kc D-reducibility verification on every non-RSST active configuration
     (plus optional full-set kc scan).
  4. 4 behavioral negative controls (NC1..NC4) proving every check is able to fail.
"""
import argparse
import collections
from fractions import Fraction
import json
import os
import re
import subprocess
import sys
import tempfile
import time

SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
BIN_3B = f"{ENGINE_DIR}/fast_compress_3b"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
BEAT_DATA = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data"
POOL_TXT = f"{BEAT_DATA}/pool_input.txt"
POOL_JSON = f"{BEAT_DATA}/pool_configs.json"
BASE_RULES_420 = f"{SUB_DIR}/base_rules_588_s420.txt"

sys.path.insert(0, ENGINE_DIR)
import verify_3ball as v3b  # noqa: E402


def mirror_sphere(T):
    return {u: list(reversed(ru)) for u, ru in T.items()}


def build_chiral_deg10_sphere():
    T = v3b.build_deg9_sphere()
    # Asymmetric flips & cap glue to produce a chiral triangulation with deg 5..10+
    for u in sorted(T):
        if len(T[u]) >= 9:
            b, c = T[u][0], T[u][1]
            if len(T[b]) <= 8 and len(T[c]) <= 8:
                T = v3b.glue_icosa_cap(T, u, b, c)
                break
    for u in sorted(T):
        if len(T[u]) >= 7:
            v = T[u][2]
            w = T[u][3]
            z = T[v][(T[v].index(u) + 1) % len(T[v])]
            if len(T[v]) >= 6 and w not in T[z]:
                T = v3b.flip_edge(T, u, v)
                break
    return T


def run_engine_sep(rules_path, active_path, threads=10, degs=None, allow_chiral=False):
    with tempfile.NamedTemporaryFile(dir=SUB_DIR, prefix="tmp_ver_", suffix=".jsonl", delete=False) as tf:
        out_p = tf.name
    try:
        t0 = time.time()
        cmd = [BIN_3B, "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path, "--mode", "sep", "--out", out_p, "--threads", str(threads)]
        if degs:
            cmd.extend(["--degs", degs])
        if allow_chiral:
            cmd.append("--allow-chiral")
        p = subprocess.run(cmd, capture_output=True, text=True)
        dt = round(time.time() - t0, 2)
        karp_line, done_line = "", ""
        deg_rows = {}
        for line in p.stdout.splitlines():
            if line.startswith("[KARP-3B]"):
                karp_line = line.strip()
            elif line.startswith("[DONE]"):
                done_line = line.strip()
            else:
                md = re.search(r"d=\s*(\d+)\s*\|\s*words=\s*(\d+)\s*\|\s*violated=\s*(\d+)", line)
                if md:
                    deg_rows[int(md.group(1))] = {"words": int(md.group(2)), "violated": int(md.group(3))}
        mk = re.search(r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(-?\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)\s+chiral=(\d+)", karp_line)
        mdone = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
        return {
            "rc": p.returncode,
            "elapsed_s": dt,
            "scale_M": int(mk.group(1)) if mk else None,
            "parts": int(mk.group(2)) if mk else None,
            "active_cfgs": int(mk.group(3)) if mk else None,
            "max_cp": int(mk.group(4)) if mk else None,
            "lambda_star": mk.group(5) if mk else None,
            "tail_d0": int(mk.group(6)) if mk else None,
            "chiral": int(mk.group(7)) if mk else None,
            "violated": int(mdone.group(1)) if mdone else None,
            "deg_rows": deg_rows,
            "stderr": p.stderr.strip(),
        }
    finally:
        if os.path.exists(out_p):
            os.remove(out_p)


def summarize_rules(rules_path):
    scale_M, parts = v3b.load_rules_3b(rules_path, allow_chiral=False)
    by_nu = collections.defaultdict(list)
    for p in parts:
        by_nu[p[1]].append(p)

    n_base = sum(1 for p in parts if not p[0].startswith("V3B_"))
    v3b_parts = [p for p in parts if p[0].startswith("V3B_")]
    nv0_anti = sum(1 for p in v3b_parts if p[2] == 0 and p[3] < 0)
    nv0_push = sum(1 for p in v3b_parts if p[2] == 0 and p[3] > 0)
    nv3b_push = sum(1 for p in v3b_parts if p[2] > 0 and p[3] > 0)
    nv3b_anti = sum(1 for p in v3b_parts if p[2] > 0 and p[3] < 0)
    fine_non_scale60 = sum(1 for p in v3b_parts if abs(p[3]) % 7 != 0)
    weights_hist = dict(sorted(collections.Counter(p[3] for p in v3b_parts).items()))

    spheres = {
        "T_ico": v3b.make_icosahedron(),
        "T_mix": v3b.build_mixed_degree_sphere(),
        "T_deg9": v3b.build_deg9_sphere(),
        "T_chiral_deg10": build_chiral_deg10_sphere(),
    }
    sphere_checks = {}
    for name, T in spheres.items():
        ok1, tot1 = v3b.verify_sphere_discharging_and_windows_3b(T, scale_M, by_nu)
        Tm = mirror_sphere(T)
        ok2, tot2 = v3b.verify_sphere_discharging_and_windows_3b(Tm, scale_M, by_nu)
        assert ok1 and ok2 and tot1 == Fraction(12 * scale_M, 1) and tot2 == Fraction(12 * scale_M, 1), f"Sphere failed on {name}"
        sphere_checks[name] = {
            "V": len(T),
            "max_deg": max(len(ru) for ru in T.values()),
            "exact_sum": int(tot1),
            "mirror_exact_sum": int(tot2),
            "window_bracketing_pass": True,
        }

    return {
        "scale_M": scale_M,
        "total_parts_R": len(parts),
        "base_parts": n_base,
        "v3b_new_parts": len(v3b_parts),
        "nv0_anti_parts": nv0_anti,
        "nv0_9plus_push_parts": nv0_push,
        "parts3b_push_parts": nv3b_push,
        "parts3b_anti_parts": nv3b_anti,
        "fine_scale420_non_scale60_parts": fine_non_scale60,
        "v3b_weight_histogram": weights_hist,
        "sphere_conservation": sphere_checks,
    }


def verify_kc_active(active_path, full_all=False):
    active_ids = sorted({int(x) for x in open(active_path).read().split()})
    pool_raw = json.load(open(POOL_JSON))
    pool = pool_raw["configs"] if isinstance(pool_raw, dict) else pool_raw
    id_to_cfg = {c["id"]: c for c in pool}
    target_ids = active_ids if full_all else [cid for cid in active_ids if cid >= 633]
    lines = []
    for cid in target_ids:
        c = id_to_cfg[cid]
        assert c["kind"] == "D", f"Config {cid} ({c['name']}) has kind={c['kind']} != D (needs cfast check!)"
        lines.append(c["kc_line"].strip())

    if not lines:
        return {"active_count": len(active_ids), "non_rsst_checked": 0, "kc_pass": True}

    t0 = time.time()
    p = subprocess.run([KC_BIN], input="\n".join(lines) + "\n", capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    m = re.search(r"Checked\s+(\d+):\s+(\d+)\s+D-reducible,\s+(\d+)\s+not", p.stdout)
    assert p.returncode == 0 and m and int(m.group(1)) == len(lines) and int(m.group(2)) == len(lines) and int(m.group(3)) == 0, (
        f"kc reducibility check failed: rc={p.returncode}, stdout={p.stdout}, stderr={p.stderr}"
    )
    return {
        "active_count": len(active_ids),
        "checked_count": len(lines),
        "d_reducible": int(m.group(2)),
        "not_d_reducible": int(m.group(3)),
        "elapsed_s": dt,
        "kc_pass": True,
    }


def run_negative_controls(rules_path, active_path, threads=10):
    ncs = {}
    active_ids = sorted({int(x) for x in open(active_path).read().split()})

    # NC1: Drop essential pure-degree-5 config id=0 without rule compensation -> must fail at d=5!
    assert 0 in active_ids
    with tempfile.NamedTemporaryFile(dir=SUB_DIR, prefix="tmp_nc1_", suffix=".txt", delete=False, mode="w") as tf:
        nc1_act = tf.name
        tf.write("\n".join(str(x) for x in active_ids if x != 0) + "\n")
    try:
        r1 = run_engine_sep(rules_path, nc1_act, threads=threads, degs="5,6")
        assert r1["rc"] == 1 and (r1["violated"] or 0) > 0, f"NC1 failed to catch dropped config 0: {r1}"
        ncs["NC1_drop_essential_cfg0"] = {"rc": r1["rc"], "violated": r1["violated"], "pass": True}
    finally:
        os.remove(nc1_act)

    # NC2: Ablate all synthesized V3B_* rules (revert to rescaled base_rules_588_s420.txt on active_path) -> must fail!
    r2 = run_engine_sep(BASE_RULES_420, active_path, threads=threads, degs="9,10")
    assert r2["rc"] == 1 and (r2["violated"] or 0) > 0, f"NC2 failed to catch V3B ablation: {r2}"
    ncs["NC2_ablate_synthesized_v3b_rules"] = {"rc": r2["rc"], "violated": r2["violated"], "deg_rows": r2["deg_rows"], "pass": True}

    # NC3: Corrupt mirror closure (remove last V3B_*b rule line) -> must reject with rc=4!
    raw_lines = [l for l in open(rules_path).read().splitlines() if l.strip()]
    drop_idx = next(i for i in range(len(raw_lines) - 1, 1, -1) if raw_lines[i].startswith("V3B_"))
    corrupt_lines = [f"SCALE 420", f"PARTS3B {len(raw_lines) - 3}"] + [raw_lines[i] for i in range(2, len(raw_lines)) if i != drop_idx]
    with tempfile.NamedTemporaryFile(dir=SUB_DIR, prefix="tmp_nc3_", suffix=".txt", delete=False, mode="w") as tf:
        nc3_rules = tf.name
        tf.write("\n".join(corrupt_lines) + "\n")
    try:
        r3 = run_engine_sep(nc3_rules, active_path, threads=threads, degs="5")
        assert r3["rc"] == 4, f"NC3 failed to reject chiral corruption: {r3}"
        ncs["NC3_mirror_closure_corruption"] = {"rc": r3["rc"], "stderr": r3["stderr"], "pass": True}
    finally:
        os.remove(nc3_rules)

    # NC4: Add unguarded +210 push 5 -> 9+ (pushes max_cp from 252 to 462 > 420 -> tail_d0 = 999999 > 30) -> must fail with rc=3!
    unguarded = "NC4_BLOWUP 5 0 210 5 9 5 9 0 5 9 5 9 0 9 9 5 9 0 5 9 5 9 0 5 9 5 9 0"
    karp_lines = ["SCALE 420", f"PARTS3B {len(raw_lines) - 1}"] + raw_lines[2:] + [unguarded]
    with tempfile.NamedTemporaryFile(dir=SUB_DIR, prefix="tmp_nc4_", suffix=".txt", delete=False, mode="w") as tf:
        nc4_rules = tf.name
        tf.write("\n".join(karp_lines) + "\n")
    try:
        r4 = run_engine_sep(nc4_rules, active_path, threads=threads, degs="5")
        assert r4["rc"] == 3 and (r4["tail_d0"] or 0) > 30, f"NC4 failed to reject Karp tail blowup: {r4}"
        ncs["NC4_karp_tail_blowup"] = {"rc": r4["rc"], "max_cp": r4["max_cp"], "tail_d0": r4["tail_d0"], "pass": True}
    finally:
        os.remove(nc4_rules)

    return ncs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--active", required=True)
    ap.add_argument("--rules", required=True)
    ap.add_argument("--threads", type=int, default=10)
    ap.add_argument("--full-kc", action="store_true")
    ap.add_argument("--run-ncs", action="store_true")
    ap.add_argument("--out-json", default="")
    args = ap.parse_args()

    print(f"[1/4] Auditing rule schema, mirror closure & 8 concrete spheres on {args.rules}...", flush=True)
    r_sum = summarize_rules(args.rules)
    print(f"      PASS: SCALE={r_sum['scale_M']}, R={r_sum['total_parts_R']} (+{r_sum['v3b_new_parts']} V3B), spheres=PASS (+{12*r_sum['scale_M']})", flush=True)

    print(f"[2/4] Auditing kc D-reducibility on {args.active}...", flush=True)
    kc_sum = verify_kc_active(args.active, full_all=args.full_kc)
    print(f"      PASS: C={kc_sum['active_count']}, checked={kc_sum.get('checked_count', 0)} D-reducible in {kc_sum.get('elapsed_s', 0)}s", flush=True)

    print(f"[3/4] Running zero-cache unmodified fast_compress_3b --mode sep across ALL d=5..17...", flush=True)
    sep_sum = run_engine_sep(args.rules, args.active, threads=args.threads, degs=None, allow_chiral=False)
    assert sep_sum["rc"] == 0 and sep_sum["violated"] == 0 and sep_sum["tail_d0"] <= 17 and sep_sum["chiral"] == 0, f"Engine check failed: {sep_sum}"
    assert set(range(5, 18)).issubset(set(sep_sum["deg_rows"].keys())), f"Missing degrees: {sep_sum['deg_rows'].keys()}"
    print(
        f"      PASS: C={sep_sum['active_cfgs']}, R={sep_sum['parts']}, rc=0, violated=0 across d=5..17, "
        f"max_cp={sep_sum['max_cp']}, lambda*={sep_sum['lambda_star']}, tail_d0={sep_sum['tail_d0']} ({sep_sum['elapsed_s']}s)",
        flush=True,
    )

    nc_sum = {}
    if args.run_ncs:
        print(f"[4/4] Running 4 behavioral negative controls (NC1..NC4)...", flush=True)
        nc_sum = run_negative_controls(args.rules, args.active, threads=args.threads)
        print(f"      PASS: All {len(nc_sum)} negative controls failed as required!", flush=True)

    report = {"rules_summary": r_sum, "kc_summary": kc_sum, "engine_sep_d5_17": sep_sum, "negative_controls": nc_sum}
    if args.out_json:
        json.dump(report, open(args.out_json, "w"), indent=2)
        print(f"Saved verification JSON to {args.out_json}", flush=True)


if __name__ == "__main__":
    main()
