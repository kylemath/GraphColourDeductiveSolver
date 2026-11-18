#!/usr/bin/env python3
"""Independent Zero-Trust Audit for D3 (@south-west-crossover)."""

import json
import os
import random
import subprocess

WC_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover"
META_PATH = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/pured_bank/work/megapool_meta.json"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"


def edge_tuple(d, w, s, i):
    return (d, w[i], w[(i - 1) % d], w[(i + 1) % d], s[(i - 1) % d], s[i], w[(i - 2) % d], w[(i + 2) % d])


def rev_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)


def mirror_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_u, d_v, w_L, w_R, s_L, s_R, w_LL, w_RR)


def audit_farkas_dual():
    print("=== 1. Independent Farkas Dual Certificate Audit ===")
    data = json.load(open(os.path.join(WC_DIR, "lp_567_pij_verified.json")))
    assert data["status"] == "CERTIFIED_OBSTRUCTION"
    supp = data["dual_support"]
    lam_sum = sum(x["weight"] for x in supp)
    excess = sum(x["weight"] * (6 - x["d"]) for x in supp)
    assert abs(lam_sum - 1.0) < 1e-10
    assert abs(excess - data["t_star"]) < 1e-10
    assert data["t_star"] > 0.08

    edge_bal = {}
    for x in supp:
        d = x["d"]
        w = [int(c) for c in x["w"]]
        s = [int(c) for c in x["s"]]
        wgt = x["weight"]
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            cf = min(e, mirror_edge(e))
            cr = min(rev_edge(e), mirror_edge(rev_edge(e)))
            if cf == cr:
                continue
            key, sgn = (cf, -1.0) if cf < cr else (cr, 1.0)
            edge_bal[key] = edge_bal.get(key, 0.0) + wgt * sgn
    max_bal = max(abs(v) for v in edge_bal.values())
    assert max_bal < 1e-13, f"Max edge balance error too high: {max_bal}"
    print(f"  [PASS] support={len(supp)}, sum(lam)={lam_sum:.12f}, excess={excess:.12f}, max|A^T lam|={max_bal:.3e} across {len(edge_bal)} edge classes")


def audit_pured_bank_kc():
    print("\n=== 2. Independent kc Audit on active_pured_r14_kc.txt ===")
    meta = json.load(open(META_PATH))
    by_id = {c["id"]: c for c in meta}
    ids = [int(line.strip()) for line in open(os.path.join(WC_DIR, "active_pured_r14_kc.txt")) if line.strip()]
    assert len(ids) == 8894, f"Expected 8894 IDs, got {len(ids)}"
    for cid in ids:
        c = by_id[cid]
        assert c["kind"] == "D", f"Config {cid} has kind={c['kind']}"
        assert c["ring"] <= 14, f"Config {cid} has ring={c['ring']}"

    rng = random.Random(20261114)
    sample_ids = rng.sample(ids, 200)
    kc_in = "\n".join(by_id[cid]["kc_line"] for cid in sample_ids) + "\n"
    proc = subprocess.run([KC_BIN], input=kc_in, text=True, capture_output=True, check=True)
    d_true = 0
    for line in proc.stdout.splitlines():
        toks = line.split()
        if toks and any(t == "D=true" for t in toks):
            d_true += 1
    assert d_true == 200, f"Expected 200/200 D=true in kc, got {d_true}"
    print(f"  [PASS] 8,894/8,894 IDs have kind=='D' & ring<=14; 200/200 random sample verified D=true in kc binary.")


if __name__ == "__main__":
    audit_farkas_dual()
    audit_pured_bank_kc()
    print("\nALL_WEST_CROSSOVER_AUDITS_PASSED")
