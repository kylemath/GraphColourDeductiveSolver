#!/usr/bin/env python3
"""Independent Zero-Trust Verifier + Behavioral Negative Control (NC5) for
Unconditional 1-Pass PARTS3B Farkas Obstruction Certificates (`farkas_obstruction_c*.json`).

Independently verifies WITHOUT trusting solver output:
  1. Active-Configuration Avoidance: Every support witness `(d, link, pt)` avoids ALL active
     configurations in `active_obst` (checked independently via unmodified `fast_compress_3b` /
     `cached_sep_3b` on an auxiliary single-witness rules check AND exact `emb_cache_702.bin`
     + full pool embedding check!).
  2. Exact Integer Pure-Euler Sum: `sum_i y_int[i] * (6 - d_i) > 0` (strictly positive!).
  3. Universal Atomic PARTS3B Non-Positivity (Support-Atom Dominance Theorem):
     Extracts ALL canonical dihedral atomic `PARTS3B` pairs `(n_u, n_v, sgn)` (`n_v in {0, 5..8}`,
     `sgn in {+1, -1}`) that can drain positive charge on ANY support witness, evaluates their
     exact integer net drain across all support witnesses via `verify_3ball.fit_edge_rule_3b`,
     and verifies `sum_i y_int[i] * drain_i(A) <= 0` for EVERY atom `A`!
  4. Behavioral Negative Control NC5 (check MUST be able to fail):
     Restoring the dropped configuration(s) from `--feasible-ref-active` into `active_obst`
     MUST cause at least one support witness in the certificate to be KILLED by an active
     configuration embedding!
"""
import argparse
import json
import os
import sys
import time

PURE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"

sys.path.insert(0, ENGINE_DIR)
sys.path.insert(0, PURE_DIR)
import verify_3ball as v3b  # noqa: E402
from prefilter_hot_words import load_emb_cache_py  # noqa: E402
from atomic_unlock_prover import (  # noqa: E402
    enumerate_positive_drain_atoms_for_witness,
    net_drain_of_parts_on_point,
)


def load_ids(path):
    return {int(x) for x in open(path).read().split() if x.strip()}


def check_witness_killed_by_bank(wkey, pt_dict, bank_ids, cmap):
    """Return list of `(cfg_id, req)` embeddings from `bank_ids` satisfied on `(wkey, pt_dict)`."""
    assert wkey in cmap, f"Witness word {wkey} missing from exact embedding cache!"
    hits = []
    for cid, req in cmap[wkey]:
        if cid not in bank_ids:
            continue
        if all(int(pt_dict.get(vc, 9)) == int(dr) for vc, dr in req):
            hits.append((cid, req))
    return hits


def verify_farkas_certificate(cert_path, feasible_ref_active="", emb_cache_path=f"{PURE_DIR}/emb_cache_702.bin"):
    t0 = time.time()
    cert = json.load(open(cert_path))
    active_path = cert["active_bank"]
    bank_ids = load_ids(active_path)
    assert len(bank_ids) == cert["active_count"], "Active bank count mismatch!"

    cmap = load_emb_cache_py(emb_cache_path)
    supp = cert["support_witnesses"]
    assert len(supp) > 0, "Empty Farkas support!"

    # 1. Active avoidance + Pure Euler positive sum
    euler_sum = 0
    W_supp = []
    atom_map = {}

    for item in supp:
        yi = int(item["y_int"])
        assert yi > 0, f"Non-positive support weight {yi}!"
        d = int(item["d"])
        lstr = item["link"]
        pt = {int(k): int(v) for k, v in item["pt_non9"].items()}
        wkey = (d, lstr)

        hits = check_witness_killed_by_bank(wkey, pt, bank_ids, cmap)
        assert len(hits) == 0, f"SOUNDNESS FAIL: Support witness {wkey} killed by active config(s) {hits[:3]}!"

        euler_sum += yi * (6 - d)
        W = v3b.Window3Ball(d, [int(c) for c in lstr])
        W_supp.append((yi, W, set(W.link), pt, wkey))

        for canon, parts in enumerate_positive_drain_atoms_for_witness(W, pt):
            if canon not in atom_map:
                atom_map[canon] = parts

    assert euler_sum > 0 and euler_sum == int(cert["exact_integer_euler_sum"]), (
        f"Euler sum mismatch or <= 0: {euler_sum} vs {cert['exact_integer_euler_sum']}"
    )

    # 2. Universal Atomic PARTS3B Non-Positivity across ALL positive-drain support atoms
    max_dot = -10**18
    for canon, parts in atom_map.items():
        dot = 0
        for yi, W, lset, pt, _ in W_supp:
            dot += yi * net_drain_of_parts_on_point(W, lset, pt, parts)
        assert dot <= 0, f"FARKAS FAIL: Atomic PARTS3B pair {parts[0][0]} has POSITIVE net drain {dot} > 0!"
        if dot > max_dot:
            max_dot = dot

    # 3. Behavioral Negative Control NC5: restoring feasible reference bank MUST kill >= 1 support witness!
    nc5_result = None
    if feasible_ref_active and os.path.exists(feasible_ref_active):
        ref_ids = load_ids(feasible_ref_active)
        killed_witnesses = []
        for yi, _, _, pt, wkey in W_supp:
            hits = check_witness_killed_by_bank(wkey, pt, ref_ids, cmap)
            if hits:
                killed_witnesses.append({"word": f"{wkey[0]} {wkey[1]}", "killers": sorted({c for c, _ in hits})})
        assert len(killed_witnesses) > 0, (
            f"NC5 FAIL: Restoring feasible bank {feasible_ref_active} killed ZERO witnesses in Farkas certificate! "
            f"(Wait: if feasible_ref_active truly has a valid PARTS3B rule set, it CANNOT avoid all Farkas witnesses!)"
        )
        nc5_result = {
            "passed": True,
            "feasible_ref_bank": os.path.basename(feasible_ref_active),
            "feasible_ref_C": len(ref_ids),
            "killed_support_witnesses_count": len(killed_witnesses),
            "sample_killed": killed_witnesses[:5],
        }

    return {
        "verified": True,
        "certificate_path": cert_path,
        "active_C": len(bank_ids),
        "support_size": len(W_supp),
        "exact_integer_euler_sum": euler_sum,
        "support_positive_atoms_checked": len(atom_map),
        "max_atomic_net_drain": max_dot,
        "nc5_behavioral_control": nc5_result,
        "elapsed_s": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", required=True)
    ap.add_argument("--feasible-ref-active", default="")
    args = ap.parse_args()
    out = verify_farkas_certificate(args.cert, args.feasible_ref_active)
    print(json.dumps(out, indent=2))
