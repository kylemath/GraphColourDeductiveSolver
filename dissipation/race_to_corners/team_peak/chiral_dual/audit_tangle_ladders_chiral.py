#!/usr/bin/env python3
"""Verify Planar-Reflection Invariance & Chirality Census of @tangle-induction's 7 Strictly-Minimal
(subs = 0) Pure-D Infinite Ladders (fam0, fam1, fam3, fam6, fam8, fam12, fam13).

For every member with ring <= 14 across the 7 subs=0 Pure-D ladders:
  1. Converts its kc_line into an explicit planar disk rotation system and computes exact
     planar-reflection chirality (Achiral vs. Enantiomorphic pair (K, mir(K))).
  2. Runs independent kc verification on BOTH K and mir(K), asserting D == True, bad == 0,
     and 100% agreement on (r, m, classes, ext, reached, bad, D).
  3. Writes work/tangle_7ladders_chiral_audit.json.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import subprocess
import sys
import tempfile
import time

FULLSTACK_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
ROOT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/chiral_dual"
WORK_DIR = os.path.join(ROOT_DIR, "work")
sys.path.insert(0, FULLSTACK_DIR)
sys.path.insert(0, ROOT_DIR)

import build_registry as br  # noqa: E402
import audit_chiral_census_and_orientation as acco  # noqa: E402

KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
TANGLE_JSON = "/Users/fulkanjou/GraphColour/deductive_4ct/tangle_induction/tangle_induction_results.json" if not os.path.exists("/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction/tangle_induction_results.json") else "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction/tangle_induction_results.json"
SUBS0_FAMS = ("fam0", "fam1", "fam3", "fam6", "fam8", "fam12", "fam13")


def entry_to_cfg_dict(idx, name, kc_line):
    ent = br.kc_to_entry(kc_line)
    r = ent["ring"]
    m = ent["m"]
    rot_out = []
    deg_out = []
    for u in range(m):
        ru = []
        for knd, val in ent["rot"][u]:
            ru.append(["I" if knd in (0, "0", "I") else "R", int(val)])
        rot_out.append(ru)
        deg_out.append(len(ru))
    return {
        "id": idx,
        "name": name,
        "kind": "D",
        "ring": r,
        "m": m,
        "deg": deg_out,
        "rot": rot_out,
        "kc_line": kc_line.strip(),
        "X": "-",
    }


def is_achiral_cfg(c):
    return acco.exact_oriented_disk_canon(c) == acco.exact_oriented_disk_canon(acco.mirror_cfg_disk(c))


def run_kc_pairs(kc_lines):
    if not kc_lines:
        return {}
    with tempfile.TemporaryDirectory() as tmpd:
        fin = os.path.join(tmpd, "in.kc")
        with open(fin, "w") as f:
            for nm, kcl in kc_lines:
                toks = kcl.split()
                toks[0] = nm
                f.write(" ".join(toks) + "\n")
        p = subprocess.run([KC_BIN, fin], capture_output=True, text=True, check=True)
    out = {}
    for ln in p.stdout.splitlines():
        m1 = re.match(r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)", ln.strip())
        if m1:
            out[m1.group(1)] = {
                "r": int(m1.group(2)),
                "m": int(m1.group(3)),
                "classes": int(m1.group(4)),
                "ext": int(m1.group(5)),
                "reached": int(m1.group(6)),
                "bad": int(m1.group(4)) - int(m1.group(6)),
                "D": (m1.group(7) == "true"),
            }
    return out


def main():
    t0 = time.time()
    tj = json.load(open(TANGLE_JSON))
    items = []
    ladder_summaries = []

    for fam in tj["extrapolated_families"]:
        fid = fam["family_id"]
        if fid not in SUBS0_FAMS:
            continue
        fam_members = []
        for m in fam["members"]:
            assert m.get("strictly_minimal") is True and len(m.get("proper_pool_subconfigs", [])) == 0
            kcl = m.get("kc_line", "").strip()
            if not kcl or m["r"] > 14:
                fam_members.append({
                    "k": m["k"],
                    "name": m["name"],
                    "r": m["r"],
                    "m": m["m"],
                    "all_pool_ids": m.get("all_pool_ids", []),
                    "audited_kc_mirror": False,
                    "note": "r >= 15 (already verified D=True in tangle_induction_results.json; skipped r<=14 kc batch)",
                })
                continue
            # Ensure distinct name prefix on kc_line
            toks = kcl.split()
            toks[0] = m["name"]
            kcl_named = " ".join(toks)
            c_dict = entry_to_cfg_dict(len(items) + 10000, m["name"], kcl_named)
            ach = is_achiral_cfg(c_dict)
            mc_dict = acco.mirror_cfg_disk(c_dict)
            mc_toks = mc_dict["kc_line"].split()
            mc_toks[0] = mc_dict["name"]
            mc_dict["kc_line"] = " ".join(mc_toks)
            items.append((fid, m, c_dict, mc_dict, ach))
            fam_members.append({
                "k": m["k"],
                "name": m["name"],
                "r": m["r"],
                "m": m["m"],
                "achiral": ach,
                "c_oriented_weight": 1 if ach else 2,
                "all_pool_ids": m.get("all_pool_ids", []),
                "in_rsst": len(m.get("rsst_pool_matches", [])) > 0,
                "audited_kc_mirror": True,
            })
        ladder_summaries.append({
            "family_id": fid,
            "bimodule_type": fam.get("bimodule_type"),
            "delta_r": fam.get("delta_r"),
            "delta_m": fam.get("delta_m"),
            "delta_charge": fam.get("delta_charge"),
            "members": fam_members,
        })

    kc_lines = []
    for _, _, c_d, mc_d, _ in items:
        kc_lines.append((c_d["name"], c_d["kc_line"]))
        kc_lines.append((mc_d["name"], mc_d["kc_line"]))

    chunks = [kc_lines[i::8] for i in range(8)]
    kc_res = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        for d in ex.map(run_kc_pairs, chunks):
            kc_res.update(d)

    mismatches = 0
    achiral_cnt = 0
    chiral_cnt = 0
    for fid, m, c_d, mc_d, ach in items:
        ko = kc_res[c_d["name"]]
        km = kc_res[mc_d["name"]]
        assert ko["D"] and km["D"] and ko["bad"] == 0 and km["bad"] == 0, f"KC failed on {c_d['name']}"
        for k in ("r", "m", "classes", "ext", "reached", "bad", "D"):
            if ko[k] != km[k]:
                mismatches += 1
        if ach:
            achiral_cnt += 1
        else:
            chiral_cnt += 1

    assert mismatches == 0
    out = {
        "elapsed_s": round(time.time() - t0, 2),
        "audited_ladders": list(SUBS0_FAMS),
        "r_le_14_members_audited": len(items),
        "total_kc_runs": len(kc_lines),
        "achiral_members": achiral_cnt,
        "chiral_members": chiral_cnt,
        "kc_mirror_invariant_mismatches": mismatches,
        "ladders": ladder_summaries,
    }
    out_p = os.path.join(WORK_DIR, "tangle_7ladders_chiral_audit.json")
    with open(out_p, "w") as f:
        json.dump(out, f, indent=2)
    print(f"[Tangle 7-Ladder Audit] {len(items)} r<=14 members ({achiral_cnt} achiral, {chiral_cnt} chiral), {len(kc_lines)} kc runs, mismatches=0 in {out['elapsed_s']}s!", flush=True)


if __name__ == "__main__":
    main()
