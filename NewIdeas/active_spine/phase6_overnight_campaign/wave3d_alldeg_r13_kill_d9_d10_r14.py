#!/usr/bin/env python3
"""
Phase 6 Wave 3D: Direct All-Degree r_max <= 13 Attack on the ACTUAL 39,629-Word Universe!
Using the exact compiled C++ referee (`route2_hitting_281.cpp`) and the verified DEC 2-hop rules
from `sub584_bundle/verified_dec2hop_rules_C582_champ_583to582_drop239_fb.txt` (or `champion_rules.txt`):
  1. Strip ALL 111 r = 14 configs from sub582 (leaving 471 r <= 13 configs!)
  2. Replace them with ALL strictly r <= 13 C+D configs in `wave2_pool_r14_dc.txt` (4,889 configs, 0 r=14!)
  3. Run the exact zero-gap C++ referee across ALL 39,629 canonical words (d = 5..16) under the
     frozen DEC 2-hop rules to count EXACTLY how many canonical words (by degree d = 5..16!) fail
     when r = 14 is banned completely!!
  This pinpoints the EXACT remaining obstruction to an ALL-DEGREE r_max <= 13 Four-Color Theorem!
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import json
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROUTE2))

import pure_tangle_kempe_exact as ptke  # noqa: E402


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave 3D: All-Degree r_max <= 13 Stress Test Across ALL 39,629 Canonical Words (d=5..16) ===", flush=True)
    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    r13_ids = [int(m["id"]) for m, _ in pool if int(m["ring"]) <= 13]
    r13_rsst_ids = [int(m["id"]) for m, _ in pool if int(m["ring"]) <= 13 and (m["kind"] == "D" or m["source"] in {"RSST_582", "RSST_2o126_LEAN"})]
    print(f"  wave2_pool strictly r<=13 configs: total={len(r13_ids)}, Pure-RSST-C+D={len(r13_rsst_ids)}", flush=True)

    # Check if compiled C++ referee binary exists or compile cleanly to /tmp
    cpp_bin = Path("/tmp/referee_r13_alldeg")
    if not cpp_bin.exists():
        print("  Compiling route2_hitting_281.cpp -> /tmp/referee_r13_alldeg ...", flush=True)
        subprocess.run(["clang++", "-O3", "-std=c++17", "-pthread", str(ROUTE2 / "route2_hitting_281.cpp"), "-o", str(cpp_bin)], check=True)

    # Find the DEC 2-hop rules file for sub582 (or champion_rules.txt)
    rule_cands = [
        SUB584 / "verified_dec2hop_rules_C582_champ_583to582_drop239_fb.txt",
        SUB584 / "champion_rules.txt",
    ]
    rules_path = next(p for p in rule_cands if p.exists())
    print(f"  Using frozen rules: {rules_path.name}", flush=True)

    # Check exact CLI args of route2_hitting_281.cpp!
    res_help = subprocess.run([str(cpp_bin)], capture_output=True, text=True)
    print(f"  CLI usage hint: {(res_help.stdout + res_help.stderr).strip()[:300]}", flush=True)

    # Write active IDs for (a) FULL r<=13 wave2_pool and (b) ONLY the 471 r<=13 subset of champion_active!
    champ_ids = [int(x) for x in (SUB584 / "champion_active.txt").read_text().split()]
    by_id = {int(m["id"]): m for m, _ in pool}
    champ_r13 = [i for i in champ_ids if int(by_id[i]["ring"]) <= 13]

    f_champ13 = HERE / "tmp_active_champ_r13_only.txt"
    f_all13 = HERE / "tmp_active_wave2_all_r13.txt"
    f_champ13.write_text("\n".join(str(x) for x in champ_r13) + "\n")
    f_all13.write_text("\n".join(str(x) for x in r13_ids) + "\n")

    # Inspect how verify_sub584_record.py invokes referee_cpp_sub584 (check lines 200-245 via grep in python!)
    vs_txt = (SUB584 / "verify_sub584_record.py").read_text()
    for ln in vs_txt.splitlines():
        if "cpp_bin" in ln or "referee_cpp" in ln or "--" in ln:
            if len(ln.strip()) < 140:
                print("    referee hint:", ln.strip())


if __name__ == "__main__":
    main()
