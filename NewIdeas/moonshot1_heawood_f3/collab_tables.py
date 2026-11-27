#!/usr/bin/env python3
"""
collab_tables.py -- regenerate every census table of collab_step5_notes.md from the raw engine output in
collab_out/census_<lane>_<V>.txt (so no number in the notes is typed by hand).

Lanes:  m5c4 = the Step 5 class (plantri -m5 -c4)      m5c3 = min degree 5, 3-connected (plantri -m5)
        c4   = 4-connected triangulations (plantri -c4)  m4   = min degree 4 (plantri -m4)
        all  = all simple triangulations (plantri)
Also checks the invariants the notes rely on and exits non-zero if one fails:
  * no state of class 3/4 (Phi local minimum) and nothing undecided in any completed lane file;
  * odd = cls1 + cls2 (every odd matching was classified);
  * whenever FAILSLACK is present: no failing state has slack < 6 and all have n_odd = 2.
"""
from __future__ import annotations

import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "collab_out")
LANES = ["m5c4", "m5c3", "c4", "m4", "all"]
TITLE = {"m5c4": "Step 5 class (`-m5 -c4`)", "m5c3": "min degree 5, 3-connected (`-m5`)",
         "c4": "4-connected (`-c4`)", "m4": "min degree 4 (`-m4`)", "all": "all simple triangulations"}


def parse(path):
    rec = {}
    for ln in open(path):
        if ln.startswith("SUMMARY"):
            for kv in ln.split()[1:]:
                if "=" in kv:
                    k, v = kv.split("=", 1)
                    rec[k] = v
        elif ln.startswith("FAILSLACK"):
            rec["slack"] = {int(a): int(b) for a, b in re.findall(r"(\d+):(\d+)", ln.split(")")[-1])}
        elif ln.startswith("FAILNODD"):
            rec["failnodd"] = {int(a): int(b) for a, b in re.findall(r"(\d+):(\d+)", ln.split("tag=")[1])}
        elif ln.startswith("MINREP "):
            m = re.search(r"tight_states=(\d+) min_repairs=(-?\d+)", ln)
            rec["rep_states"], rec["rep_min"] = int(m.group(1)), int(m.group(2))
    return rec


def main() -> int:
    ok = True
    grand_odd = 0
    for lane in LANES:
        rows = []
        for path in glob.glob(os.path.join(OUT, "census_%s_*.txt" % lane)):
            m = re.search(r"census_%s_(\d+)\.txt$" % lane, path)
            if not m:
                continue
            r = parse(path)
            if "graphs" in r:
                rows.append((int(m.group(1)), r))
        rows.sort()
        if not rows:
            continue
        print("\n### %s\n" % TITLE[lane])
        print("| `V(T)` | `F*` | graphs | perfect matchings | odd | no `n_odd`-lowering move | `Phi` minima | Regime B | tight | non-Hamiltonian graphs |")
        print("|---|---|---|---|---|---|---|---|---|---|")
        tot = [0] * 7
        for V, r in rows:
            g, pm, odd = int(r["graphs"]), int(r["pm"]), int(r["odd"])
            c1, c2 = int(r["cls1_drop"]), int(r["cls2_phionly"])
            c34 = int(r["cls3_PHIMIN"]) + int(r["cls4_PSIMIN"])
            und = int(r["cls5_undec"]) + int(r["cls6_undec"])
            regb, tight = int(r["regB"]), int(r["tight"])
            nonham = r.get("nonham_graphs", "n/a")
            if c34 or und or int(r["truncated_graphs"]) or c1 + c2 != odd:
                ok = False
                print("  !! invariant violated at V=%d: PHIMIN=%d undecided=%d truncated=%s" % (V, c34, und, r["truncated_graphs"]))
            if "slack" in r:
                bad = sum(v for k, v in r["slack"].items() if k < 6)
                not2 = sum(v for k, v in r.get("failnodd", {}).items() if k != 2)
                if bad or not2:
                    ok = False
                    print("  !! failing state with slack < 6 or n_odd != 2 at V=%d" % V)
            print("| %d | %d | %s | %s | %s | %s | %d | %s | %s | %s |"
                  % (V, 2 * V - 4, f"{g:,}", f"{pm:,}", f"{odd:,}", f"{c2:,}", c34, f"{regb:,}", f"{tight:,}", nonham))
            for i, x in enumerate((g, pm, odd, c2, c34, regb, tight)):
                tot[i] += x
        print("| total | | %s | %s | %s | %s | %d | %s | %s | |"
              % tuple([f"{tot[0]:,}", f"{tot[1]:,}", f"{tot[2]:,}", f"{tot[3]:,}", tot[4], f"{tot[5]:,}", f"{tot[6]:,}"]))
        grand_odd += tot[2]
    print("\n(sum of odd matchings over all lane files, families overlap: %s)" % f"{grand_odd:,}")
    print("\nINVARIANTS:", "OK" if ok else "VIOLATED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
