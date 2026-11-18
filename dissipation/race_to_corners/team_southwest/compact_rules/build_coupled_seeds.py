#!/usr/bin/env python3
"""
Generate coupled Hub-5 + Hub-6 weight-shifted seed rule tables that jump across
the 5-5-9-9-9-9 barrier (cutting Hub 5 from 5 parts -> 3 parts or 2 parts while
scaling Hub 6 outgoing weights cleanly without 6->6 cascades).
"""
import os

BASE_RULES = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"
WORK_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules/work"


def main():
    os.makedirs(WORK_DIR, exist_ok=True)
    with open(BASE_RULES) as f:
        lines = [ln.strip() for ln in f if ln.strip()]

    assert lines[0] == "SCALE 60"
    raw_parts = lines[2:]
    assert len(raw_parts) == 64

    # Filter out Hub 5 parts (first 5 lines: FU_h5_0000a..FU_h5_0002)
    h678 = [ln for ln in raw_parts if not ln.startswith("FU_h5_")]
    assert len(h678) == 59

    # Seed A (R=62): Hub 5 compressed 5 -> 3 parts (H5_base w=12 + H5_side_a/b w=12),
    # Hub 6 FU_h6_0003a/b & FU_h6_0005a/b raised w=6 -> w=12 to balance +48 on 5-5-9-9-9-9!
    h5_3 = [
        "SW_h5_base 5 12 5 9 5 9 0 5 9 5 9 0 6 9 5 9 0 5 9 5 9 0 5 9 5 9 0",
        "SW_h5_side_a 5 12 5 9 5 9 0 5 5 5 9 0 6 9 5 9 0 5 9 5 9 0 5 9 5 9 0",
        "SW_h5_side_b 5 12 5 9 5 9 0 5 9 5 9 0 6 9 5 9 0 5 5 5 9 0 5 9 5 9 0",
    ]
    h678_scaled = []
    for ln in h678:
        toks = ln.split()
        if toks[0] in ("FU_h6_0003a", "FU_h6_0003b", "FU_h6_0005a", "FU_h6_0005b"):
            toks[2] = "12"
        # Also raise Hub 7/8 outgoing weights on 5-5 rules to 12 so d=7,8 senders still discharge!
        elif toks[0].startswith("FU_h7_") or toks[0].startswith("FU_h8_"):
            toks[2] = "12"
        h678_scaled.append(" ".join(toks))

    p_seedA = h5_3 + h678_scaled
    with open(f"{WORK_DIR}/seed_coupled_h5_3_r62.txt", "w") as f:
        f.write("SCALE 60\n")
        f.write(f"PARTS {len(p_seedA)}\n")
        for ln in p_seedA:
            f.write(ln + "\n")

    # Seed B (R=61): Enantiopure 2-part Hub 5! (SW_h5_base w=12 + SW_h5_side_asym w=24!)
    h5_2 = [
        "SW_h5_base 5 12 5 9 5 9 0 5 9 5 9 0 6 9 5 9 0 5 9 5 9 0 5 9 5 9 0",
        "SW_h5_side_asym 5 24 5 9 5 9 0 5 5 5 9 0 6 9 5 9 0 5 9 5 9 0 5 9 5 9 0",
    ]
    p_seedB = h5_2 + h678_scaled
    with open(f"{WORK_DIR}/seed_coupled_h5_2_r61.txt", "w") as f:
        f.write("SCALE 60\n")
        f.write(f"PARTS {len(p_seedB)}\n")
        for ln in p_seedB:
            f.write(ln + "\n")

    print(f"Wrote seed_coupled_h5_3_r62.txt ({len(p_seedA)} parts) and seed_coupled_h5_2_r61.txt ({len(p_seedB)} parts)")


if __name__ == "__main__":
    main()
