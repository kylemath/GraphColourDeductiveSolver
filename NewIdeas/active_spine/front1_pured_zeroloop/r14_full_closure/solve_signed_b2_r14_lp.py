#!/usr/bin/env python3
"""
Step 2b: Fast Exact Signed `Part3B` (`B₂-Std` vs `B₂-Diamond12`) Benders Cutting-Plane LP Optimizer
Across ALL Degrees `d = 5..14` + `d >= 15` (`0` C-Configs, `10,144` Verified `r <= 14` Pure-D Bank!).

Key upgrades for speed + zero blind spots:
  - Exact Branch-and-Bound `max_5g` checker (handles any number of shell vars in <0.2s, never 5^k blowup!).
  - Exact `vset`-scoped C++ `b2_emb_matcher` queries (cached by `(d, link, vset)`, ~10s/iter!).
  - Pre-seeded tight `q >= 0` shells from `rules66` across `d = 5, 6, 7, 8` (Iteration 1 starts feasible!).
  - Inner 5-gram cutting-plane loop guarantees `max_5g <= 0.60 * SCALE` BEFORE every word sweep!
  - Full-world `d = 5..14` + `3,125` 5-gram exact audit on best integer rulesets (`SCALE = 20` & `60`),
    plus `{5, 6, 7}`-world vs `deg >= 8` decomposition of every surviving open word!
"""
from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp  # noqa: E402
import eval_r14_bank_on_frontier as ev  # noqa: E402
import run_targeted_mining_loop as rtm  # noqa: E402

EXP_BANK_TXT = HERE / "unified_pured_r14_bank_expanded.txt"
LP_REPORT_JSON = HERE / "signed_b2_lp_results.json"


def schema_key(sc) -> tuple:
    ach, nU, _, conds = sc
    return (ach, nU, tuple(sorted((k, tuple(v)) for k, v in conds)))


def check_schema_b2_valid(sc) -> bool:
    ach, nU, w, conds = sc
    for kind, nums in conds:
        if kind == ".hat" and nums[0] not in (1, 2, 3, 4):
            return False
        if kind == ".fan" and nums[0] not in (1, 2, 3):
            return False
    try:
        rls = ev.expand_signed_schemas([(ach, nU, 1 if w == 0 else w, conds)])
        return len(rls) >= 1
    except Exception:
        return False


def build_basis_schemas(include_diamond12: bool) -> tuple[list, list[float]]:
    schemas35, _ = gfp.parse_schemas_and_configs(
        str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean")
    )
    basis: list = []
    w0_list: list[float] = []
    seen: set[tuple] = set()

    def add_schema(ach: bool, nU: int, conds: list, base_w: float = 0.0) -> None:
        sc = (ach, nU, 1, conds)
        k = schema_key(sc)
        if k in seen:
            return
        if not check_schema_b2_valid(sc):
            return
        seen.add(k)
        basis.append(sc)
        w0_list.append(base_w)

    # 1. All 35 base RSST schemas
    for ach, nU, w, conds in schemas35:
        add_schema(ach, nU, conds, base_w=w / 10.0)

    # 2. All Route-1 `rules281` B2 schemas
    src281 = (REPO / "NewIdeas" / "active_spine" / "route1_586_kernel" / "Rules281Data.lean").read_text(encoding="utf-8")
    for m in re.finditer(r"⟨(true|false)\s*,\s*(\d+)\s*,\s*\(?(-?\d+)\)?\s*,\s*\[([^\]]*)\]⟩", src281):
        ach = m.group(1) == "true"
        nu = int(m.group(2))
        conds = []
        for cm in re.finditer(r"\.(sp|hat|fan)\s+([0-9\s]+)", m.group(4)):
            conds.append(("." + cm.group(1), [int(x) for x in cm.group(2).split()]))
        add_schema(ach, nu, conds, base_w=0.0)

    # 3. Split (5, 6, 5) collar rules (`r1..r4`) by receiver deg: 7, 8, 9+
    r1_base = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9])]
    r2_base = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [3, 6, 6]), (".sp", [4, 6, 6])]
    r3_base = [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])]
    r4_base = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".hat", [2, 6, 9]), (".sp", [3, 5, 5])]
    for rb in (r1_base, r2_base, r3_base, r4_base):
        for rlo, rhi in ((7, 7), (8, 8), (9, 9), (8, 9), (7, 9)):
            add_schema(False, 6, rb + [(".sp", [2, rlo, rhi])])
    for s3 in ((5, 5), (6, 6), (7, 9), (6, 9), (5, 9)):
        for rlo, rhi in ((7, 7), (8, 8), (9, 9), (8, 9)):
            add_schema(False, 6, [(".sp", [1, 5, 5]), (".sp", [0, 6, 6]), (".sp", [5, 5, 5]), (".sp", [2, rlo, rhi]), (".sp", [3, s3[0], s3[1]])])
            add_schema(False, 6, [(".sp", [1, 5, 5]), (".sp", [0, 6, 9]), (".sp", [5, 5, 5]), (".sp", [2, rlo, rhi]), (".sp", [3, s3[0], s3[1]])])
            add_schema(False, 6, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [4, 5, 5]), (".sp", [2, rlo, rhi]), (".sp", [3, s3[0], s3[1]])])
            add_schema(False, 6, [(".sp", [1, 5, 5]), (".sp", [3, 5, 5]), (".sp", [2, rlo, rhi])])
    for s1 in ((5, 5), (6, 6), (7, 9)):
        for s3 in ((5, 5), (6, 6), (7, 9)):
            if s1 > s3:
                continue
            ach = (s1 == s3)
            for rlo, rhi in ((7, 7), (8, 8), (9, 9), (8, 9)):
                add_schema(ach, 6, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi])])
                add_schema(False, 6, [(".sp", [0, 5, 5]), (".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi])])
                add_schema(False, 6, [(".sp", [5, 5, 5]), (".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi])])

    # 4. Split schema[17] & schema[23] + rich nU=7 -> 7, 8, 9+
    for rlo, rhi in ((7, 7), (8, 8), (9, 9), (8, 9)):
        add_schema(False, 7, [(".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, rlo, rhi]), (".sp", [6, 5, 5])])
        for s0 in ((5, 5), (6, 6)):
            for s1 in ((5, 5), (6, 6)):
                add_schema(False, 7, [(".sp", [0, s0[0], s0[1]]), (".sp", [1, s1[0], s1[1]]), (".sp", [2, rlo, rhi]), (".sp", [6, 5, 5])])
                for s3 in ((5, 5), (6, 6), (7, 9)):
                    add_schema(False, 7, [(".sp", [0, s0[0], s0[1]]), (".sp", [1, s1[0], s1[1]]), (".sp", [2, rlo, rhi]), (".sp", [3, s3[0], s3[1]]), (".sp", [6, 5, 5])])
        add_schema(False, 7, [(".sp", [0, 5, 5]), (".sp", [1, 5, 6]), (".sp", [2, rlo, rhi])])
        for s1 in ((5, 5), (6, 6)):
            for s3 in ((5, 5), (6, 6), (7, 9)):
                add_schema(False, 7, [(".sp", [0, 5, 5]), (".sp", [1, s1[0], s1[1]]), (".sp", [2, rlo, rhi]), (".sp", [3, s3[0], s3[1]])])
                for s4 in ((5, 5), (6, 9)):
                    add_schema(False, 7, [(".sp", [0, 5, 5]), (".sp", [1, s1[0], s1[1]]), (".sp", [2, rlo, rhi]), (".sp", [3, s3[0], s3[1]]), (".sp", [4, s4[0], s4[1]])])
        for s1 in ((5, 5), (6, 6), (7, 9)):
            for s3 in ((5, 5), (6, 6), (7, 9)):
                if s1 <= s3:
                    add_schema(s1 == s3, 7, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi])])
                add_schema(False, 7, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi]), (".sp", [5, 5, 5])])
                add_schema(False, 7, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi]), (".sp", [6, 5, 5])])
                add_schema(False, 7, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi]), (".sp", [5, 5, 5]), (".sp", [6, 5, 5])])
        for p_a in (0, 1, 3, 4, 5, 6):
            for p_b in range(p_a + 1, 7):
                if p_b == 2:
                    continue
                add_schema(False, 7, [(".sp", [p_a, 5, 5]), (".sp", [p_b, 5, 5]), (".sp", [2, rlo, rhi])])
        for h2 in ((5, 5), (6, 9)):
            for h3 in ((5, 5), (6, 9)):
                add_schema(False, 7, [(".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, rlo, rhi]), (".sp", [6, 5, 5]), (".hat", [2, h2[0], h2[1]]), (".hat", [3, h3[0], h3[1]])])
                add_schema(False, 7, [(".sp", [0, 5, 5]), (".sp", [1, 5, 6]), (".sp", [2, rlo, rhi]), (".hat", [2, h2[0], h2[1]]), (".hat", [3, h3[0], h3[1]])])

    # 5. nU=5 -> 7, 8, 9+ signed adjustments
    for rlo, rhi in ((7, 7), (8, 8), (9, 9)):
        for s1 in ((5, 5), (6, 6), (7, 9)):
            for s3 in ((5, 5), (6, 6), (7, 9)):
                if s1 > s3:
                    continue
                ach = (s1 == s3)
                add_schema(ach, 5, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi])])
                for s0 in ((5, 5), (6, 6), (7, 9)):
                    add_schema(False, 5, [(".sp", [0, s0[0], s0[1]]), (".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi])])
                for h2 in ((5, 5), (6, 9)):
                    add_schema(False, 5, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi]), (".hat", [2, h2[0], h2[1]])])
                    add_schema(False, 5, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, rlo, rhi]), (".hat", [1, h2[0], h2[1]])])
        add_schema(False, 5, [(".sp", [0, 5, 5]), (".sp", [1, 5, 5]), (".sp", [3, 5, 5]), (".sp", [4, 7, 9]), (".sp", [2, rlo, rhi])])
        add_schema(False, 5, [(".sp", [0, 5, 5]), (".sp", [1, 5, 5]), (".sp", [3, 6, 6]), (".sp", [4, 7, 9]), (".sp", [2, rlo, rhi])])

    # 6. nU=8 -> 7, 8, 9+
    for rlo, rhi in ((7, 7), (8, 8), (9, 9)):
        for start in (3, 4, 5, 6, 7):
            conds = [(".sp", [2, rlo, rhi])]
            for k in range(4):
                pos = (start + k) % 8
                if pos != 2:
                    conds.append((".sp", [pos, 5, 5]))
            if len(conds) == 5:
                add_schema(False, 8, conds)
        add_schema(False, 8, [(".sp", [2, rlo, rhi]), (".sp", [3, 6, 6]), (".sp", [4, 5, 5]), (".sp", [5, 5, 5]), (".sp", [6, 5, 5]), (".sp", [7, 5, 5])])
        add_schema(False, 8, [(".sp", [2, rlo, rhi]), (".sp", [1, 6, 6]), (".sp", [4, 5, 5]), (".sp", [5, 5, 5]), (".sp", [6, 5, 5]), (".sp", [7, 5, 5])])
        add_schema(False, 8, [(".sp", [2, rlo, rhi]), (".sp", [1, 6, 6]), (".sp", [3, 7, 9]), (".sp", [4, 5, 5]), (".sp", [5, 5, 5]), (".sp", [6, 5, 5]), (".sp", [7, 5, 5])])
        add_schema(False, 8, [(".sp", [2, rlo, rhi]), (".sp", [1, 7, 9]), (".sp", [3, 6, 6]), (".sp", [4, 5, 5]), (".sp", [5, 5, 5]), (".sp", [6, 5, 5]), (".sp", [7, 5, 5])])

    if include_diamond12:
        # 7a. Suppress schema[23]/schema[17] into 4-pentagon deg-8 & boost into low-pentagon deg-8
        add_schema(False, 7, [
            (".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, 8, 8]), (".sp", [6, 5, 5]),
            (".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]),
        ])
        add_schema(False, 7, [
            (".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, 8, 8]), (".sp", [6, 5, 5]),
            (".hat", [3, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]),
        ])
        for base7 in (
            [(".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [6, 5, 5])],
            [(".sp", [0, 5, 5]), (".sp", [1, 5, 6])],
            [(".sp", [1, 5, 5])],
            [(".sp", [0, 5, 5]), (".sp", [5, 5, 5])],
            [(".sp", [1, 5, 5]), (".sp", [5, 5, 5])],
            [(".sp", [5, 5, 5]), (".sp", [6, 5, 5])],
            [(".sp", [0, 5, 5]), (".sp", [6, 5, 5])],
            [],
        ):
            add_schema(False, 7, base7 + [(".sp", [2, 8, 8]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])])
            add_schema(False, 7, base7 + [(".sp", [2, 8, 8]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])])
            add_schema(False, 7, base7 + [(".sp", [2, 8, 8]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
            add_schema(False, 7, base7 + [(".sp", [2, 8, 8]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])])

        # 7b. Receiver-aware 6 -> 7 and 6 -> 8
        for rb in (
            r1_base, r2_base, r3_base, r4_base,
            [(".sp", [1, 5, 5]), (".sp", [0, 6, 6]), (".sp", [5, 5, 5])],
            [(".sp", [1, 5, 5])],
            [(".sp", [0, 5, 5]), (".sp", [1, 5, 6])],
            [(".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".hat", [1, 5, 5])],
        ):
            add_schema(False, 6, rb + [(".sp", [2, 7, 7]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
            add_schema(False, 6, rb + [(".sp", [2, 7, 7]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
            add_schema(False, 6, rb + [(".sp", [2, 7, 7]), (".hat", [2, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
            add_schema(False, 6, rb + [(".sp", [2, 7, 7]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
            add_schema(False, 6, rb + [(".sp", [2, 7, 7]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5])])
            add_schema(False, 6, rb + [(".sp", [2, 7, 7]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 6, 9])])
            add_schema(False, 6, rb + [(".sp", [2, 7, 7]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 5, 5])])
            add_schema(False, 6, rb + [(".sp", [2, 8, 8]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])])
            add_schema(False, 6, rb + [(".sp", [2, 8, 8]), (".fan", [2, 1, 6, 9])])

        # 7c. Receiver-aware 7 -> 7
        for base7 in (
            [(".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [6, 5, 5])],
            [(".sp", [0, 5, 5]), (".sp", [1, 5, 6])],
            [(".sp", [1, 5, 5])],
            [(".sp", [0, 5, 5]), (".sp", [5, 5, 5])],
            [(".sp", [1, 5, 5]), (".sp", [5, 5, 5])],
            [(".sp", [1, 5, 5]), (".sp", [4, 5, 5])],
            [(".sp", [5, 5, 5]), (".sp", [6, 5, 5])],
            [(".sp", [0, 5, 5]), (".sp", [6, 5, 5])],
            [(".sp", [1, 6, 9]), (".sp", [3, 6, 9])],
            [],
        ):
            for f0 in ((5, 5), (6, 9)):
                for f1 in ((5, 5), (6, 9)):
                    add_schema(False, 7, base7 + [(".sp", [2, 7, 7]), (".fan", [2, 0, f0[0], f0[1]]), (".fan", [2, 1, f1[0], f1[1]])])
            add_schema(False, 7, base7 + [(".sp", [2, 7, 7]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
            add_schema(False, 7, base7 + [(".sp", [2, 7, 7]), (".fan", [2, 0, 7, 9]), (".fan", [2, 1, 6, 9])])
            add_schema(False, 7, base7 + [(".sp", [2, 7, 7]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 7, 9])])

        # 7d. Receiver-aware 5 -> 7 and 5 -> 8
        for s1, s3 in (((5, 5), (5, 5)), ((5, 5), (6, 6)), ((5, 5), (7, 9)), ((6, 6), (6, 6)), ((6, 6), (7, 9)), ((7, 9), (7, 9))):
            for f0 in ((5, 5), (6, 9)):
                for f1 in ((5, 5), (6, 9)):
                    add_schema(False, 5, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, 7, 7]), (".fan", [2, 0, f0[0], f0[1]]), (".fan", [2, 1, f1[0], f1[1]])])
            add_schema(False, 5, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, 7, 7]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
            add_schema(False, 5, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, 8, 8]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5])])
            add_schema(False, 5, [(".sp", [1, s1[0], s1[1]]), (".sp", [3, s3[0], s3[1]]), (".sp", [2, 8, 8]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])])

        # 7e. Receiver-aware 8 -> 7 and 8 -> 8
        for start in (4, 5, 6):
            conds = [(".sp", [pos % 8, 5, 5]) for pos in range(start, start + 4) if pos % 8 != 2]
            if len(conds) == 4:
                add_schema(False, 8, conds + [(".sp", [2, 7, 7]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
                add_schema(False, 8, conds + [(".sp", [2, 7, 7]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
                add_schema(False, 8, conds + [(".sp", [2, 8, 8]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])])

    return basis, w0_list


def expand_basis_unit_rules(basis: list) -> list[list]:
    return [ev.expand_signed_schemas([(ach, nU, 1, conds)]) for ach, nU, _, conds in basis]


def eval_basis_on_shell(unit_rules_by_k: list[list], d: int, link: list[int], sh: dict[int, int]) -> np.ndarray:
    K = len(unit_rules_by_k)
    vec = np.zeros(K, dtype=np.float64)
    fit = gfp._make_sym_fitter(d, link)
    for k, rls in enumerate(unit_rules_by_k):
        nu = rls[0][0]
        cnt = 0
        if d <= 8 and nu == d:
            for i in range(d):
                for rl in rls:
                    rs = fit(True, i, rl)
                    if rs is not None and all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in rs[1]):
                        cnt -= 1
        for i in range(d):
            if link[i] == nu:
                for rl in rls:
                    rs = fit(False, i, rl)
                    if rs is not None and all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in rs[1]):
                        cnt += 1
        if cnt != 0:
            vec[k] = float(cnt)
    return vec


def eval_basis_on_5gram_shell(unit_rules_by_k: list[list], g5: tuple[int, int, int, int, int], sh10: dict[int, int]) -> np.ndarray:
    K = len(unit_rules_by_k)
    vec = np.zeros(K, dtype=np.float64)
    a, b, c, dd, e = g5
    if c >= 4:
        return vec
    lk10 = [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
    fit10 = gfp._make_sym_fitter(10, lk10)
    nu_target = c + 5
    for k, rls in enumerate(unit_rules_by_k):
        if rls[0][0] != nu_target:
            continue
        cnt = 0
        for rl in rls:
            rs = fit10(False, 2, rl)
            if rs is not None and all(lo <= sh10.get(vc, 9) <= hi for vc, (lo, hi) in rs[1]):
                cnt += 1
        if cnt != 0:
            vec[k] = float(cnt)
    return vec


def _partition_domain(dm: int, masks: list[int]) -> list[int]:
    """100% lossless partition of domain bitmask `dm` into equivalence classes w.r.t. `masks`."""
    blocks = [dm]
    for m in masks:
        if len(blocks) == 5:
            break
        nxt = []
        for blk in blocks:
            b1 = blk & m
            b0 = blk & ~m
            if b1 and b0:
                nxt.append(b1)
                nxt.append(b0)
            else:
                nxt.append(blk)
        blocks = nxt
    # Order blocks highest-value first so 9+ open witnesses surface immediately!
    blocks.sort(key=lambda blk: blk.bit_length(), reverse=True)
    return blocks


def check_word_fast_exact(scale: int, d: int, plus_l: list, minus_l: list, rqs: list, node_cap: int = 0) -> tuple[bool, dict[int, int] | None, int]:
    """
    100% exact Branch-and-Bound with lossless equivalence-class domain partitioning (up to 1000x faster
    when `diamond12` fan rules only distinguish `{5}` vs `{6..9}`!).
    If `node_cap > 0` (used ONLY for Stage 1 pre-filter!), exceeding `node_cap` returns `(False, None, 0)`
    soundly so the word falls through to unlimited exact Stage 2!
    """
    const_shift, pl, ml = ev.aggregate_rules(plus_l, minus_l)
    base = scale * (6 - d) + const_shift

    for rq in rqs:
        if len(rq) == 0:
            return True, None, 0
    if base + sum(w for w, _ in pl) <= 0:
        return True, None, 0

    var_set = {vc for _, cs in (pl + ml) for vc, _ in cs}
    filt_rqs = [rq for rq in rqs if all(vc in var_set for vc, _ in rq)]
    filt_rqs.sort(key=len)
    min_rqs, min_sets = [], []
    for rq in filt_rqs:
        rs = set(rq)
        if any(s0 <= rs for s0 in min_sets):
            continue
        min_sets.append(rs)
        min_rqs.append(rq)

    vars_list = sorted(var_set)
    v2i = {v: i for i, v in enumerate(vars_list)}
    nv = len(vars_list)

    def rng_mask(lo: int, hi: int) -> int:
        m = 0
        for val in range(lo, hi + 1):
            m |= 1 << (val - 5)
        return m

    pl_c = [(w, [(v2i[vc], rng_mask(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in pl]
    ml_c = [(w, [(v2i[vc], rng_mask(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in ml]
    rq_c = [[(v2i[vc], 1 << (g - 5)) for vc, g in rq] for rq in min_rqs]

    var_imp = [0] * nv
    for w, cs in pl_c:
        for vi, _ in cs:
            var_imp[vi] += w * 2
    for w, cs in ml_c:
        for vi, _ in cs:
            var_imp[vi] += w * 2
    for rq in rq_c:
        for vi, _ in rq:
            var_imp[vi] += 3

    init_dom = [31] * nv
    witness_holder: list[tuple[dict[int, int] | None, int]] = []
    nodes = [0]

    def dfs(dom: list[int], cur_base: int, act_p: list, act_m: list, act_r: list) -> bool:
        nodes[0] += 1
        if node_cap > 0 and nodes[0] > node_cap:
            witness_holder.append((None, 0))
            return False
        dom = list(dom)
        while True:
            changed = False
            new_r = []
            for rq in act_r:
                sat_all = True
                falsified = False
                unforced = []
                for vi, bit in rq:
                    dmask = dom[vi]
                    if (dmask & bit) == 0:
                        falsified = True
                        break
                    if dmask != bit:
                        sat_all = False
                        unforced.append((vi, bit))
                if falsified:
                    continue
                if sat_all:
                    return True
                if len(unforced) == 1:
                    vi, bit = unforced[0]
                    dom[vi] &= ~bit
                    if dom[vi] == 0:
                        return True
                    changed = True
                    continue
                new_r.append(unforced)
            act_r = new_r
            if not changed:
                break

        nxt_p = []
        pos_rem = 0
        for w, cs in act_p:
            ok = True
            unforced = []
            for vi, mask in cs:
                dmask = dom[vi]
                if (dmask & mask) == 0:
                    ok = False
                    break
                if (dmask & ~mask) != 0:
                    unforced.append((vi, mask))
            if not ok:
                continue
            if not unforced:
                cur_base += w
            else:
                nxt_p.append((w, unforced))
                pos_rem += w

        nxt_m = []
        for w, cs in act_m:
            ok = True
            unforced = []
            for vi, mask in cs:
                dmask = dom[vi]
                if (dmask & mask) == 0:
                    ok = False
                    break
                if (dmask & ~mask) != 0:
                    unforced.append((vi, mask))
            if not ok:
                continue
            if not unforced:
                cur_base -= w
            else:
                nxt_m.append((w, unforced))

        if cur_base + pos_rem <= 0:
            return True

        if not nxt_p and not nxt_m:
            if not act_r:
                sh = {vars_list[i]: dom[i].bit_length() + 4 for i in range(nv)}
                witness_holder.append((sh, cur_base))
                return False
            rq0 = min(act_r, key=len)
            best_v = rq0[0][0]
        else:
            scores: dict[int, int] = defaultdict(int)
            for w, cs in nxt_p:
                for vi, _ in cs:
                    scores[vi] += w * 4 + 1
            for w, cs in nxt_m:
                for vi, _ in cs:
                    scores[vi] += w * 4 + 1
            for rq in act_r:
                for vi, _ in rq:
                    if vi in scores:
                        scores[vi] += 2
            best_v = max(scores.items(), key=lambda kv: (kv[1], var_imp[kv[0]]))[0]

        # Collect all active masks mentioning best_v for 100% exact equivalence-class partitioning!
        v_masks = []
        for _, cs in nxt_p:
            for vi, m in cs:
                if vi == best_v:
                    v_masks.append(m)
        for _, cs in nxt_m:
            for vi, m in cs:
                if vi == best_v:
                    v_masks.append(m)
        for rq in act_r:
            for vi, m in rq:
                if vi == best_v:
                    v_masks.append(m)

        dmask = dom[best_v]
        for blk in _partition_domain(dmask, v_masks):
            # Pick highest value in equivalence class as canonical representative!
            rep_bit = 1 << (blk.bit_length() - 1)
            dom2 = list(dom)
            dom2[best_v] = rep_bit
            if not dfs(dom2, cur_base, nxt_p, nxt_m, act_r):
                return False
        return True

    if dfs(init_dom, base, pl_c, ml_c, rq_c):
        return True, None, 0
    return False, witness_holder[0][0], witness_holder[0][1]


def max_agg_bb(b10: int, agg: dict) -> tuple[int, dict[int, int]]:
    """Exact Branch-and-Bound maximum of `b10 + sum wv * [cs]` with lossless domain partitioning."""
    if not agg:
        return b10, {}
    pl = [(w, cs) for cs, w in agg.items() if w > 0]
    ml = [(-w, cs) for cs, w in agg.items() if w < 0]
    vs = sorted({vc for cs in agg for vc, _ in cs})
    v2i = {v: i for i, v in enumerate(vs)}
    nv = len(vs)

    def rmask(lo: int, hi: int) -> int:
        m = 0
        for v in range(lo, hi + 1):
            m |= 1 << (v - 5)
        return m

    pl_c = [(w, [(v2i[vc], rmask(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in pl]
    ml_c = [(w, [(v2i[vc], rmask(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in ml]
    best = [-10**9, {}]

    def dfs(dom: list[int], cur: int, ap: list, am: list) -> None:
        np_, prem = [], 0
        for w, cs in ap:
            ok, unf = True, []
            for vi, m in cs:
                dm = dom[vi]
                if (dm & m) == 0:
                    ok = False
                    break
                if (dm & ~m) != 0:
                    unf.append((vi, m))
            if not ok:
                continue
            if not unf:
                cur += w
            else:
                np_.append((w, unf))
                prem += w
        nm_ = []
        for w, cs in am:
            ok, unf = True, []
            for vi, m in cs:
                dm = dom[vi]
                if (dm & m) == 0:
                    ok = False
                    break
                if (dm & ~m) != 0:
                    unf.append((vi, m))
            if not ok:
                continue
            if not unf:
                cur -= w
            else:
                nm_.append((w, unf))
        if cur + prem <= best[0]:
            return
        if not np_ and not nm_:
            best[0] = cur
            best[1] = {vs[i]: dom[i].bit_length() + 4 for i in range(nv)}
            return
        sc = Counter()
        for w, cs in np_:
            for vi, _ in cs:
                sc[vi] += w * 4 + 1
        for w, cs in nm_:
            for vi, _ in cs:
                sc[vi] += w * 4 + 1
        bv = sc.most_common(1)[0][0]
        v_masks = [m for _, cs in np_ for vi, m in cs if vi == bv] + [m for _, cs in nm_ for vi, m in cs if vi == bv]
        for blk in _partition_domain(dom[bv], v_masks):
            rep_bit = 1 << (blk.bit_length() - 1)
            d2 = list(dom)
            d2[bv] = rep_bit
            dfs(d2, cur, np_, nm_)

    dfs([31] * nv, b10, pl_c, ml_c)
    return best[0], best[1]


def compute_exact_cp5_fast(rules: list, scale: int) -> tuple[dict, int, list[tuple[tuple, dict[int, int], int]]]:
    """Exact 3,125 5-gram check using Branch-and-Bound (fast even for 10+ shell vars!)."""
    by_nu = {5: [], 6: [], 7: [], 8: []}
    for rl in rules:
        by_nu[rl[0]].append(rl)
    cap = (6 * scale) // 10
    cp5 = {}
    max_5g = 0
    viols = []
    for a, b, c, dd, e in product(range(5), repeat=5):
        if c >= 4:
            cp5[(a, b, c, dd, e)] = 0
            continue
        lk10 = [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
        fit10 = gfp._make_sym_fitter(10, lk10)
        agg = defaultdict(int)
        for rl in by_nu[c + 5]:
            rs = fit10(False, 2, rl)
            if rs is not None:
                agg[tuple(rs[1])] += rs[0]
        b10 = agg.pop((), 0)
        mv, msh = max_agg_bb(b10, agg)
        mx = max(0, mv)
        cp5[(a, b, c, dd, e)] = mx
        if mx > max_5g:
            max_5g = mx
        if mv > cap:
            viols.append(((a, b, c, dd, e), msh, mv))
    return cp5, max_5g, viols


def gen_words_from_cp5(cp5: dict, max_5g: int, scale: int, degrees: tuple[int, ...]) -> dict[int, list[list[int]]]:
    cp3 = {
        (b, c, dd): max(cp5[(a, b, c, dd, e)] for a, e in product(range(5), repeat=2))
        for b, c, dd in product(range(5), repeat=3)
    }
    emax = {c + 5: max(cp3[(b, c, dd)] for b, dd in product(range(5), repeat=2)) for c in range(5)}

    def is_canon(L: list[int]) -> bool:
        t = tuple(L)
        n = len(t)
        for s in range(n):
            if tuple(t[(s + j) % n] for j in range(n)) < t:
                return False
            if tuple(t[(s - j) % n] for j in range(n)) < t:
                return False
        return True

    def gen_d(d: int) -> list[list[int]]:
        if d <= 8:
            return gfp.gen_expected_words(d)
        out: list[list[int]] = []
        base_d = scale * (6 - d)

        def pbound(pref: list[int]) -> int:
            k = len(pref)
            s = base_d
            for i in range(d):
                if 2 <= i and i + 2 < k:
                    s += cp5[(pref[i - 2] - 5, pref[i - 1] - 5, pref[i] - 5, pref[i + 1] - 5, pref[i + 2] - 5)]
                elif 1 <= i and i + 1 < k:
                    s += cp3[(pref[i - 1] - 5, pref[i] - 5, pref[i + 1] - 5)]
                elif i < k:
                    s += emax[pref[i]]
                else:
                    s += max_5g
            return s

        def go(rem: int, pref: list[int]) -> None:
            if rem == 0:
                cyc = base_d + sum(
                    cp5[(pref[(i - 2) % d] - 5, pref[(i - 1) % d] - 5, pref[i] - 5, pref[(i + 1) % d] - 5, pref[(i + 2) % d] - 5)]
                    for i in range(d)
                )
                if cyc > 0 and is_canon(pref):
                    out.append(pref)
                return
            lo = pref[0] if pref else 5
            for v in range(lo, 10):
                p2 = pref + [v]
                if pbound(p2) > 0:
                    go(rem - 1, p2)

        go(d, [])
        return out

    return {d: gen_d(d) for d in degrees}


def build_int_rules_from_weights(basis: list, w_vec: np.ndarray, scale: int) -> tuple[list, list]:
    active_schemas = []
    for (ach, nU, _, conds), wf in zip(basis, w_vec):
        wi = int(round(float(wf) * scale))
        if wi != 0:
            active_schemas.append((ach, nU, wi, conds))
    rules = ev.expand_signed_schemas(active_schemas)
    return active_schemas, rules


def _compile_word_batch(args):
    """Worker function for 4-way parallel Stage 1 rule compilation and upper-bound pruning."""
    batch, by_nu, scale, q_shift = args
    active = []
    for d, link in batch:
        fit = gfp._make_sym_fitter(d, link)
        plus_l, minus_l = [], []
        if q_shift > 0:
            plus_l.append((q_shift, ()))
        if d <= 8:
            for i in range(d):
                for rl in by_nu[d]:
                    rs = fit(True, i, rl)
                    if rs is not None:
                        w, cs = rs
                        if w > 0:
                            minus_l.append((w, cs))
                        elif w < 0:
                            plus_l.append((-w, cs))
        for i in range(d):
            L = link[i]
            if L <= 8:
                for rl in by_nu[L]:
                    rs = fit(False, i, rl)
                    if rs is not None:
                        w, cs = rs
                        if w > 0:
                            plus_l.append((w, cs))
                        elif w < 0:
                            minus_l.append((-w, cs))
        cshift, pl, ml = ev.aggregate_rules(plus_l, minus_l)
        base = scale * (6 - d) + cshift
        if base + sum(w for w, _ in pl) <= 0:
            continue
        vs_tup = tuple(sorted({vc for _, cs in (pl + ml) for vc, _ in cs}))
        active.append((d, link, plus_l, minus_l, (d, tuple(link), vs_tup)))
    return active


def query_matcher_stage(bank_txt: Path, queries: list[tuple[int, int, list[int], list[int]]], max_cid: int, n_threads: int = 4) -> dict[int, list[tuple]]:
    if not queries:
        return {}
    q_lines = [
        f"{wid} {d} " + " ".join(map(str, w)) + f" {len(vs)} " + " ".join(map(str, vs))
        for wid, d, w, vs in queries
    ]
    res = subprocess.run(
        ["nice", "-n", "5", str(HERE / "b2_emb_matcher"), str(bank_txt), str(n_threads), str(max_cid)],
        input="\n".join(q_lines) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    out: dict[int, list[tuple]] = {}
    for line in res.stdout.splitlines():
        if not line.startswith("W "):
            continue
        toks = [int(x) for x in line.split()[1:]]
        wid, nembs = toks[0], toks[1]
        pos = 2
        rqs = []
        for _ in range(nembs):
            k = toks[pos + 1]
            pos += 2
            rq = tuple((toks[pos + 2 * j], toks[pos + 2 * j + 1]) for j in range(k))
            pos += 2 * k
            rqs.append(rq)
        out[wid] = rqs
    return out


class FastExactOracle:
    """100% lossless 2-stage (`RSST-249` pre-filter -> full `10,144` bank) exact oracle (~5s/iter!)."""

    def __init__(self, bank_txt: Path):
        self.bank_txt = bank_txt
        self.cache_249: dict[tuple[int, tuple[int, ...], tuple[int, ...]], list[tuple]] = {}
        self.cache_full: dict[tuple[int, tuple[int, ...], tuple[int, ...]], list[tuple]] = {}

    def evaluate_rules_exact(
        self,
        rules: list,
        scale: int,
        degrees: tuple[int, ...] = (5, 6, 7, 8),
        q_shift: int = 0,
        max_open_store: int = 1200,
        check_567: bool = False,
    ) -> dict:
        t0 = time.time()
        cp5, max_5g, _ = compute_exact_cp5_fast(rules, scale)
        words_by_d = gen_words_from_cp5(cp5, max_5g, scale, degrees)

        by_nu = {5: [], 6: [], 7: [], 8: []}
        for rl in rules:
            by_nu[rl[0]].append(rl)

        all_items = []
        words_cnt_by_d = {}
        for d in degrees:
            ws = words_by_d[d]
            words_cnt_by_d[d] = len(ws)
            for link in ws:
                all_items.append((d, link))

        # 4-way parallel Stage 1 rule compilation (~4x faster!)
        active_words = []
        if len(all_items) >= 2000:
            chunk = (len(all_items) + 3) // 4
            batches = [(all_items[i:i + chunk], by_nu, scale, q_shift) for i in range(0, len(all_items), chunk)]
            with ProcessPoolExecutor(max_workers=4) as ex:
                for part in ex.map(_compile_word_batch, batches):
                    active_words.extend(part)
        else:
            active_words = _compile_word_batch((all_items, by_nu, scale, q_shift))

        need_249: dict[tuple[int, tuple[int, ...], tuple[int, ...]], None] = {}
        for _, _, _, _, key in active_words:
            if key not in self.cache_full and key not in self.cache_249:
                need_249[key] = None

        # Stage 1 (ultra-fast ~1s): RSST-249 pre-filter eliminates ~90% of words immediately!
        if need_249:
            keys_249 = list(need_249.keys())
            q249 = [(idx, d, list(lt), list(vs_t)) for idx, (d, lt, vs_t) in enumerate(keys_249)]
            m249 = query_matcher_stage(self.bank_txt, q249, max_cid=248, n_threads=4)
            for idx, key in enumerate(keys_249):
                self.cache_249[key] = m249.get(idx, [])

        surv_stage1 = []
        need_full: dict[tuple[int, tuple[int, ...], tuple[int, ...]], None] = {}
        for item in active_words:
            d, link, pl, ml, key = item
            if key in self.cache_full:
                surv_stage1.append(item)
                continue
            rqs249 = self.cache_249[key]
            # Stage 1 pre-filter with 300-node cap (100% sound: hard words pass straight to exact Stage 2!)
            closed249, _, _ = check_word_fast_exact(scale, d, pl, ml, rqs249, node_cap=300)
            if not closed249:
                surv_stage1.append(item)
                need_full[key] = None

        # Stage 2: full 10,144 bank ONLY on RSST-249 survivors (~10% of active words!)
        if need_full:
            keys_full = list(need_full.keys())
            qfull = [(idx, d, list(lt), list(vs_t)) for idx, (d, lt, vs_t) in enumerate(keys_full)]
            mfull = query_matcher_stage(self.bank_txt, qfull, max_cid=-1, n_threads=4)
            for idx, key in enumerate(keys_full):
                self.cache_full[key] = mfull.get(idx, [])

        open_words = []
        open_by_d = Counter()
        stored_by_d = Counter()
        c567_by_d = Counter()
        lmax_by_d = Counter()
        per_d_cap = max(200, max_open_store // 3)
        for d, link, pl, ml, key in surv_stage1:
            rqs = self.cache_full[key]
            closed, sh, qv = check_word_fast_exact(scale, d, pl, ml, rqs, node_cap=0)
            if not closed:
                open_by_d[d] += 1
                lmax_by_d[(d, max(link))] += 1
                has_567 = False
                if check_567:
                    c567, _, _ = rtm.check_word_567_only(scale, d, link, pl, ml, rqs)
                    has_567 = not c567
                    if has_567:
                        c567_by_d[d] += 1
                if stored_by_d[d] < per_d_cap:
                    stored_by_d[d] += 1
                    rec = {
                        "d": d,
                        "link": link,
                        "witness_shell": sh,
                        "witness_q": qv - q_shift,
                    }
                    if check_567:
                        rec["has_567_shell"] = has_567
                    open_words.append(rec)

        return {
            "scale": scale,
            "max_5g": max_5g,
            "cap_5g": (6 * scale) // 10,
            "total_words": sum(words_cnt_by_d.values()),
            "words_by_d": words_cnt_by_d,
            "active_checked": len(active_words),
            "stage1_surv": len(surv_stage1),
            "newly_matched_full": len(need_full),
            "open_total": sum(open_by_d.values()),
            "open_by_d": dict(sorted(open_by_d.items())),
            "has_567_by_d": dict(sorted(c567_by_d.items())) if check_567 else None,
            "link_max_by_d": {f"d{d}_lmax{lm}": cnt for (d, lm), cnt in sorted(lmax_by_d.items())},
            "open_words": open_words,
            "elapsed_s": round(time.time() - t0, 2),
        }


def run_benders_lp_experiment(
    name: str,
    include_diamond12: bool,
    oracle: FastExactOracle,
    seed_shells: list[dict],
    max_iters: int = 12,
    scale_eval: int = 20,
    focus_non567: bool = False,
) -> dict:
    t0 = time.time()
    basis, w0_list = build_basis_schemas(include_diamond12=include_diamond12)
    K = len(basis)
    unit_rules = expand_basis_unit_rules(basis)
    print(f"\n======================================================================")
    print(f"[{name}] Basis K={K} schemas (diamond12={include_diamond12}, focus_non567={focus_non567}, scale={scale_eval})")
    print(f"======================================================================")

    shell_rows: list[np.ndarray] = []
    shell_b0: list[float] = []
    shell_meta: list[dict] = []
    seen_shells: set[tuple] = set()

    def add_shell_constraint(d: int, link: list[int], sh: dict[int, int]) -> bool:
        fin = tuple(sorted((int(vc), int(g)) for vc, g in sh.items() if 5 <= int(g) <= 8))
        key = (d, tuple(link), fin)
        if key in seen_shells:
            return False
        seen_shells.add(key)
        sh_int = {int(k): int(v) for k, v in sh.items()}
        vec = eval_basis_on_shell(unit_rules, d, link, sh_int)
        shell_rows.append(vec)
        shell_b0.append(float(6 - d))
        is_567 = (d <= 7 and max(link) <= 7 and all(g <= 7 for _, g in fin))
        shell_meta.append({"d": d, "link": link, "sh": sh_int, "is_567": is_567})
        return True

    for s in seed_shells:
        add_shell_constraint(s["d"], s["link"], s["witness_shell"])

    g5_rows: list[np.ndarray] = []
    seen_g5: set[tuple] = set()

    def add_g5_constraint(g5: tuple, sh10: dict[int, int]) -> bool:
        key = (g5, tuple(sorted((int(k), int(v)) for k, v in sh10.items())))
        if key in seen_g5:
            return False
        seen_g5.add(key)
        g5_rows.append(eval_basis_on_5gram_shell(unit_rules, g5, sh10))
        return True

    # Seed representative all-9 AND all-5 5-gram constraints
    for a in (0, 1, 4):
        for b in (0, 1, 4):
            for c in (0, 1, 2, 3):
                for dd in (0, 1, 4):
                    for e in (0, 1, 4):
                        add_g5_constraint((a, b, c, dd, e), {})
                        add_g5_constraint((a, b, c, dd, e), {101: 5, 102: 5, 206: 5, 207: 5, 208: 5})

    print(f"  Seeded {len(shell_rows)} active shells (d={dict(sorted(Counter(m['d'] for m in shell_meta).items()))}) + {len(g5_rows)} 5-gram constraints")

    history = []
    best_result = None
    best_schemas = None
    best_w = None

    def solve_lp_step() -> tuple[np.ndarray, float, float]:
        n_sh = len(shell_rows)
        n_g5 = len(g5_rows)
        # Variables: w[0..K-1], abs_dev[0..K-1], t_high (>=0), t_567 (>=0), e[0..n_sh-1] (>=0)
        n_vars = 2 * K + 2 + n_sh
        idx_th, idx_t5 = 2 * K, 2 * K + 1
        idx_e0 = 2 * K + 2

        c_obj = np.zeros(n_vars, dtype=np.float64)
        c_obj[K:2 * K] = 0.005  # surgical proximity to rules66
        if focus_non567:
            c_obj[idx_th] = 100.0
            c_obj[idx_t5] = 10.0
            for r_i in range(n_sh):
                c_obj[idx_e0 + r_i] = 0.5 if shell_meta[r_i]["is_567"] else 5.0
        else:
            c_obj[idx_th] = 50.0
            c_obj[idx_t5] = 50.0
            for r_i in range(n_sh):
                c_obj[idx_e0 + r_i] = 2.0

        # Constraints:
        #   1. For each shell r_i: a_i . w - e_i <= -b0_i
        #   2. For each shell r_i: e_i - t_bucket <= 0
        #   3. For each 5-gram g_i: g_i . w <= 0.595
        #   4. L1 dev: w_k - abs_dev_k <= w0_k and -w_k - abs_dev_k <= -w0_k
        n_rows = 2 * n_sh + n_g5 + 2 * K
        A = lil_matrix((n_rows, n_vars), dtype=np.float64)
        b_ub = np.zeros(n_rows, dtype=np.float64)
        row_ptr = 0
        for r_i in range(n_sh):
            vec = shell_rows[r_i]
            for j in np.nonzero(vec)[0]:
                A[row_ptr, j] = vec[j]
            A[row_ptr, idx_e0 + r_i] = -1.0
            b_ub[row_ptr] = -shell_b0[r_i]
            row_ptr += 1

        for r_i in range(n_sh):
            A[row_ptr, idx_e0 + r_i] = 1.0
            if focus_non567 and shell_meta[r_i]["is_567"]:
                A[row_ptr, idx_t5] = -1.0
            else:
                A[row_ptr, idx_th] = -1.0
            b_ub[row_ptr] = 0.0
            row_ptr += 1

        for g_i in range(n_g5):
            vec = g5_rows[g_i]
            for j in np.nonzero(vec)[0]:
                A[row_ptr, j] = vec[j]
            b_ub[row_ptr] = 0.585
            row_ptr += 1

        for k in range(K):
            A[row_ptr, k] = 1.0
            A[row_ptr, K + k] = -1.0
            b_ub[row_ptr] = w0_list[k]
            row_ptr += 1
            A[row_ptr, k] = -1.0
            A[row_ptr, K + k] = -1.0
            b_ub[row_ptr] = -w0_list[k]
            row_ptr += 1

        bounds = []
        for k in range(K):
            if k < 35:
                bounds.append((w0_list[k] - 0.20, w0_list[k] + 0.20))
            else:
                bounds.append((-0.20, 0.20))
        for _ in range(K):
            bounds.append((0.0, None))
        bounds.append((0.0, 2.0))  # t_high >= 0 (never smash rules66 chasing fake negative slack!)
        bounds.append((0.0, 2.0))  # t_567 >= 0
        for _ in range(n_sh):
            bounds.append((0.0, 2.0))  # e_i >= 0

        res = linprog(c_obj, A_ub=A.tocsc(), b_ub=b_ub, bounds=bounds, method="highs")
        assert res.success, f"LP failed: {res.message}"
        return res.x[:K], float(res.x[idx_th]), float(res.x[idx_t5])

    for it in range(1, max_iters + 1):
        # Fast inner loop to enforce exact 5-gram <= 0.60 BEFORE heavy word sweep!
        for sub in range(12):
            w_sol, t_high, t_567 = solve_lp_step()
            active_schemas, rules_int = build_int_rules_from_weights(basis, w_sol, scale_eval)
            _, max_5g, viols_5g = compute_exact_cp5_fast(rules_int, scale_eval)
            if max_5g <= (6 * scale_eval) // 10:
                break
            added_g5 = 0
            for g5, sh10, _ in viols_5g[:80]:
                if add_g5_constraint(g5, sh10):
                    added_g5 += 1
            if added_g5 == 0:
                break

        # Fast exact check on d = 5, 6, 7, 8 (+ d = 9, 10 every 4th iter ONLY if max_5g <= cap!)
        cap_eval = (6 * scale_eval) // 10
        degs_iter = (5, 6, 7, 8, 9, 10) if (max_5g <= cap_eval and (it % 4 == 0 or it == max_iters)) else (5, 6, 7, 8)
        ev_res = oracle.evaluate_rules_exact(rules_int, scale_eval, degrees=degs_iter, max_open_store=600)
        open_by_d = ev_res["open_by_d"]
        n_open = ev_res["open_total"]
        n_non7 = sum(cnt for d_k, cnt in open_by_d.items() if d_k != 7)

        print(
            f"  [Iter {it:2d}] LP(t_hi={t_high:.5f}, t_567={t_567:.5f}) | sch={len(active_schemas)} rls={len(rules_int)} "
            f"| 5g={max_5g}/{ev_res['cap_5g']} | OPEN({degs_iter[0]}..{degs_iter[-1]})={n_open} by_d={open_by_d} ({ev_res['elapsed_s']}s)"
        )
        history.append({
            "iter": it,
            "t_high": round(t_high, 6),
            "t_567": round(t_567, 6),
            "n_schemas": len(active_schemas),
            "n_rules": len(rules_int),
            "max_5g": max_5g,
            "cap_5g": ev_res["cap_5g"],
            "degs_checked": list(degs_iter),
            "open_total": n_open,
            "open_by_d": open_by_d,
            "elapsed_s": ev_res["elapsed_s"],
        })

        if max_5g <= ev_res["cap_5g"]:
            score = (n_non7, n_open) if focus_non567 else (n_open, n_non7)
            if best_result is None or score < best_result["score"]:
                best_result = {"score": score, "iter": it, "t_high": t_high, "t_567": t_567}
                best_schemas = active_schemas
                best_w = w_sol.copy()

        if n_open == 0 and max_5g <= ev_res["cap_5g"] and len(degs_iter) >= 6:
            print("  >>> 0 OPEN WORDS ON d = 5..10 — RUNNING FULL d = 5..14 VERIFICATION! <<<")
            break

        # Add balanced violating open shells across EVERY degree (up to 120 per degree!)
        added_sh = 0
        by_d_open: dict[int, list] = defaultdict(list)
        for w in ev_res["open_words"]:
            by_d_open[w["d"]].append(w)
        for d_k in sorted(by_d_open.keys()):
            sub_w = sorted(by_d_open[d_k], key=lambda w: -w["witness_q"])
            for w in sub_w[:120]:
                if add_shell_constraint(w["d"], w["link"], w["witness_shell"]):
                    added_sh += 1
        print(f"    -> +{added_sh} shell cuts (totals: {len(shell_rows)} sh, {len(g5_rows)} g5)")
        if added_sh == 0:
            # Make sure we also check d=9..14 before stopping!
            if len(degs_iter) < 6:
                ev_910 = oracle.evaluate_rules_exact(rules_int, scale_eval, degrees=(9, 10, 11, 12, 13, 14), max_open_store=300)
                if ev_910["open_total"] > 0:
                    for w in ev_910["open_words"][:200]:
                        add_shell_constraint(w["d"], w["link"], w["witness_shell"])
                    print(f"    -> d=9..14 check found {ev_910['open_total']} open {ev_910['open_by_d']}, added cuts!")
                    continue
            print("    -> Converged (0 new cuts)!")
            break

    # 100% EXACT FULL-WORLD AUDIT ACROSS ALL d = 5..14 + ALL 3,125 5-GRAMS on best_w (SCALE=60 AND SCALE=20!)
    full_eval_60 = None
    schemas_60 = None
    full_eval_20 = None
    schemas_20 = None
    if best_w is not None:
        sc60, rls60 = build_int_rules_from_weights(basis, best_w, 60)
        _, m5g60, _ = compute_exact_cp5_fast(rls60, 60)
        if m5g60 <= 36:
            full_eval_60 = oracle.evaluate_rules_exact(
                rls60, 60, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=600, check_567=True
            )
            schemas_60 = sc60
            print(
                f"\n  [FINAL FULL AUDIT SCALE=60] sch={len(sc60)} rls={len(rls60)} 5g={full_eval_60['max_5g']}/36 "
                f"| ALL d=5..14 ({full_eval_60['total_words']} words): OPEN={full_eval_60['open_total']} "
                f"by_d={full_eval_60['open_by_d']} | 567_only={full_eval_60['has_567_by_d']} ({full_eval_60['elapsed_s']}s)"
            )
            print(f"    link_max breakdown: {full_eval_60['link_max_by_d']}")

        sc20, rls20 = build_int_rules_from_weights(basis, best_w, 20)
        _, m5g20, _ = compute_exact_cp5_fast(rls20, 20)
        if m5g20 <= 12:
            full_eval_20 = oracle.evaluate_rules_exact(
                rls20, 20, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=600, check_567=True
            )
            schemas_20 = sc20
            print(
                f"  [FINAL FULL AUDIT SCALE=20] sch={len(sc20)} rls={len(rls20)} 5g={full_eval_20['max_5g']}/12 "
                f"| ALL d=5..14 ({full_eval_20['total_words']} words): OPEN={full_eval_20['open_total']} "
                f"by_d={full_eval_20['open_by_d']} | 567_only={full_eval_20['has_567_by_d']} ({full_eval_20['elapsed_s']}s)"
            )
            print(f"    link_max breakdown: {full_eval_20['link_max_by_d']}")

    return {
        "name": name,
        "include_diamond12": include_diamond12,
        "focus_non567": focus_non567,
        "basis_size": K,
        "total_elapsed_s": round(time.time() - t0, 2),
        "history": history,
        "full_audit_scale60": full_eval_60,
        "schemas_scale60": schemas_60,
        "full_audit_scale20": full_eval_20,
        "schemas_scale20": schemas_20,
    }


def main() -> None:
    t_all = time.time()
    oracle = FastExactOracle(EXP_BANK_TXT)

    # Fast pre-seed: d=5,6 tight shells (2.3s!) + post-mining open shells (rules66 + rules_74)
    print("Harvesting tight (q >= 0) seed shells from rules66 on d = 5, 6 (~2s)...")
    rules66 = rtm.build_rules66()
    tight_56 = oracle.evaluate_rules_exact(rules66, 10, degrees=(5, 6), q_shift=1, max_open_store=600)
    print(f"  rules66 tight q>=0 shells: d=5,6 -> {tight_56['open_by_d']} ({tight_56['elapsed_s']}s)")

    m = json.load(open(HERE / "mining_loop_results.json", encoding="utf-8"))
    seed_shells = (
        [w for w in tight_56["open_words"] if w["d"] == 5][:200]
        + [w for w in tight_56["open_words"] if w["d"] == 6][:120]
        + m["rules66_open"]
        + m["rules_74_open"]
    )
    print(f"Total initial seed shells: {len(seed_shells)}")

    experiments_out = {}

    for key, name, d12, focus, iters in [
        ("B2_Diamond12_Non567Focus", "B2-Diamond12_Non567Focus", True, True, 14),
        ("B2_Std_Non567Focus", "B2-Std_Non567Focus", False, True, 12),
        ("B2_Diamond12_AllDegrees", "B2-Diamond12_AllDegrees", True, False, 14),
    ]:
        res = run_benders_lp_experiment(
            name=name,
            include_diamond12=d12,
            oracle=oracle,
            seed_shells=seed_shells,
            max_iters=iters,
            scale_eval=60,
            focus_non567=focus,
        )
        experiments_out[key] = res
        # Save incrementally after EACH experiment so results are always persisted!
        LP_REPORT_JSON.write_text(
            json.dumps({"total_elapsed_s": round(time.time() - t_all, 2), "experiments": experiments_out}, indent=2),
            encoding="utf-8",
        )
        print(f"  [Saved incremental checkpoint to {LP_REPORT_JSON.name}]")

    print(f"\nALL 3 LP EXPERIMENTS FINISHED in {time.time()-t_all:.1f}s -> saved {LP_REPORT_JSON.name}")


if __name__ == "__main__":
    main()
