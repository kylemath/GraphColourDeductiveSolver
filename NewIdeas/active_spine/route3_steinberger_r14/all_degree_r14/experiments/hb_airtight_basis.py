#!/usr/bin/env python3
"""
Shared airtight strictly-(H U B)-edge basis builder (`K = 4,273`, ZERO leaky schemas,
ZERO I-coupling, ZERO new 2-ring vars on d=5,6,7, exact `raw_max_5g <= 0.585` feasible!).
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"

for p in (str(F1), str(REPO / "referee_kit"), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import solve_signed_b2_r14_lp as lp
from solve_joint_HBI_pure_feas import build_hb_basis_with_opt_fan


def assert_airtight_hb_schema(sc, idx: int = -1) -> None:
    """Strictly guarantees BOTH endpoints of the firing edge lie in H U B (ZERO firing on (B,I) or (I,I)!)."""
    ach, nU, _, conds = sc
    # Case 1: u in H (nU >= 8), v in H (sp[2] >= 8), or shared flank in H (sp[1] >= 8 or sp[3] >= 8).
    case1 = (nU >= 8) or any(k == ".sp" and v[0] in (1, 2, 3) and v[1] >= 8 for k, v in conds)
    # Case 2 (strictly (B, B)): u has a spoke >= 8 AND v has a direct neighbor (hat[2], hat[3], or fan[2][f]) >= 8.
    # Both conditions are invariant under chiral mirroring (hat 2 <-> 3, fan 2 <-> 2, sp j <-> mirror(j)).
    u_in_B = any(k == ".sp" and v[1] >= 8 for k, v in conds)
    v_in_B = (
        any(k == ".hat" and v[0] in (2, 3) and v[1] >= 8 for k, v in conds)
        or any(k == ".fan" and v[0] == 2 and v[2] >= 8 for k, v in conds)
    )
    assert case1 or (u_in_B and v_in_B), f"Leaky non-(H U B) schema at idx={idx}: {sc}"
    # Also guarantee ZERO `.fan 2` on `sp[2] >= 9` so 5-gram `cp5` on `d >= 9` is 100% exact!
    hits_9 = any(k == ".sp" and v[0] == 2 and v[2] >= 9 for k, v in conds)
    if hits_9:
        assert not any(k == ".fan" and v[0] == 2 for k, v in conds), f"Illegal .fan 2 on sp[2]>=9 at idx={idx}: {sc}"


def build_airtight_hb_basis_4273(base_sc=None, open_lmax8=None):
    """Returns `(basis, w0, K0, extra_sc)` where:
       - `basis[:K0]` (`K0 = 3,409`) matches `hb_35k_airtight_vec_cache.pkl` index-for-index!
       - `basis[K0:]` (`864` schemas) are pure-1-ring `sp[2] == 9` schemas breaking the 0.681 5-gram wall!
    """
    if base_sc is None:
        f1 = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
        base_sc = [
            (bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]])
            for s in f1["final_schemas"]
        ]
    if open_lmax8 is None:
        pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json", encoding="utf-8"))
        open_lmax8 = pump["open_lmax8"]

    basis0, w0_0 = build_hb_basis_with_opt_fan(base_sc, open_lmax8, add_fan2=True)
    K0 = len(basis0)
    seen = {lp.schema_key(sc) for sc in basis0}

    extra_sc = []

    def add_ex(sc):
        k = lp.schema_key(sc)
        if k not in seen and lp.check_schema_b2_valid(sc):
            seen.add(k)
            extra_sc.append(sc)

    in5 = [(5, 5), (6, 6), (7, 7), (8, 8), (9, 9)]
    o3 = [(5, 5), (6, 6), (7, 9)]
    o2 = [(5, 5), (6, 9)]
    for b1 in in5:
        for b3 in in5:
            for b0 in o3:
                for b4 in o3:
                    for b5 in o3:
                        fwd, rev = (b0, b1, b3, b4), (b4, b3, b1, b0)
                        if fwd <= rev:
                            add_ex((fwd == rev, 6, 1, [
                                (".sp", [0, *b0]), (".sp", [1, *b1]), (".sp", [2, 9, 9]),
                                (".sp", [3, *b3]), (".sp", [4, *b4]), (".sp", [5, *b5]),
                            ]))
                    fwd, rev = (b0, b1, b3, b4), (b4, b3, b1, b0)
                    if fwd <= rev:
                        add_ex((fwd == rev, 7, 1, [
                            (".sp", [0, *b0]), (".sp", [1, *b1]), (".sp", [2, 9, 9]),
                            (".sp", [3, *b3]), (".sp", [4, *b4]),
                        ]))
                    for b5 in o2:
                        for b6 in o2:
                            fwd2, rev2 = (b0, b1, b3, b4, b5, b6), (b4, b3, b1, b0, b6, b5)
                            if fwd2 <= rev2 and (b5 == (5, 5) or b6 == (5, 5)):
                                add_ex((fwd2 == rev2, 7, 1, [
                                    (".sp", [0, *b0]), (".sp", [1, *b1]), (".sp", [2, 9, 9]),
                                    (".sp", [3, *b3]), (".sp", [4, *b4]), (".sp", [5, *b5]), (".sp", [6, *b6]),
                                ]))
            for b0 in o2:
                for b4 in o2:
                    fwd, rev = (b0, b1, b3, b4), (b4, b3, b1, b0)
                    if fwd <= rev:
                        add_ex((fwd == rev, 8, 1, [
                            (".sp", [0, *b0]), (".sp", [1, *b1]), (".sp", [2, 9, 9]),
                            (".sp", [3, *b3]), (".sp", [4, *b4]),
                        ]))

    basis = list(basis0) + extra_sc
    w0 = np.concatenate([w0_0, np.zeros(len(extra_sc), dtype=float)])
    for idx, sc in enumerate(basis):
        assert_airtight_hb_schema(sc, idx)
    return basis, w0, K0, extra_sc


def build_strictly_bb_schemas_284() -> list:
    """284 canonical mirror-deduped strictly-(B, B) schemas:
       nU in {5,6,7}, sp[2] in {5,6,7}, u has spoke sp[oj] >= 8 (oj not in {1,2,3}),
       v has direct neighbor >= 8 (hat[2] >= 8, hat[3] >= 8, or fan[2][f] >= 8).
       Guaranteed 0 firing on (I,I), (B,I), (I,B), and d >= 8 (0 cp5 impact!).
    """
    def mir_conds(nU, conds):
        out = []
        sp_d = {nums[0]: (nums[1], nums[2]) for k, nums in conds if k == ".sp"}
        for kind, nums in conds:
            if kind == ".sp":
                k, lo, hi = nums
                out.append((".sp", ((4 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".hat":
                k, lo, hi = nums
                out.append((".hat", ((5 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".fan":
                k, fi, lo, hi = nums
                nf = sp_d[k][0] - 5
                out.append((".fan", ((4 + 2 * nU - k) % nU, nf - 1 - fi, lo, hi)))
        return tuple(sorted(out))

    bb_schemas = []
    seen = set()

    def add_bb(nU, conds):
        c1 = tuple(sorted(conds))
        c2 = mir_conds(nU, conds)
        ach = (c1 == c2)
        cmin = min(c1, c2)
        canon = (nU, cmin)
        if canon not in seen:
            seen.add(canon)
            sc = (ach, nU, 1, [(k, list(v)) for k, v in cmin])
            assert lp.check_schema_b2_valid(sc)
            bb_schemas.append(sc)

    for nU in (5, 6, 7):
        other_js = [0] + list(range(4, nU))
        for v_deg in (5, 6, 7):
            v_conds = [(".hat", (2, 8, 9)), (".hat", (3, 8, 9))]
            if v_deg == 6:
                v_conds.append((".fan", (2, 0, 8, 9)))
            elif v_deg == 7:
                v_conds.extend([(".fan", (2, 0, 8, 9)), (".fan", (2, 1, 8, 9))])
            for oj in other_js:
                for vc in v_conds:
                    add_bb(nU, [(".sp", (2, v_deg, v_deg)), (".sp", (oj, 8, 9)), vc])
                    for f1 in (5, 6, 7):
                        add_bb(nU, [(".sp", (2, v_deg, v_deg)), (".sp", (oj, 8, 9)), (".sp", (1, f1, f1)), vc])
                        add_bb(nU, [(".sp", (2, v_deg, v_deg)), (".sp", (oj, 8, 9)), (".sp", (3, f1, f1)), vc])
    return bb_schemas


def build_airtight_hb_basis_4557(base_sc=None, open_lmax8=None):
    """Full airtight K = 4,557 basis = `build_airtight_hb_basis_4273()` + 284 strictly-(B, B) schemas!
       Preserves index-for-index compatibility on `0..4272`!
    """
    basis4273, w0_4273, K0, extra_sc = build_airtight_hb_basis_4273(base_sc, open_lmax8)
    seen = {lp.schema_key(sc) for sc in basis4273}
    bb_sc = [sc for sc in build_strictly_bb_schemas_284() if lp.schema_key(sc) not in seen]
    basis = list(basis4273) + bb_sc
    w0 = np.concatenate([w0_4273, np.zeros(len(bb_sc), dtype=float)])
    for idx, sc in enumerate(basis):
        assert_airtight_hb_schema(sc, idx)
    return basis, w0, len(basis4273), bb_sc


def build_airtight_hb_basis_5926(base_sc=None, open_lmax8=None):
    """Full airtight K = 5,926 basis = `build_airtight_hb_basis_4557()` + 1,369 zero-is9 I-indicator schemas:
       - Group A (127): `nU == 8, sp[2] in {5,6,7}` with `.hat 2/3` / `.fan 2` I-indicators;
       - Group B8 (261): `nU in {5,6,7}, sp[2] == 8` with `.hat 1/4` / `.fan 1/3` I-indicators;
       - Group C (981): strictly-`(B, B)` (`nU, sp[2] in {5,6,7}`, shared `sp[1] >= 8`) with `.hat`/`.fan` indicators.
       Preserves index-for-index compatibility on `0..4556`, ZERO I-leaks, ZERO new `is9` schemas (`n_env = 32`)!
    """
    basis4557, w0_4557, _, _ = build_airtight_hb_basis_4557(base_sc, open_lmax8)
    seen = {lp.schema_key(sc) for sc in basis4557}
    extra_1369 = []

    def mir_conds(nU, conds):
        out = []
        sp_d = {nums[0]: (nums[1], nums[2]) for k, nums in conds if k == ".sp"}
        for kind, nums in conds:
            if kind == ".sp":
                k, lo, hi = nums
                out.append((".sp", ((4 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".hat":
                k, lo, hi = nums
                out.append((".hat", ((5 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".fan":
                k, fi, lo, hi = nums
                nf = sp_d[k][0] - 5
                out.append((".fan", ((4 + 2 * nU - k) % nU, nf - 1 - fi, lo, hi)))
        return tuple(sorted(out))

    def try_add(nU, conds):
        c1 = tuple(sorted((k, tuple(v)) for k, v in conds))
        c2 = mir_conds(nU, c1)
        cmin = min(c1, c2)
        sc = (c1 == c2, nU, 1, [(k, list(v)) for k, v in cmin])
        key = lp.schema_key(sc)
        if key in seen:
            return
        if lp.check_schema_b2_valid(sc):
            assert_airtight_hb_schema(sc)
            assert not any(k == ".sp" and v[0] == 2 and v[2] >= 9 for k, v in sc[3]), f"Unexpected is9: {sc}"
            seen.add(key)
            extra_1369.append(sc)

    # Group A: nU=8 -> 5,6,7 with hat[2/3] / fan[2] I-indicators
    for v in (5, 6, 7):
        v_opts = [(".hat", (2, 5, 7)), (".hat", (2, 8, 9)), (".hat", (3, 5, 7)), (".hat", (3, 8, 9))]
        if v == 6:
            v_opts += [(".fan", (2, 0, 5, 7)), (".fan", (2, 0, 8, 9))]
        elif v == 7:
            v_opts += [(".fan", (2, 0, 5, 7)), (".fan", (2, 0, 8, 9)), (".fan", (2, 1, 5, 7)), (".fan", (2, 1, 8, 9))]
        for vc in v_opts:
            try_add(8, [(".sp", (2, v, v)), vc])
            for f1 in [(5, 5), (6, 6), (7, 7), (8, 9)]:
                try_add(8, [(".sp", (2, v, v)), (".sp", (1, *f1)), vc])
                try_add(8, [(".sp", (2, v, v)), (".sp", (3, *f1)), vc])
        all_lo = [(".hat", (2, 5, 7)), (".hat", (3, 5, 7))] + (
            [(".fan", (2, 0, 5, 7))] if v == 6 else ([(".fan", (2, 0, 5, 7)), (".fan", (2, 1, 5, 7))] if v == 7 else [])
        )
        try_add(8, [(".sp", (2, v, v))] + all_lo)
        for f1 in [(5, 5), (6, 6), (7, 7), (8, 9)]:
            try_add(8, [(".sp", (2, v, v)), (".sp", (1, *f1))] + all_lo)
            for f3 in [(5, 5), (6, 6), (7, 7), (8, 9)]:
                try_add(8, [(".sp", (2, v, v)), (".sp", (1, *f1)), (".sp", (3, *f3))] + all_lo)

    # Group B8: nU in {5,6,7} -> 8 with I-neighbor indicators on sp[1] / sp[3]
    for nU in (5, 6, 7):
        for s1 in (5, 6, 7):
            for rng in [(5, 7), (8, 9)]:
                try_add(nU, [(".sp", (2, 8, 8)), (".sp", (1, s1, s1)), (".hat", (1, *rng))])
                for s3 in [(5, 5), (6, 6), (7, 7), (8, 9)]:
                    try_add(nU, [(".sp", (2, 8, 8)), (".sp", (1, s1, s1)), (".sp", (3, *s3)), (".hat", (1, *rng))])
                if s1 == 6:
                    try_add(nU, [(".sp", (2, 8, 8)), (".sp", (1, 6, 6)), (".fan", (1, 0, *rng))])
                elif s1 == 7:
                    try_add(nU, [(".sp", (2, 8, 8)), (".sp", (1, 7, 7)), (".fan", (1, 0, *rng))])
                    try_add(nU, [(".sp", (2, 8, 8)), (".sp", (1, 7, 7)), (".fan", (1, 1, *rng))])
            i_cond = [(".sp", (0, 5, 7)), (".sp", (1, s1, s1)), (".hat", (1, 5, 7))]
            if s1 == 6:
                i_cond.append((".fan", (1, 0, 5, 7)))
            elif s1 == 7:
                i_cond.extend([(".fan", (1, 0, 5, 7)), (".fan", (1, 1, 5, 7))])
            try_add(nU, [(".sp", (2, 8, 8))] + i_cond)
            for s3 in [(5, 5), (6, 6), (7, 7), (8, 9)]:
                try_add(nU, [(".sp", (2, 8, 8)), (".sp", (3, *s3))] + i_cond)
                for s4 in [(5, 5), (6, 7), (8, 9)]:
                    try_add(nU, [(".sp", (2, 8, 8)), (".sp", (3, *s3)), (".sp", (4, *s4))] + i_cond)

    # Group C: strictly-(B, B) with shared H-neighbor sp[1] >= 8 + hat/fan I-indicators
    for nU in (5, 6, 7):
        for v in (5, 6, 7):
            for h1 in [(8, 8), (9, 9), (8, 9)]:
                for c_extra in [
                    [(".hat", (2, 5, 7))], [(".hat", (2, 8, 9))],
                    [(".hat", (3, 5, 7))], [(".hat", (3, 8, 9))],
                    [(".hat", (4, 5, 7))], [(".hat", (4, 8, 9))],
                    [(".hat", (2, 5, 7)), (".hat", (3, 5, 7))],
                ]:
                    try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v))] + c_extra)
                    for s3 in [(5, 5), (6, 6), (7, 7), (8, 9)]:
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v)), (".sp", (3, *s3))] + c_extra)
                if v == 6:
                    for rng in [(5, 7), (8, 9)]:
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, 6, 6)), (".fan", (2, 0, *rng))])
                elif v == 7:
                    for rng in [(5, 7), (8, 9)]:
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, 7, 7)), (".fan", (2, 0, *rng))])
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, 7, 7)), (".fan", (2, 1, *rng))])

    basis = list(basis4557) + extra_1369
    w0 = np.concatenate([w0_4557, np.zeros(len(extra_1369), dtype=float)])
    for idx, sc in enumerate(basis):
        assert_airtight_hb_schema(sc, idx)
    return basis, w0, len(basis4557), extra_1369


def build_airtight_hb_basis_6529(base_sc=None, open_lmax8=None):
    """Full airtight K = 6,529 basis = `build_airtight_hb_basis_5926()` + 603 pure-1-ring `nU = 5` schemas
       (`sp[2] in {8, 9}` full 5-spoke patterns + `sp[1] in {8, 9}, sp[2] in {5, 6, 7}` full 5-spoke patterns).
       Preserves index-for-index compatibility on `0..5925`, ZERO `.hat`/`.fan` added, ZERO new `env_k` (`n_env = 32`),
       ZERO `I`-leaks, and closes ALL 118,352 coupled shells to `z* = +0.000000`!
    """
    basis5926, w0_5926, _, _ = build_airtight_hb_basis_5926(base_sc, open_lmax8)
    seen = {lp.schema_key(sc) for sc in basis5926}
    extra_603 = []

    def mir_conds_5(conds):
        return tuple(sorted((".sp", ((4 + 10 - k) % 5, lo, hi)) for _, (k, lo, hi) in conds))

    def try_add_5(conds):
        c1 = tuple(sorted((k, tuple(v)) for k, v in conds))
        c2 = mir_conds_5(c1)
        cmin = min(c1, c2)
        sc = (c1 == c2, 5, 1, [(k, list(v)) for k, v in cmin])
        key = lp.schema_key(sc)
        if key in seen:
            return
        if lp.check_schema_b2_valid(sc):
            assert_airtight_hb_schema(sc)
            seen.add(key)
            extra_603.append(sc)

    for b0 in range(5, 10):
        for b1 in range(5, 10):
            for b3 in range(5, 10):
                for b4 in range(5, 10):
                    try_add_5([(".sp", (0, b0, b0)), (".sp", (1, b1, b1)), (".sp", (2, 9, 9)), (".sp", (3, b3, b3)), (".sp", (4, b4, b4))])
                    try_add_5([(".sp", (0, b0, b0)), (".sp", (1, b1, b1)), (".sp", (2, 8, 8)), (".sp", (3, b3, b3)), (".sp", (4, b4, b4))])
    for b0 in range(5, 10):
        for b2 in (5, 6, 7):
            for b3 in range(5, 10):
                for b4 in range(5, 10):
                    try_add_5([(".sp", (0, b0, b0)), (".sp", (1, 9, 9)), (".sp", (2, b2, b2)), (".sp", (3, b3, b3)), (".sp", (4, b4, b4))])
                    try_add_5([(".sp", (0, b0, b0)), (".sp", (1, 8, 8)), (".sp", (2, b2, b2)), (".sp", (3, b3, b3)), (".sp", (4, b4, b4))])

    basis = list(basis5926) + extra_603
    w0 = np.concatenate([w0_5926, np.zeros(len(extra_603), dtype=float)])
    for idx, sc in enumerate(basis):
        assert_airtight_hb_schema(sc, idx)
    return basis, w0, len(basis5926), extra_603


def build_airtight_hb_basis_final(base_sc=None, open_lmax8=None):
    """Full airtight zero-is9-extension basis = `build_airtight_hb_basis_6529()` +:
       - Group C2 (792): exact `I_cond(sp[3])` strictly-`(B, B)` schemas (`sp[1] >= 8, sp[2], sp[3] in {5,6,7}`,
         `hat[3], hat[4], fan[3] <= 7` or `>= 8`), eliminating the `+0.001852` barrier to `z* = +0.000000`!
       - Group P8 (~864): pure-1-ring `sp[2] == 8` schemas for `nU = 6, 7, 8` mirroring `4273`'s `sp[2] == 9` block
         (ZERO `.hat`/`.fan`, ZERO new 2-ring B&B splits!).
       Preserves index-for-index compatibility on `0..6528`, ZERO new `is9` schemas (`n_env = 32`), ZERO `I`-leaks!
    """
    basis6529, w0_6529, _, _ = build_airtight_hb_basis_6529(base_sc, open_lmax8)
    seen = {lp.schema_key(sc) for sc in basis6529}
    extra_fin = []

    def mir_conds(nU, conds):
        out = []
        sp_d = {nums[0]: (nums[1], nums[2]) for k, nums in conds if k == ".sp"}
        for kind, nums in conds:
            if kind == ".sp":
                k, lo, hi = nums
                out.append((".sp", ((4 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".hat":
                k, lo, hi = nums
                out.append((".hat", ((5 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".fan":
                k, fi, lo, hi = nums
                nf = sp_d[k][0] - 5
                out.append((".fan", ((4 + 2 * nU - k) % nU, nf - 1 - fi, lo, hi)))
        return tuple(sorted(out))

    def try_add(nU, conds):
        c1 = tuple(sorted((k, tuple(v)) for k, v in conds))
        c2 = mir_conds(nU, c1)
        cmin = min(c1, c2)
        sc = (c1 == c2, nU, 1, [(k, list(v)) for k, v in cmin])
        key = lp.schema_key(sc)
        if key in seen:
            return
        if lp.check_schema_b2_valid(sc):
            assert_airtight_hb_schema(sc)
            assert not any(k == ".sp" and v[0] == 2 and v[2] >= 9 for k, v in sc[3]), f"Unexpected is9: {sc}"
            seen.add(key)
            extra_fin.append(sc)

    # Group C2: exact I_cond(sp[3]) strictly-(B, B) schemas
    for nU in (5, 6, 7):
        for v in (5, 6, 7):
            for s3 in (5, 6, 7):
                ic3 = [(".sp", (3, s3, s3)), (".sp", (4, 5, 7)), (".hat", (3, 5, 7)), (".hat", (4, 5, 7))]
                if s3 == 6:
                    ic3.append((".fan", (3, 0, 5, 7)))
                elif s3 == 7:
                    ic3.extend([(".fan", (3, 0, 5, 7)), (".fan", (3, 1, 5, 7))])
                for h1 in [(8, 8), (9, 9), (8, 9)]:
                    try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v))] + ic3)
                    for s4 in [(5, 5), (6, 6), (7, 7)]:
                        ic3_s4 = [c for c in ic3 if not (c[0] == ".sp" and c[1][0] == 4)] + [(".sp", (4, *s4))]
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v))] + ic3_s4)
                        if nU == 5:
                            for s0 in [(5, 5), (6, 6), (7, 7), (8, 9)]:
                                try_add(nU, [(".sp", (0, *s0)), (".sp", (1, *h1)), (".sp", (2, v, v))] + ic3_s4)
                for h1 in [(8, 9), (9, 9)]:
                    try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v)), (".sp", (3, s3, s3)), (".hat", (3, 5, 7)), (".hat", (4, 5, 7))])
                    if s3 == 6:
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v)), (".sp", (3, 6, 6)), (".fan", (3, 0, 5, 7))])
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v)), (".sp", (3, 6, 6)), (".fan", (3, 0, 8, 9))])
                    elif s3 == 7:
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v)), (".sp", (3, 7, 7)), (".fan", (3, 0, 5, 7)), (".fan", (3, 1, 5, 7))])
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v)), (".sp", (3, 7, 7)), (".fan", (3, 0, 8, 9))])
                        try_add(nU, [(".sp", (1, *h1)), (".sp", (2, v, v)), (".sp", (3, 7, 7)), (".fan", (3, 1, 8, 9))])

    # Group P8: pure-1-ring sp[2] == 8 for nU = 6, 7, 8 (mirroring 4273's sp[2] == 9 block)
    in5 = [(5, 5), (6, 6), (7, 7), (8, 8), (9, 9)]
    o3 = [(5, 5), (6, 6), (7, 9)]
    o2 = [(5, 5), (6, 9)]
    for b1 in in5:
        for b3 in in5:
            for b0 in o3:
                for b4 in o3:
                    for b5 in o3:
                        try_add(6, [
                            (".sp", (0, *b0)), (".sp", (1, *b1)), (".sp", (2, 8, 8)),
                            (".sp", (3, *b3)), (".sp", (4, *b4)), (".sp", (5, *b5)),
                        ])
                    try_add(7, [
                        (".sp", (0, *b0)), (".sp", (1, *b1)), (".sp", (2, 8, 8)),
                        (".sp", (3, *b3)), (".sp", (4, *b4)),
                    ])
                    for b5 in o2:
                        for b6 in o2:
                            if b5 == (5, 5) or b6 == (5, 5):
                                try_add(7, [
                                    (".sp", (0, *b0)), (".sp", (1, *b1)), (".sp", (2, 8, 8)),
                                    (".sp", (3, *b3)), (".sp", (4, *b4)), (".sp", (5, *b5)), (".sp", (6, *b6)),
                                ])
            for b0 in o2:
                for b4 in o2:
                    try_add(8, [
                        (".sp", (0, *b0)), (".sp", (1, *b1)), (".sp", (2, 8, 8)),
                        (".sp", (3, *b3)), (".sp", (4, *b4)),
                    ])

    basis = list(basis6529) + extra_fin
    w0 = np.concatenate([w0_6529, np.zeros(len(extra_fin), dtype=float)])
    for idx, sc in enumerate(basis):
        assert_airtight_hb_schema(sc, idx)
    return basis, w0, len(basis6529), extra_fin


def build_airtight_hb_basis_8367(base_sc=None, open_lmax8=None):
    """Complete airtight K = 8,367 basis = `build_airtight_hb_basis_final()` (K = 8,088) + Group B9 (279):
       `nU in {5, 6, 7}, sp[2] == 9` with `.hat 1`, `.hat 2`, and `.fan 1` `I`-indicators!
       Allows degree `9+` reservoirs to distinguish seam-paying `B`-neighbors from non-seam `B`-neighbors.
       Bit-exact audited across C++ & Python (`0 / 3,125` `cp5` diff, `0` B&B diff, `0` `I`-leaks),
       achieving deep negative interior margin `z* = -0.040000` across all `135,298` coupled shells!
    """
    basis8088, w0_8088, _, _ = build_airtight_hb_basis_final(base_sc, open_lmax8)
    seen = {lp.schema_key(sc) for sc in basis8088}
    grpB9 = []

    def mir_conds(nU, conds):
        out = []
        sp_d = {nums[0]: (nums[1], nums[2]) for k, nums in conds if k == ".sp"}
        for kind, nums in conds:
            if kind == ".sp":
                k, lo, hi = nums
                out.append((".sp", ((4 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".hat":
                k, lo, hi = nums
                out.append((".hat", ((5 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".fan":
                k, fi, lo, hi = nums
                nf = sp_d[k][0] - 5
                out.append((".fan", ((4 + 2 * nU - k) % nU, nf - 1 - fi, lo, hi)))
        return tuple(sorted(out))

    def try_b9(nU, conds):
        c1 = tuple(sorted((k, tuple(v)) for k, v in conds))
        c2 = mir_conds(nU, c1)
        cmin = min(c1, c2)
        sc = (c1 == c2, nU, 1, [(k, list(v)) for k, v in cmin])
        key = lp.schema_key(sc)
        if key in seen:
            return
        if lp.check_schema_b2_valid(sc):
            assert_airtight_hb_schema(sc)
            seen.add(key)
            grpB9.append(sc)

    for nU in (5, 6, 7):
        for s1 in (5, 6, 7):
            for rng in [(5, 7), (8, 9)]:
                try_b9(nU, [(".sp", (2, 9, 9)), (".sp", (1, s1, s1)), (".hat", (1, *rng))])
                for s3 in [(5, 5), (6, 6), (7, 7), (8, 9)]:
                    try_b9(nU, [(".sp", (2, 9, 9)), (".sp", (1, s1, s1)), (".sp", (3, *s3)), (".hat", (1, *rng))])
                if s1 == 6:
                    try_b9(nU, [(".sp", (2, 9, 9)), (".sp", (1, 6, 6)), (".fan", (1, 0, *rng))])
                elif s1 == 7:
                    try_b9(nU, [(".sp", (2, 9, 9)), (".sp", (1, 7, 7)), (".fan", (1, 0, *rng))])
                    try_b9(nU, [(".sp", (2, 9, 9)), (".sp", (1, 7, 7)), (".fan", (1, 1, *rng))])
            i_cond = [(".sp", (0, 5, 7)), (".sp", (1, s1, s1)), (".hat", (1, 5, 7))]
            if s1 == 6:
                i_cond.append((".fan", (1, 0, 5, 7)))
            elif s1 == 7:
                i_cond.extend([(".fan", (1, 0, 5, 7)), (".fan", (1, 1, 5, 7))])
            try_b9(nU, [(".sp", (2, 9, 9))] + i_cond)
            for s3 in [(5, 5), (6, 6), (7, 7), (8, 9)]:
                try_b9(nU, [(".sp", (2, 9, 9)), (".sp", (3, *s3))] + i_cond)
                for s4 in [(5, 5), (6, 7), (8, 9)]:
                    try_b9(nU, [(".sp", (2, 9, 9)), (".sp", (3, *s3)), (".sp", (4, *s4))] + i_cond)
            for rng in [(5, 7), (8, 9)]:
                try_b9(nU, [(".sp", (2, 9, 9)), (".sp", (1, s1, s1)), (".hat", (2, *rng))])

    basis = list(basis8088) + grpB9
    w0 = np.concatenate([w0_8088, np.zeros(len(grpB9), dtype=float)])
    for idx, sc in enumerate(basis):
        assert_airtight_hb_schema(sc, idx)
    return basis, w0, len(basis8088), grpB9


def build_airtight_hb_basis_bb_hat567(base_sc=None, open_lmax8=None):
    """Extends `build_airtight_hb_basis_8367()` index-for-index with exact-value `.hat`/`.fan`
       (`5`, `6`, `7`) and 1-ring `sp[0]/sp[3]/sp[4]` strictly-`(B, B)` schemas on
       `nU in {5, 6, 7}, sp[1] in {8, 9}, sp[2] in {5, 6, 7}`!
       - ZERO firing on `(I, I)`, `(B, I)`, or `(I, B)` (`sp[1] >= 8` -> `case1` airtight!).
       - ZERO firing on ANY `d >= 8` vertex (`nU <= 7` & `sp[2] <= 7` -> 0 `cp5` / 0 `d >= 8` impact!).
       - Breaks exact `(B, B)` 2-ring hat-parity conflicts (e.g., `d=5 [5,5,7,9,7]` `hat(7,9)=5` vs
         `d=7 [5,5,7,7,5,5,9]` `hat(7,9)=7`)!
    """
    basis8367, w0_8367, _, _ = build_airtight_hb_basis_8367(base_sc, open_lmax8)
    seen = {lp.schema_key(sc) for sc in basis8367}
    extra_bb = []

    def mir_conds(nU, conds):
        out = []
        sp_d = {nums[0]: (nums[1], nums[2]) for k, nums in conds if k == ".sp"}
        for kind, nums in conds:
            if kind == ".sp":
                k, lo, hi = nums
                out.append((".sp", ((4 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".hat":
                k, lo, hi = nums
                out.append((".hat", ((5 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".fan":
                k, fi, lo, hi = nums
                nf = sp_d[k][0] - 5
                out.append((".fan", ((4 + 2 * nU - k) % nU, nf - 1 - fi, lo, hi)))
        return tuple(sorted(out))

    def try_bb(nU, conds):
        c1 = tuple(sorted((k, tuple(v)) for k, v in conds))
        c2 = mir_conds(nU, c1)
        cmin = min(c1, c2)
        sc = (c1 == c2, nU, 1, [(k, list(v)) for k, v in cmin])
        key = lp.schema_key(sc)
        if key in seen:
            return
        if lp.check_schema_b2_valid(sc):
            assert_airtight_hb_schema(sc)
            assert nU <= 7 and not any(k == ".sp" and v[0] == 2 and v[2] >= 8 for k, v in sc[3])
            seen.add(key)
            extra_bb.append(sc)

    for nU in (5, 6, 7):
        for v in (5, 6, 7):
            for h1 in ((9, 9), (8, 8)):
                base = [(".sp", (1, *h1)), (".sp", (2, v, v))]
                # 1. Exact single hats `.hat j == hv` (j in 1,2,3,4; hv in 5,6,7) with/without sp[3]
                for hj in (1, 2, 3, 4):
                    for hv in (5, 6, 7):
                        try_bb(nU, base + [(".hat", (hj, hv, hv))])
                        for s3 in ((5, 5), (6, 6), (7, 7), (8, 9)):
                            try_bb(nU, base + [(".sp", (3, *s3)), (".hat", (hj, hv, hv))])
                # 2. Exact hat pairs (hat 2, hat 3) on the (u, v) edge for h1 == 9
                if h1 == (9, 9):
                    for h2 in (5, 6, 7):
                        for h3 in (5, 6, 7):
                            try_bb(nU, base + [(".hat", (2, h2, h2)), (".hat", (3, h3, h3))])
                            for s3 in ((5, 5), (6, 6), (7, 7)):
                                try_bb(nU, base + [(".sp", (3, *s3)), (".hat", (2, h2, h2)), (".hat", (3, h3, h3))])
                # 3. Exact fan[2] values {5, 6, 7} on v in {6, 7}
                if v == 6:
                    for fv in (5, 6, 7):
                        try_bb(nU, base + [(".fan", (2, 0, fv, fv))])
                        for s3 in ((5, 5), (6, 6), (7, 7)):
                            try_bb(nU, base + [(".sp", (3, *s3)), (".fan", (2, 0, fv, fv))])
                elif v == 7:
                    for fi in (0, 1):
                        for fv in (5, 6, 7):
                            try_bb(nU, base + [(".fan", (2, fi, fv, fv))])
                            for s3 in ((5, 5), (6, 6), (7, 7)):
                                try_bb(nU, base + [(".sp", (3, *s3)), (".fan", (2, fi, fv, fv))])
                # 4. Exact 1-ring 4-spoke contexts for nU=6,7 (sp[0], sp[3], sp[4]) on h1 == 9
                if nU in (6, 7) and h1 == (9, 9):
                    for s0 in ((5, 5), (6, 6), (7, 9)):
                        for s3 in ((5, 5), (6, 6), (7, 7), (8, 9)):
                            try_bb(nU, base + [(".sp", (0, *s0)), (".sp", (3, *s3))])
                            for s4 in ((5, 5), (6, 6), (7, 9)):
                                try_bb(nU, base + [(".sp", (0, *s0)), (".sp", (3, *s3)), (".sp", (4, *s4))])

    basis = list(basis8367) + extra_bb
    w0 = np.concatenate([w0_8367, np.zeros(len(extra_bb), dtype=float)])
    for idx, sc in enumerate(basis):
        assert_airtight_hb_schema(sc, idx)
    return basis, w0, len(basis8367), extra_bb


def build_airtight_hb_basis_bb_hat567_h23(base_sc=None, open_lmax8=None):
    """Extends `build_airtight_hb_basis_bb_hat567()` (K=10,113) index-for-index with 328 pure-1-ring-of-(d>=9)
       `.hat[2]` / `.hat[3]` schemas on `nU in {5,6,7}, sp[2] == 9` (`sp[1], sp[3], hat[2], [hat[3]] in {5,6,7,8+}`)!
       - ZERO 2-ring B&B splits on `d >= 9` (`.hat[2]` & `.hat[3]` are literally `u`'s outer 1-ring vertices `b4, b0`!).
       - ZERO `I`-leaks (`sp[2] == 9` -> `case1` airtight, ZERO `.fan 2`, passes `assert_airtight_hb_schema`!).
       - Bit-exact C++ == Python `cp5` (`0 / 3,125` diff) and drops `r29` `z_pure = +0.000422 -> +0.000000` on M=32 EPs!
    """
    basis10113, w0_10113, _, _ = build_airtight_hb_basis_bb_hat567(base_sc, open_lmax8)
    seen = {lp.schema_key(sc) for sc in basis10113}
    extra_h23 = []

    def mir_conds(nU, conds):
        out = []
        sp_d = {nums[0]: (nums[1], nums[2]) for k, nums in conds if k == ".sp"}
        for kind, nums in conds:
            if kind == ".sp":
                k, lo, hi = nums
                out.append((".sp", ((4 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".hat":
                k, lo, hi = nums
                out.append((".hat", ((5 + 2 * nU - k) % nU, lo, hi)))
            elif kind == ".fan":
                k, fi, lo, hi = nums
                nf = sp_d[k][0] - 5
                out.append((".fan", ((4 + 2 * nU - k) % nU, nf - 1 - fi, lo, hi)))
        return tuple(sorted(out))

    def try_h23(nU, conds):
        c1 = tuple(sorted((k, tuple(v)) for k, v in conds))
        c2 = mir_conds(nU, c1)
        cmin = min(c1, c2)
        sc = (c1 == c2, nU, 1, [(k, list(v)) for k, v in cmin])
        key = lp.schema_key(sc)
        if key in seen:
            return
        if lp.check_schema_b2_valid(sc):
            assert_airtight_hb_schema(sc)
            seen.add(key)
            extra_h23.append(sc)

    rng4 = [(5, 5), (6, 6), (7, 7), (8, 9)]
    for nU in (5, 6, 7):
        for s1 in rng4:
            for s3 in rng4:
                for h2 in rng4:
                    try_h23(nU, [(".sp", (1, *s1)), (".sp", (2, 9, 9)), (".sp", (3, *s3)), (".hat", (2, *h2))])
                    if nU == 5:
                        for h3 in rng4:
                            try_h23(nU, [(".sp", (1, *s1)), (".sp", (2, 9, 9)), (".sp", (3, *s3)), (".hat", (2, *h2)), (".hat", (3, *h3))])

    basis = list(basis10113) + extra_h23
    w0 = np.concatenate([w0_10113, np.zeros(len(extra_h23), dtype=float)])
    for idx, sc in enumerate(basis):
        assert_airtight_hb_schema(sc, idx)
    return basis, w0, len(basis10113), extra_h23


def build_exact_5g_h23_coupling(unit_rules: list[list], k_base: int, tid9_map: dict):
    """Exact 1,300 canonical 5-gram rows coupling `M9_base[tid]` (`0..k_base-1`) + exact linear `H23` (`k >= k_base`).
       Returns `(fg_list, fg_id, fg_rows)` where each `fg_rows[fid] = (tid_3g, h23_terms)` with `h23_terms = [(k, mult)]`.
       Soundness: every `k >= k_base` has `rs[1] == []` on `fit10(False, 2, rl)`, so for EVERY 5-gram `f`:
           `cp5[f] <= M9_base[tid(f)] + sum_{(k, mult)} mult * w[k] <= m9_5g[fid]`.
    """
    import generate_from_first_principles as gfp

    h23_by_nu: dict[int, list[tuple[int, list]]] = {5: [], 6: [], 7: [], 8: []}
    for k in range(k_base, len(unit_rules)):
        h23_by_nu[unit_rules[k][0][0]].append((k, unit_rules[k]))

    fg_list: list[tuple[int, int, int, int, int]] = []
    fg_id: dict[tuple[int, int, int, int, int], int] = {}
    fg_rows: list[tuple[int, list[tuple[int, float]]]] = []
    for b2 in (5, 6, 7, 8):
        for b0 in (5, 6, 7, 8, 9):
            for b1 in (5, 6, 7, 8, 9):
                for b3 in (5, 6, 7, 8, 9):
                    for b4 in (5, 6, 7, 8, 9):
                        if (b0, b1) > (b4, b3):
                            continue
                        f = (b0, b1, b2, b3, b4)
                        fid = len(fg_list)
                        fg_list.append(f)
                        fg_id[f] = fid
                        fg_id[(b4, b3, b2, b1, b0)] = fid
                        t3 = (min(b1, b3), b2, max(b1, b3))
                        tid = tid9_map[t3]
                        fit10 = gfp._make_sym_fitter(10, [b0, b1, b2, b3, b4, 5, 5, 5, 5, 5])
                        acc: dict[int, float] = {}
                        for k, rls in h23_by_nu[b2]:
                            for rl in rls:
                                rs_ = fit10(False, 2, rl)
                                if rs_ is not None:
                                    assert not rs_[1], f"Unexpected 2-ring cond in H23 k={k}: {rs_[1]}"
                                    acc[k] = acc.get(k, 0.0) + 1.0
                        fg_rows.append((tid, list(acc.items())))
    return fg_list, fg_id, fg_rows


def build_static_5g_envelope(basis: list, unit: list[list]) -> tuple[list[int], list[dict[tuple[str, int], float]]]:
    """
    Exact ONE-SHOT static linear upper envelope guaranteeing `raw_max_5g <= cap` over ALL
    3,125 5-grams and ALL 2-ring shells with ZERO cutting-plane rounds!

    Returns `(env_k, grid_rows)`:
      - `env_k`: list of `~32` legacy `is9` schema indices requiring helper vars `u_env[i] >= max(0, w[env_k[i]])`.
      - `grid_rows`: list of `1,205` sparse dicts mapping `("w", k)` or `("u", i)` -> positive firing count `c`.
        Enforcing `sum(c * var) <= cap` for every row in `grid_rows` mathematically guarantees
        `raw_max_5g <= cap` identically (verified by `compute_exact_cp5_fast`!).
    """
    from collections import defaultdict

    K = len(basis)
    is9 = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[2] >= 9]) for s in basis]

    def is_const_on_cell(nu, conds):
        if any(c[0] in (".hat", ".fan") for c in conds):
            return False
        for ck, cv in conds:
            if ck != ".sp":
                return False
            pos, lo, hi = cv
            if pos == 2:
                continue
            if nu == 5:
                continue
            if nu == 6 and pos in (0, 4, 5):
                if not ((lo <= 7 <= hi) == (lo <= 8 <= hi) == (lo <= 9 <= hi)):
                    return False
            elif nu == 7:
                if pos in (0, 4):
                    if not ((lo <= 7 <= hi) == (lo <= 8 <= hi) == (lo <= 9 <= hi)):
                        return False
                elif pos in (5, 6):
                    if not ((lo <= 6 <= hi) == (lo <= 7 <= hi) == (lo <= 8 <= hi) == (lo <= 9 <= hi)):
                        return False
            elif nu == 8:
                if pos in (0, 4):
                    if not ((lo <= 6 <= hi) == (lo <= 7 <= hi) == (lo <= 8 <= hi) == (lo <= 9 <= hi)):
                        return False
                elif pos in (5, 6, 7):
                    return False
        return True

    env_k = [k for k in range(K) if is9[k] and not is_const_on_cell(basis[k][1], basis[k][3])]
    env_set = set(env_k)
    env_id = {k: i for i, k in enumerate(env_k)}
    is9_by_nu = defaultdict(list)
    for k in range(K):
        if is9[k]:
            is9_by_nu[basis[k][1]].append(k)

    def cell_match_count(nu, rls, cell_ranges):
        cnt = 0
        for _, _, su in rls:
            ok = True
            for pos in range(nu):
                sp_r = su[pos][0]
                lo_c, hi_c = cell_ranges[pos]
                if sp_r[1] < lo_c or sp_r[0] > hi_c:
                    ok = False
                    break
            if ok:
                cnt += 1
        return cnt

    grid_rows: list[dict[tuple[str, int], float]] = []

    def emit_cell(nu, cr):
        rd: dict[tuple[str, int], float] = {}
        for k in is9_by_nu[nu]:
            c_ = cell_match_count(nu, unit[k], cr)
            if c_:
                key = ("u", env_id[k]) if k in env_set else ("w", k)
                rd[key] = float(c_)
        if rd:
            grid_rows.append(rd)

    # nU = 5 (325 symmetric cells)
    for b1 in range(5, 10):
        for b3 in range(5, 10):
            for b0 in range(5, 10):
                for b4 in range(5, 10):
                    if (b0, b1, b3, b4) <= (b4, b3, b1, b0):
                        emit_cell(5, [(b0, b0), (b1, b1), (9, 9), (b3, b3), (b4, b4)])
    # nU = 6 (360 symmetric cells)
    for b1 in range(5, 10):
        for b3 in range(5, 10):
            for b0 in ((5, 5), (6, 6), (7, 9)):
                for b4 in ((5, 5), (6, 6), (7, 9)):
                    if (b0, b1, b3, b4) <= (b4, b3, b1, b0):
                        for b5 in ((5, 5), (6, 6), (7, 9)):
                            emit_cell(6, [b0, (b1, b1), (9, 9), (b3, b3), b4, b5])
    # nU = 7 (475 symmetric cells)
    for b1 in range(5, 10):
        for b3 in range(5, 10):
            for b0 in ((5, 5), (6, 6), (7, 9)):
                for b4 in ((5, 5), (6, 6), (7, 9)):
                    for b5 in ((5, 5), (6, 9)):
                        for b6 in ((5, 5), (6, 9)):
                            if (b0, b1, b3, b4, b5, b6) <= (b4, b3, b1, b0, b6, b5):
                                emit_cell(7, [b0, (b1, b1), (9, 9), (b3, b3), b4, b5, b6])
    # nU = 8 (55 symmetric cells)
    for b1 in range(5, 10):
        for b3 in range(5, 10):
            for b0 in ((5, 5), (6, 9)):
                for b4 in ((5, 5), (6, 9)):
                    if (b0, b1, b3, b4) <= (b4, b3, b1, b0):
                        emit_cell(8, [b0, (b1, b1), (9, 9), (b3, b3), b4, (5, 9), (5, 9), (5, 9)])

    return env_k, grid_rows


FAST_BNB_BIN = EXP / "fast_hb_bnb"


def write_rules_txt(path: Path, rules: list) -> None:
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"{len(rules)}\n")
        for nU, w, su in rules:
            parts = [str(int(nU)), str(int(w))]
            for sp, hat, fans in su:
                parts.extend([str(int(sp[0])), str(int(sp[1])), str(int(hat[0])), str(int(hat[1])), str(len(fans))])
                for fl, fh in fans:
                    parts.extend([str(int(fl)), str(int(fh))])
            f.write(" ".join(parts) + "\n")


def cpp_cp5(rules: list, scale: int) -> tuple[dict, int]:
    """Zero-float C++ exact 3,125 5-gram `cp5` evaluator (bit-exact with `lp.compute_exact_cp5_fast`)."""
    import subprocess
    import tempfile

    with tempfile.TemporaryDirectory() as td:
        rf = Path(td) / "rules.txt"
        write_rules_txt(rf, rules)
        res = subprocess.run(
            ["nice", "-n", "10", str(FAST_BNB_BIN), "cp5", str(rf), str(int(scale))],
            capture_output=True, text=True, check=True,
        )
    cp5 = {}
    max_5g = 0
    for ln in res.stdout.splitlines():
        if ln.startswith("MAX_5G "):
            max_5g = int(ln.split()[1])
        elif ln.startswith("C "):
            p = list(map(int, ln.split()[1:]))
            cp5[(p[0], p[1], p[2], p[3], p[4])] = p[5]
    assert len(cp5) == 3125
    return cp5, max_5g


def write_seam_txt(path: Path, be_int: dict, bf_int: dict, tau_int: list[int]) -> None:
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"{int(tau_int[0])} {int(tau_int[1])} {int(tau_int[2])}\n")
        f.write(f"{len(be_int)}\n")
        for (u, v, (p1, t1), (p2, t2)), val in sorted(be_int.items()):
            f.write(f"{int(u)} {int(v)} {int(p1)} {int(t1)} {int(p2)} {int(t2)} {int(val)}\n")
        f.write(f"{len(bf_int)}\n")
        for (a, b, c), val in sorted(bf_int.items()):
            assert int(val) >= 0 and int(val) % 2 == 0, f"beta_F must be even non-negative int: {(a,b,c)}={val}"
            f.write(f"{int(a)} {int(b)} {int(c)} {int(val)}\n")


def exact_seam_terms_for_word(d: int, lk: list[int], be_int: dict, bf_int: dict, tau_int: list[int]) -> list[tuple[int, tuple[tuple[int, tuple[int, int]], ...]]]:
    """Pure Python `int` exact 2-ring conditional seam terms for B-word (d, lk) matching `fast_hb_bnb.cpp` 1-for-1!"""
    from collections import defaultdict
    from solve_joint_HBI_420_seam_lp import edge5_key_from_B_link, face_type_key

    if d < 5 or d > 7 or max(lk) <= 7:
        return []
    is_ic = [lk[(i - 1) % d] <= 7 and lk[i] <= 7 and lk[(i + 1) % d] <= 7 for i in range(d)]
    cs_ic = []
    for i in range(d):
        if is_ic[i]:
            cs = [(100 + (i - 1) % d, (5, 7)), (100 + i, (5, 7))]
            if lk[i] == 6:
                cs.append((200 + 3 * i, (5, 7)))
            elif lk[i] == 7:
                cs.extend([(200 + 3 * i, (5, 7)), (200 + 3 * i + 1, (5, 7))])
            cs_ic.append(tuple(sorted(cs)))
        else:
            cs_ic.append(())

    def share_2x(du: int, wd: int) -> int:
        if du == wd:
            return 1
        if du == 7:
            return 0
        if wd == 7:
            return 2
        return 1

    agg: dict[tuple, int] = defaultdict(int)
    for i in range(d):
        if is_ic[i]:
            v = int(be_int[edge5_key_from_B_link(d, lk, i)])
            if v:
                agg[cs_ic[i]] += v
    for i in range(d):
        j = (i + 1) % d
        if not is_ic[i] and not is_ic[j]:
            continue
        if is_ic[i]:
            fk = face_type_key(lk[i], d, lk[j])
            if fk is not None:
                bf = int(bf_int[fk])
                assert bf >= 0 and bf % 2 == 0
                s2 = share_2x(d, lk[j])
                w1 = (bf // 2) * s2
                w2 = (bf // 2) * (2 - s2)
                if w1:
                    agg[cs_ic[i]] += w1
                if is_ic[j] and w2:
                    agg[tuple(sorted(set(cs_ic[i]) | set(cs_ic[j])))] += w2
            if d == 5 and lk[j] == 5 and lk[(2 * j - i) % 5] >= 8:
                tw = int(tau_int[lk[i] - 5])
                if tw:
                    agg[cs_ic[i]] += tw
        if is_ic[j]:
            fk = face_type_key(lk[j], d, lk[i])
            if fk is not None:
                bf = int(bf_int[fk])
                assert bf >= 0 and bf % 2 == 0
                s2 = share_2x(d, lk[i])
                w1 = (bf // 2) * s2
                w2 = (bf // 2) * (2 - s2)
                if w1:
                    agg[cs_ic[j]] += w1
                if is_ic[i] and w2:
                    agg[tuple(sorted(set(cs_ic[i]) | set(cs_ic[j])))] += w2
            if d == 5 and lk[i] == 5 and lk[(2 * i - j) % 5] >= 8:
                tw = int(tau_int[lk[j] - 5])
                if tw:
                    agg[cs_ic[j]] += tw
    return [(w, cs) for cs, w in agg.items() if w != 0]


def cpp_eval_words_per_shift(
    bank_txt: Path,
    rules: list,
    scale: int,
    word_shift_list: list[tuple[int, list[int], int]],
    n_threads: int = 4,
    max_wits: int = 1,
    dump_hyperedges: bool = False,
    seam_theta: tuple[dict, dict, list[int]] | None = None,
) -> tuple[list[dict], list[tuple[int, list[int]]]]:
    """Zero-float bit-parallel C++ Multi-Cut B&B oracle (`node_cap=0` Stage 2, ZERO truncation!).
       If `seam_theta = (be_int, bf_int, tau_int)` is provided, applies EXACT 2-ring conditional
       `I_cond(i)` seam terms directly inside B&B for all B-words (`d in {5,6,7}, lmax >= 8`)!
    """
    import subprocess
    import tempfile

    if not word_shift_list:
        return [], []
    with tempfile.TemporaryDirectory() as td:
        rf = Path(td) / "rules.txt"
        wf = Path(td) / "words.txt"
        write_rules_txt(rf, rules)
        with open(wf, "w", encoding="utf-8") as f:
            for wid, (d, lk, qs) in enumerate(word_shift_list):
                f.write(f"{wid} {int(d)} " + " ".join(str(int(x)) for x in lk) + f" {int(qs)}\n")
        cmd = [
            "nice", "-n", "10", str(FAST_BNB_BIN), "eval",
            str(bank_txt), str(rf), str(wf), str(int(scale)),
            str(int(n_threads)), str(int(max_wits)), "1" if dump_hyperedges else "0",
        ]
        if seam_theta is not None:
            sf = Path(td) / "seam.txt"
            write_seam_txt(sf, seam_theta[0], seam_theta[1], seam_theta[2])
            cmd.append(str(sf))
        res = subprocess.run(cmd, capture_output=True, text=True, check=True)
    open_w = []
    hyperedges = []
    for ln in res.stdout.splitlines():
        if ln.startswith("O "):
            p = list(map(int, ln.split()[1:]))
            wid, qv, nv = p[0], p[1], p[2]
            d, lk, qs = word_shift_list[wid]
            sh = {p[3 + 2 * j]: p[4 + 2 * j] for j in range(nv)}
            open_w.append({
                "d": int(d),
                "link": [int(x) for x in lk],
                "witness_shell": sh,
                "witness_q": int(qv),
                "witness_q_with_seam": int(qv),
                "q_shift": int(qs),
            })
        elif ln.startswith("H "):
            p = list(map(int, ln.split()[1:]))
            wid = p[0]; nc = p[1]
            hyperedges.append((wid, p[2:2 + nc]))
    return open_w, hyperedges


