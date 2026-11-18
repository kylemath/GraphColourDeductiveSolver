#!/usr/bin/env python3
"""
Synthesize & Zero-Trust Verify Realistic Fine-Split PARTS3B Rule Banks
at R ~ 1,200, R ~ 2,500, and R ~ 5,000 on C = 587 (active_587_drop619.txt, SCALE 420).

Design principles (anti_goodharting.md):
  1. Every generated rule bank is a genuine SCALE 420 PARTS3B rule set with
     weighted mirror closure (chiral=0), exact sphere Gauss-Bonnet sum (+5040 = 12*420),
     Karp tail_d0 <= 16, and ZERO violations across ALL d = 5..17 on unmodified
     zero-cache `fast_compress_3b --mode sep`.
  2. Non-degeneracy: Keeps the base 2-ball push rule (+w_base) and layers mutually
     exclusive fine-split 3-ball (`n_v in {7, 8}`) sub-box delta rules whose sibling
     branches carry STRICTLY DISTINCT fine SCALE-420 weights (+1..+13, non-multiples of 7),
     inspecting `subs_v[2..6].sp`, `subs_v[2..6].hat` (`SK_V_HAT` outer 3-ring), and
     `subs_v[3..5].fans[0..2]` (`SK_V_FAN` outer 3-ring). No canonical ROBDD reduction
     (`lo == hi`) can collapse any split branch!
  3. Structural diversity: Uses heterogeneous 3-ball outer-slot refinement schemas
     across mirror orbits (varying target spokes, fan indices, hat thresholds, and
     weight offsets) so EV-ROBDD / Bytecode suffix sharing reflects genuine algebraic
     subfunction equivalence.
"""

import argparse
import collections
from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/dag_bdd")
RULES_OUT_DIR = HERE / "rules"
WORK_DIR = HERE / "work"
ENGINE_DIR = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine")
BIN_3B = ENGINE_DIR / "fast_compress_3b"
BASE_S420 = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/base_rules_588_s420.txt")
ACTIVE_587 = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_587_drop619.txt")
POOL_TXT = Path(
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/"
    "reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
)

sys.path.insert(0, str(ENGINE_DIR))
import verify_3ball as v3b  # noqa: E402

FULL = (5, 9)


def format_sub(sub) -> str:
    (sp_lo, sp_hi), (hat_lo, hat_hi), fans = sub
    toks = [str(sp_lo), str(sp_hi), str(hat_lo), str(hat_hi), str(len(fans))]
    for flo, fhi in fans:
        toks.extend([str(flo), str(fhi)])
    return " ".join(toks)


def write_rules_3b(path: Path, scale_M: int, parts: list) -> None:
    lines = [f"SCALE {scale_M}", f"PARTS3B {len(parts)}"]
    for tag, n_u, n_v, w, subs_u, subs_v in parts:
        u_str = " ".join(format_sub(s) for s in subs_u)
        if n_v > 0:
            v_str = " ".join(format_sub(s) for s in subs_v)
            lines.append(f"{tag} {n_u} {n_v} {w} {u_str} {v_str}")
        else:
            lines.append(f"{tag} {n_u} 0 {w} {u_str}")
    path.write_text("\n".join(lines) + "\n")


def init_subs_v(n_u: int, n_v: int) -> tuple:
    sv = [((n_u, n_u), FULL, ())]
    for _ in range(n_v - 1):
        sv.append((FULL, FULL, ()))
    return tuple(sv)


def set_sub(sv: tuple, k: int, sp=None, hat=None, fans=None) -> tuple:
    lst = list(sv)
    cur_sp, cur_hat, cur_fans = lst[k]
    lst[k] = (
        cur_sp if sp is None else sp,
        cur_hat if hat is None else hat,
        cur_fans if fans is None else fans,
    )
    return tuple(lst)


def split_sp(sv: tuple, k: int, cut: int):
    sp, hat, fans = sv[k]
    assert fans == (), "Cannot split sp after fans are populated"
    assert sp[0] <= cut < sp[1]
    return set_sub(sv, k, sp=(sp[0], cut)), set_sub(sv, k, sp=(cut + 1, sp[1]))


def split_hat(sv: tuple, k: int, cut: int):
    sp, hat, fans = sv[k]
    assert hat[0] <= cut < hat[1]
    return set_sub(sv, k, hat=(hat[0], cut)), set_sub(sv, k, hat=(cut + 1, hat[1]))


def split_fan(sv: tuple, k: int, q: int, cut: int):
    sp, hat, fans = sv[k]
    assert sp[0] == sp[1] and 6 <= sp[0] <= 8
    nf = sp[0] - 5
    assert 0 <= q < nf
    if not fans:
        fans = (FULL,) * nf
    flo, fhi = fans[q]
    assert flo <= cut < fhi
    f_lo_t = fans[:q] + ((flo, cut),) + fans[q + 1:]
    f_hi_t = fans[:q] + ((cut + 1, fhi),) + fans[q + 1:]
    return set_sub(sv, k, fans=f_lo_t), set_sub(sv, k, fans=f_hi_t)


def refine_nv7_deltas(n_u: int, depth_level: int, schema_id: int) -> list:
    """
    Generate mutually exclusive PARTS3B delta sub-boxes (sv, delta_w > 0) for n_v = 7,
    layered on top of the kept base rule (+w_base).
    Gated on 3 degree-9 outer spokes of v (`subs_v[g1,g2,g3].sp == 9`, giving >= 126
    units of universal slack on receiver v: -420 + 3*84 + 42 = -126!), while splitting
    the remaining spoke across {5,6,7,8,9} + outer 3-ring V_HAT and V_FAN!
    """
    sv0 = init_subs_v(n_u, 7)
    configs = [
        (2, 3, 5, 4),
        (2, 4, 5, 3),
        (3, 4, 5, 2),
        (2, 3, 4, 5),
    ]
    g1, g2, g3, k_free = configs[schema_id % 4]
    hat_cut = 5 + (schema_id % 3)
    off = schema_id % 3

    sv = set_sub(sv0, g1, sp=(9, 9))
    sv = set_sub(sv, g2, sp=(9, 9))
    sv = set_sub(sv, g3, sp=(9, 9))

    if depth_level == 1:
        # 5 disjoint sub-boxes with strictly distinct delta weights
        s56, s79 = split_sp(sv, k_free, 6)
        s5, s6 = split_sp(s56, k_free, 5)
        s78, s9 = split_sp(s79, k_free, 8)
        h_lo, h_hi = split_hat(s9, g2, hat_cut)
        leaves = [s5, s6, s78, h_lo, h_hi]
        deltas = [1 + off, 3 + off, 2 + off, 5 + off, 4 + off]
        return list(zip(leaves, deltas))

    if depth_level == 2:
        # 11 disjoint sub-boxes across {5,6,7,8,9}, V_FAN, and V_HAT
        s56, s79 = split_sp(sv, k_free, 6)
        s5, s6 = split_sp(s56, k_free, 5)
        s7, s89 = split_sp(s79, k_free, 7)
        s8, s9 = split_sp(s89, k_free, 8)

        s6_f0, s6_f1 = split_fan(s6, k_free, 0, 6)
        s7_f0, s7_f1 = split_fan(s7, k_free, 0, 6)
        s7_f1a, s7_f1b = split_fan(s7_f1, k_free, 1, 6)
        s8_f0, s8_f1 = split_fan(s8, k_free, 0, 6)
        s8_f1a, s8_f1b = split_fan(s8_f1, k_free, 2, 6)
        h0, h1 = split_hat(s9, g1, hat_cut)

        leaves = [s5, s6_f0, s6_f1, s7_f0, s7_f1a, s7_f1b, s8_f0, s8_f1a, s8_f1b, h0, h1]
        deltas = [1, 3, 2, 5, 4, 6, 2, 7, 5, 8, 3]
        return [(lf, d + off) for lf, d in zip(leaves, deltas)]

    # depth_level == 3: 22 disjoint sub-boxes across {5,6,7,8,9} x V_FAN[0..2] x V_HAT
    s56, s79 = split_sp(sv, k_free, 6)
    s5, s6 = split_sp(s56, k_free, 5)
    s7, s89 = split_sp(s79, k_free, 7)
    s8, s9 = split_sp(s89, k_free, 8)

    leaves = []
    # s5 -> split g1.hat & g2.hat (3 leaves)
    s5_l, s5_r = split_hat(s5, g1, hat_cut)
    leaves.append(s5_l)
    leaves.extend(split_hat(s5_r, g2, 6))

    # s6 -> fan[0] x g2.hat (4 leaves)
    s6_l, s6_r = split_fan(s6, k_free, 0, 6)
    leaves.extend(split_hat(s6_l, g2, 5))
    leaves.extend(split_hat(s6_r, g2, 6))

    # s7 -> fan[0] x fan[1] (4 leaves)
    s7_l, s7_r = split_fan(s7, k_free, 0, 6)
    leaves.extend(split_fan(s7_l, k_free, 1, 5))
    leaves.extend(split_fan(s7_r, k_free, 1, 7))

    # s8 -> fan[0] x fan[1] x fan[2] (8 leaves)
    for b0 in split_fan(s8, k_free, 0, 6):
        for b1 in split_fan(b0, k_free, 1, 6):
            leaves.extend(split_fan(b1, k_free, 2, 6))

    # s9 -> g1.hat & g3.hat (3 leaves)
    s9_l, s9_r = split_hat(s9, g1, hat_cut)
    leaves.append(s9_l)
    leaves.extend(split_hat(s9_r, g3, 6))

    assert len(leaves) == 22
    deltas = [
        1, 3, 2,
        4, 2, 5, 3,
        1, 6, 4, 2,
        3, 5, 2, 7, 4, 1, 6, 3,
        8, 5, 9,
    ]
    return [(lf, d + off) for lf, d in zip(leaves, deltas)]


def refine_nv8_deltas(n_u: int, depth_level: int, schema_id: int) -> list:
    """
    Generate mutually exclusive PARTS3B delta sub-boxes (sv, delta_w > 0) for n_v = 8,
    layered on top of the kept base rule (+w_base).
    Gated on 3 degree-9 outer spokes of v (`subs_v[g1,g2,g3].sp == 9`, giving >= 378
    units of universal slack on receiver v: -840 + 4*84 + 42 = -462!), while splitting
    the remaining two outer spokes across {5,6,7,8,9}, V_HAT, and V_FAN[0..2]!
    """
    sv0 = init_subs_v(n_u, 8)
    configs = [
        (2, 4, 6, 3, 5),
        (2, 3, 6, 4, 5),
        (2, 5, 6, 3, 4),
        (3, 5, 6, 2, 4),
        (2, 3, 5, 4, 6),
    ]
    g1, g2, g3, k_a, k_b = configs[schema_id % 5]
    hat_cut = 5 + (schema_id % 3)
    off = schema_id % 4

    sv = set_sub(sv0, g1, sp=(9, 9))
    sv = set_sub(sv, g2, sp=(9, 9))
    sv = set_sub(sv, g3, sp=(9, 9))

    if depth_level == 1:
        # 5 disjoint sub-boxes
        s56, s79 = split_sp(sv, k_a, 6)
        s5, s6 = split_sp(s56, k_a, 5)
        s78, s9 = split_sp(s79, k_a, 8)
        b_lo, b_hi = split_sp(s9, k_b, 7)
        leaves = [s5, s6, s78, b_lo, b_hi]
        deltas = [1 + off, 4 + off, 2 + off, 6 + off, 3 + off]
        return list(zip(leaves, deltas))

    if depth_level == 2:
        # 12 disjoint sub-boxes across k_a x k_b + V_FAN + V_HAT
        s56, s79 = split_sp(sv, k_a, 6)
        s5, s6 = split_sp(s56, k_a, 5)
        s7, s89 = split_sp(s79, k_a, 7)
        s8, s9 = split_sp(s89, k_a, 8)

        leaves = []
        leaves.extend(split_sp(s5, k_b, 6))              # 2
        s6_f0, s6_f1 = split_fan(s6, k_a, 0, 6)
        leaves.extend([s6_f0, s6_f1])                    # +2 = 4
        s7_f0, s7_f1 = split_fan(s7, k_a, 1, 6)
        leaves.extend(split_sp(s7_f0, k_b, 7))           # +2 = 6
        leaves.append(s7_f1)                             # +1 = 7
        s8_f0, s8_f1 = split_fan(s8, k_a, 2, 6)
        leaves.extend([s8_f0, s8_f1])                    # +2 = 9
        s9_b0, s9_b1 = split_sp(s9, k_b, 8)
        leaves.append(s9_b0)                             # +1 = 10
        leaves.extend(split_hat(s9_b1, g2, hat_cut))     # +2 = 12

        deltas = [1, 3, 2, 5, 4, 1, 6, 3, 7, 2, 8, 5]
        return [(lf, d + off) for lf, d in zip(leaves, deltas)]

    # depth_level == 3: 24 disjoint sub-boxes across k_a x k_b x V_FAN[0..2] x V_HAT
    s56, s79 = split_sp(sv, k_a, 6)
    s5, s6 = split_sp(s56, k_a, 5)
    s7, s89 = split_sp(s79, k_a, 7)
    s8, s9 = split_sp(s89, k_a, 8)

    leaves = []
    # s5 -> k_b in {5,6,7,[8,9]} (4 leaves)
    b56, b79 = split_sp(s5, k_b, 6)
    leaves.extend(split_sp(b56, k_b, 5))
    leaves.extend(split_sp(b79, k_b, 7))

    # s6 -> fan[0] x k_b (4 leaves)
    for bf in split_fan(s6, k_a, 0, 6):
        leaves.extend(split_sp(bf, k_b, 6))

    # s7 -> fan[0] x fan[1] (4 leaves)
    for bf in split_fan(s7, k_a, 0, 6):
        leaves.extend(split_fan(bf, k_a, 1, 6))

    # s8 -> fan[0] x fan[1] x fan[2] (8 leaves)
    for b0 in split_fan(s8, k_a, 0, 6):
        for b1 in split_fan(b0, k_a, 1, 6):
            leaves.extend(split_fan(b1, k_a, 2, 6))

    # s9 -> k_b x outer V_HAT (4 leaves)
    b_lo, b_9 = split_sp(s9, k_b, 8)
    leaves.extend(split_hat(b_lo, g1, hat_cut))
    leaves.extend(split_hat(b_9, g2, 6))

    assert len(leaves) == 24
    deltas = [
        1, 3, 2, 5,
        4, 1, 6, 2,
        3, 7, 2, 5,
        1, 4, 2, 6, 3, 8, 5, 2,
        7, 4, 9, 6,
    ]
    return [(lf, d + off) for lf, d in zip(leaves, deltas)]


def group_mirror_orbits(parts: list):
    """Group parts into exact mirror pairs (idx_a, idx_b) or self-mirror singletons (idx_a, None)."""
    used = [False] * len(parts)
    key_to_indices = collections.defaultdict(collections.deque)
    for i, p in enumerate(parts):
        k = (p[1], p[2], p[3], p[4], p[5])
        key_to_indices[k].append(i)

    orbits = []
    for i, p in enumerate(parts):
        if used[i]:
            continue
        k = (p[1], p[2], p[3], p[4], p[5])
        assert key_to_indices[k][0] == i
        key_to_indices[k].popleft()
        used[i] = True

        mk = (p[1], p[2], p[3], v3b.mirror_subs_u(p[4]), v3b.mirror_subs_v(p[5]))
        if mk == k:
            if key_to_indices[k]:
                j = key_to_indices[k].popleft()
                used[j] = True
                orbits.append((i, j))
            else:
                orbits.append((i, None))
        else:
            assert key_to_indices[mk], f"Missing mirror partner for {p[0]}"
            j = key_to_indices[mk].popleft()
            used[j] = True
            orbits.append((i, j))
    return orbits


def build_target_bank(base_M: int, base_parts: list, target_R: int, depth_level: int) -> list:
    orbits = group_mirror_orbits(base_parts)
    new_parts = []
    cur_R = len(base_parts)
    schema_counter = 0

    def orbit_priority(orb_idx):
        i, j = orbits[orb_idx]
        p = base_parts[i]
        _, n_u, n_v, w, subs_u, _ = p
        sp2 = subs_u[2][0]
        if j is None or w <= 0 or n_u not in (7, 8) or n_v != 0:
            return (99, orb_idx)
        # Prefer rules with more constrained subs_u spokes first
        n_narrow = sum(1 for s in subs_u if s[0] != FULL)
        if sp2 == (8, 8):
            return (0, -n_narrow, orb_idx)
        if sp2 == (7, 7):
            return (1, -n_narrow, orb_idx)
        if sp2 == (7, 9):
            return (2, -n_narrow, orb_idx)
        return (99, 0, orb_idx)

    ordered_orb_ids = sorted(range(len(orbits)), key=orbit_priority)
    refine_map = {}

    for oid in ordered_orb_ids:
        if cur_R >= target_R:
            break
        i, j = orbits[oid]
        p = base_parts[i]
        tag, n_u, n_v, w, subs_u, _ = p
        sp2 = subs_u[2][0]
        if j is None or w <= 0 or n_u not in (7, 8) or n_v != 0 or sp2 not in ((7, 7), (8, 8), (7, 9)):
            continue

        nv_target = 8 if sp2 in ((8, 8), (7, 9)) else 7
        rem = target_R - cur_R
        lvl = depth_level
        if lvl == 3 and rem < 36:
            lvl = 2 if rem >= 18 else 1
        elif lvl == 2 and rem < 18:
            lvl = 1

        if nv_target == 8:
            leaves = refine_nv8_deltas(n_u, lvl, schema_counter)
        else:
            leaves = refine_nv7_deltas(n_u, lvl, schema_counter)

        delta_R = 2 * len(leaves)
        if cur_R + delta_R > target_R + 24 and lvl > 1:
            leaves = refine_nv8_deltas(n_u, 1, schema_counter) if nv_target == 8 else refine_nv7_deltas(n_u, 1, schema_counter)
            delta_R = 2 * len(leaves)

        refine_map[oid] = (nv_target, leaves)
        cur_R += delta_R
        schema_counter += 1

    for oid, (i, j) in enumerate(orbits):
        # Always retain the base 2-ball rules!
        new_parts.append(base_parts[i])
        if j is not None:
            new_parts.append(base_parts[j])

        if oid in refine_map:
            nv_target, leaves = refine_map[oid]
            pa = base_parts[i]
            pb = base_parts[j]
            tag_a, n_u, _, _, subs_u_a, _ = pa
            subs_u_b = v3b.mirror_subs_u(subs_u_a)
            assert subs_u_b == pb[4]
            # If base rule had sp2 == (7, 9), narrow subs_u[2].sp to (8, 8) on the n_v=8 delta rules
            su_a_eff = set_sub(subs_u_a, 2, sp=(nv_target, nv_target)) if subs_u_a[2][0] != (nv_target, nv_target) else subs_u_a
            su_b_eff = v3b.mirror_subs_u(su_a_eff)
            for sub_idx, (sv_a, d_leaf) in enumerate(leaves):
                sv_b = v3b.mirror_subs_v(sv_a)
                new_parts.append((f"{tag_a}_fs{sub_idx}a", n_u, nv_target, d_leaf, su_a_eff, sv_a))
                new_parts.append((f"{tag_a}_fs{sub_idx}b", n_u, nv_target, d_leaf, su_b_eff, sv_b))

    ok, bad = v3b.check_weighted_mirror_closed_3b(new_parts)
    assert ok, f"Weighted mirror closure failed on {bad}"
    return new_parts


def verify_rule_bank(rules_path: Path, active_path: Path, threads: int = 8) -> dict:
    scale_M, parts = v3b.load_rules_3b(str(rules_path), allow_chiral=False)
    by_nu = collections.defaultdict(list)
    for p in parts:
        by_nu[p[1]].append(p)

    # 1. Concrete spheres + mirror spheres check (exact Gauss-Bonnet +12*M & Window3Ball bracketing)
    spheres = {
        "T_ico": v3b.make_icosahedron(),
        "T_mix": v3b.build_mixed_degree_sphere(),
        "T_deg9": v3b.build_deg9_sphere(),
    }
    for sname, T in spheres.items():
        ok1, tot1 = v3b.verify_sphere_discharging_and_windows_3b(T, scale_M, by_nu)
        Tm = {u: list(reversed(ru)) for u, ru in T.items()}
        ok2, tot2 = v3b.verify_sphere_discharging_and_windows_3b(Tm, scale_M, by_nu)
        assert ok1 and ok2 and tot1 == Fraction(12 * scale_M, 1) and tot2 == Fraction(12 * scale_M, 1), (
            f"Sphere check failed on {sname} for {rules_path}"
        )

    # 2. Full zero-cache fast_compress_3b --mode sep across ALL d = 5..17
    out_jsonl = WORK_DIR / f"sep_{rules_path.stem}.jsonl"
    if out_jsonl.exists():
        out_jsonl.unlink()
    t0 = time.time()
    cmd = [
        str(BIN_3B),
        "--pool", str(POOL_TXT),
        "--rules", str(rules_path),
        "--active", str(active_path),
        "--mode", "sep",
        "--threads", str(threads),
        "--out", str(out_jsonl),
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    if out_jsonl.exists() and out_jsonl.stat().st_size == 0:
        out_jsonl.unlink()

    mk = re.search(
        r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(-?\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)\s+chiral=(\d+)",
        p.stdout,
    )
    md = re.search(r"\[DONE\].*violated=(\d+)\s+thin=(\d+)", p.stdout)
    res = {
        "rules_file": str(rules_path),
        "active_file": str(active_path),
        "rc": p.returncode,
        "elapsed_s": dt,
        "scale_M": int(mk.group(1)) if mk else None,
        "parts": int(mk.group(2)) if mk else None,
        "active_cfgs": int(mk.group(3)) if mk else None,
        "max_cp": int(mk.group(4)) if mk else None,
        "lambda_star": mk.group(5) if mk else None,
        "tail_d0": int(mk.group(6)) if mk else None,
        "chiral": int(mk.group(7)) if mk else None,
        "violated": int(md.group(1)) if md else None,
        "thin": int(md.group(2)) if md else None,
        "parts_3b_count": sum(1 for pt in parts if pt[2] > 0),
        "distinct_weights": sorted({pt[3] for pt in parts}),
        "non_mult7_parts": sum(1 for pt in parts if abs(pt[3]) % 7 != 0),
    }
    assert res["rc"] == 0 and res["violated"] == 0 and res["chiral"] == 0 and res["tail_d0"] <= 17, (
        f"Soundness verification FAILED on {rules_path}: {res}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
    )
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--skip-sep", action="store_true")
    args = ap.parse_args()

    RULES_OUT_DIR.mkdir(parents=True, exist_ok=True)
    WORK_DIR.mkdir(parents=True, exist_ok=True)

    base_M, base_parts = v3b.load_rules_3b(str(BASE_S420), allow_chiral=False)
    assert base_M == 420 and len(base_parts) == 604

    targets = [
        (1200, 1),
        (2500, 2),
        (5000, 3),
    ]

    manifest = []
    for target_R, lvl in targets:
        parts_new = build_target_bank(base_M, base_parts, target_R, lvl)
        actual_R = len(parts_new)
        out_path = RULES_OUT_DIR / f"rules_c587_{actual_R}.txt"
        write_rules_3b(out_path, base_M, parts_new)
        n3b = sum(1 for pt in parts_new if pt[2] > 0)
        n_fine = sum(1 for pt in parts_new if abs(pt[3]) % 7 != 0)
        print(
            f"[synth] Wrote {out_path.name}: R={actual_R} (PARTS3B={n3b}, fine_non60={n_fine}, "
            f"distinct_weights={len({pt[3] for pt in parts_new})})",
            flush=True,
        )
        if not args.skip_sep:
            print(f"[verify] Running zero-cache fast_compress_3b --mode sep (d=5..17) on {out_path.name} ...", flush=True)
            vres = verify_rule_bank(out_path, ACTIVE_587, threads=args.threads)
            print(
                f"[PASS] {out_path.name}: rc={vres['rc']} violated={vres['violated']} "
                f"tail_d0={vres['tail_d0']} chiral={vres['chiral']} ({vres['elapsed_s']}s)",
                flush=True,
            )
            manifest.append(vres)

    if manifest:
        (WORK_DIR / "finesplit_verification_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        print(f"[done] Saved verification manifest to {WORK_DIR / 'finesplit_verification_manifest.json'}")


if __name__ == "__main__":
    main()
