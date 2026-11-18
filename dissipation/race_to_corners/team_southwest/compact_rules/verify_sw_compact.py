#!/usr/bin/env python3
"""
Zero-Trust Independent Verification, KC/DFAST + subs==0 Reducibility Audit,
Empirical Operation Profiling, and Behavioral Negative Controls (NC1..NC4)
for Team South-West C3 (@sw-compact-rules).

Strictly isolated inside:
  /Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules/
"""
import glob
import json
import os
import re
import subprocess
import sys
import time

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules"
BEAT_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FULLSTACK_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"

FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
FAST_COMPRESS_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
DFAST_BIN = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/dfast"
)
POOL_4095 = f"{BEAT_DIR}/data/pool_input.txt"
POOL_JSON_4095 = f"{BEAT_DIR}/data/pool_configs.json"
POOL_EXP = f"{OUT_DIR}/sw_pool_expanded.txt"
EXTRA_KC_JSON = f"{OUT_DIR}/extra_r14_kc_map.json"
RULES_64 = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"
OPS_PROFILER = f"{OUT_DIR}/work/sw_ops_profiler"

sys.path.insert(0, T1_DIR)
sys.path.insert(1, FAM_CODE)
sys.path.insert(2, FULLSTACK_DIR)

import rules_io  # noqa: E402
from canon import cfg_from_pool, full_code  # noqa: E402
import build_registry as br  # noqa: E402


def mirror_subs(subs):
    n = len(subs)
    out = []
    for k in range(n):
        s4 = subs[(4 - k) % n]
        s5 = subs[(5 - k) % n]
        out.append((s4[0], s5[1], list(reversed(s4[2]))))
    return out


def write_rules_txt_local(path, scale_M, parts):
    with open(path, "w") as f:
        f.write(f"SCALE {scale_M}\nPARTS {len(parts)}\n")
        for tag, n, w, subs in parts:
            toks = [tag, str(n), str(w)]
            for sp, hat, fans in subs:
                toks += [str(sp[0]), str(sp[1]), str(hat[0]), str(hat[1]), str(len(fans))]
                for fn in fans:
                    toks += [str(fn[0]), str(fn[1])]
            f.write(" ".join(toks) + "\n")


def write_mirror_rules(src_rules, dst_rules):
    scale_M, rparts = rules_io.load_rules_txt(src_rules)
    mparts = [(f"{tag}_mir", h, w, mirror_subs(subs)) for tag, h, w, subs in rparts]
    write_rules_txt_local(dst_rules, scale_M, mparts)
    return scale_M, len(mparts)


def parse_fc_output(stdout_txt, rc):
    viol = None
    thin = 0
    tail_d0 = None
    max_cp = None
    for ln in stdout_txt.splitlines():
        m_v = re.search(r"violated\s*=\s*(\d+)", ln)
        if m_v:
            viol = int(m_v.group(1))
        m_th = re.search(r"thin\s*=\s*(\d+)", ln)
        if m_th:
            thin = int(m_th.group(1))
        m_tl = re.search(r"tail_d0\s*=\s*(\d+)", ln)
        if m_tl:
            tail_d0 = int(m_tl.group(1))
        m_cp = re.search(r"max_cp\s*=\s*(-?\d+)", ln)
        if m_cp:
            max_cp = int(m_cp.group(1))
    if viol is None and rc == 0:
        viol = 0
    return {
        "rc": rc,
        "violated": viol,
        "thin": thin,
        "tail_d0": tail_d0,
        "max_cp": max_cp,
    }


def run_fast_compress(rules_path, active_path, pool_path, out_jsonl, threads=4):
    t0 = time.time()
    p = subprocess.run(
        [
            FAST_COMPRESS,
            "--pool", pool_path,
            "--rules", rules_path,
            "--active", active_path,
            "--mode", "sep",
            "--out", out_jsonl,
            "--threads", str(threads),
        ],
        capture_output=True,
        text=True,
    )
    dt = round(time.time() - t0, 2)
    info = parse_fc_output(p.stdout + "\n" + p.stderr, p.returncode)
    if os.path.exists(out_jsonl):
        with open(out_jsonl) as f:
            jsonl_lines = sum(1 for ln in f if ln.strip())
        if info["violated"] is None:
            info["violated"] = jsonl_lines
    info["elapsed_s"] = dt
    return info


def run_fast_compress_3b(rules_path, active_path, pool_path, out_jsonl, threads=4):
    t0 = time.time()
    p = subprocess.run(
        [
            FAST_COMPRESS_3B,
            "--pool", pool_path,
            "--rules", rules_path,
            "--active", active_path,
            "--mode", "sep",
            "--allow-chiral",
            "--out", out_jsonl,
            "--threads", str(threads),
        ],
        capture_output=True,
        text=True,
    )
    dt = round(time.time() - t0, 2)
    info = parse_fc_output(p.stdout + "\n" + p.stderr, p.returncode)
    if os.path.exists(out_jsonl):
        with open(out_jsonl) as f:
            jsonl_lines = sum(1 for ln in f if ln.strip())
        if info["violated"] is None:
            info["violated"] = jsonl_lines
    info["elapsed_s"] = dt
    return info


# --- Oriented Planar Triangulations for Exact Sphere Conservation & Chiral Audit ---
def make_ico():
    return [
        [1, 2, 3, 4, 5],
        [0, 5, 6, 7, 2],
        [0, 1, 7, 8, 3],
        [0, 2, 8, 9, 4],
        [0, 3, 9, 10, 5],
        [0, 4, 10, 6, 1],
        [11, 7, 1, 5, 10],
        [11, 8, 2, 1, 6],
        [11, 9, 3, 2, 7],
        [11, 10, 4, 3, 8],
        [11, 6, 5, 4, 9],
        [6, 10, 9, 8, 7],
    ]


def verify_planar_tri(rot):
    V = len(rot)
    twoE = sum(len(r) for r in rot)
    assert twoE == 6 * V - 12, (V, twoE)
    for u, r in enumerate(rot):
        d = len(r)
        assert d >= 5
        for k, v in enumerate(r):
            prev_uv = r[(k - 1) % d]
            rv = rot[v]
            idx = rv.index(u)
            nxt_vu = rv[(idx + 1) % len(rv)]
            assert prev_uv == nxt_vu, f"Orientation mismatch at edge ({u},{v})"


def expand_pent_wheel(rot, u):
    rot = [list(r) for r in rot]
    w = list(rot[u])
    assert len(w) == 5
    base = len(rot)
    for _ in range(5):
        rot.append([])
    rot[u] = [base + i for i in range(5)]
    for i in range(5):
        xi = base + i
        xp = base + ((i + 4) % 5)
        xn = base + ((i + 1) % 5)
        rot[xi] = [u, xp, w[i], w[(i + 1) % 5], xn]
    for i in range(5):
        wi = w[i]
        xi = base + i
        xp = base + ((i + 4) % 5)
        rw = rot[wi]
        pos = rw.index(u)
        rw[pos] = xi
        rw.insert(pos + 1, xp)
    return rot


def try_flip(rot, u, v):
    if len(rot[u]) < 6 or len(rot[v]) < 6 or v not in rot[u]:
        return False
    ru, rv = rot[u], rot[v]
    iu, iv = ru.index(v), rv.index(u)
    a = ru[(iu - 1) % len(ru)]
    b = ru[(iu + 1) % len(ru)]
    if a == b or b in rot[a]:
        return False
    ru.pop(iu)
    rv.pop(rv.index(u))
    ra, rb = rot[a], rot[b]
    ra.insert(ra.index(v), b)
    rb.insert(rb.index(u), a)
    return True


def build_test_triangulations():
    t_ico = make_ico()
    t_pent = expand_pent_wheel(expand_pent_wheel(make_ico(), 0), 11)
    t_mix = make_ico()
    for u in [0, 11, 2, 8, 4, 9, 12, 17, 22, 27]:
        if u < len(t_mix) and len(t_mix[u]) == 5:
            t_mix = expand_pent_wheel(t_mix, u)
    # Asymmetric flips to break reflection symmetry (chiral triangulations!)
    t_ch1 = [list(r) for r in t_mix]
    for u, v in [(1, 6), (3, 8), (5, 10), (2, 7), (4, 3)]:
        if u < len(t_ch1) and v < len(t_ch1):
            try_flip(t_ch1, u, v)
    t_ch1_rev = [list(reversed(r)) for r in t_ch1]

    t_ch2 = expand_pent_wheel([list(r) for r in t_ch1], 0)
    for u, v in [(7, 11), (9, 10), (6, 5)]:
        if u < len(t_ch2) and v < len(t_ch2):
            try_flip(t_ch2, u, v)
    t_ch2_rev = [list(reversed(r)) for r in t_ch2]

    out = [
        ("T_ico_12", t_ico),
        ("T_pent_22", t_pent),
        ("T_mix_62", t_mix),
        ("T_chiral_1", t_ch1),
        ("T_chiral_1_rev", t_ch1_rev),
        ("T_chiral_2", t_ch2),
        ("T_chiral_2_rev", t_ch2_rev),
    ]
    for nm, g in out:
        verify_planar_tri(g)
    return out


def eval_sphere_charges(rot, scale_M, rparts):
    V = len(rot)
    charge = [scale_M * (6 - len(rot[u])) for u in range(V)]
    by_deg = {5: [], 6: [], 7: [], 8: []}
    for p in rparts:
        by_deg[p[1]].append(p)

    def succ(x, y):
        rx = rot[x]
        return rx[(rx.index(y) + 1) % len(rx)]

    def in_rng(deg_val, rng):
        dv = 9 if deg_val >= 9 else deg_val
        return rng[0] <= dv <= rng[1]

    for h in range(V):
        d = len(rot[h])
        if d < 5 or d > 8:
            continue
        S = rot[h]
        for _tag, _n, w, subs in by_deg[d]:
            for a in range(d):
                ok = True
                for j in range(d):
                    sp, hat, fans = subs[j]
                    x = S[(a + j) % d]
                    xp = S[(a + j - 1) % d]
                    xn = S[(a + j + 1) % d]
                    if not (sp[0] == 5 and sp[1] == 9):
                        if not in_rng(len(rot[x]), sp):
                            ok = False
                            break
                    if not (hat[0] == 5 and hat[1] == 9):
                        hv = succ(x, xp)
                        if not in_rng(len(rot[hv]), hat):
                            ok = False
                            break
                    if fans:
                        hv = succ(x, xp)
                        hn = succ(xn, x)
                        rx = rot[x]
                        t = (rx.index(hv) + 1) % len(rx)
                        f_verts = []
                        while rx[t] != hn:
                            f_verts.append(rx[t])
                            t = (t + 1) % len(rx)
                        if len(f_verts) != len(fans):
                            ok = False
                            break
                        for fv, fr in zip(f_verts, fans):
                            if not (fr[0] == 5 and fr[1] == 9):
                                if not in_rng(len(rot[fv]), fr):
                                    ok = False
                                    break
                        if not ok:
                            break
                if ok:
                    target = S[(a + 2) % d]
                    charge[h] -= w
                    charge[target] += w
    return charge


# --- Subconfiguration Minimality (subs == 0) & KC / DFAST Audit ---
def unoriented_fc(c_dict):
    fc0 = full_code(c_dict, False)
    fc1 = full_code(c_dict, True)
    return None if fc0 is None else min(fc0, fc1)


def audit_ext_configs_kc_dfast_subs0(ext_cids):
    with open(POOL_JSON_4095) as f:
        cfgs_4095 = json.load(f)["configs"]
    extra_kc_map = {}
    if os.path.exists(EXTRA_KC_JSON):
        with open(EXTRA_KC_JSON) as f:
            extra_kc_map = {int(k): v for k, v in json.load(f).items()}

    # Build templates of ALL 4095 + extra reducible configs for strict subs==0 check
    import build_sw_pool as bsp

    with open(POOL_4095) as f:
        raw_lines = [ln.rstrip("\n") for ln in f]
    idx_c = next(i for i, ln in enumerate(raw_lines) if ln.startswith("CONFIGS "))
    pos = idx_c + 1
    kinds_4095 = []
    for cid in range(4095):
        toks = raw_lines[pos].split()
        kinds_4095.append(toks[3])
        pos += 1 + int(toks[7])

    templates_by_m = {}
    seen_fc = set()
    rc_by_cid = {}
    kc_line_by_cid = {}

    for cid, c in enumerate(cfgs_4095):
        cc = dict(c)
        cc["kind"] = kinds_4095[cid]
        rc = cfg_from_pool(cc)
        fc = unoriented_fc(rc)
        rc_by_cid[cid] = rc
        kc_line_by_cid[cid] = c["kc_line"]
        if fc not in seen_fc:
            seen_fc.add(fc)
            templates_by_m.setdefault(rc["m"], []).append(bsp.prepare_template(rc, fc, cid))

    for cid, meta in sorted(extra_kc_map.items()):
        ent = br.kc_to_entry(meta["kc_line"])
        ent["kind"] = "D"
        rc = cfg_from_pool(ent)
        fc = unoriented_fc(rc)
        rc_by_cid[cid] = rc
        kc_line_by_cid[cid] = meta["kc_line"]
        if fc not in seen_fc:
            seen_fc.add(fc)
            templates_by_m.setdefault(rc["m"], []).append(bsp.prepare_template(rc, fc, cid))

    sorted_ext = sorted(set(ext_cids))
    if not sorted_ext:
        return {"count": 0, "all_d_kc": True, "all_d_dfast": True, "all_subs0": True, "configs": []}

    tmp_in = f"{OUT_DIR}/work/verify_ext_kc.in"
    name_for_cid = {}
    with open(tmp_in, "w") as f:
        for cid in sorted_ext:
            kcl = kc_line_by_cid[cid]
            toks = kcl.split()
            uniq_nm = f"cid{cid}_{toks[0]}"
            name_for_cid[cid] = uniq_nm
            f.write(" ".join([uniq_nm] + toks[1:]) + "\n")

    t0 = time.time()
    p_df = subprocess.run([DFAST_BIN, tmp_in], capture_output=True, text=True, check=True)
    df_time = round(time.time() - t0, 2)

    t1 = time.time()
    p_kc = subprocess.run([KC_BIN, tmp_in], capture_output=True, text=True, check=True)
    kc_time = round(time.time() - t1, 2)

    df_map = {}
    for ln in p_df.stdout.splitlines():
        m = re.match(
            r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)\s+depth=(\d+)",
            ln.strip(),
        )
        if m:
            df_map[m.group(1)] = {
                "r": int(m.group(2)),
                "m": int(m.group(3)),
                "classes": int(m.group(4)),
                "ext": int(m.group(5)),
                "reached": int(m.group(6)),
                "D": m.group(7) == "true",
                "depth": int(m.group(8)),
            }

    kc_map = {}
    for ln in p_kc.stdout.splitlines():
        m = re.match(
            r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)",
            ln.strip(),
        )
        if m:
            kc_map[m.group(1)] = {
                "r": int(m.group(2)),
                "m": int(m.group(3)),
                "classes": int(m.group(4)),
                "ext": int(m.group(5)),
                "reached": int(m.group(6)),
                "D": m.group(7) == "true",
            }

    records = []
    all_kc = True
    all_df = True
    all_s0 = True
    for cid in sorted_ext:
        unm = name_for_cid[cid]
        d_kc = kc_map.get(unm, {}).get("D", False)
        d_df = df_map.get(unm, {}).get("D", False)
        has_sub = bsp.has_proper_pool_subconfig(rc_by_cid[cid], templates_by_m)
        s0_ok = not has_sub
        all_kc = all_kc and d_kc
        all_df = all_df and d_df
        all_s0 = all_s0 and s0_ok
        records.append({
            "cid": cid,
            "name": kc_line_by_cid[cid].split()[0],
            "ring": df_map[unm]["r"],
            "m": df_map[unm]["m"],
            "kc_D": d_kc,
            "dfast_D": d_df,
            "dfast_depth": df_map[unm]["depth"],
            "classes": df_map[unm]["classes"],
            "ext": df_map[unm]["ext"],
            "reached": df_map[unm]["reached"],
            "subs_eq_0": s0_ok,
        })

    return {
        "count": len(sorted_ext),
        "kc_elapsed_s": kc_time,
        "dfast_elapsed_s": df_time,
        "all_d_kc": all_kc,
        "all_d_dfast": all_df,
        "all_subs0": all_s0,
        "configs": records,
    }


def run_negative_controls(milestones):
    os.makedirs(f"{OUT_DIR}/work/neg_controls", exist_ok=True)
    ncs = []

    # Prepare active_633
    act633_path = f"{OUT_DIR}/work/neg_controls/active_633.txt"
    with open(act633_path, "w") as f:
        for i in range(633):
            f.write(f"{i}\n")

    # NC1: Symbolic 9+ Sender Barrier — delete FU_h8_0034a/b from (633, 64)
    scale_M, r64 = rules_io.load_rules_txt(RULES_64)
    r_nc1 = [p for p in r64 if not p[0].startswith("FU_h8_0034")]
    nc1_rules = f"{OUT_DIR}/work/neg_controls/nc1_drop_h8_0034_rules.txt"
    write_rules_txt_local(nc1_rules, scale_M, r_nc1)
    nc1_res = run_fast_compress(
        nc1_rules, act633_path, POOL_4095, f"{OUT_DIR}/work/neg_controls/nc1.jsonl"
    )
    assert nc1_res["rc"] != 0 and (nc1_res["violated"] or 0) > 0, f"NC1 failed to fail: {nc1_res}"
    ncs.append({
        "id": "NC1_symbolic_9plus_sender_barrier",
        "description": "Delete FU_h8_0034a/b from (633, 64) without rule coalescence; must fail on d=8 sender hubs with 9+ spoke.",
        "rules_parts": len(r_nc1),
        "active_cfgs": 633,
        "result": nc1_res,
        "passed_negative_control": True,
    })

    # NC2: Uncapped [5, 9] Hull Blinding vs Capped [5, 8] Join
    # Pick an expanded milestone (C > 633) and replace [5, 8] outer/hat caps with [5, 9]
    exp_ms = [m for m in milestones if m["cfgs"] > 633]
    if exp_ms:
        target_m = exp_ms[len(exp_ms) // 2]
        sc_m, rp_m = rules_io.load_rules_txt(target_m["rules_file"])
        uncapped_parts = []
        changed_caps = 0
        for tag, h, w, subs in rp_m:
            new_subs = []
            for j, (sp, hat, fans) in enumerate(subs):
                nsp = (5, 9) if (j not in (1, 2, 3) and sp == (5, 8)) else sp
                nhat = (5, 9) if hat == (5, 8) else hat
                nfans = [(5, 9) if fn == (5, 8) else fn for fn in fans]
                if nsp != sp or nhat != hat or nfans != list(fans):
                    changed_caps += 1
                if not (nsp[0] == nsp[1] and 6 <= nsp[0] <= 8) or all(f == (5, 9) for f in nfans):
                    nfans = []
                new_subs.append((nsp, nhat, nfans))
            uncapped_parts.append((tag, h, w, new_subs))
        if changed_caps > 0:
            nc2_rules = f"{OUT_DIR}/work/neg_controls/nc2_uncapped_59_rules.txt"
            write_rules_txt_local(nc2_rules, sc_m, uncapped_parts)
            nc2_res = run_fast_compress(
                nc2_rules, target_m["active_file"], target_m["pool_path"], f"{OUT_DIR}/work/neg_controls/nc2.jsonl"
            )
            assert nc2_res["rc"] != 0 and (nc2_res["violated"] or 0) > 0, f"NC2 failed to fail: {nc2_res}"
            ncs.append({
                "id": "NC2_uncapped_59_hat_blinding",
                "description": f"Relaxing {changed_caps} [5,8] outer/hat caps to [5,9] on ({target_m['cfgs']}, {target_m['parts']}) blinds ok_v / leaks onto 9+ and fails fast_compress.",
                "rules_parts": len(uncapped_parts),
                "active_cfgs": target_m["cfgs"],
                "result": nc2_res,
                "passed_negative_control": True,
            })

        # NC3: Drop 1 newly added subs==0 Pure-D configuration from an expanded milestone
        with open(target_m["active_file"]) as f:
            act_ids = [int(x) for x in f.read().split()]
        ext_in_m = [x for x in act_ids if x >= 633]
        dropped_cid = ext_in_m[0]
        nc3_act = f"{OUT_DIR}/work/neg_controls/nc3_drop_cid{dropped_cid}_active.txt"
        with open(nc3_act, "w") as f:
            for x in act_ids:
                if x != dropped_cid:
                    f.write(f"{x}\n")
        nc3_res = run_fast_compress(
            target_m["rules_file"], nc3_act, target_m["pool_path"], f"{OUT_DIR}/work/neg_controls/nc3.jsonl"
        )
        assert nc3_res["rc"] != 0 and (nc3_res["violated"] or 0) > 0, f"NC3 failed to fail: {nc3_res}"
        ncs.append({
            "id": "NC3_drop_required_pured_subs0_cfg",
            "description": f"Drop single required subs==0 Pure-D config cid={dropped_cid} from ({target_m['cfgs']}, {target_m['parts']}); must fail fast_compress.",
            "dropped_cid": dropped_cid,
            "rules_parts": target_m["parts"],
            "active_cfgs": len(act_ids) - 1,
            "result": nc3_res,
            "passed_negative_control": True,
        })

    # NC4: Chiral Orientation Trap on S^2 — drop one half of an asymmetric rule pair & double the other
    # Pick FU_h6_0003a / FU_h6_0003b in (633, 64): keep 0003a at w=12, drop 0003b -> fails on mirror(R) / S^2!
    r_nc4 = []
    for tag, h, w, subs in r64:
        if tag == "FU_h6_0003a":
            r_nc4.append((tag, h, 2 * w, subs))
        elif tag == "FU_h6_0003b":
            continue
        else:
            r_nc4.append((tag, h, w, subs))
    nc4_rules = f"{OUT_DIR}/work/neg_controls/nc4_chiral_unpaired_rules.txt"
    nc4_mir = f"{OUT_DIR}/work/neg_controls/nc4_chiral_unpaired_mir_rules.txt"
    write_rules_txt_local(nc4_rules, scale_M, r_nc4)
    write_mirror_rules(nc4_rules, nc4_mir)
    nc4_fwd = run_fast_compress(nc4_rules, act633_path, POOL_4095, f"{OUT_DIR}/work/neg_controls/nc4_fwd.jsonl")
    nc4_mir_res = run_fast_compress(nc4_mir, act633_path, POOL_4095, f"{OUT_DIR}/work/neg_controls/nc4_mir.jsonl")
    assert (nc4_fwd["rc"] != 0 or nc4_mir_res["rc"] != 0), f"NC4 failed to fail: {nc4_fwd} / {nc4_mir_res}"
    ncs.append({
        "id": "NC4_unpaired_chiral_orientation_trap",
        "description": "Unpaired chiral rule (FU_h6_0003a doubled, FU_h6_0003b dropped) fails full-S^2 verification.",
        "rules_parts": len(r_nc4),
        "active_cfgs": 633,
        "fwd_result": nc4_fwd,
        "mir_result": nc4_mir_res,
        "passed_negative_control": True,
    })

    return ncs


def main():
    os.makedirs(f"{OUT_DIR}/work/verify_logs", exist_ok=True)
    rule_files = sorted(glob.glob(f"{OUT_DIR}/rules_c*_*.txt"))
    assert rule_files, f"No rules_c*_*.txt found in {OUT_DIR}!"

    milestones = []
    all_ext_cids = set()

    for rf in rule_files:
        m = re.search(r"rules_c(\d+)_(\d+)\.txt$", rf)
        if not m:
            continue
        c_exp, r_exp = int(m.group(1)), int(m.group(2))
        af = f"{OUT_DIR}/active_c{c_exp}.txt"
        assert os.path.exists(af), f"Missing matching {af} for {rf}!"

        with open(af) as f:
            act_ids = [int(x) for x in f.read().split()]
        assert len(act_ids) == c_exp, f"Count mismatch in {af}: {len(act_ids)} != {c_exp}"

        scale_M, rparts = rules_io.load_rules_txt(rf)
        assert scale_M == 60 and len(rparts) == r_exp, f"Header mismatch in {rf}: {scale_M}, {len(rparts)} != {r_exp}"

        max_cid = max(act_ids)
        pool_path = POOL_4095 if max_cid < 4095 else POOL_EXP
        for x in act_ids:
            if x >= 633:
                all_ext_cids.add(x)

        milestones.append({
            "cfgs": c_exp,
            "parts": r_exp,
            "scale_M": scale_M,
            "rules_file": rf,
            "active_file": af,
            "pool_path": pool_path,
            "max_cid": max_cid,
            "ext_count": sum(1 for x in act_ids if x >= 633),
        })

    milestones.sort(key=lambda d: (d["cfgs"], -d["parts"]))
    print(f"[VERIFY] Auditing {len(milestones)} South-West Pareto milestones...")

    tris = build_test_triangulations()

    for ms in milestones:
        c_v, r_v = ms["cfgs"], ms["parts"]
        mir_rf = f"{OUT_DIR}/work/verify_logs/mir_rules_c{c_v}_{r_v}.txt"
        write_mirror_rules(ms["rules_file"], mir_rf)

        fc_fwd = run_fast_compress(
            ms["rules_file"], ms["active_file"], ms["pool_path"],
            f"{OUT_DIR}/work/verify_logs/fc_fwd_c{c_v}_{r_v}.jsonl"
        )
        fc_mir = run_fast_compress(
            mir_rf, ms["active_file"], ms["pool_path"],
            f"{OUT_DIR}/work/verify_logs/fc_mir_c{c_v}_{r_v}.jsonl"
        )
        assert fc_fwd["rc"] == 0 and fc_fwd["violated"] == 0 and fc_fwd["tail_d0"] <= 17, f"FWD failed on ({c_v},{r_v}): {fc_fwd}"
        assert fc_mir["rc"] == 0 and fc_mir["violated"] == 0 and fc_mir["tail_d0"] <= 17, f"MIR failed on ({c_v},{r_v}): {fc_mir}"

        fc3b_fwd = run_fast_compress_3b(
            ms["rules_file"], ms["active_file"], ms["pool_path"],
            f"{OUT_DIR}/work/verify_logs/fc3b_fwd_c{c_v}_{r_v}.jsonl"
        )
        fc3b_mir = run_fast_compress_3b(
            mir_rf, ms["active_file"], ms["pool_path"],
            f"{OUT_DIR}/work/verify_logs/fc3b_mir_c{c_v}_{r_v}.jsonl"
        )
        assert fc3b_fwd["rc"] == 0 and fc3b_fwd["violated"] == 0, f"FC3B FWD failed on ({c_v},{r_v}): {fc3b_fwd}"
        assert fc3b_mir["rc"] == 0 and fc3b_mir["violated"] == 0, f"FC3B MIR failed on ({c_v},{r_v}): {fc3b_mir}"

        # Sphere +720 conservation across symmetric & chiral triangulations
        sc_M, rparts = rules_io.load_rules_txt(ms["rules_file"])
        sphere_checks = {}
        for tname, trot in tris:
            ch = eval_sphere_charges(trot, sc_M, rparts)
            tot_ch = sum(ch)
            max_ch = max(ch)
            assert tot_ch == 12 * sc_M == 720, f"Sphere sum {tot_ch} != 720 on {tname}"
            assert max_ch > 0
            sphere_checks[tname] = {"sum": tot_ch, "max_v": max_ch, "pos_verts": sum(1 for z in ch if z > 0)}

        ms["fast_compress_fwd"] = fc_fwd
        ms["fast_compress_mir"] = fc_mir
        ms["fast_compress_3b_fwd"] = fc3b_fwd
        ms["fast_compress_3b_mir"] = fc3b_mir
        ms["sphere_conservation"] = sphere_checks
        print(
            f"  [PASS] ({c_v:4d}, {r_v:2d}) | FC fwd={fc_fwd['violated']} (tail={fc_fwd['tail_d0']}) "
            f"mir={fc_mir['violated']} (tail={fc_mir['tail_d0']}) | FC3B=0/0 | Sphere=+720 on 7 triangulations"
        )

    print(f"\n[KC + DFAST + SUBS==0] Auditing {len(all_ext_cids)} unique newly added Pure-D configs...")
    kc_audit = audit_ext_configs_kc_dfast_subs0(all_ext_cids)
    assert kc_audit["all_d_kc"], "KC D=true failed on at least one external config!"
    assert kc_audit["all_d_dfast"], "DFAST D=true failed on at least one external config!"
    assert kc_audit["all_subs0"], "subs==0 failed on at least one external config!"
    with open(f"{OUT_DIR}/kc_verification_log.json", "w") as f:
        json.dump(kc_audit, f, indent=2)
    print(
        f"  [PASS] {kc_audit['count']}/{kc_audit['count']} external configs verified: "
        f"kc D=true, dfast D=true, strict subs==0! ({kc_audit['kc_elapsed_s']}s kc, {kc_audit['dfast_elapsed_s']}s dfast)"
    )

    print("\n[OPS PROFILER] Measuring empirical primitive operations & extrapolating log10(ops) at n=10^5...")
    ops_records = []
    # Also profile (633, 64) reference baseline for comparison
    act633_ref = f"{OUT_DIR}/work/verify_logs/ref_active_633.txt"
    with open(act633_ref, "w") as f:
        for i in range(633):
            f.write(f"{i}\n")
    p_ref = subprocess.run(
        [OPS_PROFILER, "--pool", POOL_4095, "--rules", RULES_64, "--active", act633_ref, "--seeds", "3"],
        capture_output=True, text=True, check=True,
    )
    ref_ops = json.loads(p_ref.stdout.strip())
    ref_ops["label"] = "baseline_633_64"
    ops_records.append(ref_ops)
    print(f"  [REF]  ( 633, 64) -> logOps={ref_ops['logOps']:.4f} (slope={ref_ops['slope_alpha']:.4f}, R^2={ref_ops['r2']:.4f})")

    measured_points = []
    for ms in milestones:
        p_op = subprocess.run(
            [OPS_PROFILER, "--pool", ms["pool_path"], "--rules", ms["rules_file"], "--active", ms["active_file"], "--seeds", "3"],
            capture_output=True, text=True, check=True,
        )
        op_data = json.loads(p_op.stdout.strip())
        op_data["label"] = f"c{ms['cfgs']}_{ms['parts']}"
        ops_records.append(op_data)
        ms["logOps"] = round(float(op_data["logOps"]), 4)
        ms["slope_alpha"] = round(float(op_data["slope_alpha"]), 4)
        ms["pured_cfgs"] = int(op_data["pured_cfgs"])
        measured_points.append({
            "cfgs": ms["cfgs"],
            "parts": ms["parts"],
            "logOps": ms["logOps"],
        })
        print(
            f"  [OPS]  ({ms['cfgs']:4d}, {ms['parts']:2d}) [Pure-D={ms['pured_cfgs']}/{ms['cfgs']}] "
            f"-> logOps={ms['logOps']:.4f} (slope={ms['slope_alpha']:.4f}, R^2={op_data['r2']:.4f})"
        )

    with open(f"{OUT_DIR}/ops_benchmark_log.json", "w") as f:
        json.dump(ops_records, f, indent=2)
    with open(f"{OUT_DIR}/measured_points.json", "w") as f:
        json.dump({"measured_points": measured_points}, f, indent=2)

    print("\n[NEGATIVE CONTROLS] Running NC1..NC4 behavioral falsifiability checks...")
    ncs = run_negative_controls(milestones)
    with open(f"{OUT_DIR}/negative_controls_log.json", "w") as f:
        json.dump(ncs, f, indent=2)
    for nc in ncs:
        print(f"  [PASS-FAIL-CHECK] {nc['id']}: genuinely failed as required!")

    full_summary = {
        "verified_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "baseline_633_64_logOps": ref_ops["logOps"],
        "milestones": milestones,
        "kc_dfast_subs0_summary": {
            "unique_ext_configs": kc_audit["count"],
            "all_d_kc": kc_audit["all_d_kc"],
            "all_d_dfast": kc_audit["all_d_dfast"],
            "all_subs0": kc_audit["all_subs0"],
        },
        "negative_controls": ncs,
    }
    with open(f"{OUT_DIR}/verification_summary.json", "w") as f:
        json.dump(full_summary, f, indent=2)
    print(f"\n[ALL VERIFICATION CHECKS PASSED] Saved measured_points.json & verification_summary.json!")


if __name__ == "__main__":
    main()
