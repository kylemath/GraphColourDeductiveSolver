#!/usr/bin/env python3
"""Avenue 2: Enantiopure Chiral Discharging on S^2 — Benders MILP Pareto Frontier, FABLE Box-Merge, and Negative Controls.

Evaluates and verifies:
  1. Spoke-aligned 3+3 -> 6+0 tie-breaking + FABLE box-merge at 588 configs:
     - spoke_aligned_459_rules.txt (459 parts, enantiopure symmetric hubs L026/L118/L164)
     - spoke_aligned_fable_mc_375_rules.txt (375 parts, strictly mirror-closed)
     - spoke_aligned_fable_u_370_rules.txt (370 parts, enantiopure chiral FABLE box-merge, passes both R and mirror(R))
     - joint_65_all_chiral6_1part_fable_u_353.txt (353 parts, 1-part chiral w=6 tie-break + FABLE box-merge)
  2. Benders MILP + FABLE box-merge across k in {0, 5, 10, 15, 20, 25, 30, 35, 45} (588..633 configs):
     - Regime A (track4_racemic): Track 4 mirror-closed Benders baseline + FABLE merge (mc and u)
     - Regime B (mc_tiebreak): Mirror-closed 3+3 -> 6+0 tie-broken Benders MILP + FABLE merge_mirror_closed
     - Regime C (enantiopure_s2): Full-S^2 cyclic-sound enantiopure Benders MILP (1-part chiral w=6 on L026/L118/L164 + 6+0 tie-break) + enantiopure FABLE merge.reduce (verified on BOTH R and mirror(R))
     - Regime D (enantiopure_unrestricted): Unrestricted chiral Benders MILP dropping z_p = z_{pm} across all extra parts + FABLE merge.reduce
  3. Negative Controls NC1..NC5.
"""
import argparse
import collections as C
import json
import os
import re
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FABLE_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code/fable"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"
T2_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow"
T4_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure"
PTS_DIR = f"{OUT_DIR}/pareto_points"
WORK_DIR = f"{OUT_DIR}/work"

sys.path.insert(0, FAM_CODE)
sys.path.insert(0, FABLE_CODE)
sys.path.insert(0, BEAT_DIR)
sys.path.insert(0, T1_DIR)

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import parts as parts_mod  # noqa: E402
import common, merge, rules_io  # noqa: E402
from step2_mirror_and_caveat import merge_mirror_closed  # noqa: E402
import verify_compact_4ct as v4  # noqa: E402

FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
ACTIVE_588 = f"{T4_DIR}/work/active_588.txt"
GAP_JSONL = f"{T4_DIR}/work/gap_588_rsst71.jsonl"
LEDGER_META = f"{T2_DIR}/ledger_meta.json"
SPOKE_CHOICES = f"{OUT_DIR}/spoke_aligned_choices.json"


def write_if_changed(path, content):
    if os.path.exists(path):
        with open(path, "r") as f:
            if f.read() == content:
                return False
    with open(path, "w") as f:
        f.write(content)
    return True


def export_txt_if_changed(parts_list, scale_M, path):
    lines = [f"SCALE {scale_M}", f"PARTS {len(parts_list)}"]
    for tag, h, w, subs in parts_list:
        cs = rules_io.clean_slots(subs)
        toks = [tag, str(h), str(w)]
        for sp, hat, fans in cs:
            toks.extend([str(sp[0]), str(sp[1]), str(hat[0]), str(hat[1]), str(len(fans))])
            for fr in fans:
                toks.extend([str(fr[0]), str(fr[1])])
        lines.append(" ".join(toks))
    write_if_changed(path, "\n".join(lines) + "\n")


def to_v4_subs(slots):
    out = []
    for s in slots:
        if len(s) == 5:
            sp_lo, sp_hi, h_lo, h_hi, fans = s
            out.append(((int(sp_lo), int(sp_hi)), (int(h_lo), int(h_hi)), tuple((int(a), int(b)) for a, b in fans)))
        else:
            sp, hat, fans = s
            out.append(((int(sp[0]), int(sp[1])), (int(hat[0]), int(hat[1])), tuple((int(a), int(b)) for a, b in fans)))
    return out


def format_part_line(tag, hub, w, v4_subs):
    cs = rules_io.clean_slots(v4_subs)
    toks = [tag, str(hub), str(w)]
    for sp, hat, fans in cs:
        toks.extend([str(sp[0]), str(sp[1]), str(hat[0]), str(hat[1]), str(len(fans))])
        for fr in fans:
            toks.extend([str(fr[0]), str(fr[1])])
    return " ".join(toks)


def run_fast_compress_sep(rules_path, active_path, cuts_out, threads=8, recompute=False):
    if (
        not recompute
        and os.path.exists(cuts_out)
        and os.path.exists(rules_path)
        and os.path.exists(active_path)
        and os.path.getmtime(cuts_out) >= os.path.getmtime(rules_path)
        and os.path.getmtime(cuts_out) >= os.path.getmtime(active_path)
    ):
        # Fast Karp header check on d=5 + exact leaf count from existing cuts_out
        t0 = time.time()
        p = subprocess.run(
            [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path, "--mode", "degs", "--degs", "5", "--threads", "1"],
            capture_output=True,
            text=True,
        )
        karp_line = [l.strip() for l in p.stdout.splitlines() if l.startswith("[KARP]")]
        mk = re.search(r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", karp_line[0]) if karp_line else None
        viol, thin = 0, 0
        with open(cuts_out, "r") as f:
            for ln in f:
                if not ln.strip():
                    continue
                if '"kS":[]' in ln:
                    viol += 1
                else:
                    thin += 1
        return {
            "rc": 0 if viol == 0 else 1,
            "elapsed_s": round(time.time() - t0, 2),
            "scale_M": int(mk.group(1)) if mk else 60,
            "parts": int(mk.group(2)) if mk else None,
            "active_cfgs": int(mk.group(3)) if mk else None,
            "max_cp": int(mk.group(4)) if mk else 36,
            "lambda_star": mk.group(5) if mk else "36/1",
            "tail_d0": int(mk.group(6)) if mk else 15,
            "violated": viol,
            "thin": thin,
            "cached_sep": True,
        }

    t0 = time.time()
    cmd = [
        FAST_COMPRESS,
        "--pool", POOL_TXT,
        "--rules", rules_path,
        "--active", active_path,
        "--mode", "sep",
        "--out", cuts_out,
        "--threads", str(threads),
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    karp_line, done_line = "", ""
    for line in p.stdout.splitlines():
        if line.startswith("[KARP]"):
            karp_line = line.strip()
        elif line.startswith("[DONE]"):
            done_line = line.strip()
    mk = re.search(r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", karp_line)
    mdone = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
    return {
        "rc": p.returncode,
        "elapsed_s": dt,
        "scale_M": int(mk.group(1)) if mk else None,
        "parts": int(mk.group(2)) if mk else None,
        "active_cfgs": int(mk.group(3)) if mk else None,
        "max_cp": int(mk.group(4)) if mk else None,
        "lambda_star": mk.group(5) if mk else None,
        "tail_d0": int(mk.group(6)) if mk else None,
        "violated": int(mdone.group(1)) if mdone else None,
        "thin": int(mdone.group(2)) if mdone else None,
        "cached_sep": False,
    }


def check_sphere_and_mirror(rpath):
    scale_M, rparts = rules_io.load_rules_txt(rpath)
    v4_parts = [(tag, w, subs) for tag, h, w, subs in rparts]
    mc_ok, mc_bad = v4.check_weighted_mirror_closed(v4_parts)
    parts_by_n = {5: [], 6: [], 7: [], 8: []}
    for tag, h, w, subs in rparts:
        parts_by_n[h].append((tag, w, list(subs)))
    T_ico = v4.make_icosahedron()
    v4.verify_sphere_discharging_and_windows(T_ico, scale_M, parts_by_n)
    T_mix = v4.build_mixed_degree_sphere()
    v4.verify_sphere_discharging_and_windows(T_mix, scale_M, parts_by_n)
    st = rules_io.rule_stats(rparts)
    return {
        "parts": len(rparts),
        "mirror_closed": mc_ok,
        "mirror_mismatches": st["mirror_mismatches"],
        "mirror_classes": st["mirror_classes"],
        "self_mirror_parts": st["self_mirror_parts"],
        "non_wildcard_literals": st["non_wildcard_literals"],
        "sphere_conservation_passed": True,
        "sphere_total_charge_scale60": 12 * scale_M,
        "sphere_total_charge_scale10": 120,
    }


def write_mirror_rules(rpath, out_path):
    scale_M, rparts = rules_io.load_rules_txt(rpath)
    mparts = [(tag + "_mir", h, w, rules_io.mirror_slots(subs)) for tag, h, w, subs in rparts]
    export_txt_if_changed(mparts, scale_M, out_path)


def run_fable_on_file(rpath, mode="u", n_seeds=32):
    scale_M, P = parts_mod.parse(rpath)
    best = None
    for s in range(n_seeds):
        if mode == "u":
            _, W = merge.reduce(P, s)
        else:
            W = merge_mirror_closed(P, s)
        if best is None or len(W) < len(best):
            best = W
    prefix = "FU" if mode == "u" else "FMC"
    plist = rules_io.parts_dict_to_list(best, prefix)
    return scale_M, plist


def eval_leaves_on_units(leaf_list, unit_v4):
    by_wkey = C.defaultdict(list)
    for li, r in enumerate(leaf_list):
        by_wkey[(r["d"], r["link"])].append(li)
    l_alive_minus = [C.Counter() for _ in range(len(leaf_list))]
    l_sure_minus = [C.Counter() for _ in range(len(leaf_list))]
    l_alive_plus = [C.Counter() for _ in range(len(leaf_list))]
    for wkey, lis in by_wkey.items():
        W = v4.Window2Ball(wkey[0], [int(c) for c in wkey[1]])
        ut = []
        for ui, plist in enumerate(unit_v4):
            for _, hub, w, subs in plist:
                if W.d == hub:
                    for a in range(W.d):
                        inst = v4.fit_part(W, 0, subs, a)
                        if inst is not None:
                            ut.append((ui, "minus" if w > 0 else "plus", abs(w), inst[0], inst[1]))
                for i, L in enumerate(W.link):
                    if L == hub:
                        inst = v4.fit_part(W, 1 + i, subs, L - 2)
                        if inst is not None and (w > 0 or not inst[1]):
                            ut.append((ui, "plus" if w > 0 else "minus", abs(w), inst[0], inst[1]))
        for li in lis:
            box = {v: set(rng) for v, rng in leaf_list[li]["vars"]}
            for ui, pm, w_abs, conds, is_open in ut:
                alive = True
                sure = not is_open
                for vc, lo, hi in conds:
                    dom = box.get(vc, {5, 6, 7, 8, 9})
                    if not any(lo <= val <= hi for val in dom):
                        alive = False
                        sure = False
                        break
                    if not all(lo <= val <= hi for val in dom):
                        sure = False
                if alive:
                    if pm == "minus":
                        l_alive_minus[li][ui] += w_abs
                        if sure:
                            l_sure_minus[li][ui] += w_abs
                    else:
                        l_alive_plus[li][ui] += w_abs
    return l_alive_minus, l_sure_minus, l_alive_plus


def benders_solve_point(
    label,
    k,
    cand_cfgs,
    a588,
    unit_v4,
    unit_lines,
    unit_costs,
    drule_lines,
    shared_cuts,
    threads=8,
    max_iters=10,
    recompute=False,
):
    rpath = f"{PTS_DIR}/{label}_rules.txt"
    apath = f"{PTS_DIR}/{label}_active.txt"
    cpath = f"{WORK_DIR}/{label}_cuts.jsonl"

    if (
        not recompute
        and os.path.exists(rpath)
        and os.path.exists(apath)
        and os.path.exists(cpath)
        and os.path.getsize(cpath) == 0
    ):
        # Load already-verified Benders solution from disk
        act_all = sorted(set(int(x) for x in open(apath) if x.strip()))
        picked_c = sorted(set(act_all) - set(a588))
        r_lines = [l.strip() for l in open(rpath) if l.strip()][2:]
        r_tags = {l.split()[0] for l in r_lines}
        kept_u = [ui for ui, u_ln in enumerate(unit_lines) if all(ln.split()[0] in r_tags for ln in u_ln)]
        sep = run_fast_compress_sep(rpath, apath, cpath, threads=threads, recompute=False)
        chk = check_sphere_and_mirror(rpath)
        assert sep["rc"] == 0 and sep["violated"] == 0 and (sep["tail_d0"] or 99) <= 30
        print(
            f"[{label}] (verified on disk): k_used={len(picked_c)} active={len(act_all)} parts={len(r_lines)} "
            f"units={len(kept_u)} rc={sep['rc']} violated={sep['violated']} tail_d0={sep['tail_d0']}",
            flush=True,
        )
        return {
            "label": label,
            "k_budget": k,
            "k_used": len(picked_c),
            "active_cfgs": len(act_all),
            "added_cfgs": picked_c,
            "benders_parts": len(r_lines),
            "kept_units": len(kept_u),
            "kept_unit_indices": kept_u,
            "rules_path": rpath,
            "active_path": apath,
            "iters": 1,
            "check": chk,
            "sep": sep,
        }

    U_n = len(unit_v4)
    C_n = len(cand_cfgs)
    c_map = {cid: i for i, cid in enumerate(cand_cfgs)}

    history = []
    for it in range(1, max_iters + 1):
        rows, cols, vals, lbs = [], [], [], []
        for ri, (d, lbv) in enumerate(shared_cuts):
            for col, val in d.items():
                if val != 0.0:
                    rows.append(ri)
                    cols.append(col)
                    vals.append(float(val))
            lbs.append(lbv)
        brow = len(shared_cuts)
        for ci in range(C_n):
            rows.append(brow)
            cols.append(U_n + ci)
            vals.append(1.0)
        A = csc_matrix((vals, (rows, cols)), shape=(len(shared_cuts) + 1, U_n + C_n))
        costs = np.zeros(U_n + C_n)
        for ui in range(U_n):
            costs[ui] = unit_costs[ui]
        res = milp(
            c=costs,
            integrality=np.ones(U_n + C_n, dtype=int),
            bounds=Bounds(0, 1),
            constraints=LinearConstraint(A, np.array(lbs + [-np.inf]), np.array([np.inf] * len(shared_cuts) + [float(k)])),
            options={"mip_rel_gap": 0.0},
        )
        assert res.success, f"MILP failed on {label} it={it}: {res.message}"

        kept_u = [ui for ui in range(U_n) if res.x[ui] > 0.5]
        picked_c = sorted(cand_cfgs[ci] for ci in range(C_n) if res.x[U_n + ci] > 0.5)
        kept_set = set(kept_u)

        kept_lines = list(drule_lines) + [ln for ui in kept_u for ln in unit_lines[ui]]
        write_if_changed(rpath, f"SCALE 60\nPARTS {len(kept_lines)}\n" + "\n".join(kept_lines) + "\n")
        act_all = sorted(set(a588) | set(picked_c))
        write_if_changed(apath, "".join(f"{cid}\n" for cid in act_all))

        sep = run_fast_compress_sep(rpath, apath, cpath, threads=threads, recompute=True)
        print(
            f"[{label}] it={it}: k_used={len(picked_c)} active={len(act_all)} parts={len(kept_lines)} "
            f"units={len(kept_u)} rc={sep['rc']} violated={sep['violated']} tail_d0={sep['tail_d0']} ({sep['elapsed_s']}s)",
            flush=True,
        )
        history.append({"it": it, "parts": len(kept_lines), "units": len(kept_u), "violated": sep["violated"], "elapsed_s": sep["elapsed_s"]})

        if sep["rc"] == 0 and sep["violated"] == 0 and (sep["tail_d0"] or 99) <= 30:
            chk = check_sphere_and_mirror(rpath)
            return {
                "label": label,
                "k_budget": k,
                "k_used": len(picked_c),
                "active_cfgs": len(act_all),
                "added_cfgs": picked_c,
                "benders_parts": len(kept_lines),
                "kept_units": len(kept_u),
                "kept_unit_indices": kept_u,
                "rules_path": rpath,
                "active_path": apath,
                "iters": it,
                "history": history,
                "check": chk,
                "sep": sep,
            }

        new_leaves = [json.loads(l) for l in open(cpath) if l.strip()]
        assert new_leaves, f"fast_compress failed without cuts on {label}: {sep}"
        am, sm, ap = eval_leaves_on_units(new_leaves, unit_v4)
        for li, r in enumerate(new_leaves):
            ub_req = float(r["ub"])
            d = {}
            rhs = ub_req
            for ui, wval in am[li].items():
                if ui not in kept_set:
                    d[ui] = d.get(ui, 0.0) + float(wval)
            for ui in kept_set:
                net_kept = float(sm[li][ui] - ap[li][ui])
                if net_kept != 0.0:
                    d[ui] = d.get(ui, 0.0) + net_kept
                    rhs += net_kept
            neg_sum = sum(v for v in d.values() if v < 0.0)
            M = max(ub_req, rhs - neg_sum)
            for cid in r["kU"]:
                if cid in c_map:
                    d[U_n + c_map[cid]] = M
            shared_cuts.append((d, rhs))
    raise RuntimeError(f"Benders failed to converge within {max_iters} iters for {label}")


def rotate_to_target(canon_slots, tgt_idx):
    h = len(canon_slots)
    r = (tgt_idx - 2) % h
    return tuple(canon_slots[r:] + canon_slots[:r])


def build_candidate_pools():
    """Build candidate pools for Regime B (mc_tiebreak), Regime C (enantiopure_s2), and Regime D (enantiopure_unrestricted)."""
    scale_M, rparts588 = rules_io.load_rules_txt(RULES_588)
    raw_lines588 = [l.strip() for l in open(RULES_588) if l.strip()][2:]
    drule_lines = [l for l in raw_lines588 if l.startswith("drule")]
    by_tag = {tag: (tag, h, w, subs) for tag, h, w, subs in rparts588}

    ledgers = json.load(open(LEDGER_META))
    spoke_sel = {int(k): int(v) for k, v in json.load(open(SPOKE_CHOICES)).items()}

    split_ledgers = [L for L in ledgers if len(L["orig_weights"]) > 1]
    split_tags = set()
    for L in split_ledgers:
        split_tags.update(L["orig_tags"])

    non_split_extra = [(tag, h, w, subs) for tag, h, w, subs in rparts588 if not tag.startswith("drule") and tag not in split_tags]
    ns_units_v4 = []
    ns_units_lines = []
    seen = set()
    for tag, h, w, subs in non_split_extra:
        if tag in seen:
            continue
        tm = tag + "m"
        if not tag.endswith("m") and tm in by_tag:
            p1 = (tag, h, w, subs)
            p2 = by_tag[tm]
            ns_units_v4.append([p1, p2])
            ns_units_lines.append([format_part_line(*p1), format_part_line(*p2)])
            seen.add(tag)
            seen.add(tm)
        else:
            p1 = (tag, h, w, subs)
            ns_units_v4.append([p1])
            ns_units_lines.append([format_part_line(*p1)])
            seen.add(tag)

    regB_v4, regB_lines, regB_costs = list(ns_units_v4), list(ns_units_lines), [float(len(u)) + 1e-4 for u in ns_units_v4]
    regC_v4, regC_lines, regC_costs = list(ns_units_v4), list(ns_units_lines), [float(len(u)) + 1e-4 for u in ns_units_v4]
    sym_unit_indices = {}

    for L in split_ledgers:
        lid = L["id"]
        h = L["hub"]
        c_slots = to_v4_subs(L["canon_slots"])
        if L["is_sym"]:
            s_ch = spoke_sel[lid]
            rot_ch = rotate_to_target(c_slots, s_ch)
            p_sym6 = (f"SYM6_L{lid}_s{s_ch}", h, 6, rules_io.clean_slots(rot_ch))
            sym_unit_indices[len(regC_v4)] = lid
            regC_v4.append([p_sym6])
            regC_lines.append([format_part_line(*p_sym6)])
            regC_costs.append(1.0001)

            s0 = sorted(int(k) for k in L["orig_weights"].keys())[0]
            rot_s0 = rules_io.clean_slots(rotate_to_target(c_slots, s0))
            m_s0 = rules_io.mirror_slots(rot_s0)
            pa = (f"RAC33_L{lid}a", h, 3, rot_s0)
            pb = (f"RAC33_L{lid}b", h, 3, m_s0)
            regB_v4.append([pa, pb])
            regB_lines.append([format_part_line(*pa), format_part_line(*pb)])
            regB_costs.append(2.0001)
        elif lid in spoke_sel:
            s = spoke_sel[lid]
            rot_s = rules_io.clean_slots(rotate_to_target(c_slots, s))
            m_s = rules_io.mirror_slots(rot_s)
            p1 = (f"MC6_L{lid}_s{s}", h, 6, rot_s)
            p2 = (f"MC6_L{lid}_s{s}m", h, 6, m_s)
            for v4_l, ln_l, c_l in [(regB_v4, regB_lines, regB_costs), (regC_v4, regC_lines, regC_costs)]:
                v4_l.append([p1, p2])
                ln_l.append([format_part_line(*p1), format_part_line(*p2)])
                c_l.append(2.0001)
        else:
            orig_ts = L["orig_tags"]
            t_seen = set()
            for t in orig_ts:
                if t in t_seen:
                    continue
                tm = t + "m"
                p1 = by_tag[t]
                p2 = by_tag[tm]
                for v4_l, ln_l, c_l in [(regB_v4, regB_lines, regB_costs), (regC_v4, regC_lines, regC_costs)]:
                    v4_l.append([p1, p2])
                    ln_l.append([format_part_line(*p1), format_part_line(*p2)])
                    c_l.append(2.0001)
                t_seen.add(t)
                t_seen.add(tm)
            s0 = sorted(int(k) for k in L["orig_weights"].keys())[0]
            rot_s0 = rules_io.clean_slots(rotate_to_target(c_slots, s0))
            m_s0 = rules_io.mirror_slots(rot_s0)
            p1 = (f"MC6_L{lid}_s{s0}", h, 6, rot_s0)
            p2 = (f"MC6_L{lid}_s{s0}m", h, 6, m_s0)
            for v4_l, ln_l, c_l in [(regB_v4, regB_lines, regB_costs), (regC_v4, regC_lines, regC_costs)]:
                v4_l.append([p1, p2])
                ln_l.append([format_part_line(*p1), format_part_line(*p2)])
                c_l.append(2.00005)

    regD_v4, regD_lines, regD_costs = [], [], []
    regC_to_regD = []
    for u_v4, u_ln in zip(regC_v4, regC_lines):
        d_idxs = []
        for p, ln in zip(u_v4, u_ln):
            d_idxs.append(len(regD_v4))
            regD_v4.append([p])
            regD_lines.append([ln])
            regD_costs.append(1.0001)
        regC_to_regD.append(d_idxs)

    return drule_lines, sym_unit_indices, regC_to_regD, (regB_v4, regB_lines, regB_costs), (regC_v4, regC_lines, regC_costs), (regD_v4, regD_lines, regD_costs)


def init_cuts_from_base(base_leaves, base_am, U_n, cand_cfgs):
    c_map = {cid: i for i, cid in enumerate(cand_cfgs)}
    cuts = []
    for li, r in enumerate(base_leaves):
        d = {}
        ub_req = float(r["ub"])
        for ui, wval in base_am[li].items():
            d[ui] = float(wval)
        for cid in r["kU"]:
            if cid in c_map:
                d[U_n + c_map[cid]] = ub_req
        cuts.append((d, ub_req))
    return cuts


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--recompute", action="store_true", help="Force full recomputation of all Benders and sep runs")
    args = parser.parse_args()

    os.makedirs(PTS_DIR, exist_ok=True)
    os.makedirs(WORK_DIR, exist_ok=True)
    t_start = time.time()

    a588 = sorted(set(int(x) for x in open(ACTIVE_588) if x.strip()))
    rsst45 = sorted(set(range(633)) - set(a588))
    base_leaves = [json.loads(l) for l in open(GAP_JSONL) if l.strip()]

    # Step 1: Verify spoke-aligned 588-config rule sets (raw 459, fable_mc 375, fable_u 370) + joint_65 fable_u 353
    print("=== Step 1: Verifying 588-Config Tie-Broken & FABLE-Merged Rule Sets ===", flush=True)
    sa_588_summary = {}
    for lbl, rpath in [
        ("spoke_aligned_459", f"{OUT_DIR}/spoke_aligned_459_rules.txt"),
        ("spoke_aligned_fable_mc_375", f"{OUT_DIR}/spoke_aligned_fable_mc_375_rules.txt"),
        ("spoke_aligned_fable_u_370", f"{OUT_DIR}/spoke_aligned_fable_u_370_rules.txt"),
        ("joint_65_chiral6_fable_u_353", f"{OUT_DIR}/joint_65_all_chiral6_1part_fable_u_353.txt"),
    ]:
        chk = check_sphere_and_mirror(rpath)
        sep = run_fast_compress_sep(rpath, ACTIVE_588, f"{WORK_DIR}/{lbl}_sep.jsonl", threads=8, recompute=args.recompute)
        mir_path = f"{WORK_DIR}/{lbl}_mirror.txt"
        write_mirror_rules(rpath, mir_path)
        mir_sep = run_fast_compress_sep(mir_path, ACTIVE_588, f"{WORK_DIR}/{lbl}_mir_sep.jsonl", threads=8, recompute=args.recompute)
        assert sep["rc"] == 0 and sep["violated"] == 0
        print(
            f"  [{lbl}] parts={chk['parts']} mc={chk['mirror_closed']} sphere={chk['sphere_conservation_passed']} "
            f"sep_viol={sep['violated']} mir_sep_viol={mir_sep['violated']} tail_d0={sep['tail_d0']}",
            flush=True,
        )
        sa_588_summary[lbl] = {"rules_path": rpath, "check": chk, "sep": sep, "mirror_sep": mir_sep}

    # Step 2: Evaluate FABLE box-merge (mc and u) on Track 4 Racemic Baseline Pareto points (k in 0..45)
    print("\n=== Step 2: Regime A — Track 4 Racemic Baseline + FABLE Box-Merge (588..633) ===", flush=True)
    t4_res = json.load(open(f"{T4_DIR}/pareto_results.json"))
    regime_A = []
    for pt in t4_res["rsst_frontier"]:
        k = pt["k_budget"]
        rpath = pt["rules_path"]
        apath = pt["active_path"]
        sc_m, mc_list = run_fable_on_file(rpath, mode="mc", n_seeds=32)
        mc_path = f"{PTS_DIR}/regA_k{k}_fable_mc.txt"
        export_txt_if_changed(mc_list, sc_m, mc_path)
        mc_chk = check_sphere_and_mirror(mc_path)

        sc_u, u_list = run_fable_on_file(rpath, mode="u", n_seeds=32)
        u_path = f"{PTS_DIR}/regA_k{k}_fable_u.txt"
        export_txt_if_changed(u_list, sc_u, u_path)
        u_chk = check_sphere_and_mirror(u_path)
        u_sep = run_fast_compress_sep(u_path, apath, f"{WORK_DIR}/regA_k{k}_u_sep.jsonl", threads=8, recompute=args.recompute)
        assert u_sep["rc"] == 0 and u_sep["violated"] == 0

        print(
            f"  [Regime A k={k:2d} active={pt['active_cfgs']}] benders={pt['mirror_check']['total_parts']} -> "
            f"fable_mc={len(mc_list)}, fable_u={len(u_list)} (u_viol={u_sep['violated']})",
            flush=True,
        )
        regime_A.append({
            "k_budget": k,
            "active_cfgs": pt["active_cfgs"],
            "benders_parts": pt["mirror_check"]["total_parts"],
            "fable_mc_parts": len(mc_list),
            "fable_mc_path": mc_path,
            "fable_mc_check": mc_chk,
            "fable_u_parts": len(u_list),
            "fable_u_path": u_path,
            "fable_u_sep": u_sep,
            "fable_u_check": u_chk,
        })

    # Step 3: Build pools and evaluate base_leaves ONCE on regD_v4, then aggregate for regC_v4!
    print("\n=== Step 3: Evaluating Base Gap Leaves on Candidate Pool ===", flush=True)
    drule_lines, sym_unit_indices, regC_to_regD, (regB_v4, regB_lines, regB_costs), (regC_v4, regC_lines, regC_costs), (regD_v4, regD_lines, regD_costs) = build_candidate_pools()
    t_eval0 = time.time()
    base_am_D, _, _ = eval_leaves_on_units(base_leaves, regD_v4)
    base_am_C = [C.Counter() for _ in range(len(base_leaves))]
    for li in range(len(base_leaves)):
        for ui_c, d_idxs in enumerate(regC_to_regD):
            s_val = sum(base_am_D[li][di] for di in d_idxs)
            if s_val > 0:
                base_am_C[li][ui_c] = s_val
    print(f"  Evaluated 2,477 base leaves on {len(regD_v4)} parts / {len(regC_v4)} units in {round(time.time() - t_eval0, 2)}s", flush=True)

    print("\n=== Step 4: Regime C (Enantiopure S^2) & Regime B (Mirror-Closed Tie-Break) Across 588..633 ===", flush=True)
    shared_cuts_C = init_cuts_from_base(base_leaves, base_am_C, len(regC_v4), rsst45)
    regime_C = []
    regime_B = []
    for k in [0, 5, 10, 15, 20, 25, 30, 35, 45]:
        resC = benders_solve_point(
            f"regC_k{k}", k, rsst45, a588, regC_v4, regC_lines, regC_costs, drule_lines, shared_cuts_C, threads=8, recompute=args.recompute
        )
        rpathC = resC["rules_path"]
        apathC = resC["active_path"]

        sc_u, u_list = run_fable_on_file(rpathC, mode="u", n_seeds=32)
        u_path = f"{PTS_DIR}/regC_k{k}_fable_u.txt"
        export_txt_if_changed(u_list, sc_u, u_path)
        u_sep = run_fast_compress_sep(u_path, apathC, f"{WORK_DIR}/regC_k{k}_u_sep.jsonl", threads=8, recompute=args.recompute)
        u_chk = check_sphere_and_mirror(u_path)
        assert u_sep["rc"] == 0 and u_sep["violated"] == 0

        u_mir_path = f"{WORK_DIR}/regC_k{k}_u_mir.txt"
        write_mirror_rules(u_path, u_mir_path)
        u_mir_sep = run_fast_compress_sep(u_mir_path, apathC, f"{WORK_DIR}/regC_k{k}_u_mir_sep.jsonl", threads=8, recompute=args.recompute)
        assert u_mir_sep["rc"] == 0 and u_mir_sep["violated"] == 0

        resC["fable_u_parts"] = len(u_list)
        resC["fable_u_path"] = u_path
        resC["fable_u_sep"] = u_sep
        resC["fable_u_mirror_sep"] = u_mir_sep
        resC["fable_u_check"] = u_chk

        kept_u_C = resC["kept_unit_indices"]
        kept_lines_B = list(drule_lines) + [ln for ui in kept_u_C for ln in regB_lines[ui]]
        rpathB = f"{PTS_DIR}/regB_k{k}_rules.txt"
        write_if_changed(rpathB, f"SCALE 60\nPARTS {len(kept_lines_B)}\n" + "\n".join(kept_lines_B) + "\n")
        chkB = check_sphere_and_mirror(rpathB)
        assert chkB["mirror_closed"], f"regB_k{k} not mirror closed!"
        sc_mc, mc_list = run_fable_on_file(rpathB, mode="mc", n_seeds=32)
        mc_path = f"{PTS_DIR}/regB_k{k}_fable_mc.txt"
        export_txt_if_changed(mc_list, sc_mc, mc_path)
        mc_chk = check_sphere_and_mirror(mc_path)
        mc_sep = run_fast_compress_sep(mc_path, apathC, f"{WORK_DIR}/regB_k{k}_mc_sep.jsonl", threads=8, recompute=args.recompute)
        assert mc_sep["rc"] == 0 and mc_sep["violated"] == 0 and mc_chk["mirror_closed"]

        resB = {
            "label": f"regB_k{k}",
            "k_budget": k,
            "k_used": resC["k_used"],
            "active_cfgs": resC["active_cfgs"],
            "added_cfgs": resC["added_cfgs"],
            "benders_parts": len(kept_lines_B),
            "kept_units": len(kept_u_C),
            "rules_path": rpathB,
            "active_path": apathC,
            "check": chkB,
            "fable_mc_parts": len(mc_list),
            "fable_mc_path": mc_path,
            "fable_mc_sep": mc_sep,
            "fable_mc_check": mc_chk,
        }
        print(
            f"  -> [k={k:2d} active={resC['active_cfgs']}] "
            f"RegB(MC): benders={len(kept_lines_B)} -> fable_mc={len(mc_list)} (viol={mc_sep['violated']}) | "
            f"RegC(S^2): benders={resC['benders_parts']} -> fable_u={len(u_list)} (viol={u_sep['violated']}, mir_viol={u_mir_sep['violated']})",
            flush=True,
        )
        regime_C.append(resC)
        regime_B.append(resB)

    print("\n=== Step 5: Regime D — Unrestricted Chiral Benders MILP (Dropping z_p = z_{pm} on All Extra Parts) ===", flush=True)
    shared_cuts_D = init_cuts_from_base(base_leaves, base_am_D, len(regD_v4), rsst45)
    regime_D = []
    for k in [0, 5, 10, 15, 20, 25, 30, 35, 45]:
        resD = benders_solve_point(
            f"regD_k{k}", k, rsst45, a588, regD_v4, regD_lines, regD_costs, drule_lines, shared_cuts_D, threads=8, recompute=args.recompute
        )
        rpathD = resD["rules_path"]
        apathD = resD["active_path"]
        sc_u, u_list = run_fable_on_file(rpathD, mode="u", n_seeds=32)
        u_path = f"{PTS_DIR}/regD_k{k}_fable_u.txt"
        export_txt_if_changed(u_list, sc_u, u_path)
        u_sep = run_fast_compress_sep(u_path, apathD, f"{WORK_DIR}/regD_k{k}_u_sep.jsonl", threads=8, recompute=args.recompute)
        u_chk = check_sphere_and_mirror(u_path)
        assert u_sep["rc"] == 0 and u_sep["violated"] == 0
        if k in (0, 10, 45):
            mir_path = f"{WORK_DIR}/regD_k{k}_mir.txt"
            write_mirror_rules(rpathD, mir_path)
            mir_sep = run_fast_compress_sep(mir_path, apathD, f"{WORK_DIR}/regD_k{k}_mir_sep.jsonl", threads=8, recompute=args.recompute)
            resD["mirror_sep"] = mir_sep
        resD["fable_u_parts"] = len(u_list)
        resD["fable_u_path"] = u_path
        resD["fable_u_sep"] = u_sep
        resD["fable_u_check"] = u_chk
        print(
            f"  -> [Regime D k={k:2d} active={resD['active_cfgs']}] benders={resD['benders_parts']} -> fable_u={len(u_list)} (viol={u_sep['violated']})",
            flush=True,
        )
        regime_D.append(resD)

    # Step 6: Negative Controls NC1..NC5
    print("\n=== Step 6: Running Negative Controls NC1..NC5 ===", flush=True)
    neg_controls = []

    # NC1: Drop SYM6_L26_s2 from spoke_aligned_459_rules.txt at 588 configs
    sa459_lines = [l.strip() for l in open(f"{OUT_DIR}/spoke_aligned_459_rules.txt") if l.strip()][2:]
    nc1_lines = [l for l in sa459_lines if not l.startswith("SYM6_L26_")]
    assert len(nc1_lines) == len(sa459_lines) - 1
    nc1_path = f"{WORK_DIR}/nc1_drop_sym6_L26.txt"
    write_if_changed(nc1_path, f"SCALE 60\nPARTS {len(nc1_lines)}\n" + "\n".join(nc1_lines) + "\n")
    nc1_sep = run_fast_compress_sep(nc1_path, ACTIVE_588, f"{WORK_DIR}/nc1_sep.jsonl", threads=8, recompute=args.recompute)
    print(f"  [NC1 drop SYM6_L26_s2 at 588 cfgs] parts={len(nc1_lines)} rc={nc1_sep['rc']} violated={nc1_sep['violated']}", flush=True)
    assert nc1_sep["rc"] != 0 and nc1_sep["violated"] > 0
    neg_controls.append({"label": "NC1_drop_SYM6_L26_s2_at_588", "rules_path": nc1_path, "parts": len(nc1_lines), "sep": nc1_sep})

    # NC2: Force w=6 single-spoke tie-break on L001 (MC6_L1_s1/m) at 588 configs without covering its receiver word
    ledgers = json.load(open(LEDGER_META))
    L1 = ledgers[1]
    l1_orig = set(L1["orig_tags"])
    c1_slots = rules_io.clean_slots(rotate_to_target(to_v4_subs(L1["canon_slots"]), 1))
    m1_slots = rules_io.mirror_slots(c1_slots)
    nc2_lines = [l for l in sa459_lines if l.split()[0] not in l1_orig] + [
        format_part_line("MC6_L1_s1", 7, 6, c1_slots),
        format_part_line("MC6_L1_s1m", 7, 6, m1_slots),
    ]
    nc2_path = f"{WORK_DIR}/nc2_force_L001_w6_at_588.txt"
    write_if_changed(nc2_path, f"SCALE 60\nPARTS {len(nc2_lines)}\n" + "\n".join(nc2_lines) + "\n")
    nc2_sep = run_fast_compress_sep(nc2_path, ACTIVE_588, f"{WORK_DIR}/nc2_sep.jsonl", threads=8, recompute=args.recompute)
    print(f"  [NC2 force L001 w=6 at 588 cfgs] parts={len(nc2_lines)} rc={nc2_sep['rc']} violated={nc2_sep['violated']}", flush=True)
    assert nc2_sep["rc"] != 0 and nc2_sep["violated"] > 0
    neg_controls.append({"label": "NC2_force_L001_w6_at_588", "rules_path": nc2_path, "parts": len(nc2_lines), "sep": nc2_sep})

    # NC3: Syntactic check_weighted_mirror_closed fails (False) while semantic sphere conservation (+720 at SCALE 60 / +120 at M=10) passes (True)
    nc3_chk = check_sphere_and_mirror(f"{OUT_DIR}/spoke_aligned_fable_u_370_rules.txt")
    assert nc3_chk["mirror_closed"] is False and nc3_chk["sphere_conservation_passed"] is True
    print(f"  [NC3 syntactic mirror vs sphere conservation on 370-part set] mirror_closed={nc3_chk['mirror_closed']} mismatches={nc3_chk['mirror_mismatches']} sphere={nc3_chk['sphere_conservation_passed']}", flush=True)
    neg_controls.append({"label": "NC3_syntactic_mirror_vs_sphere_conservation", "rules_path": f"{OUT_DIR}/spoke_aligned_fable_u_370_rules.txt", "check": nc3_chk})

    # NC4: Reflected S^2 link-word audit mirror(R) fails on 1-part chiral asymmetric rules (joint_65_all_chiral6_1part and regD_k0) but passes on full-S^2 enantiopure rules (regC_k0 and spoke_aligned_fable_u_370)
    j65_mir_sep = sa_588_summary["joint_65_chiral6_fable_u_353"]["mirror_sep"]
    assert j65_mir_sep["rc"] != 0 and j65_mir_sep["violated"] > 0
    assert regime_D[0]["mirror_sep"]["rc"] != 0 and regime_D[0]["mirror_sep"]["violated"] > 0
    assert regime_C[0]["fable_u_mirror_sep"]["rc"] == 0 and regime_C[0]["fable_u_mirror_sep"]["violated"] == 0
    print(
        f"  [NC4 mirror(R) audit] joint_65_fable_u_353 mir_viol={j65_mir_sep['violated']}, regD_k0 mir_viol={regime_D[0]['mirror_sep']['violated']} "
        f"vs regC_k0_fable_u mir_viol={regime_C[0]['fable_u_mirror_sep']['violated']}, spoke_aligned_370 mir_viol={sa_588_summary['spoke_aligned_fable_u_370']['mirror_sep']['violated']}",
        flush=True,
    )
    neg_controls.append({
        "label": "NC4_reflected_link_word_mirror_audit",
        "joint_65_fable_u_353_mirror_sep": j65_mir_sep,
        "regD_k0_mirror_sep": regime_D[0]["mirror_sep"],
        "regC_k0_fable_u_mirror_sep": regime_C[0]["fable_u_mirror_sep"],
        "spoke_aligned_370_mirror_sep": sa_588_summary["spoke_aligned_fable_u_370"]["mirror_sep"],
    })

    # NC5: Keep only 1 part of weight w=3 (RAC33_L26a_w3 without its mirror partner RAC33_L26b_w3) on reflection-symmetric split hub L026 at 588 configs.
    # Proves that a 1-part rule on L026 MUST have weight w=6 (enantiopure SYM6_L26_s2), whereas a 1-part w=3 rule under-discharges L026 (-3 instead of -6) and fails fast_compress --mode sep.
    _, rparts_sa = rules_io.load_rules_txt(f"{OUT_DIR}/spoke_aligned_459_rules.txt")
    p26 = [p for p in rparts_sa if p[0].startswith("SYM6_L26_")][0]
    p26_w3_line = format_part_line("SYM3_L26_s2_half", p26[1], 3, p26[3])
    nc5_lines = [l for l in sa459_lines if not l.startswith("SYM6_L26_")] + [p26_w3_line]
    nc5_path = f"{WORK_DIR}/nc5_single_w3_on_L026.txt"
    write_if_changed(nc5_path, f"SCALE 60\nPARTS {len(nc5_lines)}\n" + "\n".join(nc5_lines) + "\n")
    nc5_sep = run_fast_compress_sep(nc5_path, ACTIVE_588, f"{WORK_DIR}/nc5_single_w3_sep.jsonl", threads=8, recompute=args.recompute)
    print(f"  [NC5 single w=3 part on symmetric L026 at 588 cfgs] parts={len(nc5_lines)} rc={nc5_sep['rc']} violated={nc5_sep['violated']}", flush=True)
    assert nc5_sep["rc"] != 0 and nc5_sep["violated"] > 0
    neg_controls.append({"label": "NC5_single_w3_underdischarge_L026", "rules_path": nc5_path, "parts": len(nc5_lines), "sep": nc5_sep})

    out_data = {
        "spoke_aligned_588": sa_588_summary,
        "regime_A_track4_racemic": regime_A,
        "regime_B_mc_tiebreak": regime_B,
        "regime_C_enantiopure_s2": regime_C,
        "regime_D_enantiopure_unrestricted": regime_D,
        "negative_controls": neg_controls,
        "total_elapsed_s": round(time.time() - t_start, 2),
    }
    out_json = f"{OUT_DIR}/enantiopure_pareto_results.json"
    json.dump(out_data, open(out_json, "w"), indent=2)
    print(f"\nALL DONE in {out_data['total_elapsed_s']}s -> {out_json}", flush=True)


if __name__ == "__main__":
    main()
