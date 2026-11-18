"""Step 3: Test coarsening the degree alphabet on the 41-position template
on the 588-config world using fast_compress (--mode sep, d=5..17 + Karp tail).

Tests:
1. Partition coarsenings of {5, 6, 7, 8, 9+} across all 40 slot positions
   (spokes, hats, fans), respecting Window::deg_info invariants on fans:
   - Baseline: {5}, {6}, {7}, {8}, {9+}
   - P_89 (4-atom / >=6,>=7,>=8 Boolean closure): {5}, {6}, {7}, {8,9+}
     tested in keep_f02, drop_fans, and disjoint-dedup variants
   - Other 4-atom contiguous partitions: P_78, P_67, P_56
   - 3-atom partitions: P_789 (>=6,>=7), P_67_89 (>=6,>=8), P_56_89 (>=7,>=8)
   - 2-atom partitions: P_ge6 (>=6), P_ge7 (>=7)
2. 2nd-ring-only coarsenings (hats + fans only, exact spokes preserved):
   - P_789_2nd, P_67_2nd, P_56_2nd, P_ge6_2nd, P_ge7_2nd
   - Single-threshold-only 2nd-ring (no exact =6, =7 on hats/fans)
3. Single-threshold-only across all 40 slots (no exact =6, =7, =8, =9+).
4. Spokes-only P_89 and negative controls confirming violated > 0.
"""
import argparse
import collections as C
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from common_rules import load_outside_588, mirror_slots, rng_str, FULL  # noqa: E402

BIN = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress"
POOL = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
ACTIVE_588 = os.path.join(HERE, "active_588.txt")
RULES_DIR = os.path.join(HERE, "coarsened_rules")
OUT_JSON = os.path.join(HERE, "step3_results.json")


def partition_map(blocks):
    """Map every interval [lo, hi] in {5..9} to its tightest block-union [lo', hi']."""
    blk_of = {}
    for b in blocks:
        b_lo, b_hi = min(b), max(b)
        for d in b:
            blk_of[d] = (b_lo, b_hi)

    def fn(lo, hi):
        if (lo, hi) == FULL:
            return FULL
        return (blk_of[lo][0], blk_of[hi][1])

    return fn


def single_thresh_map(choice_6="<=6", choice_7=">=7", choice_8=">=8"):
    """Map every interval [lo, hi] to a single-threshold interval from
    {*, =5 (<=5), <=6, <=7, <=8, >=6, >=7, >=8}.
    """
    c6 = (5, 6) if choice_6 == "<=6" else (6, 9)
    c7 = (7, 9) if choice_7 == ">=7" else (5, 7)
    c8 = (8, 9) if choice_8 == ">=8" else (5, 8)
    exact_map = {
        (5, 9): (5, 9),
        (5, 5): (5, 5),
        (5, 6): (5, 6),
        (5, 7): (5, 7),
        (5, 8): (5, 8),
        (6, 9): (6, 9),
        (7, 9): (7, 9),
        (8, 9): (8, 9),
        (9, 9): (8, 9),
        (6, 6): c6,
        (7, 7): c7,
        (8, 8): c8,
        (6, 7): (5, 9),
        (6, 8): (5, 9),
        (7, 8): (7, 9) if choice_7 == ">=7" else (5, 8),
    }
    return lambda lo, hi: exact_map[(lo, hi)]


def normalize_fans(fans):
    if not fans or all(f == FULL for f in fans):
        return ()
    return tuple(fans)


def coarsen_part_slots(slots, sp_fn, h_fn, f_fn, fan_89_mode="keep_f02", pos_mask=None):
    """Apply literal maps to slots while keeping fast_compress fan semantics sound.
    If pos_mask is given, pos_mask(layer, off) -> bool gates coarsening per position.
    """
    from common_rules import wrap_off, T_SLOT
    hdeg = len(slots)
    new_slots = []
    for j, (sp_lo, sp_hi, h_lo, h_hi, fans) in enumerate(slots):
        off = wrap_off(j - T_SLOT, hdeg)
        do_sp = True if pos_mask is None else pos_mask("s", off)
        do_h = True if pos_mask is None else pos_mask("h", off)
        do_f = True if pos_mask is None else pos_mask("f", off)
        nsp_lo, nsp_hi = sp_fn(sp_lo, sp_hi) if do_sp else (sp_lo, sp_hi)
        nh_lo, nh_hi = h_fn(h_lo, h_hi) if do_h else (h_lo, h_hi)
        if not fans or all(f == FULL for f in fans):
            nfans = fans if (sp_fn is h_fn is f_fn and pos_mask is None and fan_89_mode == "exact") else ()
        elif nsp_lo == nsp_hi:
            assert 6 <= nsp_lo <= 8, f"unexpected fans on spoke {(nsp_lo, nsp_hi)}"
            nfans = tuple(f_fn(f[0], f[1]) if do_f else f for f in fans)
            if fan_89_mode != "exact":
                nfans = normalize_fans(nfans)
        elif (nsp_lo, nsp_hi) == (8, 9):
            if fan_89_mode == "keep_f02":
                assert len(fans) == 3, f"expected 3 fans on spoke 8, got {fans}"
                f0 = f_fn(fans[0][0], fans[0][1]) if do_f else fans[0]
                f2 = f_fn(fans[2][0], fans[2][1]) if do_f else fans[2]
                nfans = normalize_fans([f0, FULL, f2])
            elif fan_89_mode == "drop_fans":
                nfans = ()
            else:
                raise ValueError(fan_89_mode)
        else:
            nfans = ()
        new_slots.append((nsp_lo, nsp_hi, nh_lo, nh_hi, nfans))
    return tuple(new_slots)


def norm_sig(p):
    """Canonical signature of a rule's box+weight for collision detection."""
    norm_s = tuple(
        (s[0], s[1], s[2], s[3], normalize_fans(s[4])) for s in p["slots"]
    )
    return (p["hub"], p["w"], norm_s)


def box_sig(p):
    """Canonical box signature ignoring weight."""
    norm_s = tuple(
        (s[0], s[1], s[2], s[3], normalize_fans(s[4])) for s in p["slots"]
    )
    return (p["hub"], norm_s)


def check_mirror_closure(parts):
    by_geom = C.Counter((p["hub"], p["w"], p["slots"]) for p in parts)
    for p in parts:
        ms = mirror_slots(p["slots"])
        k = (p["hub"], p["w"], ms)
        if by_geom[k] != by_geom[(p["hub"], p["w"], p["slots"])]:
            return False
    return True


def apply_scheme(parts, name, sp_fn, h_fn, f_fn, fan_89_mode="drop_fans", dedup_mode="none", pos_mask=None):
    out = []
    # Track original box identity to distinguish true original duplicates (drule1 / drule1#2)
    for p in parts:
        ns = coarsen_part_slots(p["slots"], sp_fn, h_fn, f_fn, fan_89_mode=fan_89_mode, pos_mask=pos_mask)
        out.append({
            "tag": p["tag"],
            "pre": p["pre"],
            "hub": p["hub"],
            "w": p["w"],
            "slots": ns,
            "orig_sig": norm_sig(p),
        })

    # Inspect collisions among rules with distinct orig_sig
    by_new = C.defaultdict(list)
    by_new_box = C.defaultdict(list)
    for q in out:
        nsig = norm_sig(q)
        by_new[nsig].append(q)
        by_new_box[box_sig(q)].append(q)

    same_w_diff_orig = 0
    diff_w_collisions = 0
    for nsig, grp in by_new.items():
        if len(set(x["orig_sig"] for x in grp)) > 1:
            same_w_diff_orig += 1
    for bsig, grp in by_new_box.items():
        if len(set(x["w"] for x in grp)) > 1:
            diff_w_collisions += 1

    if dedup_mode == "drop_new_dups":
        # Keep original multiplicity of each orig_sig, drop only newly colliding distinct orig_sigs
        kept = []
        chosen_orig_per_new = {}
        for q in out:
            nsig = norm_sig(q)
            osig = q["orig_sig"]
            if nsig not in chosen_orig_per_new:
                chosen_orig_per_new[nsig] = osig
                kept.append(q)
            elif chosen_orig_per_new[nsig] == osig:
                kept.append(q)
        final = kept
    elif dedup_mode == "none":
        final = out
    else:
        raise ValueError(dedup_mode)

    assert check_mirror_closure(final), f"Mirror closure failed for {name}!"

    # Alphabet and literal statistics
    used_intervals = C.Counter()
    nonwild_total = 0
    changed_rules = 0
    for p, q in zip(parts, out):
        if p["slots"] != q["slots"]:
            changed_rules += 1
    for q in final:
        for sp_lo, sp_hi, h_lo, h_hi, fans in q["slots"]:
            for lo, hi in [(sp_lo, sp_hi), (h_lo, h_hi)] + list(fans):
                s = rng_str(lo, hi)
                used_intervals[s] += 1
                if (lo, hi) != FULL:
                    nonwild_total += 1

    meta = {
        "name": name,
        "parts_in": len(parts),
        "parts_out": len(final),
        "changed_rules": changed_rules,
        "nonwild_literals": nonwild_total,
        "same_w_new_collisions": same_w_diff_orig,
        "diff_w_box_collisions": diff_w_collisions,
        "used_nonwild_intervals": dict(sorted((k, v) for k, v in used_intervals.items() if k != "*")),
        "mirror_closed": True,
    }
    return final, meta


def write_rule_file(parts, path):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write("SCALE 60\n")
        f.write(f"PARTS {len(parts)}\n")
        for p in parts:
            toks = [p["tag"], str(p["hub"]), str(p["w"])]
            for sp_lo, sp_hi, h_lo, h_hi, fans in p["slots"]:
                toks.extend([str(sp_lo), str(sp_hi), str(h_lo), str(h_hi), str(len(fans))])
                for fl, fh in fans:
                    toks.extend([str(fl), str(fh)])
            f.write(" ".join(toks) + "\n")


def build_schemes(base_parts):
    id_fn = lambda lo, hi: (lo, hi)
    p89 = partition_map([[5], [6], [7], [8, 9]])
    p78 = partition_map([[5], [6], [7, 8], [9]])
    p67 = partition_map([[5], [6, 7], [8], [9]])
    p56 = partition_map([[5, 6], [7], [8], [9]])
    p789 = partition_map([[5], [6], [7, 8, 9]])
    p67_89 = partition_map([[5], [6, 7], [8, 9]])
    p56_89 = partition_map([[5, 6], [7], [8, 9]])
    pge6 = partition_map([[5], [6, 7, 8, 9]])
    pge7 = partition_map([[5, 6], [7, 8, 9]])
    pge8 = partition_map([[5, 6, 7], [8, 9]])

    st_min_ge7 = single_thresh_map("<=6", ">=7", ">=8")
    st_min_le7 = single_thresh_map("<=6", "<=7", ">=8")
    st_up_le6 = single_thresh_map(">=6", ">=7", ">=8")

    specs = [
        # (name, sp_fn, h_fn, f_fn, fan_89_mode, dedup_mode, pos_mask)
        ("baseline", id_fn, id_fn, id_fn, "exact", "none", None),
        ("P_89_drop_fans", p89, p89, p89, "drop_fans", "none", None),
        ("P_89_drop_fans_dedup", p89, p89, p89, "drop_fans", "drop_new_dups", None),
        ("P_78", p78, p78, p78, "drop_fans", "none", None),
        ("P_67", p67, p67, p67, "drop_fans", "none", None),
        ("P_56", p56, p56, p56, "drop_fans", "none", None),
        ("P_789", p789, p789, p789, "drop_fans", "none", None),
        ("P_67_89", p67_89, p67_89, p67_89, "drop_fans", "none", None),
        ("P_56_89", p56_89, p56_89, p56_89, "drop_fans", "none", None),
        ("P_ge6", pge6, pge6, pge6, "drop_fans", "none", None),
        ("P_ge7", pge7, pge7, pge7, "drop_fans", "none", None),
        ("P_ge8", pge8, pge8, pge8, "drop_fans", "none", None),
        # Layer-localized coarsenings on the 41-position template
        ("P_789_2nd_only", id_fn, p789, p789, "exact", "none", None),
        ("P_789_hats_only", id_fn, p789, id_fn, "exact", "none", None),
        ("P_789_fans_only", id_fn, id_fn, p789, "exact", "none", None),
        ("P_789_outer_2nd_only", id_fn, p789, p789, "exact", "none", lambda layer, off: (layer == "f" and abs(off) >= 2) or (layer == "h" and off not in (-1, 0, 1, 2))),
        ("P_789_outer_hats_only", id_fn, p789, id_fn, "exact", "none", lambda layer, off: (layer == "h" and off not in (-1, 0, 1, 2))),
        ("P_789_fans_plus_outer_hats", id_fn, p789, p789, "exact", "none", lambda layer, off: (layer == "f") or (layer == "h" and off not in (-1, 0, 1, 2))),
        ("P_67_fans_only", id_fn, id_fn, p67, "exact", "none", None),
        ("P_56_fans_only", id_fn, id_fn, p56, "exact", "none", None),
        ("P_ge6_fans_only", id_fn, id_fn, pge6, "exact", "none", None),
        ("P_ge7_fans_only", id_fn, id_fn, pge7, "exact", "none", None),
        ("SingleThresh_fans_le6_ge7", id_fn, id_fn, st_min_ge7, "exact", "none", None),
        ("P_89_outer_spokes_only", p89, id_fn, id_fn, "drop_fans", "none", lambda layer, off: (layer == "s" and abs(off) >= 2)),
        ("P_89_nonT_spokes_only", p89, id_fn, id_fn, "drop_fans", "none", lambda layer, off: (layer == "s" and off != 0)),
        ("P_67_2nd_only", id_fn, p67, p67, "exact", "none", None),
        ("P_56_2nd_only", id_fn, p56, p56, "exact", "none", None),
        ("P_ge6_2nd_only", id_fn, pge6, pge6, "exact", "none", None),
        ("P_ge7_2nd_only", id_fn, pge7, pge7, "exact", "none", None),
        ("SingleThresh_2nd_only_le6_ge7", id_fn, st_min_ge7, st_min_ge7, "exact", "none", None),
        ("SingleThresh_2nd_only_ge6_ge7", id_fn, st_up_le6, st_up_le6, "exact", "none", None),
        ("SingleThresh_all_le6_ge7_ge8", st_min_ge7, st_min_ge7, st_min_ge7, "drop_fans", "none", None),
        ("SingleThresh_all_le6_le7_ge8", st_min_le7, st_min_le7, st_min_le7, "drop_fans", "none", None),
        ("SingleThresh_all_ge6_ge7_ge8", st_up_le6, st_up_le6, st_up_le6, "drop_fans", "none", None),
    ]

    built = []
    for name, sp_fn, h_fn, f_fn, f89, dm, pmask in specs:
        pts, meta = apply_scheme(base_parts, name, sp_fn, h_fn, f_fn, fan_89_mode=f89, dedup_mode=dm, pos_mask=pmask)
        rpath = os.path.join(RULES_DIR, f"{name}.txt")
        write_rule_file(pts, rpath)
        meta["rule_path"] = rpath
        built.append(meta)
    return built


def parse_fast_compress_output(stdout):
    res = {"deg_rows": []}
    for line in stdout.splitlines():
        m_karp = re.search(
            r"\[KARP\] scale_M=(\d+) parts=(\d+) active_cfgs=(\d+) max_cp=([-0-9]+) lambda\*=([-0-9]+/\d+) tail_d0=(\d+)",
            line,
        )
        if m_karp:
            res["karp"] = {
                "scale_M": int(m_karp.group(1)),
                "parts": int(m_karp.group(2)),
                "active_cfgs": int(m_karp.group(3)),
                "max_cp": int(m_karp.group(4)),
                "lambda_star": m_karp.group(5),
                "tail_d0": int(m_karp.group(6)),
            }
        m_deg = re.search(
            r"d=\s*(\d+)\s*\|\s*words=\s*(\d+)\s*\|\s*violated=\s*(\d+)\s*\|\s*thin=\s*(\d+)\s*\|\s*([0-9.]+)s",
            line,
        )
        if m_deg:
            res["deg_rows"].append({
                "d": int(m_deg.group(1)),
                "words": int(m_deg.group(2)),
                "violated": int(m_deg.group(3)),
                "thin": int(m_deg.group(4)),
                "secs": float(m_deg.group(5)),
            })
        m_done = re.search(
            r"\[DONE\] mode=(\S+) violated=(\d+) thin=(\d+) total_secs=([0-9.]+)s",
            line,
        )
        if m_done:
            res["done"] = {
                "mode": m_done.group(1),
                "violated": int(m_done.group(2)),
                "thin": int(m_done.group(3)),
                "total_secs": float(m_done.group(4)),
            }
    return res


def run_fc(rule_path, out_jsonl, mode="sep", degs=None, threads=4):
    cmd = [
        BIN,
        "--pool", POOL,
        "--rules", rule_path,
        "--active", ACTIVE_588,
        "--mode", mode,
        "--out", out_jsonl,
        "--threads", str(threads),
    ]
    if degs:
        cmd.extend(["--degs", degs])
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    parsed = parse_fast_compress_output(p.stdout)
    return {
        "cmd": " ".join(cmd),
        "returncode": p.returncode,
        "wall_secs": round(dt, 2),
        "parsed": parsed,
        "stdout_tail": "\n".join(p.stdout.splitlines()[-25:]),
        "stderr": p.stderr.strip(),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--inspect", action="store_true")
    ap.add_argument("--screen", action="store_true")
    ap.add_argument("--screen-missing", action="store_true")
    ap.add_argument("--full", nargs="*", default=None, help="Scheme names (or 'auto' / 'all')")
    ap.add_argument("--threads", type=int, default=4)
    args = ap.parse_args()

    base_parts = load_outside_588()
    built = build_schemes(base_parts)
    by_name = {m["name"]: m for m in built}

    if args.inspect or (not args.screen and not args.screen_missing and args.full is None):
        print(json.dumps(built, indent=2))
        if not args.screen and not args.screen_missing and args.full is None:
            return

    results = {}
    if os.path.exists(OUT_JSON):
        results = json.load(open(OUT_JSON))
    results["schemes"] = by_name
    results.setdefault("screen_degs_5_8", {})
    results.setdefault("full_sep", {})

    # Backfill deg_rows on existing entries using fixed parser
    for prev in list(results["screen_degs_5_8"].values()) + list(results["full_sep"].values()):
        if prev.get("stdout_tail"):
            re_p = parse_fast_compress_output(prev["stdout_tail"])
            if re_p.get("deg_rows"):
                prev["parsed"]["deg_rows"] = re_p["deg_rows"]

    if args.screen or args.screen_missing:
        for m in built:
            name = m["name"]
            if name == "baseline":
                continue
            prev = results["screen_degs_5_8"].get(name)
            if args.screen_missing and prev is not None and prev.get("returncode", -6) != -6:
                continue
            print(f"\n>>> Screening {name} (--mode degs 5,6,7,8,9) ...", flush=True)
            out_j = os.path.join(RULES_DIR, f"{name}.screen.jsonl")
            r = run_fc(m["rule_path"], out_j, mode="degs", degs="5,6,7,8,9", threads=args.threads)
            results["screen_degs_5_8"][name] = r
            done = r["parsed"].get("done", {})
            karp = r["parsed"].get("karp", {})
            print(
                f"  rc={r['returncode']} secs={r['wall_secs']} karp={karp} degs={r['parsed'].get('deg_rows')} done={done}",
                flush=True,
            )
            with open(OUT_JSON, "w") as f:
                json.dump(results, f, indent=2)

    if args.full is not None:
        targets = args.full
        if not targets or targets == ["auto"]:
            # Run full sep on all schemes that passed screen_degs_5_8 (or baseline if desired) + key negative controls
            passing = [
                n for n, r in results["screen_degs_5_8"].items()
                if r["returncode"] == 0 and r["parsed"].get("done", {}).get("violated", -1) == 0
            ]
            neg = ["P_78", "P_67", "P_56", "P_789", "P_ge6", "P_ge7", "P_789_2nd_only"]
            targets = list(dict.fromkeys(passing + neg))
        elif targets == ["all"]:
            targets = [m["name"] for m in built]

        for name in targets:
            m = by_name[name]
            print(f"\n>>> FULL sep {name} (d=5..17 + Karp) ...", flush=True)
            out_j = os.path.join(RULES_DIR, f"{name}.sep.jsonl")
            r = run_fc(m["rule_path"], out_j, mode="sep", threads=args.threads)
            results["full_sep"][name] = r
            done = r["parsed"].get("done", {})
            karp = r["parsed"].get("karp", {})
            print(
                f"  rc={r['returncode']} secs={r['wall_secs']} karp={karp} done={done}",
                flush=True,
            )
            with open(OUT_JSON, "w") as f:
                json.dump(results, f, indent=2)

    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved {OUT_JSON}")


if __name__ == "__main__":
    main()
