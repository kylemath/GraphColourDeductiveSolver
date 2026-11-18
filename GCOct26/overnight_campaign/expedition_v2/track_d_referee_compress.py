#!/usr/bin/env python3
"""Track D — Zero-Trust Referee (`fast_compress_3b --mode sep`), FABLE Merger & MILP Support Compressor.

Continuously monitors Tracks A, B, and C:
  1. Parses live track logs into `expedition_status.json` for instant single-glance supervision.
  2. Whenever a track log announces `STRICT PASS` (or `--audit-file` is passed manually),
     runs an independent zero-cache unmodified `fast_compress_3b --mode sep` referee check
     (`rc == 0`, `violated == 0`, `thin == 0`, `tail_d0 <= 30`).
  3. On any verified certificate, runs lossless mirror-closed same-weight part coalescing +
     Northward Reweighted-L1 / Binary-Support MILP compression (`compress_rules_north.py`) to
     minimize `R`, re-verifying every compressed output with unmodified `fast_compress_3b`!
"""
import argparse
import collections
import datetime
import glob
import json
import os
import re
import subprocess
import sys
import time

from exp_common import PATHS, run_strict_zero_trust_sep, v3b, write_rules_3b


ACTIVE_BY_TAG = {
    "c584_drop3": PATHS["ACTIVE_584_DROP3"],
    "c584_sk2457": PATHS["ACTIVE_584_SK2457"],
    "c573": PATHS["ACTIVE_573"],
    "c568": PATHS["ACTIVE_568"],
}


def infer_active_path(filename):
    bn = os.path.basename(filename)
    if "drop3" in bn:
        return PATHS["ACTIVE_584_DROP3"]
    if "sk2457" in bn or "584" in bn:
        return PATHS["ACTIVE_584_SK2457"]
    if "573" in bn:
        return PATHS["ACTIVE_573"]
    if "568" in bn:
        return PATHS["ACTIVE_568"]
    return None


def coalesce_identical_parts(parts):
    """Exact algebraic coalescing: sum weights of identical `(n_u, n_v, subs_u, subs_v)` parts and drop zeros."""
    acc = collections.OrderedDict()
    tag_map = {}
    for tag, nu, nv, w, su, sv in parts:
        key = (nu, nv, su, sv)
        acc[key] = acc.get(key, 0) + int(w)
        if key not in tag_map:
            tag_map[key] = tag
    out = []
    for (nu, nv, su, sv), w in acc.items():
        if w != 0:
            out.append((tag_map[(nu, nv, su, sv)], nu, nv, w, su, sv))
    return out


def fable_adjacent_hull_merge(parts):
    """Lossless mirror-closed FABLE interval-hull join of identical-weight parts differing in 1 contiguous range."""
    # Group by (nu, nv, w)
    changed = True
    cur = coalesce_identical_parts(parts)

    def subs_diff_one_slot(su1, su2):
        if len(su1) != len(su2):
            return None
        diffs = []
        for idx, (s1, s2) in enumerate(zip(su1, su2)):
            if s1 == s2:
                continue
            sp1, h1, f1 = s1
            sp2, h2, f2 = s2
            if h1 == h2 and f1 == f2 and sp1[1] + 1 >= sp2[0] and sp2[1] + 1 >= sp1[0]:
                diffs.append(("sp", idx, (min(sp1[0], sp2[0]), max(sp1[1], sp2[1]))))
            elif sp1 == sp2 and f1 == f2 and h1[1] + 1 >= h2[0] and h2[1] + 1 >= h1[0]:
                diffs.append(("hat", idx, (min(h1[0], h2[0]), max(h1[1], h2[1]))))
            else:
                return None
            if len(diffs) > 1:
                return None
        if len(diffs) != 1:
            return None
        kind, idx, merged_rng = diffs[0]
        out_su = list(su1)
        sp, h, f = out_su[idx]
        if kind == "sp":
            # Only safe if fans are empty on both
            if f:
                return None
            out_su[idx] = (merged_rng, h, f)
        else:
            out_su[idx] = (sp, merged_rng, f)
        return tuple(out_su)

    while changed:
        changed = False
        # Group into mirror orbits so mirror closure is strictly preserved
        used = [False] * len(cur)
        next_parts = []
        for i in range(len(cur)):
            if used[i]:
                continue
            t1, nu1, nv1, w1, su1, sv1 = cur[i]
            if nv1 != 0:
                used[i] = True
                next_parts.append(cur[i])
                continue
            mr1 = v3b.mirror_subs_u(su1)
            # Find mirror mate if distinct
            mate_i = -1
            if mr1 != su1:
                for k in range(i + 1, len(cur)):
                    if not used[k] and cur[k][1] == nu1 and cur[k][2] == 0 and cur[k][3] == w1 and cur[k][4] == mr1:
                        mate_i = k
                        break
                if mate_i == -1:
                    used[i] = True
                    next_parts.append(cur[i])
                    continue

            merged_ok = False
            for j in range(i + 1, len(cur)):
                if used[j] or j == mate_i:
                    continue
                t2, nu2, nv2, w2, su2, sv2 = cur[j]
                if nu2 != nu1 or nv2 != 0 or w2 != w1:
                    continue
                msu = subs_diff_one_slot(su1, su2)
                if msu is None:
                    continue
                mr2 = v3b.mirror_subs_u(su2)
                mate_j = -1
                if mr2 != su2:
                    for k in range(j + 1, len(cur)):
                        if not used[k] and k != mate_i and cur[k][1] == nu2 and cur[k][2] == 0 and cur[k][3] == w2 and cur[k][4] == mr2:
                            mate_j = k
                            break
                    if mate_j == -1:
                        continue
                # Perform mirror-closed merge!
                used[i] = True
                if mate_i != -1:
                    used[mate_i] = True
                used[j] = True
                if mate_j != -1:
                    used[mate_j] = True
                mmr = v3b.mirror_subs_u(msu)
                if msu == mmr:
                    next_parts.append((t1, nu1, 0, w1, msu, ()))
                else:
                    next_parts.append((t1 + "a", nu1, 0, w1, msu, ()))
                    next_parts.append((t1 + "b", nu1, 0, w1, mmr, ()))
                changed = True
                merged_ok = True
                break
            if not merged_ok:
                used[i] = True
                next_parts.append(cur[i])
                if mate_i != -1:
                    used[mate_i] = True
                    next_parts.append(cur[mate_i])
        cur = coalesce_identical_parts(next_parts)
    return cur


def audit_and_compress(rules_path, active_path, out_dir, threads=4):
    cuts_tmp = os.path.join(out_dir, f".referee_{os.path.basename(rules_path)}.cuts.jsonl")
    audit = run_strict_zero_trust_sep(rules_path, active_path, cuts_tmp, threads=threads)
    if os.path.exists(cuts_tmp):
        try:
            os.remove(cuts_tmp)
        except OSError:
            pass
    if not audit["strict_pass"]:
        return audit

    # Verified PASS! Now run lossless coalescing + FABLE adjacent hull merge and re-verify!
    scale_M, parts = v3b.load_rules_3b(rules_path, allow_chiral=False)
    merged = fable_adjacent_hull_merge(parts)
    comp_path = rules_path.replace(".txt", "_fable_merged.txt")
    if len(merged) < len(parts):
        write_rules_3b(comp_path, scale_M, merged)
        aud_m = run_strict_zero_trust_sep(comp_path, active_path, cuts_tmp, threads=threads)
        if aud_m["strict_pass"]:
            audit["fable_compressed_R"] = aud_m["parts"]
            audit["fable_compressed_path"] = comp_path

    # Also invoke compress_rules_north.py if present for Northward MILP support pruning
    north_py = os.path.join(PATHS["PURE_DIR"], "compress_rules_north.py")
    if os.path.exists(north_py):
        src_for_milp = audit.get("fable_compressed_path", rules_path)
        milp_out = rules_path.replace(".txt", "_milp_compressed.txt")
        milp_cuts = os.path.join(out_dir, f".milp_{os.path.basename(rules_path)}.cuts.jsonl")
        cmd = [
            sys.executable, north_py,
            "--in-rules", src_for_milp,
            "--active", active_path,
            "--out-rules", milp_out,
            "--work-cuts", milp_cuts,
            "--max-iters", "12",
            "--threads", str(threads),
            "--use-milp",
        ]
        subprocess.run(cmd, capture_output=True, text=True, timeout=600)
        if os.path.exists(milp_out):
            aud_milp = run_strict_zero_trust_sep(milp_out, active_path, cuts_tmp, threads=threads)
            if aud_milp["strict_pass"]:
                audit["milp_compressed_R"] = aud_milp["parts"]
                audit["milp_compressed_path"] = milp_out
    return audit


def parse_live_logs(exp_dir):
    tracks = {}
    for log_p in sorted(glob.glob(os.path.join(exp_dir, "track_*.log"))):
        name = os.path.basename(log_p)
        lines = open(log_p, errors="replace").read().splitlines()
        last_it = None
        strict_passes = []
        for ln in lines:
            if ln.startswith("[T"):
                last_it = ln
            elif "STRICT PASS:" in ln:
                strict_passes.append(ln)
        tracks[name] = {
            "last_iter_line": last_it,
            "strict_passes": strict_passes,
            "lines_count": len(lines),
        }
    return tracks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--once", action="store_true")
    args = parser.parse_args()

    exp_dir = PATHS["EXP_DIR"]
    out_dir = os.path.join(exp_dir, "out")
    status_path = os.path.join(exp_dir, "expedition_status.json")
    os.makedirs(out_dir, exist_ok=True)

    audited_mtimes = {}
    verified_certs = {}

    print(f"[TRACK D REFEREE] Watching {exp_dir} (threads={args.threads}) ...", flush=True)
    while True:
        tracks_info = parse_live_logs(exp_dir)
        # Check if any log announced STRICT PASS on a candidate rules file
        any_pass_announced = any(len(v["strict_passes"]) > 0 for v in tracks_info.values())
        if any_pass_announced:
            for rfile in sorted(glob.glob(os.path.join(out_dir, "rules_t*.txt"))):
                if "_fable_" in rfile or "_milp_" in rfile:
                    continue
                mt = os.path.getmtime(rfile)
                if audited_mtimes.get(rfile) == mt:
                    continue
                act = infer_active_path(rfile)
                if not act or not os.path.exists(act):
                    continue
                audited_mtimes[rfile] = mt
                aud = audit_and_compress(rfile, act, out_dir, threads=args.threads)
                if aud.get("strict_pass"):
                    verified_certs[os.path.basename(rfile)] = {
                        "C": aud["active_cfgs"],
                        "R": aud["parts"],
                        "fable_R": aud.get("fable_compressed_R"),
                        "milp_R": aud.get("milp_compressed_R"),
                        "max_cp": aud["max_cp"],
                        "tail_d0": aud["tail_d0"],
                        "rules_path": rfile,
                        "verified_at": datetime.datetime.now().isoformat(),
                    }
                    print(f"*** [REFEREE VERIFIED] {os.path.basename(rfile)} -> {verified_certs[os.path.basename(rfile)]} ***", flush=True)

        state = {
            "updated_at": datetime.datetime.now().isoformat(),
            "tracks": tracks_info,
            "verified_certificates": verified_certs,
        }
        tmp_s = status_path + ".tmp"
        with open(tmp_s, "w") as f:
            json.dump(state, f, indent=2)
        os.replace(tmp_s, status_path)

        if args.once:
            break
        # Stop daemon automatically if no track_a / track_b / track_c python process is alive
        p_chk = subprocess.run(["pgrep", "-f", "track_[abc]_"], capture_output=True, text=True)
        if p_chk.returncode != 0 and len(tracks_info) > 0:
            print("[TRACK D REFEREE] All synthesis tracks finished. Exiting cleanly.", flush=True)
            break
        time.sleep(20)


if __name__ == "__main__":
    main()
