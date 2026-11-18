#!/usr/bin/env python3
"""Step 2 verification: Family-level common C-contraction test on the two largest degree-edit families.

Executes the "Cheapest next test" from dissipation/families/REPORT.md:
1. Reconstructs oriented degree-edit components on pool_configs.json[0:633].
2. Tests the largest m=8 family (31 members) and m=7 family (25 members):
   - Identifies the most common aligned canonical BFS contraction X.
   - Evaluates that shared X across every member on TWO independent local reducibility
     engines (studio15/cfast --fixed and wheeldis/loop/kc -x) plus discharge/dfast.
   - Runs exhaustive |X|<=4 search (cfast --search) across all non-D members to test whether
     ANY single canonical interior-interior contraction X reduces all non-D members,
     cross-checked with kc -x and Lean CGlue/CGlueM checks (admissibleX, foldSafeX, NoClassChord).
"""
import collections
import json
import os
import re
import subprocess
import sys
import time

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FULLSTACK_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"

CFAST = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/studio15/cfast"
DFAST = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/dfast"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work"

sys.path.insert(0, FAM_CODE)
sys.path.insert(1, FULLSTACK_DIR)
sys.path.insert(2, BEAT_DIR)

from canon import cfg_from_pool, shape_codes  # noqa: E402
from editgraph import build, components  # noqa: E402
import build_registry as br  # noqa: E402
import build_pool as bp  # noqa: E402


def parse_ii_edges(xstr):
    """Parse X string into sorted tuple of frozenset interior edge pairs, or None if R-I edges exist."""
    if not xstr or xstr.strip() in ("-", ""):
        return None
    edges = []
    for tok in xstr.strip().strip("{}").split(","):
        a, b = tok.strip().split("-")
        if a[0] != "I" or b[0] != "I":
            return None
        edges.append(frozenset((int(a[1:]), int(b[1:]))))
    return frozenset(edges)


def to_canon_x(edge_set, order):
    """Map original interior edge set to sorted canonical BFS coordinate tuples."""
    pos = {v: k for k, v in enumerate(order)}
    return tuple(sorted(tuple(sorted((pos[u], pos[v]))) for e in edge_set for u, v in [tuple(e)]))


def canon_to_orig_str(canon_edges, order):
    """Map canonical BFS edge tuple back to original Iu-Iv string (u < v)."""
    parts = []
    for a, b in canon_edges:
        u, v = order[a], order[b]
        if u > v:
            u, v = v, u
        parts.append(f"I{u}-I{v}")
    return ",".join(parts)


def run_dfast_family(cfgs_fam):
    tmp_in = f"{OUT_DIR}/fam_dfast_tmp.in"
    with open(tmp_in, "w") as f:
        for c in cfgs_fam:
            f.write(c["kc_line"] + "\n")
    p = subprocess.run([DFAST, tmp_in], capture_output=True, text=True, check=True)
    res = {}
    for line in p.stdout.splitlines():
        m = re.match(
            r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)\s+depth=(\d+)",
            line.strip(),
        )
        if m:
            res[m.group(1)] = {
                "r": int(m.group(2)),
                "m": int(m.group(3)),
                "classes": int(m.group(4)),
                "ext": int(m.group(5)),
                "reached": int(m.group(6)),
                "D": m.group(7) == "true",
                "depth": int(m.group(8)),
            }
    return res


def run_cfast_fixed(c, xstr):
    tmp_in = f"{OUT_DIR}/fam_cfast_tmp.in"
    with open(tmp_in, "w") as f:
        f.write(c["kc_line"] + "\n")
    p = subprocess.run([CFAST, tmp_in, "--fixed", xstr], capture_output=True, text=True, check=True)
    header = p.stdout.splitlines()[0].strip()
    m_h = re.search(r"bad=(\d+)\s+D=(true|false)", header)
    bad = int(m_h.group(1)) if m_h else None
    d_ok = (m_h.group(2) == "true") if m_h else None
    status, leftover = None, None
    for line in p.stdout.splitlines()[1:]:
        m_f = re.search(r":\s+(INADMISSIBLE|C-REDUCIBLE|fails),\s+leftover.*=\s+(-?\d+)", line)
        if m_f:
            status = m_f.group(1)
            leftover = int(m_f.group(2))
    return {"D": d_ok, "bad": bad, "status": status, "leftover": leftover, "raw": p.stdout.strip()}


def run_kc_fixed(cfgs_with_x):
    tmp_in = f"{OUT_DIR}/fam_kc_tmp.in"
    tmp_x = f"{OUT_DIR}/fam_kc_tmp.x"
    with open(tmp_in, "w") as fi, open(tmp_x, "w") as fx:
        for c, xstr in cfgs_with_x:
            fi.write(c["kc_line"] + "\n")
            nm = c["kc_line"].split()[0]
            fx.write(f"{nm} {{{xstr}}}\n")
    p = subprocess.run([KC_BIN, "-x", tmp_x, tmp_in], capture_output=True, text=True, check=True)
    res = {}
    cur = None
    for line in p.stdout.splitlines():
        m1 = re.match(
            r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)",
            line.strip(),
        )
        if m1:
            cur = m1.group(1)
            res[cur] = {
                "classes": int(m1.group(4)),
                "ext": int(m1.group(5)),
                "reached": int(m1.group(6)),
                "D": m1.group(7) == "true",
                "adm": None,
                "leftover": None,
                "x_kc": None,
            }
        else:
            m2 = re.match(r"^\s*X=(\S+)\s+adm=(yes|no)(?:\s+leftover\s+(\d+))?", line)
            if m2 and cur is not None:
                res[cur]["x_kc"] = m2.group(1)
                res[cur]["adm"] = m2.group(2)
                res[cur]["leftover"] = int(m2.group(3)) if m2.group(3) is not None else -1
    return res


def run_cfast_search(c):
    tmp_in = f"{OUT_DIR}/fam_search_tmp.in"
    with open(tmp_in, "w") as f:
        f.write(c["kc_line"] + "\n")
    p = subprocess.run(
        [CFAST, tmp_in, "--search", "--kmax", "4", "--limit", "50000"],
        capture_output=True,
        text=True,
        check=True,
    )
    all_working = []
    ii_working = []
    for line in p.stdout.splitlines():
        m = re.search(r"C-REDUCIBLE with X=\{([^}]+)\}\s+size=(\d+)\s+ringEdges=(\d+)", line)
        if m:
            xstr = m.group(1)
            ring_edges = int(m.group(3))
            all_working.append((xstr, int(m.group(2)), ring_edges))
            if ring_edges == 0:
                ii_working.append(xstr)
    return all_working, ii_working


def check_lean_x(c, xstr):
    eqR, eqI, lbl = br.parse_x_and_labels(c["m"], c["ring"], xstr)
    adm_strict = br.lean_admissible_x(c, eqR, eqI, lbl, check_ring_distinct=True)
    adm_m = br.lean_admissible_x(c, eqR, eqI, lbl, check_ring_distinct=False)
    fs = br.lean_fold_safe_x(c, eqR, eqI, lbl)
    ncc_ok, ncc_mode = bp.check_no_class_chord(c, eqR, eqI, lbl)
    return {
        "adm_CGlue": adm_strict,
        "adm_CGlueM": adm_m,
        "foldSafeX": fs,
        "NoClassChord": ncc_ok,
        "ncc_mode": ncc_mode,
    }


def analyze_family(fam_idx, member_ids, pool_cfgs, orders):
    cfgs_fam = [pool_cfgs[i] for i in member_ids]
    orders_fam = {i: orders[i] for i in member_ids}
    sym_orders = {i: len(orders[i]) for i in member_ids}
    kind_counts = dict(collections.Counter(c["kind"] for c in cfgs_fam))

    # Align all RSST I-I X sets to canonical BFS order (index 0; verify unique if aut == 1)
    canon_x_counts = collections.Counter()
    member_canon_x = {}
    for i in member_ids:
        c = pool_cfgs[i]
        xi = parse_ii_edges(c["X"])
        if xi is not None:
            cx = to_canon_x(xi, orders_fam[i][0])
            canon_x_counts[cx] += 1
            member_canon_x[i] = cx

    top_canon_x, top_count = canon_x_counts.most_common(1)[0]
    print(f"\n=== Family #{fam_idx}: size={len(member_ids)}, m={cfgs_fam[0]['m']}, rings={sorted(set(c['ring'] for c in cfgs_fam))} ===")
    print(f"Kinds: {kind_counts}")
    print(f"Symmetry (number of canonical BFS orders): {dict(collections.Counter(sym_orders.values()))}")
    print(f"Aligned canonical I-I X distribution among pure I-I C members: {dict((str(k), v) for k, v in canon_x_counts.most_common())}")
    print(f"Most common aligned canonical X*: {top_canon_x} (RSST X in {top_count} members)")

    dfast_res = run_dfast_family(cfgs_fam)
    kc_pairs = []
    orig_x_by_id = {}
    for i in member_ids:
        assert len(orders_fam[i]) == 1, f"Expected unique BFS order for id={i}"
        ox = canon_to_orig_str(top_canon_x, orders_fam[i][0])
        orig_x_by_id[i] = ox
        kc_pairs.append((pool_cfgs[i], ox))
    print(f"Original-index strings mapped from X*: {dict(collections.Counter(orig_x_by_id.values()))}")

    kc_res = run_kc_fixed(kc_pairs)
    rows = []
    search_ii_by_member = {}
    all_cands_canon = set()

    for i in member_ids:
        c = pool_cfgs[i]
        nm = c["kc_line"].split()[0]
        df = dfast_res[nm]
        kc = kc_res[nm]
        assert df["D"] == kc["D"] and df["classes"] == kc["classes"] and df["ext"] == kc["ext"] and df["reached"] == kc["reached"], (
            f"dfast vs kc mismatch on {nm}: {df} vs {kc}"
        )
        ox = orig_x_by_id[i]
        row = {
            "id": i,
            "name": c["name"],
            "kc_name": nm,
            "ring": c["ring"],
            "m": c["m"],
            "kind": c["kind"],
            "rsst_X": c["X"].strip(),
            "tested_X": ox,
            "D": df["D"],
            "classes": df["classes"],
            "reached": df["reached"],
            "bad": df["classes"] - df["reached"],
        }
        if not df["D"]:
            cf = run_cfast_fixed(c, ox)
            assert cf["bad"] == row["bad"], (nm, cf, row)
            assert (cf["status"] == "INADMISSIBLE") == (kc["adm"] == "no"), (nm, cf, kc)
            if kc["adm"] == "yes":
                assert cf["leftover"] == kc["leftover"], f"leftover mismatch on {nm}: cfast={cf['leftover']} kc={kc['leftover']}"
            lean_chk = check_lean_x(c, ox)
            all_w, ii_w = run_cfast_search(c)
            canon_ii = set()
            for xs in ii_w:
                es = parse_ii_edges(xs)
                cx = to_canon_x(es, orders_fam[i][0])
                canon_ii.add(cx)
                all_cands_canon.add(cx)
            search_ii_by_member[i] = canon_ii
            row.update({
                "cfast_status": cf["status"],
                "kc_adm": kc["adm"],
                "leftover": kc["leftover"],
                "lean_Xstar": lean_chk,
                "cfast_search_all_working": len(all_w),
                "cfast_search_II_working": len(canon_ii),
                "rsst_X_lean": check_lean_x(c, c["X"].strip()),
            })
        else:
            row.update({"cfast_status": "D=true", "kc_adm": "-", "leftover": 0})
        rows.append(row)

    # Cross-check ALL candidate canonical I-I sets found by cfast --search using kc -x across ALL non-D members!
    # Pass ALL (member, candidate) pairs in ONE kc -x invocation so D-closure runs only once per member.
    non_d_ids = [r["id"] for r in rows if not r["D"]]
    kc_cov = {}
    if all_cands_canon:
        cand_list = sorted(all_cands_canon)
        tmp_in = f"{OUT_DIR}/fam_cands_kc.in"
        tmp_x = f"{OUT_DIR}/fam_cands_kc.x"
        id_by_nm = {pool_cfgs[i]["kc_line"].split()[0]: i for i in non_d_ids}
        with open(tmp_in, "w") as fi, open(tmp_x, "w") as fx:
            for i in non_d_ids:
                fi.write(pool_cfgs[i]["kc_line"] + "\n")
                nm = pool_cfgs[i]["kc_line"].split()[0]
                for cx in cand_list:
                    ox = canon_to_orig_str(cx, orders_fam[i][0])
                    fx.write(f"{nm} {{{ox}}}\n")
        p = subprocess.run([KC_BIN, "-x", tmp_x, tmp_in], capture_output=True, text=True, check=True)
        passed_by_cx = collections.defaultdict(set)
        adm_by_cx = collections.defaultdict(set)
        cur = None
        for line in p.stdout.splitlines():
            m1 = re.match(r"^(\S+)\s+r=\d+\s+m=\d+", line.strip())
            if m1:
                cur = m1.group(1)
            else:
                m2 = re.match(r"^\s*X=(\S+)\s+adm=(yes|no)(?:\s+leftover\s+(\d+))?", line)
                if m2 and cur is not None:
                    es = parse_ii_edges(m2.group(1))
                    if es is None:
                        continue
                    cid = id_by_nm[cur]
                    cx = to_canon_x(es, orders_fam[cid][0])
                    if m2.group(2) == "yes":
                        adm_by_cx[cx].add(cur)
                        if int(m2.group(3)) == 0:
                            passed_by_cx[cx].add(cur)
        for cx in cand_list:
            kc_cov[cx] = (len(passed_by_cx[cx]), len(adm_by_cx[cx]), sorted(passed_by_cx[cx]))

    cfast_common = set.intersection(*(search_ii_by_member[i] for i in non_d_ids))
    max_cfast_single = max(
        ((sum(1 for i in non_d_ids if cx in search_ii_by_member[i]), cx) for cx in all_cands_canon),
        default=(0, ()),
    )
    max_kc_single = max(((v[0], v[1], cx) for cx, v in kc_cov.items()), default=(0, 0, ()))

    summary_counts = dict(collections.Counter((r["kind"], r["cfast_status"]) for r in rows))
    print(f"Summary on X*={top_canon_x}: {summary_counts}")
    print(f"Exhaustive |X|<=4 I-I search across {len(non_d_ids)} non-D members:")
    print(f"  Distinct canonical I-I working X found on >=1 member (cfast): {len(all_cands_canon)}")
    print(f"  Common I-I X reducing ALL {len(non_d_ids)} non-D members (cfast): {len(cfast_common)}")
    print(f"  Best single canonical I-I X under cfast: {max_cfast_single[0]}/{len(non_d_ids)} non-D members, X={max_cfast_single[1]}")
    print(f"  Best single canonical I-I X under kc -x: {max_kc_single[0]}/{len(non_d_ids)} non-D members (adm={max_kc_single[1]}), X={max_kc_single[2]}")

    print("\nDetailed non-D table:")
    for r in rows:
        if r["D"]:
            continue
        print(
            f"  id={r['id']:3d} {r['name']:12s} r={r['ring']:2d} {r['kind']:7s} "
            f"RSST_X={r['rsst_X']:20s} tested={r['tested_X']} -> {r['cfast_status']:11s} "
            f"(adm={r['kc_adm']}, leftover={r['leftover']:4d}/{r['bad']:5d}) "
            f"search_II={r['cfast_search_II_working']:2d} search_all={r['cfast_search_all_working']:3d} "
            f"lean_X*={r['lean_Xstar']['adm_CGlue']}/{r['lean_Xstar']['foldSafeX']}"
        )

    return {
        "family_idx": fam_idx,
        "size": len(member_ids),
        "m": cfgs_fam[0]["m"],
        "rings": sorted(set(c["ring"] for c in cfgs_fam)),
        "kinds": kind_counts,
        "top_canon_x": [list(e) for e in top_canon_x],
        "top_canon_x_rsst_count": top_count,
        "summary_counts": {f"{k[0]}|{k[1]}": v for k, v in summary_counts.items()},
        "non_d_count": len(non_d_ids),
        "distinct_canon_ii_cands": len(all_cands_canon),
        "common_all_non_d_count": len(cfast_common),
        "best_single_cfast": {"covered": max_cfast_single[0], "total_non_d": len(non_d_ids), "canon_x": [list(e) for e in max_cfast_single[1]]},
        "best_single_kc": {"covered": max_kc_single[0], "adm_yes": max_kc_single[1], "total_non_d": len(non_d_ids), "canon_x": [list(e) for e in max_kc_single[2]]},
        "kc_candidate_coverage": [
            {"canon_x": [list(e) for e in cx], "kc_covered": v[0], "kc_adm_yes": v[1], "cfast_covered": sum(1 for i in non_d_ids if cx in search_ii_by_member[i])}
            for cx, v in sorted(kc_cov.items(), key=lambda kv: (-kv[1][0], -kv[1][1], str(kv[0])))[:15]
        ],
        "members": rows,
    }


def main():
    t0 = time.time()
    print("Local reducibility binary availability:")
    for label, p in [
        ("studio15/cfast", CFAST),
        ("discharge/dfast", DFAST),
        ("track4_pareto/work/kc (compiled from wheeldis/loop/kc/kc.cpp)", KC_BIN),
        ("wheeldis/loop/kc/kc (prebuilt)", "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/loop/kc/kc"),
        ("wheeldis/out/job52/cfast (prebuilt)", "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job52/cfast"),
        ("wheeldis/out/job52/dfast18 (prebuilt)", "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job52/dfast18"),
    ]:
        print(f"  {label}: {'EXISTS' if os.path.exists(p) else 'MISSING'} ({p})")

    pool_cfgs = json.load(open(POOL_JSON))["configs"][:633]
    R = [cfg_from_pool(c) for c in pool_cfgs]
    res = build(R)
    E = res["edges"]
    comp, _ = components(633, [E["deg1"], E["degk"]])
    fams = sorted(comp.values(), key=len, reverse=True)
    orders = [shape_codes(r["irot"])[1] for r in R]

    print("\nTop 6 oriented degree-edit families in RSST 633:")
    for idx, f in enumerate(fams[:6], 1):
        print(f"  #{idx}: size={len(f)}, m={R[f[0]]['m']}, kinds={dict(collections.Counter(pool_cfgs[i]['kind'] for i in f))}")

    out1 = analyze_family(1, fams[0], pool_cfgs, orders)
    out2 = analyze_family(2, fams[1], pool_cfgs, orders)

    out_path = f"{OUT_DIR}/family_test.json"
    json.dump({"family_1": out1, "family_2": out2, "elapsed_secs": round(time.time() - t0, 2)}, open(out_path, "w"), indent=2)
    print(f"\nSaved structured results to {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
