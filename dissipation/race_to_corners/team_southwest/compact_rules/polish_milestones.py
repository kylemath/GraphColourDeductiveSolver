#!/usr/bin/env python3
"""
Polish checkpoints produced by sw_coalesce_engine using:
1. Exact FABLE adjacent-interval box-algebra merging (32 seeds, preserves exact charge function F!).
2. Exact HiGHS Integer Linear Programming (scipy.optimize.milp) over hitting-set clauses
   to guarantee provably minimum Pure-D subs==0 configuration additions!
"""
import collections as C
import glob
import json
import os
import random
import re
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"
sys.path.insert(0, T1_DIR)
import rules_io  # noqa: E402

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules"


def fable_exact_merge_parts(rparts, n_seeds=32):
    """Exact charge-preserving box-algebra normal form directly on (tag, h, w, subs) tuples."""
    FULL = (5, 9)

    def to_box(h, subs):
        slots = []
        for sp, hat, fans in subs:
            if not (sp[0] == sp[1] and 6 <= sp[0] <= 8):
                fans_t = ()
            else:
                fans_t = () if all(f == FULL for f in fans) else tuple(fans)
            slots.append((sp, hat, fans_t))
        return (h, tuple(slots))

    def coords(box):
        hub, slots = box
        out = []
        for j, (sp, hat, fans) in enumerate(slots):
            out.append((j, "sp"))
            out.append((j, "hat"))
            for k in range(len(fans)):
                out.append((j, "fan", k))
        return out

    def get_c(box, c):
        s = box[1][c[0]]
        return s[0] if c[1] == "sp" else s[1] if c[1] == "hat" else s[2][c[2]]

    def put_c(box, c, iv):
        hub, slots = box
        slots = list(slots)
        sp, hat, fans = slots[c[0]]
        if c[1] == "sp":
            if not (iv[0] == iv[1] and 6 <= iv[0] <= 8):
                fans = ()
            sp = iv
        elif c[1] == "hat":
            hat = iv
        else:
            fans = fans[: c[2]] + (iv,) + fans[c[2] + 1 :]
            if all(f == FULL for f in fans):
                fans = ()
        slots[c[0]] = (sp, hat, fans)
        return (hub, tuple(slots))

    def blank_c(box, c):
        hub, slots = box
        slots = list(slots)
        sp, hat, fans = slots[c[0]]
        if c[1] == "sp":
            if any(f != FULL for f in fans):
                return None
            slots[c[0]] = ("*", hat, ())
        elif c[1] == "hat":
            slots[c[0]] = (sp, "*", fans)
        else:
            slots[c[0]] = (sp, hat, fans[: c[2]] + ("*",) + fans[c[2] + 1 :])
        return (hub, tuple(slots), c)

    base_W = C.Counter()
    for _tag, h, w, subs in rparts:
        base_W[to_box(h, subs)] += w
    base_W = {b: w for b, w in base_W.items() if w != 0}

    best_W = dict(base_W)
    for seed in range(n_seeds):
        rng = random.Random(seed)
        W = dict(base_W)
        changed = True
        while changed:
            changed = False
            idx = C.defaultdict(list)
            for b, w in W.items():
                for c in coords(b):
                    k = blank_c(b, c)
                    if k is not None:
                        idx[(k, w)].append(b)
            keys = [k for k, v in idx.items() if len(v) > 1]
            rng.shuffle(keys)
            for k in keys:
                c = k[0][2]
                w = k[1]
                live = [b for b in idx[k] if W.get(b) == w]
                live.sort(key=lambda b: get_c(b, c))
                i = 0
                while i + 1 < len(live):
                    a, b = live[i], live[i + 1]
                    ia, ib = get_c(a, c), get_c(b, c)
                    if ia[1] + 1 == ib[0]:
                        m = put_c(a, c, (ia[0], ib[1]))
                        del W[a]
                        del W[b]
                        W[m] = W.get(m, 0) + w
                        if W[m] == 0:
                            del W[m]
                        live[i + 1] = m if W.get(m) == w else None
                        changed = True
                        if live[i + 1] is None:
                            i += 1
                    i += 1
        if len(W) < len(best_W):
            best_W = W

    out = []
    for idx_i, (box, w) in enumerate(sorted(best_W.items(), key=lambda kv: (kv[0][0], -kv[1], kv[0][1]))):
        h, slots = box
        subs_out = []
        for sp, hat, fans in slots:
            subs_out.append((sp, hat, list(fans)))
        out.append((f"SW_h{h}_{idx_i:03d}", h, w, subs_out))
    return out


def solve_exact_hitting_set_milp(clauses_path):
    if not os.path.exists(clauses_path):
        return None
    clauses = []
    with open(clauses_path) as f:
        for ln in f:
            toks = [int(x) for x in ln.split()]
            if toks:
                clauses.append(toks)
    if not clauses:
        return []

    all_cids = sorted({cid for cl in clauses for cid in cl})
    cid_to_col = {cid: j for j, cid in enumerate(all_cids)}
    m_rows = len(clauses)
    n_cols = len(all_cids)

    rows, cols, vals = [], [], []
    for i, cl in enumerate(clauses):
        for cid in cl:
            rows.append(i)
            cols.append(cid_to_col[cid])
            vals.append(1.0)

    A = csc_matrix((vals, (rows, cols)), shape=(m_rows, n_cols))
    c_obj = np.ones(n_cols, dtype=float)
    integrality = np.ones(n_cols, dtype=int)
    bounds = Bounds(np.zeros(n_cols), np.ones(n_cols))
    constraints = LinearConstraint(A, np.ones(m_rows), np.full(m_rows, np.inf))

    res = milp(c=c_obj, integrality=integrality, bounds=bounds, constraints=constraints, options={"time_limit": 15.0})
    assert res.success and res.x is not None, f"MILP failed on {clauses_path}: {res.message}"
    chosen = [all_cids[j] for j in range(n_cols) if res.x[j] > 0.5]
    return chosen


def main():
    work_dirs = sorted(glob.glob(f"{OUT_DIR}/work*"))
    summary = []
    for wd in work_dirs:
        for rfile in sorted(glob.glob(f"{wd}/ckpt_r*_c*_rules.txt")):
            m = re.search(r"ckpt_r(\d+)_c(\d+)_rules\.txt$", rfile)
            if not m:
                continue
            r_raw, c_raw = int(m.group(1)), int(m.group(2))
            pfx = rfile[: -len("_rules.txt")]
            afile = pfx + "_active.txt"
            cfile = pfx + "_clauses.txt"

            scale_M, rparts = rules_io.load_rules_txt(rfile)
            merged_parts = fable_exact_merge_parts(rparts, n_seeds=48)
            milp_ext = solve_exact_hitting_set_milp(cfile)

            with open(afile) as fa:
                act_ids = [int(x) for x in fa.read().split()]
            rsst_kept = [x for x in act_ids if x < 633]
            ext_greedy = [x for x in act_ids if x >= 633]

            summary.append({
                "work_dir": os.path.basename(wd),
                "prefix": pfx,
                "r_raw": r_raw,
                "r_fable": len(merged_parts),
                "c_pruned_greedy": len(act_ids),
                "rsst_kept": len(rsst_kept),
                "ext_greedy": len(ext_greedy),
                "ext_milp": len(milp_ext) if milp_ext is not None else len(ext_greedy),
                "merged_parts": merged_parts,
                "milp_ext_ids": milp_ext,
                "scale_M": scale_M,
            })
            print(
                f"[{os.path.basename(wd)}] R: {r_raw} -> {len(merged_parts)} (FABLE) | "
                f"Ext: {len(ext_greedy)} -> {len(milp_ext) if milp_ext is not None else len(ext_greedy)} (MILP) | "
                f"C_pruned={len(act_ids)}"
            )

    out_j = f"{OUT_DIR}/work/polished_summary.json"
    with open(out_j, "w") as f:
        json.dump([{k: v for k, v in s.items() if k not in ("merged_parts",)} for s in summary], f, indent=2)
    print(f"Saved {len(summary)} polished checkpoints to {out_j}")


if __name__ == "__main__":
    main()
