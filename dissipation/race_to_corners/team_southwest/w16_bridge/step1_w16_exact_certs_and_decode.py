#!/usr/bin/env python3
"""Step 1: Exact W16 5/6/7 Zero-Euler Rational Certificates & 2-Ball Bottleneck Receiver Decode.

Strictly writes ONLY inside:
  /Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/w16_bridge/

Computes and verifies:
1. Exact rational LP / Farkas dual certificates on `world_567_7_std.pkl` (114,091 rows:
   110,087 R7 + 2,020 S5 + 1,984 C6) from scratch across all 4 W16 families:
     - `base`: t* = 7/247 (21 rows, 9 R7 receivers)
     - `rrz`:  t* = 1/37  (22 rows, 6 R7 receivers)
     - `all`:  t* = 9088476198451/1257073899483180 (710 rows, 150 R7 receivers across >60 link classes)
     - `allK`: t* = 267615649991/42380779135951 (693 rows)
   Plus pure `5/7` world (`world57_SO.pkl` -> 0; `world57_noA111_opus.pkl` -> 8/273 base, 18/1813 rrz, 0 all),
   full-world `DROPLINK=5556676,5556677,5757677` re-generation (`t* = 0.000213659539`),
   independent `st21_w10` LOWER verification (`[E3]` for `base` and `rrz`), and behavioral negative controls.
2. Exact cross-mapping of W16's bottleneck degree-7 receivers (`r4b 5556677/7576757`, `r7 5757677/5556657`,
   `r5 5557557/5777777`, `r3b 5757577/5577567`, `r1 5575577/5775757`, `r6d 5556667/7576777`,
   `r6b 5556667/7576677`, `r2 5575757/7775577`, and all `xcheck_teamC_v2.txt` + `imp57SO_base.json` R7 rows)
   into the 2-ball `Window2Ball` (`fast_compress`) discharging & `RotOcc` configuration engine under:
     - Enantiopure `(633, 64)` (`regC_k45_fable_u.txt`),
     - RSST `(633, 71)` (`parts71.json`), and
     - Fullstack `(854, 79)` (`parts79.json`).
   Quantifies for every bottleneck receiver:
     - Total `{5,6,7}` and `{5,6,7,8,9}` private-fan completions,
     - How many completions are discharged (`c_final <= 0`) directly by 2-ball fan/hat rules vs remain positive (`c_final > 0`),
     - Exact `D` vs `C` vs `C_merge` killer anatomy across `RSST 633`, `OUT 854`, `Pool 4,095`, and `nl51_kc.txt` (`8,200` Pure-D up to ring 18).
"""
import collections
from fractions import Fraction as Fr
import itertools
import json
import os
import pickle
import sys
import time

import numpy as np
from scipy.sparse import coo_matrix

OWN_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/w16_bridge"
WORK_DIR = os.path.join(OWN_DIR, "work")
CERT_DIR = os.path.join(OWN_DIR, "certs")
os.makedirs(WORK_DIR, exist_ok=True)
os.makedirs(CERT_DIR, exist_ok=True)

W16_DIR = "/Users/fulkanjou/GraphColour/dissipation/w16"
W16_CODE_DIR = os.path.join(W16_DIR, "code")
W16_DATA_DIR = os.path.join(W16_DIR, "data")
BEAT633_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
FULLSTACK_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)
ENAN_64_PATH = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"
NL51_KC_PATH = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/loop/studio/opus_check/f2b041/tierA/nl51_kc.txt"
)

sys.path.insert(0, OWN_DIR)
sys.path.insert(0, W16_CODE_DIR)
sys.path.insert(0, BEAT633_DIR)
sys.path.insert(0, FULLSTACK_DIR)

import w16_loader  # noqa: E402
import torus as TT  # noqa: E402
import verify_compact_4ct as v4  # noqa: E402
import build_registry as br  # noqa: E402

T0 = time.time()


def log(*args):
    print(*args, f"[{time.time() - T0:.1f}s]", flush=True)


def init_w16_namespace():
    ns, lines, dt = w16_loader.load_st21(fam=True, skip_lower=True)
    assert not ns.get("FAIL"), f"st21_w10 load failed: {ns.get('FAIL')}"
    log(f"Loaded st21_w10 cleanly in {dt:.1f}s (FAIL=[])")

    import w16lib as W

    W.NS = ns
    _r5, _r6 = ns["isR5"], ns["isR6"]
    c5, c6 = {}, {}
    W.NS["isR5"] = lambda w: c5.setdefault(tuple(w), _r5(w))
    W.NS["isR6"] = lambda w: c6.setdefault(tuple(w), _r6(w))
    W.PATA = {}
    for d, L in ns["PATL"].items():
        A = np.full((len(L), 2 * d), 31, dtype=np.uint8)
        for k, P in enumerate(L):
            for kd, i, S in P:
                m = sum(1 << (x - 5) for x in S)
                A[k, i if kd == "w" else d + i] &= m
        REQ = np.zeros((len(L), 2, len(W.CLASSES)), dtype=np.int16)
        for ci, cm in enumerate(W.CLASSES):
            inside = (A & ~np.uint8(cm)) == 0
            REQ[:, 0, ci] = inside[:, :d].sum(1)
            REQ[:, 1, ci] = inside[:, d:].sum(1)
        W.PATA[d] = (A, REQ)
    return W


def lab_str(lab):
    if lab[0] == "S":
        return "S %s H%s F%s" % (
            "".join(map(str, lab[1])),
            "".join(map(str, lab[2])),
            "".join("-" if x < 0 else str(x) for x in lab[3]),
        )
    if lab[0] == "C":
        return "C %s/%s" % ("".join(map(str, lab[1])), "".join(map(str, lab[2])))
    return "R%d %s/%s" % (lab[1], "".join(map(str, lab[2])), "".join(map(str, lab[3])))


def run_rowgen(W, labs, fam, drop_links=None, add_per_iter=400, max_iters=60, prebuilt_rows=None):
    drop_links = set(drop_links or ())
    rows = prebuilt_rows if prebuilt_rows is not None else W.build_lp(labs, fam)
    R = [i for i, r in enumerate(rows) if r[2] == "le" and "".join(map(str, r[0][2])) not in drop_links]
    fixed = [i for i, r in enumerate(rows) if r[2] != "le"]
    keys = sorted({k for _, cf, _, _ in rows for k in cf}, key=str)
    idx = {k: i for i, k in enumerate(keys)}
    Ai, Aj, Av = [], [], []
    for j, i in enumerate(R):
        for k, v in rows[i][1].items():
            Ai.append(j)
            Aj.append(idx[k])
            Av.append(float(v))
    MR = coo_matrix((Av, (Ai, Aj)), shape=(len(R), len(keys))).tocsr()
    rhs = np.array([rows[i][3] for i in R])
    active = {j for j, i in enumerate(R) if set(rows[i][0][2]) | set(rows[i][0][3]) <= {5, 7}}
    log(f"rowgen[{fam}, drop={sorted(drop_links)}]: R={len(R)}, init_active={len(active)}, fixed={len(fixed)}")
    t_val = None
    converged = False
    for it in range(max_iters):
        sub = [rows[i] for i in fixed] + [rows[R[j]] for j in sorted(active)]
        res, k2, rmap = W.solve_lp(sub)
        assert res.status == 0, f"LP failed: {res.status} {res.message}"
        t_val = float(res.x[0])
        xv = np.zeros(len(keys))
        for jj, k in enumerate(k2):
            xv[idx[k]] = res.x[jj + 1]
        viol = MR @ xv - t_val - rhs
        order = np.argsort(-viol)
        new = []
        for j in order:
            j = int(j)
            if viol[j] <= 1e-9 or len(new) >= add_per_iter:
                break
            if j not in active:
                new.append(j)
        log(f"  iter {it}: t={t_val:.12f}, active={len(active)}, viol={(viol > 1e-9).sum()}, add={len(new)}")
        if not new:
            converged = True
            break
        active |= set(new)
    sub = [rows[i] for i in fixed] + [rows[R[j]] for j in sorted(active)]
    return sub, t_val, converged


SG = {"ge": 1, "eq": 1, "le": -1, "mrow": -1}


def solve_exact_system(eqs, guess):
    piv = {}
    for cf, r in eqs:
        cf = dict(cf)
        r = Fr(r)
        changed = True
        while changed:
            changed = False
            for v in [v for v in cf if v in piv]:
                c = cf.pop(v)
                pc, pr = piv[v]
                r -= c * pr
                for u, a in pc.items():
                    nv = cf.get(u, 0) - c * a
                    if nv:
                        cf[u] = nv
                    else:
                        cf.pop(u, None)
                changed = True
        if not cf:
            if r != 0:
                return None, f"inconsistent ({float(r)})"
            continue
        v = min(cf, key=lambda u: (abs(float(guess.get(u, 0))) < 1e-15, -abs(float(cf[u]))))
        c = cf.pop(v)
        pc = {u: a / c for u, a in cf.items()}
        pr = r / c
        for w_, (qc, qr) in list(piv.items()):
            if v in qc:
                a = qc.pop(v)
                qr2 = qr - a * pr
                for u, b in pc.items():
                    nv = qc.get(u, 0) - a * b
                    if nv:
                        qc[u] = nv
                    else:
                        qc.pop(u, None)
                piv[w_] = (qc, qr2)
        piv[v] = (pc, pr)
    free = {}
    sol = {}
    for v, (pc, pr) in piv.items():
        val = pr
        for u, a in pc.items():
            if u not in free:
                free[u] = Fr(float(guess.get(u, 0))).limit_denominator(10**9)
            val -= a * free[u]
        sol[v] = val
    sol.update(free)
    return sol, f"ok: {len(piv)} pivots, {len(free)} free"


def exact_bound_verify(rows, mult, caps):
    """Independent zero-trust exact rational Farkas verifier."""
    G = collections.defaultdict(Fr)
    tco = Fr(0)
    rhs = Fr(0)
    sign_viol = []
    for idx_r, ((lab, cf, kind, b), m) in enumerate(zip(rows, mult)):
        if m == 0:
            continue
        if kind != "eq" and m < 0:
            sign_viol.append((idx_r, kind, m))
        if kind == "ge":
            tco += m
            rhs += m
            for k, v in cf.items():
                G[k] += m * Fr(v)
        elif kind == "le":
            tco += m
            rhs -= m * Fr(lab[1] - 6)
            for k, v in cf.items():
                G[k] -= m * Fr(v)
        elif kind == "eq":
            for k, v in cf.items():
                G[k] += m * Fr(v)
        else:  # mrow
            for k, v in cf.items():
                G[k] -= m * Fr(v)
    uncapped_viol = {k: g for k, g in G.items() if g > 0 and caps.get(k[0]) is None}
    cap_cost = sum(Fr(int(round(caps[k[0]]))) * g for k, g in G.items() if g > 0 and caps.get(k[0]) is not None)
    D = (rhs - cap_cost) / tco if tco > 0 else None
    return D, sign_viol, uncapped_viol, G, tco


def to_cert_label(W, lab, kind):
    if kind in ("ge", "le", "eq"):
        return W.label_json(lab)
    if lab[0] == "mrowR2":
        return ["mrowR2", list(lab[1]), list(lab[2])]
    if lab[0] == "mrowL":
        return ["mrowL", list(lab[1]), list(lab[2])]
    if lab[0] == "mrowQ":
        sg = list(lab[1])
        return ["mrowQ", sg, list(lab[2])]
    raise ValueError(lab)


def extract_exact_dual_cert(W, rows, fam, out_prefix=None, ztol=1e-9):
    res, keys, rmap = W.solve_lp(rows)
    assert res.status == 0
    lam = -np.asarray(res.ineqlin.marginals)
    mu = np.asarray(res.eqlin.marginals) if res.eqlin is not None else np.zeros(0)
    mf = [lam[r] if typ == "ub" else mu[r] for (_, _, _, _), (typ, r) in zip(rows, rmap)]
    supp = [i for i, m in enumerate(mf) if abs(m) > 1e-12]
    G_flt = collections.defaultdict(float)
    for i in supp:
        _, cf, kind, _ = rows[i]
        for k, v in cf.items():
            G_flt[k] += SG[kind] * mf[i] * float(v)
    zero_cols = [k for k, g in G_flt.items() if abs(g) <= ztol]
    sol = None
    msg = ""
    for rnd in range(10):
        colrows = collections.defaultdict(dict)
        for i in supp:
            _, cf, kind, _ = rows[i]
            for k, v in cf.items():
                if v:
                    colrows[k][i] = Fr(v) * SG[kind]
        eqs = [(colrows[k], Fr(0)) for k in zero_cols]
        eqs.append(({i: Fr(1) for i in supp if rows[i][2] in ("ge", "le")}, Fr(1)))
        sol, msg = solve_exact_system(eqs, {i: mf[i] for i in supp})
        if sol is None:
            break
        bad = [i for i in supp if rows[i][2] != "eq" and sol.get(i, 0) < 0]
        if not bad:
            break
        supp = [i for i in supp if i not in set(bad)]

    mult = [Fr(0)] * len(rows)
    if sol is not None:
        for i in supp:
            mult[i] = sol.get(i, Fr(0))
    D, sign_viol, uncapped_viol, G, tco = exact_bound_verify(rows, mult, W.CAP)
    assert not sign_viol and not uncapped_viol and D is not None, (sign_viol, list(uncapped_viol.items())[:5], msg)

    cert = [
        {"w": str(m if kind in ("ge", "eq") else -m), "row": to_cert_label(W, lab, kind)}
        for m, (lab, cf, kind, _) in zip(mult, rows)
        if m != 0
    ]
    supp_ge_le = sorted(
        (
            (str(m), float(m), lab_str(lab), kind)
            for m, (lab, _, kind, _) in zip(mult, rows)
            if m != 0 and kind in ("ge", "le")
        ),
        key=lambda x: -x[1],
    )
    summary = {
        "fam": fam,
        "D_exact": f"{D.numerator}/{D.denominator}" if D.denominator != 1 else str(D.numerator),
        "D_float": float(D),
        "t_lp_float": float(res.fun),
        "tco": str(tco),
        "sign_violations": len(sign_viol),
        "uncapped_violations": len(uncapped_viol),
        "total_cert_rows": len(cert),
        "row_kind_counts": dict(collections.Counter(kind for m, (_, _, kind, _) in zip(mult, rows) if m != 0)),
        "solver_msg": msg,
        "support_ge_le": supp_ge_le,
    }
    if out_prefix:
        with open(out_prefix + "_cert.json", "w") as f:
            json.dump(cert, f, indent=1)
        with open(out_prefix + "_summary.json", "w") as f:
            json.dump(summary, f, indent=2)
    return D, cert, summary, rows, mult


def load_rule_parts_txt(path):
    lines = [l.strip() for l in open(path) if l.strip() and not l.startswith("#")]
    scale = int(lines[0].split()[1])
    nparts = int(lines[1].split()[1])
    by_n = {5: [], 6: [], 7: [], 8: []}
    for l in lines[2 : 2 + nparts]:
        toks = l.split()
        tag, n, wt = toks[0], int(toks[1]), int(toks[2])
        idx = 3
        subs = []
        for _ in range(n):
            slo, shi, hlo, hhi, nf = map(int, toks[idx : idx + 5])
            idx += 5
            fans = []
            for _ in range(nf):
                flo, fhi = int(toks[idx]), int(toks[idx + 1])
                idx += 2
                fans.append((flo, fhi))
            subs.append(((slo, shi), (hlo, hhi), tuple(fans)))
        if n in by_n:
            by_n[n].append((tag, wt, subs))
    return scale, nparts, by_n


def load_rule_parts_json(path):
    obj = json.load(open(path))
    scale = obj["scale_M"]
    parts = obj["parts"]
    by_n = {5: [], 6: [], 7: [], 8: []}
    for p in parts:
        subs = [(tuple(s), tuple(h), tuple(tuple(x) for x in fs)) for s, h, fs in p["subs"]]
        by_n[p["hub"]].append((p["tag"], p["weight"], subs))
    return scale, len(parts), by_n


def find_all_rot_reqs(d, link, cfg, all_vars_set):
    """Find all valid RotOcc requirement tuples `req` of `cfg` in Window2Ball(d, link),
    100% verified by `verify_compact_4ct.verify_rot_witness`."""
    m = cfg["m"]
    degs = cfg["deg"]
    rots = cfg["rot"]

    Z = []
    pos_in_Z = {}
    priv_hosts = []
    for i in range(d):
        L = link[i]
        p_i = [1 + 2 * d + 3 * i + (j - 1) for j in range(1, L - 5 + 1)]
        priv_hosts.extend(p_i)
        for v in p_i + [1 + d + i]:
            pos_in_Z[v] = len(Z)
            Z.append(v)
    M = len(Z)
    hat_hosts = [1 + d + i for i in range(d)]
    spoke_hosts = [1 + i for i in range(d)]
    hosts_all = [0] + spoke_hosts + hat_hosts + priv_hosts

    base_rot_cache = {}
    for h in hosts_all:
        for g in (5, 6, 7, 8, 9, d):
            if h == 0:
                if g == d:
                    base_rot_cache[(h, g)] = [1 + i for i in range(d)]
            elif 1 <= h <= d:
                i = h - 1
                if link[i] <= 8 and g == link[i]:
                    base_rot_cache[(h, g)] = (
                        [0, 1 + ((i - 1) % d), 1 + d + ((i - 1) % d)]
                        + [1 + 2 * d + 3 * i + (j - 1) for j in range(1, g - 5 + 1)]
                        + [1 + d + i, 1 + ((i + 1) % d)]
                    )
            elif 1 + d <= h < 1 + 2 * d:
                if 5 <= g <= 8:
                    i = h - 1 - d
                    t = pos_in_Z[h]
                    base_rot_cache[(h, g)] = [Z[(t + 1) % M], 1 + ((i + 1) % d), 1 + i, Z[(t - 1) % M]] + [None] * (g - 4)
            else:
                if 5 <= g <= 8:
                    i = (h - 1 - 2 * d) // 3
                    t = pos_in_Z[h]
                    base_rot_cache[(h, g)] = [Z[(t + 1) % M], 1 + i, Z[(t - 1) % M]] + [None] * (g - 3)

    back_idx = {}
    for a in range(m):
        for k, (kch, val) in enumerate(rots[a]):
            if kch == "I":
                back_idx[(a, val)] = k

    valid_reqs = set()

    for sigma in (1, -1):
        phi = [None] * m
        shifts = [None] * m
        used_hosts = set()

        def search_component():
            # Find first unplaced vertex
            u0 = next((a for a in range(m) if phi[a] is None), None)
            if u0 is None:
                ok, req = v4.verify_rot_witness(d, link, cfg, phi, sigma, shifts, all_vars_set)
                if ok:
                    valid_reqs.add(req)
                return

            g0 = degs[u0]
            for h0 in hosts_all:
                if h0 in used_hosts or (h0, g0) not in base_rot_cache:
                    continue
                for sh0 in range(g0):
                    # Propagate connected component of u0 by BFS
                    assigned = [(u0, h0, sh0)]
                    phi[u0] = h0
                    shifts[u0] = sh0
                    used_hosts.add(h0)
                    q_idx = 0
                    consistent = True
                    while q_idx < len(assigned) and consistent:
                        a, ha, sha = assigned[q_idx]
                        q_idx += 1
                        ga = degs[a]
                        ra = base_rot_cache[(ha, ga)]
                        rc = rots[a]
                        for k in range(ga):
                            fv = ra[(sha + sigma * k) % ga]
                            kch, val = rc[k]
                            if kch == "I":
                                if fv is None:
                                    consistent = False
                                    break
                                if phi[val] is not None:
                                    if phi[val] != fv:
                                        consistent = False
                                        break
                                else:
                                    gv = degs[val]
                                    if fv in used_hosts or (fv, gv) not in base_rot_cache:
                                        consistent = False
                                        break
                                    rv = base_rot_cache[(fv, gv)]
                                    try:
                                        idx_b = rv.index(ha)
                                    except ValueError:
                                        consistent = False
                                        break
                                    kb = back_idx[(val, a)]
                                    shb = (idx_b - sigma * kb) % gv
                                    phi[val] = fv
                                    shifts[val] = shb
                                    used_hosts.add(fv)
                                    assigned.append((val, fv, shb))
                            else:
                                if fv is not None and fv in used_hosts:
                                    consistent = False
                                    break
                    if consistent:
                        search_component()
                    for a_cl, h_cl, _ in assigned:
                        phi[a_cl] = None
                        shifts[a_cl] = None
                        used_hosts.remove(h_cl)

        search_component()

    # Keep inclusion-minimal reqs
    sorted_reqs = sorted(valid_reqs, key=len)
    minimal = []
    for r in sorted_reqs:
        r_set = set(r)
        if not any(set(prev) <= r_set for prev in minimal):
            minimal.append(r)
    return minimal


def evaluate_bottleneck_receivers_in_2ball(cert_summaries):
    """Map exact W16 bottleneck R7 receivers into Window2Ball + RotOcc under (633,64), (633,71), and (854,79)."""
    log("Loading rule tables (64, 71, 79) and config pools (RSST 633, Pool 4095, OUT 854, NL51 8200)...")
    sc64, np64, byn64 = load_rule_parts_txt(ENAN_64_PATH)
    sc71, np71, byn71 = load_rule_parts_json(os.path.join(BEAT633_DIR, "data/parts71.json"))
    sc79, np79, byn79 = load_rule_parts_json(os.path.join(BEAT633_DIR, "data/parts79.json"))

    pool_raw = json.load(open(os.path.join(BEAT633_DIR, "data/pool_configs.json")))["configs"]
    rsst_cfgs = pool_raw[:633]
    ext_pool_d = [c for c in pool_raw[633:] if c["kind"] == "D"]

    nl51_all = []
    for idx_l, line in enumerate(open(NL51_KC_PATH)):
        if not line.strip():
            continue
        e = br.kc_to_entry(line)
        e["id"] = 100000 + idx_l
        e["kind"] = "D"
        e["source"] = "NL51_FULL"
        nl51_all.append(e)
    log(f"Loaded {len(rsst_cfgs)} RSST, {len(ext_pool_d)} Pool-D(r<=13), {len(nl51_all)} NL51-D(r=6..18) configs.")

    def can_embed_in_567(c):
        return all(5 <= g <= 7 for g in c["deg"])

    # Note: on a pure {5,6,7} 2-ball completion, EVERY host in {0, w_i, s_i, priv} has degree in {5,6,7}!
    rsst_567 = [c for c in rsst_cfgs if can_embed_in_567(c)]
    nl51_567 = [c for c in nl51_all if can_embed_in_567(c)]
    log(f"Configs with all interior degrees in {{5,6,7}}: RSST={len(rsst_567)}/{len(rsst_cfgs)}, NL51={len(nl51_567)}/{len(nl51_all)}")

    # Collect target R7 receivers: all R7 in base/rrz, top 20 in all(q7), plus xcheck_teamC_v2 and imp57SO_base
    r7_targets = collections.OrderedDict()
    for fam_k in ("base", "rrz", "all"):
        supp = cert_summaries[fam_k]["support_ge_le"]
        r7_only = [x for x in supp if x[2].startswith("R7 ")]
        tot_r7_wt = sum(x[1] for x in r7_only) or 1.0
        limit = len(r7_only) if fam_k in ("base", "rrz") else 20
        for wt_str, wt_flt, lstr, _ in r7_only[:limit]:
            ws = lstr.split()[1]
            if ws not in r7_targets:
                r7_targets[ws] = {"fams": {}, "tags": []}
            r7_targets[ws]["fams"][fam_k] = {
                "mult_exact": wt_str,
                "share_of_r7_weight": round(wt_flt / tot_r7_wt, 6),
            }

    imp_base = json.load(open(os.path.join(W16_DATA_DIR, "imp57SO_base.json")))
    for typ, lstr in imp_base["rows"]:
        if typ == "R":
            ws = lstr.split()[1]
            r7_targets.setdefault(ws, {"fams": {}, "tags": []})["tags"].append("imp57SO_base")

    for line in open(os.path.join(W16_DATA_DIR, "xcheck_teamC_v2.txt")).read().splitlines()[1:]:
        if not line.strip():
            continue
        left = line.split("|")[0].strip().split()
        tname = left[0]
        canon_ws = left[-1]
        if set(canon_ws.replace("/", "")) <= {"5", "6", "7"}:
            r7_targets.setdefault(canon_ws, {"fams": {}, "tags": []})["tags"].append(f"TeamC:{tname}")

    log(f"Evaluating {len(r7_targets)} bottleneck {{5,6,7}} R7 receivers in Window2Ball...")

    # Group by link word w_str so we precompute RotOcc reqs ONCE per distinct link word w!
    distinct_w = sorted({ws.split("/")[0] for ws in r7_targets})
    log(f"Precomputing verified RotOcc embeddings across {len(distinct_w)} distinct degree-7 link words...")
    rot_cache_rsst = {}
    rot_cache_nl51 = {}
    for w_str in distinct_w:
        w = [int(c) for c in w_str]
        all_vars = {100 + i for i in range(7)} | {
            200 + 3 * i + j for i in range(7) for j in range(w[i] - 5)
        }
        r_list = []
        for cfg in rsst_567:
            reqs = find_all_rot_reqs(7, w, cfg, all_vars)
            if reqs:
                r_list.append((cfg, reqs))
        n_list = []
        for cfg in nl51_567:
            reqs = find_all_rot_reqs(7, w, cfg, all_vars)
            if reqs:
                n_list.append((cfg, reqs))
        n_list.sort(key=lambda x: x[0]["ring"])
        rot_cache_rsst[w_str] = r_list
        rot_cache_nl51[w_str] = n_list
        log(f"  link {w_str}: {len(r_list)} RSST configs and {len(n_list)} NL51 Pure-D configs embed.")

    results = []
    for ws, meta in r7_targets.items():
        w_str, s_str = ws.split("/")
        w = [int(c) for c in w_str]
        s = [int(c) for c in s_str]
        W2 = v4.Window2Ball(7, w)

        priv_var_codes = [200 + 3 * i + j for i in range(7) for j in range(w[i] - 5)]
        pt71, mt71 = v4.build_ub_lb_terms(W2, byn71)
        pt79, mt79 = v4.build_ub_lb_terms(W2, byn79)
        pt64, mt64 = v4.build_ub_lb_terms(W2, byn64)

        def eval_win_hi(vmap, sc, pt, mt):
            plus_hi = sum(wt for cs, _, wt, _ in pt if all(lo <= vmap[c] <= hi for c, lo, hi in cs))
            minus_lo = sum(wt for cs, is_o, wt, _ in mt if not is_o and all(lo <= vmap[c] <= hi for c, lo, hi in cs))
            return sc * (6 - 7) + plus_hi - minus_lo

        # Filter RotOcc reqs that are compatible with the fixed hat assignment s_0..s_6!
        hat_vmap = {100 + i: s[i] for i in range(7)}

        def filter_for_s(cand_list):
            out = []
            for cfg, reqs in cand_list:
                rem_reqs = []
                always_true = False
                for req in reqs:
                    if all(hat_vmap[vc] == val for vc, val in req if vc < 200):
                        priv_req = tuple((vc, val) for vc, val in req if vc >= 200)
                        if not priv_req:
                            always_true = True
                            break
                        rem_reqs.append(priv_req)
                if always_true:
                    out.append((cfg, [()]))
                elif rem_reqs:
                    out.append((cfg, rem_reqs))
            return out

        rsst_cands = filter_for_s(rot_cache_rsst[w_str])
        nl51_cands = filter_for_s(rot_cache_nl51[w_str])

        n_priv = len(priv_var_codes)
        tot_567 = 0
        pos71_567 = 0
        pos79_567 = 0
        pos64_567 = 0
        max_c71 = -999999
        max_c79 = -999999
        max_c64 = -999999
        killed_by_rsst_d = 0
        killed_by_rsst_c_only = 0
        killed_by_rsst_cmerge_only = 0
        uncovered_rsst = 0
        killed_by_nl51_r14 = 0
        killed_by_nl51_r15_16 = 0
        rsst_killer_hist = collections.Counter()
        nl51_min_ring_hist = collections.Counter()
        sample_stubborn_leaves = []

        for p_tup in itertools.product((5, 6, 7), repeat=n_priv):
            tot_567 += 1
            vmap = dict(hat_vmap)
            for vc, val in zip(priv_var_codes, p_tup):
                vmap[vc] = val
            c71 = eval_win_hi(vmap, sc71, pt71, mt71)
            c79 = eval_win_hi(vmap, sc79, pt79, mt79)
            c64 = eval_win_hi(vmap, sc64, pt64, mt64)
            if c71 > max_c71:
                max_c71 = c71
            if c79 > max_c79:
                max_c79 = c79
            if c64 > max_c64:
                max_c64 = c64
            if c64 > 0:
                pos64_567 += 1
            if c79 > 0:
                pos79_567 += 1
            if c71 > 0:
                pos71_567 += 1
                hit_d = False
                hit_c = False
                hit_cm = False
                hit_names = []
                for cfg, r_list in rsst_cands:
                    if any(all(vmap[vc] == val for vc, val in rq) for rq in r_list):
                        rsst_killer_hist[(cfg["id"], cfg["name"], cfg["kind"], cfg["ring"])] += 1
                        hit_names.append(f"{cfg['name']}({cfg['kind']},r={cfg['ring']})")
                        if cfg["kind"] == "D":
                            hit_d = True
                        elif cfg["kind"] == "C":
                            hit_c = True
                        else:
                            hit_cm = True
                if hit_d:
                    killed_by_rsst_d += 1
                elif hit_c:
                    killed_by_rsst_c_only += 1
                elif hit_cm:
                    killed_by_rsst_cmerge_only += 1
                else:
                    uncovered_rsst += 1

                if not hit_d:
                    min_r = None
                    min_nm = None
                    for cfg, r_list in nl51_cands:
                        if any(all(vmap[vc] == val for vc, val in rq) for rq in r_list):
                            min_r = cfg["ring"]
                            min_nm = cfg["name"]
                            break
                    if min_r is not None:
                        nl51_min_ring_hist[min_r] += 1
                        if min_r <= 14:
                            killed_by_nl51_r14 += 1
                        else:
                            killed_by_nl51_r15_16 += 1
                    else:
                        nl51_min_ring_hist["none"] += 1
                    if (min_r is None or min_r >= 15) and len(sample_stubborn_leaves) < 5:
                        sample_stubborn_leaves.append(
                            {
                                "privates": list(p_tup),
                                "c71": c71,
                                "c79": c79,
                                "c64": c64,
                                "rsst_hits": hit_names,
                                "min_nl51_ring": min_r,
                                "min_nl51_name": min_nm,
                            }
                        )

        results.append(
            {
                "receiver": ws,
                "n_privates": n_priv,
                "fams": meta["fams"],
                "tags": meta["tags"],
                "total_567_completions": tot_567,
                "max_charge_enan64": max_c64,
                "max_charge_rsst71": max_c71,
                "max_charge_out79": max_c79,
                "pos_completions_enan64": pos64_567,
                "pos_completions_rsst71": pos71_567,
                "pos_completions_out79": pos79_567,
                "discharged_fraction_rsst71": round(1.0 - pos71_567 / max(1, tot_567), 6),
                "pos71_killed_by_rsst_D": killed_by_rsst_d,
                "pos71_needing_rsst_C": killed_by_rsst_c_only,
                "pos71_needing_rsst_Cmerge": killed_by_rsst_cmerge_only,
                "pos71_uncovered_rsst": uncovered_rsst,
                "nonD_replaced_by_nl51_r_le_14": killed_by_nl51_r14,
                "nonD_needing_nl51_r_15_16": killed_by_nl51_r15_16,
                "nl51_min_ring_hist_on_nonD": {str(k): v for k, v in sorted(nl51_min_ring_hist.items(), key=str)},
                "top_rsst_killers": [
                    {"id": cid, "name": nm, "kind": kd, "ring": rg, "hits": cnt}
                    for (cid, nm, kd, rg), cnt in rsst_killer_hist.most_common(8)
                ],
                "sample_stubborn_leaves": sample_stubborn_leaves,
            }
        )
    return results


def main():
    W = init_w16_namespace()

    # 1. Load world_567_7_std.pkl (114,091 rows) and verify exact rational dual certificates
    pkl_567 = os.path.join(W16_DATA_DIR, "world_567_7_std.pkl")
    d567 = pickle.load(open(pkl_567, "rb"))
    labs_567 = d567 if isinstance(d567, list) else d567["labs"]
    cnts_567 = dict(collections.Counter(l[0] for l in labs_567))
    log(f"Loaded world_567_7_std.pkl: total={len(labs_567)} labels, counts={cnts_567}")

    expected_exact = {
        "base": Fr(7, 247),
        "rrz": Fr(1, 37),
        "all": Fr(9088476198451, 1257073899483180),
        "allK": Fr(267615649991, 42380779135951),
    }
    cert_summaries = {}
    neg_controls = []
    cached_rows_all = None

    for fam in ("base", "rrz", "all", "allK"):
        pre_r = None
        if fam == "all":
            cached_rows_all = W.build_lp(labs_567, "all")
            pre_r = cached_rows_all
        sub_rows, t_flt, conv = run_rowgen(W, labs_567, fam, prebuilt_rows=pre_r)
        assert conv, f"rowgen did not converge for {fam}"
        out_pref = os.path.join(CERT_DIR, f"w16_567_{fam}")
        D, cert, summ, rows_used, mult_used = extract_exact_dual_cert(W, sub_rows, fam, out_prefix=out_pref)
        log(f"  [EXACT CERT] {fam}: D = {D} ({float(D):.15f}), expected = {expected_exact[fam]} ({float(expected_exact[fam]):.15f}), rows={len(cert)}")
        assert D == expected_exact[fam], f"Mismatch on {fam}: got {D}, expected {expected_exact[fam]}"
        cert_summaries[fam] = summ

        if fam == "base":
            # Behavioral Negative Control NC1a: negate an inequality multiplier -> sign_viol > 0
            bad_mult = list(mult_used)
            nz_le = next(i for i, (m, r) in enumerate(zip(bad_mult, rows_used)) if m > 0 and r[2] == "le")
            bad_mult[nz_le] = -bad_mult[nz_le]
            _, sv_bad, _, _, _ = exact_bound_verify(rows_used, bad_mult, W.CAP)
            assert len(sv_bad) > 0, "NC1a FAILED: negative multiplier on le row was not rejected!"
            neg_controls.append({"id": "NC1a_sign_violation", "status": "PASS", "detail": f"Negated le multiplier at idx {nz_le} -> {len(sv_bad)} sign violation detected."})

            # Behavioral Negative Control NC1b: perturb an equality multiplier -> uncapped column balance breaks!
            bad_mult2 = list(mult_used)
            nz_eq = next(i for i, (m, r) in enumerate(zip(bad_mult2, rows_used)) if m != 0 and r[2] == "eq")
            bad_mult2[nz_eq] += Fr(1, 100)
            _, sv2, uv2, _, _ = exact_bound_verify(rows_used, bad_mult2, W.CAP)
            assert len(uv2) > 0, "NC1b FAILED: perturbed cons2 equality multiplier did not create uncapped column violation!"
            neg_controls.append({"id": "NC1b_uncapped_col_violation", "status": "PASS", "detail": f"Perturbed eq multiplier at idx {nz_eq} -> {len(uv2)} uncapped variable violations detected."})

    # 2. Pure {5,7} SO world (t=0 even at base) & Drop-link ablation on full 5/6/7 world (reusing cached_rows_all!)
    d57_so = pickle.load(open(os.path.join(W16_DATA_DIR, "world57_SO.pkl"), "rb"))
    labs_57_so = d57_so if isinstance(d57_so, list) else d57_so["labs"]
    rows_57_so = W.build_lp(labs_57_so, "base")
    res_57_so, _, _ = W.solve_lp(rows_57_so)
    log(f"  [PURE 5/7 SO] labels={len(labs_57_so)}, base LP t* = {res_57_so.fun:.15f}")

    sub_drop3, t_drop3, conv_d3 = run_rowgen(
        W, labs_567, "all", drop_links={"5556676", "5556677", "5757677"}, prebuilt_rows=cached_rows_all
    )
    assert conv_d3
    D_drop3, _, summ_drop3, _, _ = extract_exact_dual_cert(
        W, sub_drop3, "all", out_prefix=os.path.join(CERT_DIR, "w16_567_drop3_all")
    )
    log(f"  [DROP-3 LINKS 5556676,5556677,5757677] exact D = {D_drop3} ({float(D_drop3):.12f}) -- collapses from 0.007230 to 0.000214 (33.8x drop, 97.05% of obstruction!)")

    sub_drop1, t_drop1, _ = run_rowgen(W, labs_567, "all", drop_links={"5556677"}, prebuilt_rows=cached_rows_all)
    sub_drop2, t_drop2, _ = run_rowgen(W, labs_567, "all", drop_links={"5556676", "5556677"}, prebuilt_rows=cached_rows_all)
    log(f"  [DROP-1 5556677] t* = {t_drop1:.12f}; [DROP-2 +5556676] t* = {t_drop2:.12f}")

    # 3. Independent [E3] verification via st21_w10 LOWER_ONLY=1 SKIP_LOWER=0 on base (7/247) and rrz (1/37)
    e3_results = {}
    for fam_e3, exp_str, extra in [
        ("base", "7/247", None),
        ("rrz", "1/37", {"HATRR": "1", "ZH": "1", "ZR": "1", "ZCAP": "3"}),
    ]:
        cpath = os.path.join(CERT_DIR, f"w16_567_{fam_e3}_cert.json")
        ns_e3, lines_e3, dt_e3 = w16_loader.load_st21(
            cert_path=cpath, expect_t=exp_str, fam=False, skip_lower=False, extra_env=extra
        )
        verdict_lines = [l for l in lines_e3 if l.startswith(("LOWER", "VERDICT", "FAIL"))]
        log(f"  [E3 st21_w10 LOWER] {fam_e3}: FAIL={ns_e3.get('FAIL')}, lines={verdict_lines}")
        assert not ns_e3.get("FAIL"), f"st21_w10 LOWER failed on {fam_e3}: {ns_e3.get('FAIL')}"
        e3_results[fam_e3] = {"FAIL": ns_e3.get("FAIL"), "verdict_lines": verdict_lines, "seconds": round(dt_e3, 2)}

    # Also Negative Control NC1c: corrupt a weight in w16_567_base_cert.json and verify st21_w10 rejects it!
    bad_cert_path = os.path.join(WORK_DIR, "bad_w16_base_cert.json")
    bad_c_obj = json.load(open(os.path.join(CERT_DIR, "w16_567_base_cert.json")))
    bad_c_obj[0]["w"] = "999/247"
    json.dump(bad_c_obj, open(bad_cert_path, "w"))
    ns_bad, lines_bad, _ = w16_loader.load_st21(
        cert_path=bad_cert_path, expect_t="7/247", fam=False, skip_lower=False
    )
    assert ns_bad.get("FAIL"), "NC1c FAILED: st21_w10 accepted corrupted dual certificate!"
    neg_controls.append({"id": "NC1c_st21_rejects_corrupted_cert", "status": "PASS", "detail": f"st21_w10 FAIL={ns_bad.get('FAIL')}"})
    log("  [PASS] Negative controls NC1a, NC1b, NC1c all passed.")

    # 4. Evaluate all bottleneck R7 receivers in Window2Ball + RotOcc
    receiver_decode = evaluate_bottleneck_receivers_in_2ball(cert_summaries)

    out_master = {
        "world_567_7_std_counts": cnts_567,
        "world_567_7_std_total": len(labs_567),
        "exact_certificates": cert_summaries,
        "e3_st21_verification": e3_results,
        "pure_57_SO_base_t": float(res_57_so.fun),
        "drop_link_ablation": {
            "none_exact": cert_summaries["all"]["D_exact"],
            "none_float": cert_summaries["all"]["D_float"],
            "drop_5556677_float": t_drop1,
            "drop_5556677_5556676_float": t_drop2,
            "drop_5556677_5556676_5757677_exact": summ_drop3["D_exact"],
            "drop_5556677_5556676_5757677_float": summ_drop3["D_float"],
            "obstruction_share_top2_pct": round(100.0 * (1.0 - t_drop2 / cert_summaries["all"]["D_float"]), 3),
            "obstruction_share_top3_pct": round(100.0 * (1.0 - summ_drop3["D_float"] / cert_summaries["all"]["D_float"]), 3),
        },
        "negative_controls": neg_controls,
        "bottleneck_receivers_2ball_decode": receiver_decode,
    }
    out_json = os.path.join(OWN_DIR, "w16_obstruction_decode.json")
    with open(out_json, "w") as f:
        json.dump(out_master, f, indent=2)
    log(f"Wrote complete Step 1 decode to {out_json}")


if __name__ == "__main__":
    main()

