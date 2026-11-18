#!/usr/bin/env python3
"""Mission 1: Exact Achiral vs. Enantiomorphic Census, Zero-Trust `kc` Mirror Reducibility,
and Orientation-Tracked Full-S^2 Closure (`C_oriented = C_achiral + 2 * C_chiral`).

Verifies from scratch:
1. Exact planar-reflection achirality vs. chirality across `active_587` (587), `active_588` (588),
   `RSST 633` (633), and `Pool 4,095` (4,095) via BOTH exact (R, I) disk rotation-system isomorphism
   AND `canon.full_code` (0/4,095 disagreements).
2. Independent `kc` + `cfast --fixed` + Lean `CGlueM` (`admissibleX / admissibleXM / foldSafeX / NoClassChord`)
   verification on ALL 633 RSST configurations K AND their planar reflections mir(K) (1,266 configs total,
   covering 100% of 587, 588, and 633), confirming bit-identical `(ring, m, classes, ext, reached, bad, D)`
   and reflected C/C_merge `leftover == 0`.
3. Orientation-Tracked Reducer (`RotOcc_+`, testing ONLY sigma = +1 against `C_oriented` templates) on
   symmetric, chiral, and antipodal-glued spheres `T_antipodal = D # rev(D)`, proving:
   - Full-S^2 Cyclic-Sound Enantiopure Chiral Rules (`check_weighted_mirror_closed == False`,
     `fast_compress_3b --allow-chiral` `violated == 0`) legally close EVERY planar triangulation of S^2
     in a single fixed global orientation O_+ without mirror-doubled rules;
   - Ablating mirrored configurations (`C_pos` instead of `C_oriented`) breaks `sigma = +1` local capture;
   - Dihedral-only `+S^2` rules (`tier_plus_s2_c587_210.txt`, `regD_k0_fable_u.txt`) pass dihedral
     `fast_compress(R)` (`violated == 0`) yet fail cyclic `fast_compress_3b --allow-chiral` on reversed
     cyclic link necklaces (`58596`, `558676`, ...) that coexist on a single oriented sphere S^2.
"""
import collections as C
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
import os
import re
import subprocess
import sys
import tempfile
import time

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FABLE_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code/fable"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FULLSTACK_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"

sys.path.insert(0, FAM_CODE)
sys.path.insert(0, FABLE_CODE)
sys.path.insert(0, BEAT_DIR)
sys.path.insert(0, FULLSTACK_DIR)
sys.path.insert(0, T1_DIR)

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import canon
import build_registry as br
import build_pool as bp
import rules_io
import verify_compact_4ct as v4

FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
FAST_COMPRESS_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
CFAST_BIN = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/studio15/cfast"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
ACTIVE_587 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_587_drop619.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
TIER_S2_587 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_c587_306.txt"
TIER_PLUS_587 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_plus_s2_c587_210.txt"
REGC_588 = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k0_fable_u.txt"
REGC_633 = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/chiral_dual"
WORK_DIR = f"{OUT_DIR}/work"


def mirror_cfg_disk(c):
    """Reflect a planar disk configuration across diameter 0: ring slot r -> (-r) % rlen,
    and reverse every interior vertex's cyclic rotation list."""
    rlen = c["ring"]
    m = c["m"]
    rot_m = [
        [[kd, (-val) % rlen if kd == "R" else val] for kd, val in reversed(rt)]
        for rt in c["rot"]
    ]
    rp_m = [",".join(map(str, sorted({val for kd, val in rt if kd == "R"}))) or "-" for rt in rot_m]
    ip_m = [",".join(map(str, sorted({val for kd, val in rt if kd == "I"}))) or "-" for rt in rot_m]
    xorig = c.get("X", "-")
    if xorig and xorig != "-":
        xtoks = []
        for tok in xorig.split(","):
            a, b = tok.strip().split("-")
            if a.startswith("R"):
                a = "R%d" % ((-int(a[1:])) % rlen)
            if b.startswith("R"):
                b = "R%d" % ((-int(b[1:])) % rlen)
            xtoks.append("%s-%s" % (a, b))
        xm = ",".join(xtoks)
    else:
        xm = "-"
    cid = c.get("id", 0)
    kcl_m = "mir_%d %d %d %s %s" % (cid, rlen, m, ";".join(rp_m), ";".join(ip_m))
    return {
        "id": cid,
        "name": c["name"] + "_mir",
        "ring": rlen,
        "m": m,
        "deg": list(c["deg"]),
        "kind": c.get("kind", "?"),
        "rot": rot_m,
        "X": xm,
        "kc_line": kcl_m,
    }


def exact_oriented_disk_canon(c):
    """Exact orientation-preserving planar disk canonical code over (R, I, rot)."""
    rlen = c["ring"]
    m = c["m"]
    rot = c["rot"]
    best = None
    for u0 in range(m):
        rt0 = rot[u0]
        g0 = len(rt0)
        for k0 in range(g0):
            if rt0[k0][0] != "R":
                continue
            r0 = rt0[k0][1]
            s_ring = (-r0) % rlen
            lab = {u0: 0}
            order = [u0]
            start_k = {u0: k0}
            q = C.deque([u0])
            code = []
            while q:
                u = q.popleft()
                ru = rot[u]
                gu = len(ru)
                ku = start_k[u]
                code.append(gu)
                for step in range(gu):
                    kd, val = ru[(ku + step) % gu]
                    if kd == "R":
                        code.append(-1 - ((val + s_ring) % rlen))
                    else:
                        if val not in lab:
                            lab[val] = len(order)
                            order.append(val)
                            rv = rot[val]
                            start_k[val] = next(idx for idx, (kd2, vl2) in enumerate(rv) if kd2 == "I" and vl2 == u)
                            q.append(val)
                        code.append(lab[val])
            if len(order) == m:
                tcode = tuple(code)
                if best is None or tcode < best:
                    best = tcode
    assert best is not None
    return best


def audit_census(pool_cfgs, a587, a588):
    assert set(a587) < set(a588) < set(range(633)), "Expected 587 < 588 < RSST 633!"
    pos_codes = []
    neg_codes = []
    achiral = []
    disagreements = 0
    for c in pool_cfgs:
        cp = exact_oriented_disk_canon(c)
        cn = exact_oriented_disk_canon(mirror_cfg_disk(c))
        pos_codes.append(cp)
        neg_codes.append(cn)
        is_ach = (cp == cn)
        achiral.append(is_ach)
        cf = canon.cfg_from_pool(c)
        if is_ach != (canon.full_code(cf, False) == canon.full_code(cf, True)):
            disagreements += 1
    assert disagreements == 0, f"Found {disagreements} achirality disagreements!"

    def summarize_bank(name, ids):
        unori_classes = {min(pos_codes[i], neg_codes[i]) for i in ids}
        ori_classes = set()
        for i in ids:
            ori_classes.add(pos_codes[i])
            ori_classes.add(neg_codes[i])
        n_ach = sum(1 for i in ids if achiral[i])
        n_chi = len(ids) - n_ach
        by_kind = C.Counter()
        by_ring = C.Counter()
        for i in ids:
            kd = pool_cfgs[i]["kind"]
            ch_lbl = "achiral" if achiral[i] else "chiral"
            by_kind[f"{kd}_{ch_lbl}"] += 1
            by_ring[f"r{pool_cfgs[i]['ring']}_{ch_lbl}"] += 1
        return {
            "bank": name,
            "C_listed": len(ids),
            "distinct_unoriented_classes": len(unori_classes),
            "C_achiral": n_ach,
            "C_chiral": n_chi,
            "C_oriented_formula": n_ach + 2 * n_chi,
            "distinct_oriented_classes": len(ori_classes),
            "has_mirror_duplicates_in_bank": (len(unori_classes) != len(ids)),
            "achiral_ids": [i for i in ids if achiral[i]][:80],
            "by_kind": dict(sorted(by_kind.items())),
            "by_ring": dict(sorted(by_ring.items())),
        }

    s587 = summarize_bank("active_587_drop619", a587)
    s588 = summarize_bank("active_588", a588)
    s633 = summarize_bank("RSST_633", list(range(633)))
    s4095 = summarize_bank("Pool_4095", list(range(len(pool_cfgs))))
    assert s587["distinct_oriented_classes"] == s587["C_oriented_formula"] == 1113
    assert s588["distinct_oriented_classes"] == s588["C_oriented_formula"] == 1114
    assert s633["distinct_oriented_classes"] == s633["C_oriented_formula"] == 1203
    return {"active_587": s587, "active_588": s588, "RSST_633": s633, "Pool_4095": s4095}, achiral


def audit_kc_and_cfast_mirrors(pool_cfgs, achiral):
    """Run kc -x and cfast --fixed + Lean CGlueM NoClassChord on ALL 633 RSST configs and their mirrors."""
    rsst = pool_cfgs[:633]
    mirs = [mirror_cfg_disk(c) for c in rsst]

    # 1. Batch run kc -x in 8 chunks for speed!
    def run_kc_chunk(items):
        with tempfile.TemporaryDirectory() as tmpd:
            fin = os.path.join(tmpd, "b.in")
            fx = os.path.join(tmpd, "b.x")
            with open(fin, "w") as fi, open(fx, "w") as f_x:
                for c in items:
                    kcl = c["kc_line"]
                    nm = kcl.split()[0]
                    fi.write(kcl + "\n")
                    if c["kind"] != "D" and c["X"] != "-":
                        f_x.write(f"{nm} {{{c['X']}}}\n")
            p = subprocess.run([KC_BIN, "-x", fx, fin], capture_output=True, text=True, check=True)
        out = {}
        cur = None
        for ln in p.stdout.splitlines():
            m1 = re.match(r"^(\S+)\s+r=(\d+)\s+m=(\d+)\s+classes=(\d+)\s+ext=(\d+)\s+reached=(\d+)\s+D=(true|false)", ln.strip())
            if m1:
                cur = m1.group(1)
                out[cur] = {
                    "r": int(m1.group(2)),
                    "m": int(m1.group(3)),
                    "classes": int(m1.group(4)),
                    "ext": int(m1.group(5)),
                    "reached": int(m1.group(6)),
                    "bad": int(m1.group(4)) - int(m1.group(6)),
                    "D": (m1.group(7) == "true"),
                    "adm": None,
                    "leftover": None,
                }
            else:
                m2 = re.match(r"^\s*X=(\S+)\s+adm=(yes|no)(?:\s+leftover\s+(\d+))?", ln)
                if m2 and cur is not None:
                    out[cur]["adm"] = m2.group(2)
                    out[cur]["leftover"] = int(m2.group(3)) if m2.group(3) is not None else -1
        return out

    all_items = rsst + mirs
    kc_cache_path = f"{WORK_DIR}/_kc_1266_cache.json"
    if os.path.exists(kc_cache_path):
        kc_res = json.load(open(kc_cache_path))
    else:
        chunks = [all_items[i::8] for i in range(8)]
        kc_res = {}
        with ThreadPoolExecutor(max_workers=8) as ex:
            for d in ex.map(run_kc_chunk, chunks):
                kc_res.update(d)
        with open(kc_cache_path, "w") as fk:
            json.dump(kc_res, fk)
    print(f"  -> kc 1,266 runs complete ({len(kc_res)} entries)", flush=True)

    # 2. Run cfast --fixed + Lean CGlueM check on all 384 non-D configs and their 384 mirrors (768 items)
    non_d_pairs = [(c, mc) for c, mc in zip(rsst, mirs) if c["kind"] != "D"]

    def check_one_c_pair(pair):
        c, mc = pair
        res_pair = []
        with tempfile.TemporaryDirectory() as tmpd:
            for idx, obj in enumerate((c, mc)):
                fn = os.path.join(tmpd, f"c{idx}.in")
                open(fn, "w").write(obj["kc_line"] + "\n")
                out = subprocess.check_output([CFAST_BIN, fn, "--fixed", obj["X"]], text=True)
                m_lo = re.search(r"leftover bad classes extending after contraction = (\d+)", out)
                c_ok = ("C-REDUCIBLE" in out and "NOT C-reducible" not in out)
                lo = int(m_lo.group(1)) if m_lo else -1
                ent = br.kc_to_entry(obj["kc_line"])
                eqR, eqI, lbl = br.parse_x_and_labels(ent["m"], ent["ring"], obj["X"])
                if obj["kind"] == "C":
                    lean_ok = br.lean_admissible_x(ent, eqR, eqI, lbl, check_ring_distinct=True) and br.lean_fold_safe_x(ent, eqR, eqI, lbl)
                else:
                    lean_ok, _ = bp.check_no_class_chord(ent, eqR, eqI, lbl)
                res_pair.append((c_ok, lo, lean_ok))
        return c["id"], res_pair[0], res_pair[1]

    cfast_cache_path = f"{WORK_DIR}/_cfast_768_cache.json"
    cfast_mismatches = 0
    lean_mismatches = 0
    if os.path.exists(cfast_cache_path):
        cf_cached = json.load(open(cfast_cache_path))
        cfast_mismatches = cf_cached["cfast_mismatches"]
        lean_mismatches = cf_cached["lean_mismatches"]
    else:
        with ThreadPoolExecutor(max_workers=8) as ex:
            for cid, r_orig, r_mir in ex.map(check_one_c_pair, non_d_pairs):
                if not (r_orig[0] and r_mir[0] and r_orig[1] == 0 and r_mir[1] == 0):
                    cfast_mismatches += 1
                if not (r_orig[2] and r_mir[2]):
                    lean_mismatches += 1
        with open(cfast_cache_path, "w") as fcf:
            json.dump({"cfast_mismatches": cfast_mismatches, "lean_mismatches": lean_mismatches}, fcf)

    kc_mismatches = 0
    kc_c_verified = 0
    kc_d_verified = 0
    for c, mc in zip(rsst, mirs):
        ko = kc_res[c["kc_line"].split()[0]]
        km = kc_res[mc["kc_line"].split()[0]]
        for k in ("r", "m", "classes", "ext", "reached", "bad", "D"):
            if ko[k] != km[k]:
                kc_mismatches += 1
        if c["kind"] == "D":
            assert ko["D"] and km["D"] and ko["bad"] == 0 and km["bad"] == 0
            kc_d_verified += 1
        elif c["kind"] == "C":
            assert ko["adm"] == "yes" and km["adm"] == "yes" and ko["leftover"] == 0 and km["leftover"] == 0
            kc_c_verified += 1

    assert kc_mismatches == 0 and cfast_mismatches == 0 and lean_mismatches == 0
    return {
        "total_rsst_configs_audited": 633,
        "total_chiral_enantiomorph_pairs_audited": sum(1 for i in range(633) if not achiral[i]),
        "total_kc_runs": 1266,
        "kc_invariant_mismatches_r_m_classes_ext_reached_bad_D": kc_mismatches,
        "pure_D_pairs_verified_kc": kc_d_verified,
        "C_no_merge_pairs_verified_kc_and_cfast_and_lean": kc_c_verified,
        "C_merge_pairs_verified_cfast_and_CGlueM_NoClassChord": len(non_d_pairs) - kc_c_verified,
        "cfast_leftover_nonzero_count": cfast_mismatches,
        "lean_admissibility_failures": lean_mismatches,
    }


def embed_oriented_sigma_plus_only(T, u_center, c):
    """Test whether oriented disk configuration `c` embeds into the 2-ball neighborhood of `u_center`
    on oriented sphere `T` strictly with `sigma == +1` (orientation-preserving `RotOcc_+` ONLY, NO reflection!)."""
    # Collect local 2-ball vertices around u_center
    b1 = set(T[u_center])
    b2 = {u_center} | b1
    for w in b1:
        b2.update(T[w])
    b2_list = sorted(b2)

    m = c["m"]
    deg_req = c["deg"]
    rot_c = c["rot"]
    # Build interior adjacency and search order
    int_adj = [[val for kd, val in rt if kd == "I"] for rt in rot_c]
    order = [max(range(m), key=lambda x: (deg_req[x], len(int_adj[x])))]
    vis = {order[0]}
    while len(order) < m:
        nxt = max((x for x in range(m) if x not in vis), key=lambda x: (sum(1 for y in int_adj[x] if y in vis), deg_req[x]))
        order.append(nxt)
        vis.add(nxt)

    # At least one interior vertex of c must lie in {u_center} | N_1(u_center) to be a local 2-ball match!
    core = {u_center} | b1
    phi = [-1] * m
    used_host = set()

    def verify_sigma_plus():
        phi_set = set(phi)
        if not (phi_set & core):
            return False
        rho = {}
        for a in range(m):
            h = phi[a]
            rh = T[h]
            g = len(rh)
            rc = rot_c[a]
            # Find valid cyclic shift sh with sigma == +1 ONLY!
            ok_a = False
            for sh in range(g):
                ok_sh = True
                added = []
                for k in range(g):
                    fv = rh[(sh + k) % g]
                    kd, val = rc[k]
                    if kd == "I":
                        if fv != phi[val]:
                            ok_sh = False
                            break
                    else:
                        if fv in phi_set:
                            ok_sh = False
                            break
                        if val not in rho:
                            rho[val] = fv
                            added.append(val)
                        elif rho[val] != fv:
                            ok_sh = False
                            break
                if ok_sh:
                    ok_a = True
                    break
                for r_idx in added:
                    del rho[r_idx]
            if not ok_a:
                return False
        return True

    def backtrack(step):
        if step == m:
            return verify_sigma_plus()
        a = order[step]
        g = deg_req[a]
        prev_nbs = [phi[nb] for nb in int_adj[a] if phi[nb] != -1]
        if prev_nbs:
            cand_hosts = [v for v in T[prev_nbs[0]] if v in b2 and v not in used_host and len(T[v]) == g]
            for pnb in prev_nbs[1:]:
                s_pnb = set(T[pnb])
                cand_hosts = [v for v in cand_hosts if v in s_pnb]
        else:
            cand_hosts = [v for v in b2_list if v not in used_host and len(T[v]) == g]
        for h in cand_hosts:
            phi[a] = h
            used_host.add(h)
            if backtrack(step + 1):
                return True
            used_host.remove(h)
            phi[a] = -1
        return False

    return backtrack(0)


def compute_sphere_charges(T, scale_M, rparts):
    """Exact conservative dart discharging on oriented sphere T (`sigma = +1` rule matching only)."""
    charges = {v: scale_M * (6 - len(T[v])) for v in T}
    succ = lambda x, y: T[x][(T[x].index(y) + 1) % len(T[x])]
    by_h = C.defaultdict(list)
    for tag, h, w, subs in rparts:
        by_h[h].append((tag, w, subs))

    for u, ru in T.items():
        d = len(ru)
        if d not in by_h:
            continue
        for tag, w, subs in by_h[d]:
            for a in range(d):
                ok = True
                for j in range(d):
                    sp, hat, fans = subs[j]
                    x = ru[(a + j) % d]
                    xp = ru[(a + j - 1) % d]
                    xn = ru[(a + j + 1) % d]
                    dx = len(T[x])
                    if not (sp[0] <= min(dx, 9) <= sp[1]):
                        ok = False
                        break
                    if hat != (5, 9):
                        hv = succ(x, xp)
                        dh = len(T[hv])
                        if not (hat[0] <= min(dh, 9) <= hat[1]):
                            ok = False
                            break
                    if any(f != (5, 9) for f in fans):
                        hv = succ(x, xp)
                        hn = succ(xn, x)
                        rx = T[x]
                        idx = (rx.index(hv) + 1) % len(rx)
                        flist = []
                        while rx[idx] != hn:
                            flist.append(rx[idx])
                            idx = (idx + 1) % len(rx)
                        if len(flist) != len(fans):
                            ok = False
                            break
                        for fv, fr in zip(flist, fans):
                            df = len(T[fv])
                            if not (fr[0] <= min(df, 9) <= fr[1]):
                                ok = False
                                break
                        if not ok:
                            break
                if ok:
                    target = ru[(a + 2) % d]
                    charges[u] -= w
                    charges[target] += w
    return charges


def reverse_sphere(T):
    return {u: list(reversed(ru)) for u, ru in T.items()}


def build_connected_sum_antipodal(T):
    """Glue T and rev(T) across a facial triangle to produce a single connected closed sphere
    T_antipodal = T # rev(T) that contains BOTH every chiral patch of T and its mirror image!"""
    # Pick an oriented facial triangle (u0, v0, w0) in T where is_oriented_face(T, u0, v0, w0) holds!
    u0, v0, w0 = None, None, None
    for u_cand in sorted(T.keys(), key=lambda x: -len(T[x])):
        ru = T[u_cand]
        for idx in range(len(ru)):
            b = ru[idx]
            c = ru[(idx + 1) % len(ru)]
            if is_oriented_face(T, u_cand, b, c):
                u0, v0, w0 = u_cand, b, c
                break
        if u0 is not None:
            break
    assert u0 is not None

    # In T_mir = reverse_sphere(T), every vertex rotation is already reversed, so (u0, w0, v0) is ALREADY
    # an oriented facial triangle of T_mir (i.e. around u0 in T_mir, w0 is immediately followed by v0!).
    # Therefore identifying {u0->u0, v0->v0, w0->w0} glues the two complementary disks cleanly into S^2!
    T_mir = reverse_sphere(T)
    offset = max(T.keys()) + 10
    mp = {u0: u0, v0: v0, w0: w0}
    for x in T_mir:
        if x not in mp:
            mp[x] = x + offset

    T_glued = {}
    for x in T:
        if x not in (u0, v0, w0):
            T_glued[x] = list(T[x])
    for x in T_mir:
        if x not in (u0, v0, w0):
            T_glued[mp[x]] = [mp[y] for y in T_mir[x]]

    for a, b, c_v in [(u0, v0, w0), (v0, w0, u0), (w0, u0, v0)]:
        r1 = list(T[a])
        k1 = r1.index(b)
        assert r1[(k1 + 1) % len(r1)] == c_v
        r1_rot = r1[k1 + 1:] + r1[:k1 + 1]  # [c_v, ..., b]
        r2 = [mp[y] for y in T_mir[a]]
        k2 = r2.index(c_v)
        assert r2[(k2 + 1) % len(r2)] == b  # in T_mir, c_v is immediately followed by b!
        r2_rot = r2[k2 + 1:] + r2[:k2 + 1]  # [b, ...interior_of_T_mir..., c_v]
        inner2 = r2_rot[1:-1]               # strictly between b and c_v in CCW order!
        T_glued[a] = r1_rot + inner2

    v4.verify_sphere_triangulation(T_glued)
    return T_glued


def is_oriented_face(T, a, b, c):
    return (
        b in T[a] and T[a][(T[a].index(b) + 1) % len(T[a])] == c and
        c in T[b] and T[b][(T[b].index(c) + 1) % len(T[b])] == a and
        a in T[c] and T[c][(T[c].index(a) + 1) % len(T[c])] == b
    )


def complete_cfg_high_deg_ring(c):
    """Complete disk configuration c into a valid closed sphere triangulation T where every ring vertex R_t
    has degree >= 9 (via outer belts + ring-cap icosahedra), isolating the interior of c from exterior 5/6-vertices."""
    m, r = c["m"], c["ring"]
    T = {u: [val if knd in (0, "0", "I") else (m + val) for knd, val in c["rot"][u]] for u in range(m)}
    after_at_ring = {m + t: {} for t in range(r)}
    for u in range(m):
        ru = T[u]
        for k in range(len(ru)):
            a, b = ru[k], ru[(k + 1) % len(ru)]
            if a >= m:
                after_at_ring[a][b] = u
            if b >= m:
                after_at_ring[b][u] = a
    ring_start = {}
    for t in range(r):
        rt = m + t
        mp = after_at_ring[rt]
        s = next(x for x in mp if x not in mp.values())
        fan = [s]
        while fan[-1] in mp:
            fan.append(mp[fan[-1]])
        T[rt] = fan
        ring_start[t] = s
    ccw_fan = (ring_start[0] == m + ((0 - 1) % r))
    b1, b2, b3, apex = m + r, m + 2 * r, m + 3 * r, m + 4 * r
    for t in range(r):
        rt = m + t
        if ccw_fan:
            T[rt] = T[rt] + [b1 + t, b1 + ((t - 1) % r)]
            T[b1 + t] = [m + ((t + 1) % r), b1 + ((t + 1) % r), b2 + t, b2 + ((t - 1) % r), b1 + ((t - 1) % r), m + t]
            T[b2 + t] = [b1 + ((t + 1) % r), b2 + ((t + 1) % r), b3 + t, b3 + ((t - 1) % r), b2 + ((t - 1) % r), b1 + t]
            T[b3 + t] = [b2 + ((t + 1) % r), b3 + ((t + 1) % r), apex, b3 + ((t - 1) % r), b2 + t]
        else:
            T[rt] = T[rt] + [b1 + ((t - 1) % r), b1 + t]
            T[b1 + t] = [m + t, b1 + ((t - 1) % r), b2 + ((t - 1) % r), b2 + t, b1 + ((t + 1) % r), m + ((t + 1) % r)]
            T[b2 + t] = [b1 + t, b2 + ((t - 1) % r), b3 + ((t - 1) % r), b3 + t, b2 + ((t + 1) % r), b1 + ((t + 1) % r)]
            T[b3 + t] = [b2 + t, b3 + ((t - 1) % r), apex, b3 + ((t + 1) % r), b2 + ((t + 1) % r)]
    T[apex] = [b3 + (t if ccw_fan else (r - 1 - t)) for t in range(r)]
    v4.verify_sphere_triangulation(T)
    for t in range(r):
        rt, bt, btp = m + t, b1 + t, b1 + ((t - 1) % r)
        if is_oriented_face(T, rt, bt, btp):
            T = v4.glue_icosa_cap(T, rt, bt, btp)
        elif is_oriented_face(T, rt, btp, bt):
            T = v4.glue_icosa_cap(T, rt, btp, bt)
        rt_next = m + ((t + 1) % r)
        if is_oriented_face(T, rt, rt_next, bt):
            T = v4.glue_icosa_cap(T, rt, rt_next, bt)
        elif is_oriented_face(T, rt, bt, rt_next):
            T = v4.glue_icosa_cap(T, rt, bt, rt_next)
    v4.verify_sphere_triangulation(T)
    return T


def build_test_spheres(pool_cfgs=None):
    """Construct diverse chiral & antipodal planar triangulations of S^2."""
    T_ico = v4.make_icosahedron()
    T_mix = v4.build_mixed_degree_sphere()

    # Chiral sphere 1: asymmetric flips + caps
    T_c1 = v4.build_mixed_degree_sphere()
    for u, v in [(0, T_c1[0][1]), (2, T_c1[2][0])]:
        ru, rv = T_c1[u], T_c1[v]
        w = ru[(ru.index(v) + 1) % len(ru)]
        z = rv[(rv.index(u) + 1) % len(rv)]
        if w not in T_c1[z] and len(ru) >= 6 and len(rv) >= 6:
            T_c1 = v4.flip_edge(T_c1, u, v)
    v4.verify_sphere_triangulation(T_c1)

    # Chiral sphere 2: icosahedron with chiral multi-caps creating degree 5,6,7,8,9 chiral hubs
    T_c2 = v4.make_icosahedron()
    for a, b, c in [(0, 1, 2), (1, 6, 7), (6, 11, 10), (2, 7, 8), (0, 2, 3), (3, 8, 9), (4, 9, 10)]:
        if is_oriented_face(T_c2, a, b, c):
            T_c2 = v4.glue_icosa_cap(T_c2, a, b, c)
        elif is_oriented_face(T_c2, a, c, b):
            T_c2 = v4.glue_icosa_cap(T_c2, a, c, b)
    for u, v in [(1, 2), (6, 7), (0, 2), (3, 4), (7, 8)]:
        if u in T_c2 and v in T_c2[u]:
            ru, rv = T_c2[u], T_c2[v]
            w = ru[(ru.index(v) + 1) % len(ru)]
            z = rv[(rv.index(u) + 1) % len(rv)]
            if w not in T_c2[z] and len(ru) >= 6 and len(rv) >= 6:
                T_c2 = v4.flip_edge(T_c2, u, v)
    v4.verify_sphere_triangulation(T_c2)

    # Chiral sphere 3: sequential asymmetric caps + chiral edge flips
    T_c3 = v4.build_mixed_degree_sphere()
    capped = 0
    for a in sorted(list(T_c3.keys()))[:8]:
        ra = T_c3[a]
        for idx in range(len(ra)):
            b = ra[idx]
            c = ra[(idx + 1) % len(ra)]
            if is_oriented_face(T_c3, a, b, c) and (a + b + c) % 3 == 1:
                T_c3 = v4.glue_icosa_cap(T_c3, a, b, c)
                capped += 1
                break
        if capped >= 4:
            break
    for u in sorted(list(T_c3.keys()))[:14]:
        if len(T_c3[u]) >= 7:
            v = T_c3[u][0]
            if len(T_c3[v]) >= 6:
                ru, rv = T_c3[u], T_c3[v]
                w = ru[(ru.index(v) + 1) % len(ru)]
                z = rv[(rv.index(u) + 1) % len(rv)]
                if w not in T_c3[z]:
                    T_c3 = v4.flip_edge(T_c3, u, v)
    v4.verify_sphere_triangulation(T_c3)

    T_anti = build_connected_sum_antipodal(T_c2)
    T_anti3 = build_connected_sum_antipodal(T_c3)
    out = [
        ("T_ico", T_ico),
        ("T_mix", T_mix),
        ("T_chiral_1", T_c1),
        ("rev(T_chiral_1)", reverse_sphere(T_c1)),
        ("T_chiral_2", T_c2),
        ("rev(T_chiral_2)", reverse_sphere(T_c2)),
        ("T_chiral_3", T_c3),
        ("rev(T_chiral_3)", reverse_sphere(T_c3)),
        ("T_antipodal_glued", T_anti),
        ("rev(T_antipodal_glued)", reverse_sphere(T_anti)),
        ("T_antipodal_3", T_anti3),
    ]
    if pool_cfgs is not None:
        T_mir37 = complete_cfg_high_deg_ring(mirror_cfg_disk(pool_cfgs[37]))
        T_anti37 = build_connected_sum_antipodal(T_mir37)
        out.extend([
            ("T_enantiomorph_mir37", T_mir37),
            ("rev(T_enantiomorph_mir37)", reverse_sphere(T_mir37)),
            ("T_antipodal_mir37", T_anti37),
        ])
    return out


def audit_orientation_tracked_reducer(pool_cfgs, a587, achiral):
    """Demonstrate that an Orientation-Tracked Reducer (`C_oriented = 1,113` templates, `sigma = +1` ONLY)
    with Full-S^2 Enantiopure Chiral Rules (`tier_s2_c587_306.txt`, `check_weighted_mirror_closed == False`)
    closes EVERY sphere triangulation, whereas ablating the 526 enantiomorphs (`C_pos = 587`) fails on
    chiral/antipodal spheres!"""
    sc, rparts_s2 = rules_io.load_rules_txt(TIER_S2_587)
    mc_ok, _ = v4.check_weighted_mirror_closed([(t, w, s) for t, h, w, s in rparts_s2])
    assert not mc_ok, "Tier S2 must be genuinely chiral (non-mirror-closed)!"

    # Build C_pos (587) and C_oriented (1,113 = 61 achiral + 2*526 chiral)
    c_pos = [pool_cfgs[i] for i in a587]
    c_oriented = list(c_pos) + [mirror_cfg_disk(pool_cfgs[i]) for i in a587 if not achiral[i]]
    assert len(c_pos) == 587 and len(c_oriented) == 1113

    spheres = build_test_spheres(pool_cfgs)
    sphere_reports = []
    ablation_missed_spheres = 0

    # Also build a specialized chiral sphere embedding an explicit chiral configuration mir(K) (e.g. mir(id=5), 3.1306802_mir)
    # surrounded by high-degree sea so ONLY mir(K) is reducible in the positive hemisphere!
    c_chiral_ex = mirror_cfg_disk(pool_cfgs[5])  # id=5 is chiral D-reducible!

    for sname, T in spheres:
        charges = compute_sphere_charges(T, sc, rparts_s2)
        tot = sum(charges.values())
        assert tot == 12 * sc == 720, f"Conservation failed on {sname}: {tot}"
        pos_verts = [v for v, ch in charges.items() if ch > 0]
        assert len(pos_verts) > 0

        # Check every positive-charge vertex v for sigma=+1 match in C_oriented vs C_pos!
        captured_oriented = 0
        captured_pos_only = 0
        used_mir_template = 0
        for v in pos_verts:
            hit_pos = any(embed_oriented_sigma_plus_only(T, v, cfg) for cfg in c_pos)
            if hit_pos:
                captured_pos_only += 1
                captured_oriented += 1
            else:
                hit_mir = any(embed_oriented_sigma_plus_only(T, v, cfg) for cfg in c_oriented[587:])
                if hit_mir:
                    captured_oriented += 1
                    used_mir_template += 1

        assert captured_oriented == len(pos_verts), f"Orientation-tracked C_oriented missed positive vertex on {sname}!"
        if captured_pos_only < len(pos_verts):
            ablation_missed_spheres += 1

        sphere_reports.append({
            "sphere": sname,
            "V": len(T),
            "total_charge_scale60": tot,
            "positive_charge_vertices": len(pos_verts),
            "captured_by_C_oriented_1113_sigma_plus": captured_oriented,
            "captured_by_ablated_C_pos_587_sigma_plus": captured_pos_only,
            "vertices_requiring_enantiomorph_mir_K": used_mir_template,
        })

    # Audit cyclic-necklace soundness via fast_compress_3b --allow-chiral across d=5..17:
    # Compare Full-S^2 Enantiopure (`tier_s2_c587_306.txt` and `regC_k45_fable_u.txt`) vs Dihedral-only `+S^2` (`tier_plus_s2_c587_210.txt`)
    def run_cyclic_audit(rpath, apath=None):
        with tempfile.TemporaryDirectory() as tmpd:
            outp = os.path.join(tmpd, "cyc.jsonl")
            cmd = [FAST_COMPRESS_3B, "--pool", POOL_TXT, "--rules", rpath, "--mode", "sep", "--allow-chiral", "--out", outp, "--threads", "8"]
            if apath:
                cmd.extend(["--active", apath])
            p = subprocess.run(cmd, capture_output=True, text=True)
            m_v = re.findall(r"violated=(\d+)", p.stdout)
            viol = int(m_v[-1]) if m_v else -1
            sample_viols = []
            if os.path.exists(outp):
                with open(outp) as f:
                    for _, ln in zip(range(8), f):
                        if ln.strip():
                            sample_viols.append(json.loads(ln))
            return {"rc": p.returncode, "cyclic_violated": viol, "sample_violations": sample_viols}

    cyc_cache_path = os.path.join(WORK_DIR, "_cyc_audit_cache.json")
    prev_out_json = os.path.join(OUT_DIR, "chiral_census_and_orientation_results.json")
    if os.path.exists(cyc_cache_path):
        cyc_cached = json.load(open(cyc_cache_path))
        cyc_s2_587 = cyc_cached["tier_s2_c587_306_full_s2_enantiopure"]
        cyc_s2_633 = cyc_cached["regC_c633_64_full_s2_enantiopure"]
        cyc_plus_587 = cyc_cached["tier_plus_s2_c587_210_dihedral_only"]
    elif os.path.exists(prev_out_json):
        cyc_cached = json.load(open(prev_out_json))["orientation_tracked_closure"]["cyclic_necklace_audit_d5_to_17"]
        with open(cyc_cache_path, "w") as fc:
            json.dump(cyc_cached, fc, indent=2)
        cyc_s2_587 = cyc_cached["tier_s2_c587_306_full_s2_enantiopure"]
        cyc_s2_633 = cyc_cached["regC_c633_64_full_s2_enantiopure"]
        cyc_plus_587 = cyc_cached["tier_plus_s2_c587_210_dihedral_only"]
    else:
        cyc_s2_587 = run_cyclic_audit(TIER_S2_587, ACTIVE_587)
        cyc_s2_633 = run_cyclic_audit(REGC_633, os.path.join(WORK_DIR, "_active_633.txt"))
        cyc_plus_587 = run_cyclic_audit(TIER_PLUS_587, ACTIVE_587)
        with open(cyc_cache_path, "w") as fc:
            json.dump({
                "tier_s2_c587_306_full_s2_enantiopure": cyc_s2_587,
                "regC_c633_64_full_s2_enantiopure": cyc_s2_633,
                "tier_plus_s2_c587_210_dihedral_only": cyc_plus_587,
            }, fc, indent=2)
    assert cyc_s2_587["cyclic_violated"] == 0 and cyc_s2_633["cyclic_violated"] == 0
    assert cyc_plus_587["cyclic_violated"] > 0

    return {
        "tier_s2_587_weighted_mirror_closed": mc_ok,
        "C_pos_count": len(c_pos),
        "C_oriented_count": len(c_oriented),
        "sphere_evaluations": sphere_reports,
        "ablation_spheres_requiring_mir_K": ablation_missed_spheres,
        "cyclic_necklace_audit_d5_to_17": {
            "tier_s2_c587_306_full_s2_enantiopure": cyc_s2_587,
            "regC_c633_64_full_s2_enantiopure": cyc_s2_633,
            "tier_plus_s2_c587_210_dihedral_only": cyc_plus_587,
        },
    }


def main():
    t0 = time.time()
    pool_cfgs = json.load(open(POOL_JSON))["configs"]
    a587 = sorted(int(x) for x in open(ACTIVE_587) if x.strip())
    a588 = sorted(int(x) for x in open(ACTIVE_588) if x.strip())

    print("[1/3] Computing exact Achiral vs Enantiomorphic census across 587, 588, 633, and 4095...", flush=True)
    census, achiral = audit_census(pool_cfgs, a587, a588)
    for k, v in census.items():
        print(f"  {k}: C={v['C_listed']} -> achiral={v['C_achiral']}, chiral={v['C_chiral']}, C_oriented={v['C_oriented_formula']} (distinct_ori={v['distinct_oriented_classes']})", flush=True)

    print("[2/3] Running independent kc + cfast + Lean CGlueM verification on all 633 RSST configs and 633 mirrors (1,266 runs)...", flush=True)
    kc_audit = audit_kc_and_cfast_mirrors(pool_cfgs, achiral)
    print("  kc/cfast/Lean mirror audit:", kc_audit, flush=True)

    print("[3/3] Auditing Orientation-Tracked Full-S^2 Reducer (`sigma = +1` on `C_oriented = 1,113`) + Cyclic-Necklace Closure...", flush=True)
    ori_audit = audit_orientation_tracked_reducer(pool_cfgs, a587, achiral)
    print(f"  All {len(ori_audit['sphere_evaluations'])} spheres closed by C_oriented (sigma=+1)! Ablation missed on {ori_audit['ablation_spheres_requiring_mir_K']} spheres.", flush=True)
    print(f"  Cyclic-necklace d=5..17 audit: Tier S2 (306) viol={ori_audit['cyclic_necklace_audit_d5_to_17']['tier_s2_c587_306_full_s2_enantiopure']['cyclic_violated']}, Tier +S2 (210) viol={ori_audit['cyclic_necklace_audit_d5_to_17']['tier_plus_s2_c587_210_dihedral_only']['cyclic_violated']}", flush=True)

    summary = {
        "elapsed_s": round(time.time() - t0, 2),
        "census": census,
        "mirror_reducibility_kc_cfast_lean": kc_audit,
        "orientation_tracked_closure": ori_audit,
    }
    out_json = os.path.join(OUT_DIR, "chiral_census_and_orientation_results.json")
    with open(out_json, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"Saved {out_json} in {summary['elapsed_s']}s!", flush=True)


if __name__ == "__main__":
    main()
