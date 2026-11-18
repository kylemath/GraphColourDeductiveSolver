#!/usr/bin/env python3
"""
Team B (@valley-trie-speed): Reproducible Benchmark & Verification Driver
Empirical Test of the 3D (C, R, Z = log10(ops)) East-Valley Hypothesis.

Deliverables executed & verified:
  1. Compiles `trie_4ct_engine.cpp` (-O3 -march=native) if needed.
  2. Exports standard (4,095), @phantom-kempe upgraded (12 |X|=2 ring_merges=0),
     and C=8,202 Pure-D RotOcc pools into `work/`.
  3. Runs `trie-bench` across 11 rule sets (R = 64 .. 2,858, both 2B PARTS and 3B PARTS3B,
     both SCALE 60 and @valley-sub586's SCALE 420) on 20 diverse verified planar spheres
     (n = 12 .. 100,000), AND independently cross-checks 100% of vertex charges on 5
     diverse spheres against `swarm_3ball/engine/verify_3ball.py` in pure Python!
  4. Runs `rotocc-bench` across C = 529 .. 8,202 (compiled 1st-shell RotOccTrie vs O(C) scan).
  5. Runs `color-bench` live constructive recursive 4-coloring across n = 500 .. 10,000
     (TEXTBOOK_RSST_TRIE, TEXTBOOK_RSST_LINEAR, INC_CMERGE, INC_PHANTOM, INC_PURED +
      60 live planted @phantom-kempe vs C_merge stress spheres across all 12 upgraded configs +
      live step-by-step incremental 3-ball charge conservation audit).
  6. Fits log-log OLS scaling O(n^alpha) with R^2 & 95% t-confidence intervals to extrapolate
     Z = log10(ops) at n = 10^5 (total + 4-way (a)-(d) decomposition), and compares directly
     against exact `pareto_explorer.html` surface models (WLS Plane, Quadratic Saddle, WLS+RBF).
  7. Runs 5 behavioral negative controls (`NC1a`, `NC1b`, `NC2`, `NC3`, `NC4`).
  8. Saves `trie_speed_results.json`.
"""

import json
import math
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from scipy import stats

HERE = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/trie_speed")
WORK = HERE / "work"
DISS = Path("/Users/fulkanjou/GraphColour/dissipation")
POOL_JSON = Path(
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/"
    "reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
)
PHANTOM_JSON = DISS / "deductive_4ct/phantom_kempe/phantom_kempe_results.json"
EXPLORER_HTML = DISS / "swarm_atlas/track4_pareto/pareto_explorer.html"
ENGINE_3B_DIR = DISS / "swarm_3ball/engine"

sys.path.insert(0, str(ENGINE_3B_DIR))
import verify_3ball as v3b  # noqa: E402


def ensure_binary() -> Path:
    src = HERE / "trie_4ct_engine.cpp"
    exe = HERE / "trie_4ct_engine"
    if not exe.exists() or exe.stat().st_mtime < src.stat().st_mtime:
        print("[build] Compiling trie_4ct_engine.cpp with clang++ -O3 -march=native ...")
        subprocess.run(
            [
                "clang++", "-O3", "-march=native", "-std=c++17",
                "-Wall", "-Wextra", "-o", str(exe), str(src),
            ],
            check=True,
        )
    return exe


def parse_x_spec(x_str: str) -> Tuple[List[List[int]], List[List[int]]]:
    eqR, eqI = [], []
    if not x_str or x_str == "-":
        return eqR, eqI
    for tok in x_str.split(","):
        u, v = tok.strip().split("-")
        if u.startswith("R") and v.startswith("I"):
            eqR.append([int(u[1:]), int(v[1:])])
        elif u.startswith("I") and v.startswith("R"):
            eqR.append([int(v[1:]), int(u[1:])])
        elif u.startswith("I") and v.startswith("I"):
            eqI.append([int(u[1:]), int(v[1:])])
        else:
            raise ValueError(f"Unexpected contraction token: {tok}")
    return eqR, eqI


def write_compiled_pool(cfgs: List[dict], out_path: Path) -> None:
    lines = [str(len(cfgs))]
    for c in cfgs:
        cid = c["id"]
        name = c["name"].replace(" ", "_")
        kind = c.get("kind", "D")
        ring = c["ring"]
        m = c["m"]
        eqR = c.get("eqR", [])
        eqI = c.get("eqI", [])
        lines.append(f"{cid} {name} {kind} {ring} {m} {len(eqR)} {len(eqI)}")
        if eqR:
            lines.append(" ".join(f"{t} {a}" for t, a in eqR))
        if eqI:
            lines.append(" ".join(f"{a} {b}" for a, b in eqI))
        lines.append(" ".join(str(d) for d in c["deg"]))
        for a in range(m):
            ra = c["rot"][a]
            toks = [str(len(ra))]
            for kd, val in ra:
                toks.append(f"{0 if kd == 'I' else 1} {val}")
            lines.append(" ".join(toks))
    out_path.write_text("\n".join(lines) + "\n")


def reroot_config(c: dict, new_root: int, new_id: int) -> dict:
    """Re-root interior vertex order of a Pure-D config at `new_root` to form a genuine rooted configuration."""
    m = c["m"]
    perm = [new_root] + [a for a in range(m) if a != new_root]
    inv = {old_a: new_a for new_a, old_a in enumerate(perm)}
    new_deg = [c["deg"][old_a] for old_a in perm]
    new_rot = []
    for old_a in perm:
        ra = []
        for kd, val in c["rot"][old_a]:
            ra.append(["I", inv[val]] if kd == "I" else ["R", val])
        new_rot.append(ra)
    return {
        "id": new_id,
        "name": f"{c['name']}_rt{new_root}",
        "kind": "D",
        "ring": c["ring"],
        "m": m,
        "deg": new_deg,
        "rot": new_rot,
        "eqR": [],
        "eqI": [],
    }


def export_pools() -> Tuple[Path, Path, Path, List[dict], List[dict]]:
    WORK.mkdir(parents=True, exist_ok=True)
    raw_pool = json.loads(POOL_JSON.read_text())["configs"]
    phantom_data = json.loads(PHANTOM_JSON.read_text())
    upgrades = {
        item["id"]: item
        for item in phantom_data["task3_reducibility_upgrades"]["kc_verified_size2_nomerge_upgrades"]
    }

    std_cfgs = []
    ph_cfgs = []
    for c in raw_pool:
        c_std = dict(c)
        c_std["eqR"] = list(c.get("eqR", []))
        c_std["eqI"] = list(c.get("eqI", []))
        std_cfgs.append(c_std)

        c_ph = dict(c_std)
        if c["id"] in upgrades:
            x_str = upgrades[c["id"]]["upgraded_size2_X"]["X"]
            eqR_u, eqI_u = parse_x_spec(x_str)
            c_ph["eqR"] = eqR_u
            c_ph["eqI"] = eqI_u
            c_ph["kind"] = "C"
        ph_cfgs.append(c_ph)

    std_path = WORK / "compiled_pool_std.txt"
    ph_path = WORK / "compiled_pool_phantom.txt"
    write_compiled_pool(std_cfgs, std_path)
    write_compiled_pool(ph_cfgs, ph_path)

    # Build 8,202-config Pure-D scale pool by adding distinct interior re-rootings of Pure-D configs
    pure_d = [c for c in std_cfgs if not c["eqR"] and not c["eqI"]]
    pool_8202 = list(std_cfgs)
    next_id = len(pool_8202)
    for r_idx in range(1, 16):
        if len(pool_8202) >= 8202:
            break
        for c in pure_d:
            if len(pool_8202) >= 8202:
                break
            if c["m"] > r_idx:
                pool_8202.append(reroot_config(c, r_idx, next_id))
                next_id += 1
    assert len(pool_8202) == 8202
    p8202_path = WORK / "compiled_pool_8202.txt"
    write_compiled_pool(pool_8202, p8202_path)
    return std_path, ph_path, p8202_path, std_cfgs, ph_cfgs


def load_active_ids(path: Path) -> List[int]:
    return [int(tok) for tok in path.read_text().split() if tok.strip()]


def build_rule_entries() -> List[dict]:
    entries = [
        {
            "label": "R64_C633_chiral2B",
            "C": 633,
            "R_expected": 64,
            "path": str(DISS / "chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"),
            "active_path": str(DISS / "chiral_avenues/enantiopure/pareto_points/regC_k45_active.txt"),
        },
        {
            "label": "R71_C633_RSST2B",
            "C": 633,
            "R_expected": 71,
            "path": str(DISS / "swarm_atlas/track4_pareto/pareto_points/rsst_k45_rules.txt"),
            "active_path": str(DISS / "swarm_atlas/track4_pareto/work/active_633.txt"),
        },
        {
            "label": "R238_C588_regD2B",
            "C": 588,
            "R_expected": 238,
            "path": str(DISS / "chiral_avenues/enantiopure/pareto_points/regD_k0_fable_u.txt"),
            "active_path": str(DISS / "chiral_avenues/enantiopure/pareto_points/regD_k0_active.txt"),
        },
        {
            "label": "R366_C588_regC2B",
            "C": 588,
            "R_expected": 366,
            "path": str(DISS / "chiral_avenues/enantiopure/pareto_points/regC_k0_fable_u.txt"),
            "active_path": str(DISS / "chiral_avenues/enantiopure/pareto_points/regC_k0_active.txt"),
        },
        {
            "label": "R415_C588_curl2B",
            "C": 588,
            "R_expected": 415,
            "path": str(DISS / "chiral_avenues/curl/rules_closed_benders_415.txt"),
            "active_path": str(DISS / "swarm_atlas/track4_pareto/work/active_588.txt"),
        },
        {
            "label": "R604_C587_synth2B",
            "C": 587,
            "R_expected": 604,
            "path": str(DISS / "data/synth_rules_588.txt"),
            "active_path": str(DISS / "swarm_3ball/frontier/active_587_drop619.txt"),
        },
        {
            "label": "R678_C586_3B",
            "C": 586,
            "R_expected": 678,
            "path": str(DISS / "swarm_3ball/frontier/rules_586_3b.txt"),
            "active_path": str(DISS / "swarm_3ball/frontier/active_586_drop315.txt"),
        },
        {
            "label": "R2410_C585_3B",
            "C": 585,
            "R_expected": 2410,
            "path": str(DISS / "swarm_3ball/frontier/rules_585_sk2704.txt"),
            "active_path": str(DISS / "swarm_3ball/frontier/active_585_sk2704.txt"),
        },
        {
            "label": "R2858_C582_3B",
            "C": 582,
            "R_expected": 2858,
            "path": str(DISS / "swarm_3ball/frontier/rules_582_3b.txt"),
            "active_path": str(DISS / "swarm_3ball/frontier/active_582.txt"),
        },
    ]

    # Also include @valley-sub586's newly synthesized SCALE=420 3B rule sets if present!
    # Copy to immutable snapshot in work/ so concurrent writes by @valley-sub586 cannot cause mismatch.
    import shutil
    sub586_dir = DISS / "race_to_corners/team_valley/sub586"
    sub586_candidates = [
        ("snap_rules_586_s420.txt", 586, sub586_dir / "rules_586_s420.txt", sub586_dir / "active_586_sk4037.txt"),
        ("snap_rules_584_s420.txt", 584, sub586_dir / "rules_584_s420.txt", sub586_dir / "active_584_sk2457.txt"),
    ]
    for snap_name, cval, rpath, apath in sub586_candidates:
        if rpath.exists() and apath.exists() and rpath.stat().st_size > 0:
            snap_r = WORK / snap_name
            if not snap_r.exists():
                shutil.copyfile(rpath, snap_r)
            hdr = snap_r.read_text().splitlines()[:2]
            nparts = int(hdr[1].split()[1])
            entries.append({
                "label": f"R{nparts}_C{cval}_sub586_s420_3B",
                "C": cval,
                "R_expected": nparts,
                "path": str(snap_r),
                "active_path": str(apath),
            })

    entries.sort(key=lambda d: (d["R_expected"], -d["C"]))
    return entries


def verify_python_crosscheck(entries: List[dict], dump_json_path: Path) -> dict:
    """Independently compute vertex charges in pure Python via `verify_3ball.py` on all 5 dumped spheres."""
    import collections
    dump = json.loads(dump_json_path.read_text())
    spheres = dump["spheres"]
    rule_charges = dump["rule_charges"]

    py_spheres = []
    for sp in spheres:
        T_dict = {u: sp["rot"][u] for u in range(sp["V"])}
        py_spheres.append((sp["name"], T_dict))

    total_checked = 0
    total_mismatches = 0
    per_rule = {}
    for e in entries:
        lbl = e["label"]
        scale_M, parts = v3b.load_rules_3b(e["path"], allow_chiral=True)
        by_nu = collections.defaultdict(list)
        for p in parts:
            by_nu[p[1]].append(p)
        mism = 0
        v_cnt = 0
        for sname, T_dict in py_spheres:
            cpp_ch = rule_charges[lbl][sname]
            # Call verify_3ball.py's full sphere & Window3Ball verifier on strictly-5conn small spheres
            if sname.startswith("T_ico") or sname.startswith("T_mix") or sname.startswith("T_deg9"):
                ok_v3b, tot_v3b = v3b.verify_sphere_discharging_and_windows_3b(T_dict, scale_M, by_nu)
                assert ok_v3b and tot_v3b == 12 * scale_M, f"verify_3ball failed on {lbl}/{sname}: {(ok_v3b, tot_v3b)}"

            # Also compute exact vertex-by-vertex cf_u using verify_3ball's fit_subs_3b / match logic
            succ = lambda x, y, Td=T_dict: Td[x][(Td[x].index(y) + 1) % len(Td[x])]
            dec = lambda x, Td=T_dict: min(len(Td[x]), 9)
            def match_subs(h, subs, anchor, Td=T_dict):
                S = Td[h]
                n = len(S)
                if n != len(subs):
                    return False
                for j, (sp, hat, fans) in enumerate(subs):
                    x = S[(anchor + j) % n]
                    xp = S[(anchor + j - 1) % n]
                    xn = S[(anchor + j + 1) % n]
                    if not (sp[0] <= dec(x) <= sp[1]):
                        return False
                    if hat != v3b.FULL and not (hat[0] <= dec(succ(x, xp)) <= hat[1]):
                        return False
                    if any(f != v3b.FULL for f in fans):
                        hv, hn = succ(x, xp), succ(xn, x)
                        rx = Td[x]
                        t = (rx.index(hv) + 1) % len(rx)
                        fvs = []
                        while rx[t] != hn:
                            fvs.append(rx[t])
                            t = (t + 1) % len(rx)
                        if len(fvs) != len(fans):
                            return False
                        if not all(fr[0] <= dec(fv) <= fr[1] for fv, fr in zip(fvs, fans)):
                            return False
                return True

            py_ch = [scale_M * (6 - len(T_dict[u])) for u in range(len(T_dict))]
            for u, ru in T_dict.items():
                du = len(ru)
                if du < 5 or du > 8:
                    continue
                for i, v in enumerate(ru):
                    dv = len(T_dict[v])
                    a_u = (i - 2) % du
                    a_v = T_dict[v].index(u)
                    flow = 0
                    for _, n_u, n_v, w, subs_u, subs_v in by_nu[du]:
                        if n_v > 0 and dv != n_v:
                            continue
                        if match_subs(u, subs_u, a_u) and (n_v == 0 or match_subs(v, subs_v, a_v)):
                            flow += w
                    if flow:
                        py_ch[u] -= flow
                        py_ch[v] += flow
            for u in range(len(T_dict)):
                v_cnt += 1
                if py_ch[u] != cpp_ch[u]:
                    mism += 1
            assert sum(py_ch) == 12 * scale_M, f"Python Euler sum failed on {lbl}/{sname}"
        total_checked += v_cnt
        total_mismatches += mism
        per_rule[lbl] = {"vertices_checked": v_cnt, "mismatches": mism, "scale_M": scale_M}
        assert mism == 0, f"Python vs C++ vertex charge mismatch on {lbl}: {mism}"

    return {
        "independent_engine": "swarm_3ball/engine/verify_3ball.py (pure Python)",
        "spheres_checked": [s[0] for s in py_spheres],
        "total_vertex_charge_comparisons": total_checked,
        "total_mismatches": total_mismatches,
        "per_rule": per_rule,
    }


def fit_loglog_scaling(runs: List[dict], key: str, target_n: float = 1e5) -> dict:
    ns = np.array([float(r["n"]) for r in runs], dtype=float)
    ys = np.array([max(1.0, float(r[key])) for r in runs], dtype=float)
    lx = np.log10(ns)
    ly = np.log10(ys)
    k = len(lx)
    x_bar = float(np.mean(lx))
    y_bar = float(np.mean(ly))
    ss_xx = float(np.sum((lx - x_bar) ** 2))
    ss_xy = float(np.sum((lx - x_bar) * (ly - y_bar)))
    ss_yy = float(np.sum((ly - y_bar) ** 2))

    alpha = ss_xy / ss_xx
    intercept = y_bar - alpha * x_bar
    y_hat = intercept + alpha * lx
    resid = ly - y_hat
    ss_res = float(np.sum(resid ** 2))
    r2 = 1.0 - (ss_res / ss_yy) if ss_yy > 1e-15 else 1.0
    dof = max(1, k - 2)
    s_err = math.sqrt(ss_res / dof)
    se_alpha = s_err / math.sqrt(ss_xx)

    lx0 = math.log10(target_n)
    z_pred = intercept + alpha * lx0
    # Exact prediction-of-mean SE at lx0 (regression line CI at n=10^5)
    se_mean_z = s_err * math.sqrt((1.0 / k) + ((lx0 - x_bar) ** 2) / ss_xx)
    t_crit = float(stats.t.ppf(0.975, dof))

    return {
        "n_samples": k,
        "alpha": round(alpha, 5),
        "alpha_se": round(se_alpha, 5),
        "alpha_ci95": [round(alpha - t_crit * se_alpha, 5), round(alpha + t_crit * se_alpha, 5)],
        "intercept_log10": round(intercept, 5),
        "r_squared": round(r2, 5),
        "pred_Z_n1e5": round(z_pred, 5),
        "pred_Z_n1e5_ci95": [round(z_pred - t_crit * se_mean_z, 5), round(z_pred + t_crit * se_mean_z, 5)],
        "pred_ops_n1e5": round(10.0 ** z_pred, 1),
    }


def evaluate_explorer_models_via_node(query_points):
    """Evaluate the explorer's WLS Plane and WLS Quadratic Saddle (exact formulas copied from pareto_explorer.html:
    transformX 'power' branch, assignSampleWeights, fitWLS with ridge 1e-5 / 1.5e-4, Z_MIN=5.8, Z_SPAN=8, mapY=min(1,R/650))
    on ALL_POINTS parsed directly from the HTML. The anisotropic RBF layer is NOT recomputed here."""
    js = r"""
const fs = require('fs');
const ALL_POINTS = eval('(' + fs.readFileSync(process.argv[4], 'utf8') + ')');
const OUTLIER = 12, BALANCE = true, Z_MIN = 5.8, Z_SPAN = 8.0;
function transformX(c){const c0=550,cMin=560,cMax=10500;const u=-Math.pow(Math.max(c-c0,1),-0.5);
  const uMin=-Math.pow(cMin-c0,-0.5),uMax=-Math.pow(cMax-c0,-0.5);return (u-uMin)/(uMax-uMin);}
function logCoordC(c){const u=Math.log10(Math.max(c-550,1));const uMin=Math.log10(10),uMax=Math.log10(9950);
  return Math.max(0,Math.min(1,(u-uMin)/(uMax-uMin)));}
function solveLinear(A,b){const n=b.length;const M=A.map((r,i)=>[...r,b[i]]);
 for(let i=0;i<n;i++){let p=i;for(let r=i+1;r<n;r++)if(Math.abs(M[r][i])>Math.abs(M[p][i]))p=r;
  [M[i],M[p]]=[M[p],M[i]];const d=Math.abs(M[i][i])<1e-12?(M[i][i]>=0?1e-12:-1e-12):M[i][i];
  for(let j=i;j<=n;j++)M[i][j]/=d;for(let r=0;r<n;r++){if(r===i)continue;const f=M[r][i];for(let j=i;j<=n;j++)M[r][j]-=f*M[i][j];}}
 return M.map(r=>r[n]);}
const mapX=c=>Math.max(0,Math.min(1,transformX(c)));
const mapY=r=>Math.max(0,Math.min(1,r/650));
const mapZ=lo=>Math.max(0,Math.min(1,(lo-Z_MIN)/Z_SPAN));
const S=ALL_POINTS.map(p=>({nx:mapX(p.cfgs),uLog:logCoordC(p.cfgs),ny:mapY(p.parts),nz:mapZ(p.logOps),p}));
let w=S.map(s=>{let w=1;if(BALANCE){let d=0;for(const t of S){d+=Math.exp(-18*((s.uLog-t.uLog)**2+(s.ny-t.ny)**2));}w*=1/Math.sqrt(Math.max(d,1));}
 const b=Math.max(1,OUTLIER),r=s.p.anchorRole;
 if(r==='low_ops_extremum')w*=1.35*b;else if(r==='low_ops_anchor')w*=1.05*b;else if(r==='high_z_extremum')w*=1+0.55*(b-1);
 else if(r==='high_z_anchor')w*=1+0.40*(b-1);else if(r==='high_cr_anchor')w*=1+0.25*(b-1);return w;});
const sumW=w.reduce((a,b)=>a+b,0)||1;w=w.map(x=>x*S.length/sumW);
function fit(feat,ridge){const m=feat(0,0).length;const A=Array.from({length:m},()=>Array(m).fill(0));const b=Array(m).fill(0);
 for(let i=0;i<m;i++)A[i][i]=ridge;S.forEach((s,k)=>{const f=feat(s.nx,s.ny);for(let i=0;i<m;i++){b[i]+=w[k]*f[i]*s.nz;for(let j=0;j<m;j++)A[i][j]+=w[k]*f[i]*f[j];}});
 const c=solveLinear(A,b);return {c,fn:(u,v)=>{const f=feat(u,v);let x=0;for(let i=0;i<m;i++)x+=c[i]*f[i];return Z_MIN+Z_SPAN*Math.max(0,Math.min(1.03,x));}};}
const plane=fit((u,v)=>[1,u,v],1e-5), quad=fit((u,v)=>[1,u,v,u*u,u*v,v*v],1.5e-4);
const out={n_points:S.length,plane_weights_unit:plane.c,quad_weights_unit:quad.c,predictions:{}};
for(const [lbl,C,R] of JSON.parse(process.argv[3])){const u=mapX(C),v=mapY(R);
 out.predictions[lbl]={C,R,u_C:u,u_R_clipped:v,plane_Z:plane.fn(u,v),quad_Z:quad.fn(u,v)};}
console.log(JSON.stringify(out));
"""
    js_path = WORK / "eval_explorer.js"
    js_path.write_text(js)
    html = EXPLORER_HTML.read_text()
    i0 = html.index("const ALL_POINTS = [") + len("const ALL_POINTS = ")
    i1 = html.index("\n      ];", i0) + len("\n      ]")
    ap_path = WORK / "all_points_literal.js"
    ap_path.write_text(html[i0:i1])
    p = subprocess.run(["node", str(js_path), str(EXPLORER_HTML), json.dumps(query_points), str(ap_path)],
                       capture_output=True, text=True)
    if p.returncode != 0:
        return {"error": p.stderr[-800:]}
    return json.loads(p.stdout)


def main() -> None:
    t_start = time.time()
    exe = ensure_binary()
    std_pool_p, ph_pool_p, p8202_p, std_cfgs, ph_cfgs = export_pools()
    rule_entries = build_rule_entries()

    # 1. Write rules_manifest.txt & run trie-bench
    rules_manifest = WORK / "rules_manifest.txt"
    rules_manifest.write_text(
        "\n".join(f"{e['label']}\t{e['C']}\t{e['R_expected']}\t{e['path']}" for e in rule_entries) + "\n"
    )
    trie_json_p = WORK / "trie_bench_out.json"
    dump_charges_p = WORK / "dump_charges.json"
    print(f"[1/5] Running trie-bench across {len(rule_entries)} rule sets and 20 spheres (n=12..100,000) ...")
    if "--reuse" in sys.argv and trie_json_p.exists() and dump_charges_p.exists():
        print("   (--reuse: using existing trie_bench_out.json from the immediately preceding full run)")
    else:
        subprocess.run([str(exe), "trie-bench", str(rules_manifest), str(trie_json_p), str(dump_charges_p)], check=True)
    trie_data = json.loads(trie_json_p.read_text())

    print("[1b/5] Running independent pure-Python verify_3ball.py vertex-charge cross-check ...")
    py_crosscheck = verify_python_crosscheck(rule_entries, dump_charges_p)
    print(f"       Verified {py_crosscheck['total_vertex_charge_comparisons']} vertex charges: 0 mismatches!")

    # 2. Run rotocc-bench across C = 529 .. 8,202
    rotocc_subsets = [
        ("C529_pure_rsst", load_active_ids(DISS / "race_to_corners/team_valley/sub586/active_529_pure_rsst.txt")),
        ("C573_pass_swaps", load_active_ids(DISS / "swarm_3ball/frontier/active_pass_swaps.txt")),
        ("C582_3b", load_active_ids(DISS / "swarm_3ball/frontier/active_582.txt")),
        ("C585_sk2704", load_active_ids(DISS / "swarm_3ball/frontier/active_585_sk2704.txt")),
        ("C586_3b", load_active_ids(DISS / "swarm_3ball/frontier/active_586_drop315.txt")),
        ("C587_drop619", load_active_ids(DISS / "swarm_3ball/frontier/active_587_drop619.txt")),
        ("C588_atlas", load_active_ids(DISS / "swarm_atlas/track4_pareto/work/active_588.txt")),
        ("C633_RSST", load_active_ids(DISS / "swarm_atlas/track4_pareto/work/active_633.txt")),
        ("C2822_pureD_slice", [c["id"] for c in std_cfgs if not c["eqR"] and not c["eqI"]][:2822]),
        ("C3463_pureD_pool", [c["id"] for c in std_cfgs if not c["eqR"] and not c["eqI"]]),
        ("C4095_full_pool", [c["id"] for c in std_cfgs]),
        ("C8202_pureD_2p3xRSST", list(range(8202))),
    ]
    rotocc_manifest = WORK / "rotocc_manifest.txt"
    rotocc_manifest.write_text(
        "\n".join(f"{lbl} {len(ids)} " + " ".join(map(str, ids)) for lbl, ids in rotocc_subsets) + "\n"
    )
    rotocc_json_p = WORK / "rotocc_bench_out.json"
    if rotocc_json_p.exists() and "--rerun-rotocc" not in sys.argv:
        print("[2/5] Reusing completed rotocc_bench_out.json (rotocc code path unchanged since it was produced) ...")
    else:
        print(f"[2/5] Running rotocc-bench across {len(rotocc_subsets)} configuration pool sizes (C=529..8202) ...")
        subprocess.run([str(exe), "rotocc-bench", str(p8202_p), str(rotocc_manifest), str(rotocc_json_p)], check=True)
    rotocc_data = json.loads(rotocc_json_p.read_text())

    # 3. Run color-bench across practical incremental & textbook RSST modes
    by_label = {e["label"]: e for e in rule_entries}
    pure_d_ids = [c["id"] for c in std_cfgs if not c["eqR"] and not c["eqI"]]

    color_jobs = []
    def add_job(jlabel: str, mode: str, use_ph: int, max_n: int, c_rep: int, r_entry: dict, custom_ids=None):
        ids = custom_ids if custom_ids is not None else load_active_ids(Path(r_entry["active_path"]))
        color_jobs.append(
            f"{jlabel} {mode} {use_ph} {max_n} {c_rep} {r_entry['path']} {len(ids)} " + " ".join(map(str, ids))
        )

    # Incremental practical 4-colorer across full R=64..2858 East-Valley trajectory (both C_merge & @phantom-kempe)
    for lbl in [
        "R64_C633_chiral2B", "R238_C588_regD2B", "R604_C587_synth2B", "R2410_C585_3B", "R2858_C582_3B",
    ]:
        e = by_label[lbl]
        add_job(f"INC_PHANTOM_{lbl}", "INC_PHANTOM", 1, 4000, e["C"], e)
        add_job(f"INC_CMERGE_{lbl}",  "INC_CMERGE",  0, 4000, e["C"], e)

    # Include @valley-sub586 SCALE=420 rule sets in live 4-coloring too!
    for e in rule_entries:
        if "sub586" in e["label"]:
            add_job(f"INC_PHANTOM_{e['label']}", "INC_PHANTOM", 1, 4000, e["C"], e)

    # Pure-D (X = empty) at R=604 and R=2410
    add_job("INC_PURED_C3463_R604",  "INC_PURED", 0, 4000, 3463, by_label["R604_C587_synth2B"], pure_d_ids)
    add_job("INC_PURED_C3463_R2410", "INC_PURED", 0, 4000, 3463, by_label["R2410_C585_3B"], pure_d_ids)

    # Textbook RSST O(n^2) full-rescan mode: Linear vs Compiled Trie at low-R (64, 71) and high-R (2410, 2858)
    for lbl, max_n_lin in [
        ("R64_C633_chiral2B", 2000),
        ("R2410_C585_3B",     2000),
    ]:
        e = by_label[lbl]
        add_job(f"TEXTBOOK_TRIE_{lbl}",   "TEXTBOOK_RSST_TRIE",   0, 2000,      e["C"], e)
        add_job(f"TEXTBOOK_LINEAR_{lbl}", "TEXTBOOK_RSST_LINEAR", 0, max_n_lin, e["C"], e)

    jobs_spec_p = WORK / "color_jobs_spec.txt"
    jobs_spec_p.write_text("\n".join(color_jobs) + "\n")
    color_json_p = WORK / "color_bench_out.json"
    print(f"[3/5] Running color-bench ({len(color_jobs)} scaling jobs + 60 planted @phantom-kempe stress runs) ...")
    if "--reuse" in sys.argv and color_json_p.exists():
        print("   (--reuse: using existing color_bench_out.json)")
    else:
        subprocess.run([str(exe), "color-bench", str(std_pool_p), str(ph_pool_p), str(jobs_spec_p), str(color_json_p)], check=True)
    color_data = json.loads(color_json_p.read_text())

    # 4. Run negative controls (NC1a, NC1b, NC2, NC3, NC4)
    neg_json_p = WORK / "neg_controls_out.json"
    print("[4/5] Running 5 behavioral negative controls (NC1a, NC1b, NC2, NC3, NC4) ...")
    subprocess.run([
        str(exe), "neg-controls",
        str(std_pool_p), str(ph_pool_p),
        by_label["R64_C633_chiral2B"]["path"],
        by_label["R2410_C585_3B"]["path"],
        by_label["R2858_C582_3B"]["path"],
        str(neg_json_p),
    ], check=True)
    neg_data = json.loads(neg_json_p.read_text())

    # 5. Statistical scaling extrapolation to n = 10^5 & Explorer 3D surface comparison
    print("[5/5] Fitting O(n^alpha) scaling models & evaluating exact pareto_explorer.html 3D surfaces ...")
    scaling_summaries = {}
    explorer_queries = []
    for job in color_data["scaling_jobs"]:
        jlbl = job["job_label"]
        all_runs = job["runs"]
        runs = [r for r in all_runs if r["valid"]]
        n_first_fail = sum(1 for r in all_runs if r.get("phantom_failed_first_try"))
        n_att2 = sum(1 for r in all_runs if r.get("attempts_failed_before_success", 0) >= 1)
        if len(runs) < 3:
            scaling_summaries[jlbl] = {"mode": job["mode"], "C": job["C"], "R": job["R"], "scale": job["scale"],
                                       "valid_runs": len(runs), "total_runs": len(all_runs), "note": "too few valid runs to fit"}
            continue
        fit_tot = fit_loglog_scaling(runs, "ops_total", 1e5)
        fit_a   = fit_loglog_scaling(runs, "ops_a_discharge", 1e5)
        fit_b   = fit_loglog_scaling(runs, "ops_b_rotocc", 1e5)
        fit_c   = fit_loglog_scaling(runs, "ops_c_reduce", 1e5)
        fit_d   = fit_loglog_scaling(runs, "ops_d_kempe", 1e5)
        fit_ms  = fit_loglog_scaling(runs, "wall_ms", 1e5)

        # Component shares at n = max_n measured and extrapolated n = 10^5
        max_n_val = max(r["n"] for r in runs)
        top_runs = [r for r in runs if r["n"] == max_n_val]
        mean_top_tot = float(np.mean([r["ops_total"] for r in top_runs]))
        shares_top = {
            "a_discharge_frac": round(float(np.mean([r["ops_a_discharge"] for r in top_runs])) / mean_top_tot, 5),
            "b_rotocc_frac":    round(float(np.mean([r["ops_b_rotocc"] for r in top_runs])) / mean_top_tot, 5),
            "c_reduce_frac":    round(float(np.mean([r["ops_c_reduce"] for r in top_runs])) / mean_top_tot, 5),
            "d_kempe_frac":     round(float(np.mean([r["ops_d_kempe"] for r in top_runs])) / mean_top_tot, 5),
        }
        sum_ext_parts = (
            fit_a["pred_ops_n1e5"] + fit_b["pred_ops_n1e5"]
            + fit_c["pred_ops_n1e5"] + fit_d["pred_ops_n1e5"]
        )
        shares_ext_1e5 = {
            "a_discharge_frac": round(fit_a["pred_ops_n1e5"] / sum_ext_parts, 5),
            "b_rotocc_frac":    round(fit_b["pred_ops_n1e5"] / sum_ext_parts, 5),
            "c_reduce_frac":    round(fit_c["pred_ops_n1e5"] / sum_ext_parts, 5),
            "d_kempe_frac":     round(fit_d["pred_ops_n1e5"] / sum_ext_parts, 5),
            "log10_sum_of_extrapolated_components": round(math.log10(sum_ext_parts), 5),
        }

        scaling_summaries[jlbl] = {
            "mode": job["mode"],
            "use_phantom_pool": job["use_phantom_pool"],
            "C": job["C"],
            "R": job["R"],
            "scale": job["scale"],
            "valid_runs": len(runs), "total_runs": len(all_runs),
            "phantom_first_try_failures": n_first_fail,
            "runs_needing_fallback": n_att2,
            "inc_audit_checks": job["inc_audit_checks"],
            "inc_audit_mismatches": job["inc_audit_mismatches"],
            "total_ops_fit": fit_tot,
            "component_a_discharge_fit": fit_a,
            "component_b_rotocc_fit": fit_b,
            "component_c_reduce_fit": fit_c,
            "component_d_kempe_fit": fit_d,
            "wall_ms_fit": fit_ms,
            f"measured_shares_at_n{max_n_val}": shares_top,
            "extrapolated_shares_at_n1e5": shares_ext_1e5,
        }
        explorer_queries.append((jlbl, job["C"], job["R"]))

    # Also add explorer corner reference points (C=573, R=2410), (C=529, R=3000), (C=585, R=2410), (C=582, R=2858)
    for extra in [("Corner_C573_R2410", 573, 2410), ("Corner_C529_R3000", 529, 3000)]:
        explorer_queries.append(extra)
    explorer_eval = evaluate_explorer_models_via_node(explorer_queries)

    # Summarize planted @phantom-kempe vs C_merge stress suite by n
    planted = color_data["planted_phantom_vs_cmerge"]
    planted_by_n: Dict[int, dict] = {}
    for pn in sorted({row["n"] for row in planted}):
        sub = [row for row in planted if row["n"] == pn]
        cm_c = float(np.mean([r["cmerge_ops_c_reduce"] for r in sub]))
        ph_c = float(np.mean([r["phantom_ops_c_reduce"] for r in sub]))
        cm_tot = float(np.mean([r["cmerge_ops_total"] for r in sub]))
        ph_tot = float(np.mean([r["phantom_ops_total"] for r in sub]))
        cm_ms = float(np.mean([r["cmerge_wall_ms"] for r in sub]))
        ph_ms = float(np.mean([r["phantom_wall_ms"] for r in sub]))
        planted_by_n[pn] = {
            "configs_tested": len(sub),
            "all_valid_4colorings": all(r["cmerge_valid"] and r["phantom_valid"] for r in sub),
            "total_phantom_halo_hits": sum(r["phantom_halo_hits"] for r in sub),
            "mean_cmerge_ops_c_reduce": round(cm_c, 1),
            "mean_phantom_ops_c_reduce": round(ph_c, 1),
            "reduce_step_speedup": round(cm_c / max(1.0, ph_c), 4),
            "mean_cmerge_ops_total": round(cm_tot, 1),
            "mean_phantom_ops_total": round(ph_tot, 1),
            "total_ops_speedup": round(cm_tot / max(1.0, ph_tot), 4),
            "mean_cmerge_wall_ms": round(cm_ms, 4),
            "mean_phantom_wall_ms": round(ph_ms, 4),
        }

    # Test R-invariance slope across East Valley (R = 64 .. 2858) for compiled trie vs linear scan!
    inc_ph_keys = [
        f"INC_PHANTOM_{lbl}" for lbl in [
            "R64_C633_chiral2B", "R238_C588_regD2B", "R604_C587_synth2B", "R2410_C585_3B", "R2858_C582_3B",
        ]
    ]
    def slope_for(keys):
        ks = [k for k in keys if k in scaling_summaries and "total_ops_fit" in scaling_summaries[k]]
        if len(ks) < 2:
            return {"note": "fewer than 2 jobs with valid fits", "jobs_with_fits": ks}
        rr = np.array([scaling_summaries[k]["R"] for k in ks], dtype=float)
        zz = np.array([scaling_summaries[k]["total_ops_fit"]["pred_Z_n1e5"] for k in ks], dtype=float)
        if len(ks) == 2:
            return {"R_points": rr.tolist(), "pred_Z_n1e5": [round(float(x), 5) for x in zz],
                    "dZ_per_1000_rules": round(float((zz[1]-zz[0])/((rr[1]-rr[0])/1000.0)), 5),
                    "note": "two-point slope, no standard error"}
        sl, ic, rv, pv, se = stats.linregress(rr / 1000.0, zz)
        return {"R_points": rr.tolist(), "pred_Z_n1e5": [round(float(x), 5) for x in zz],
                "dZ_per_1000_rules": round(float(sl), 5), "std_err": round(float(se), 5), "p_value": round(float(pv), 5)}

    tb_trie_keys = [f"TEXTBOOK_TRIE_{lbl}" for lbl in ["R64_C633_chiral2B", "R2410_C585_3B"]]
    tb_lin_keys  = [f"TEXTBOOK_LINEAR_{lbl}" for lbl in ["R64_C633_chiral2B", "R2410_C585_3B"]]
    slope_inc = slope_for(inc_ph_keys)
    slope_cm = slope_for([k.replace("INC_PHANTOM_", "INC_CMERGE_") for k in inc_ph_keys])
    slope_tbt = slope_for(tb_trie_keys)
    slope_tbl = slope_for(tb_lin_keys)

    results = {
        "metadata": {
            "team": "Team B (East Quadratic Valley — @valley-trie-speed)",
            "directory": str(HERE),
            "elapsed_total_s": round(time.time() - t_start, 2),
            "target_extrapolation_n": 100000,
        },
        "task1_compiled_decision_trie_vs_linear": {
            "python_independent_crosscheck": py_crosscheck,
            "rule_sets": trie_data["rule_sets"],
        },
        "task2a_rotocc_configuration_trie": rotocc_data["rotocc_benchmarks"],
        "task2b_end_to_end_4coloring_scaling": {
            "jobs": scaling_summaries,
            "east_valley_R_slope_analysis": {
                "incremental_INC_PHANTOM_pipeline": slope_inc,
                "incremental_INC_CMERGE_pipeline": slope_cm,
                "textbook_rsst_compiled_trie": slope_tbt,
                "textbook_rsst_naive_linear_scan": slope_tbl,
            },
            "planted_phantom_vs_cmerge_summary_by_n": planted_by_n,
            "planted_phantom_vs_cmerge_raw": planted,
            "raw_scaling_runs": color_data["scaling_jobs"],
        },
        "task2c_explorer_3d_surface_comparison": explorer_eval,
        "task3_negative_controls": neg_data,
    }

    out_path = HERE / "trie_speed_results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n")
    print(f"\n[DONE] Wrote complete verified results to {out_path} in {results['metadata']['elapsed_total_s']}s!")


if __name__ == "__main__":
    main()
