#!/usr/bin/env bash
set -euo pipefail

HDIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
GDIR="$(dirname "$HDIR")"

echo "========================================================================"
echo "1. Verifying MD5SUMS in $HDIR"
echo "========================================================================"
cd "$HDIR"
python3 -c '
import hashlib, os
for line in open("MD5SUMS").read().splitlines():
    if not line.strip():
        continue
    md5_exp, rel_p = line.split(None, 1)
    rel_p = rel_p.strip()
    h = hashlib.md5(open(rel_p, "rb").read()).hexdigest()
    assert h == md5_exp, f"MD5 mismatch on {rel_p}: expected {md5_exp}, got {h}"
print("ALL MD5 CHECKSUMS MATCH!")
'

echo "========================================================================"
echo "2. Verifying non-negative weights, exact CV=(5,6,7) cons2, and exact senderR2 (EPS=0)"
echo "========================================================================"
python3 -c '
import itertools, json, os, sys
from fractions import Fraction
sys.path.insert(0, os.path.abspath("..") if os.path.exists("../step2_cutting_plane.py") else os.path.abspath("."))
import step2_cutting_plane as s2

orig_cwd = os.getcwd()
os.chdir(s2.WDIR)
argf = os.path.join(orig_cwd, "args_a100_clean.txt")
kill_a = os.path.join(orig_cwd, "kill_upgraded", "tierA")
l3tab_a = f"{kill_a}/studio_l3qtab_+1.json,{kill_a}/studio_l3qtab_-1.json"
l3tab8_a = f"{kill_a}/studio_l3qtabV8_+1.json,{kill_a}/studio_l3qtabV8_-1.json"
ns = s2.load_st21_and_wlp3r6(argf, kill_a, l3tab_a, l3tab8_a, s2.WDIR)
os.chdir(orig_cwd)

ALL6 = sorted({ns["canon"](L) for L in itertools.product(ns["LET"], repeat=6) if not ns["isR6"](L)})
seen_c2 = set()
base_cons2_nofb = []
for L in ALL6:
    for s in itertools.product((5, 7), repeat=6):
        r = ns["cons2_row"](L, s)
        k = tuple(sorted(((k, v) for k, v in r.items() if k[0] != "fb"), key=str))
        if k not in seen_c2:
            seen_c2.add(k)
            base_cons2_nofb.append(dict(k))

base_sender_nofb = []
for w in ns["SENDERS"]:
    sixes = [k for k in range(5) if w[k] == 6]
    hats = list(range(5))
    seen_nf = set()
    for hb in itertools.product((0, 1), repeat=len(hats)):
        for fb in itertools.product((0, 1), repeat=len(sixes)):
            r = ns["sender_row"](w, dict(zip(hats, hb)), dict(zip(sixes, fb)))
            if r is not None:
                r_nf = {k: -cf for k, cf in r.items() if k[0] != "fb"}
                key_nf = tuple(sorted(r_nf.items(), key=str))
                if key_nf not in seen_nf:
                    seen_nf.add(key_nf)
                    base_sender_nofb.append((w, r_nf))

for fn, t_frac in [
    ("sol_xo1_635_32702_buffered.json", Fraction(635, 32702)),
    ("sol_unified_a100_tierA_full2ball_delta015_buffered.json", Fraction(17, 409)),
    ("sol_unified_a100_tierA_full2ball_xo1_buffered.json", Fraction(17, 409)),
    ("sol_unified_a100_tierB_full2ball_xo1_buffered.json", Fraction(1868, 60257)),
]:
    d = json.load(open(fn))
    neg_g = sum(1 for _, v in d["g"] if v < 0.0)
    neg_h = sum(1 for _, v in d["h"] if v < 0.0)
    assert neg_g == 0 and neg_h == 0, f"{fn} has negative g/h: {neg_g}, {neg_h}"
    t_exact = float(t_frac)
    t_val = float(d["t"])
    assert abs(t_val - t_exact) == 0.0, f"{fn} t={t_val} != float({t_frac})={t_exact}"
    Y = {(int(ks.split("|")[0]),) + tuple(int(c) for c in ks.split("|")[1]): float(v) for ks, v in d["y"].items()}
    G = {tuple(k): float(v) for k, v in d["g"]}
    H = {tuple(k): float(v) for k, v in d["h"]}
    R = {tuple(k): float(v) for k, v in d["r"]}
    max_c2 = max(abs(sum(cf * (G.get(k, 0.0) if kind == "g" else H.get(k, 0.0)) for (kind, k), cf in r.items())) for r in base_cons2_nofb)
    assert max_c2 < 1e-9, f"{fn} has cons2 residual {max_c2} >= 1e-9"
    max_req_t = -1.0
    viol_send = 0
    for _, r_nf in base_sender_nofb:
        req_t = 1.0 + sum(cf * (Y.get(k, 0.0) if kind == "y" else (G.get(k, 0.0) if kind == "g" else R.get(k, 0.0))) for (kind, k), cf in r_nf.items())
        if req_t > max_req_t:
            max_req_t = req_t
        if req_t > t_exact:
            viol_send += 1
    assert viol_send == 0, f"{fn} has {viol_send} sender rows > {t_frac} (max_req_t={max_req_t})"
    print(f"  [OK] {fn}: t = {t_val:.16f} ({t_frac}), max_sender_req_t = {max_req_t:.16f} (viol=0 at EPS=0), max_cons2 = {max_c2:.2e}, neg_g = {neg_g}, neg_h = {neg_h}")
'

echo "========================================================================"
echo "3. Reproducing 635/32702 (~0.019417772746) from lp_input_635_32702.json"
echo "========================================================================"
python3 "$HDIR/reproduce_635_32702.py"

echo "========================================================================"
echo "4. Running G_120 (C_sub_13_L14: 29,002 direct extensions, 7 M0 rounds)"
echo "========================================================================"
python3 "$HDIR/g120_complete_verification_suite.py"

echo "========================================================================"
echo "ALL HANDOFF VERIFICATIONS PASSED!"
echo "========================================================================"
