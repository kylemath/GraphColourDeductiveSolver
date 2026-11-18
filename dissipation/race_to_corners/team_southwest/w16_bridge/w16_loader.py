#!/usr/bin/env python3
"""Self-contained loader for W16 Studio-side row & admissibility engine (st21_w10.py + w16lib).

Reads ONLY read-only reference files under:
  - /Users/fulkanjou/GraphColour/dissipation/w16/code/
  - /Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/
Writes temporary zero-solution / empty-cert stubs ONLY inside:
  - /Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/w16_bridge/work/
"""
import contextlib
import io
import json
import os
import sys
import time

OWN_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/w16_bridge"
WORK_DIR = os.path.join(OWN_DIR, "work")
CERT_DIR = os.path.join(OWN_DIR, "certs")
os.makedirs(WORK_DIR, exist_ok=True)
os.makedirs(CERT_DIR, exist_ok=True)

W16_CODE_DIR = "/Users/fulkanjou/GraphColour/dissipation/w16/code"
DISCHARGE_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge"
WHEELDIS_DIR = os.path.join(DISCHARGE_DIR, "wheeldis")
F2B041_DIR = os.path.join(WHEELDIS_DIR, "loop/studio/opus_check/f2b041")
K95F_DIR = os.path.join(F2B041_DIR, "keep95p131f")
TAB_DIR = os.path.join(K95F_DIR, "tab")


def ensure_stubs():
    sol_fam = os.path.join(WORK_DIR, "sol_zero_fam.json")
    sol_base = os.path.join(WORK_DIR, "sol_zero_base.json")
    cert_empty = os.path.join(WORK_DIR, "cert_empty.json")
    with open(sol_fam, "w") as f:
        json.dump(
            {
                "t": 1.0,
                "l3q": True,
                "model": "R6x2",
                "apexcls": "cv",
                "v6": False,
                "hat5": True,
                "q7m": True,
                "y": {},
                "g": {},
                "h": {},
                "x": {},
            },
            f,
        )
    with open(sol_base, "w") as f:
        json.dump(
            {
                "t": 1.0,
                "l3q": True,
                "model": "R6x2",
                "apexcls": "cv",
                "v6": False,
                "hat5": True,
                "y": {},
                "g": {},
                "h": {},
                "x": {},
            },
            f,
        )
    if not os.path.exists(cert_empty):
        with open(cert_empty, "w") as f:
            json.dump([], f)
    return sol_fam, sol_base, cert_empty


def load_st21(cert_path=None, expect_t="0", fam=True, skip_lower=True, extra_env=None):
    sol_fam, sol_base, cert_empty = ensure_stubs()
    sol_path = sol_fam if fam else sol_base
    if cert_path is None:
        cert_path = cert_empty
    args_path = os.path.join(K95F_DIR, "args/args.txt")
    st16_dir = os.path.join(DISCHARGE_DIR, "studio17")

    env = {
        "W10_HERE": WHEELDIS_DIR,
        "W10_ST16": st16_dir,
        "F2B": os.path.join(K95F_DIR, "rules_studio_keep95p131f.json"),
        "L3Q": "1",
        "L3TAB": f"{TAB_DIR}/studio_l3qtab_+1.json,{TAB_DIR}/studio_l3qtab_-1.json",
        "L3Q8": "1",
        "L3TAB8": f"{TAB_DIR}/V8/studio_l3qtabV8_+1.json,{TAB_DIR}/V8/studio_l3qtabV8_-1.json",
        "KILLDIR": os.path.join(TAB_DIR, "kill"),
        "RPATN": "out/job31/s39o_rpatN3_studio.txt",
        "HAT5": "1",
        "V6": "0",
        "FB": "0",
        "XO": "0",
        "LOWER_ONLY": "1",
        "SKIP_LOWER": "1" if skip_lower else "0",
        "EXPECT_T": str(expect_t),
        "EXPECT_PAT": "18159,608,158",
        "WLP3X_DEF": "1",
        "WLP_SEPF": "1",
        "DMAXP": "17",
    }
    if fam:
        env.update({"HATRR": "1", "ZH": "1", "ZR": "1", "ZCAP": "3", "Q7": "1", "Q7M": "1", "Q7CAP": "3"})
    else:
        env.update({"HATRR": "0", "ZH": "0", "ZR": "0", "Q7": "0", "Q7M": "0", "Q7CAP": ""})
    if extra_env:
        env.update(extra_env)
    for k, v in env.items():
        if v == "":
            os.environ.pop(k, None)
        else:
            os.environ[k] = str(v)

    st21_py = os.path.join(W16_CODE_DIR, "st21_w10.py")
    if W16_CODE_DIR not in sys.path:
        sys.path.insert(0, W16_CODE_DIR)
    cwd = os.getcwd()
    old_argv = list(sys.argv)
    os.chdir(WHEELDIS_DIR)
    sys.argv = [st21_py, sol_path, cert_path, args_path]
    ns = {"__file__": st21_py, "__name__": "st21lib"}
    t0 = time.time()
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            exec(compile(open(st21_py).read(), st21_py, "exec"), ns)
    except SystemExit:
        pass
    finally:
        os.chdir(cwd)
        sys.argv = old_argv
    out_lines = buf.getvalue().splitlines()
    return ns, out_lines, time.time() - t0


if __name__ == "__main__":
    ns, lines, dt = load_st21()
    print(f"Loaded st21_w10 in {dt:.2f}s, FAIL={ns.get('FAIL')}")
    for l in lines:
        if any(l.startswith(p) for p in ("patterns distinct", "R5 ", "cons2:", "VERDICT", "LOWER", "FAIL")):
            print(" ", l)
