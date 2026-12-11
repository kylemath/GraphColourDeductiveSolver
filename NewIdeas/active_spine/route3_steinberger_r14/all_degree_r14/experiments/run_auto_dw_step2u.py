#!/usr/bin/env python3
"""
Automated Dantzig-Wolfe (`solve_I_fast_dw_pricing.py`, ~2.5 min/EP) + Clean `hb_w0`-Anchored
Cell-Coupled `M_5..M_9` Benders (`step2u_clean_hb0_sparse_close.py`) Global Closure Driver!

Alternates:
  1. Master `(H U B)` closure over current `M` zero-float-certified `I`-EPs (`step2u`).
  2. If `phi_HB_coupled_exact_int.json` is written -> 100.000% GLOBAL EXACT-Z CLOSURE -> EXIT 0!
  3. If `step2u_dual_support.npz` is written -> exact DW `I`-pricing (`solve_I_fast_dw_pricing.py`)
     generates & exact-Z certifies `EP_{M+1}` in ~170s; if `RC < -1e-4`, continues automatically!
"""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import time
import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"
CERT_JSON = OUT / "phi_HB_coupled_exact_int.json"
DUAL_NPZ = EXP / "step2u_dual_support.npz"


def main() -> None:
    t0 = time.time()
    max_rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    print(f"=== AUTOMATED DW + STEP 2U GLOBAL CLOSURE DRIVER (max_rounds={max_rounds}) ===", flush=True)

    for rnd in range(1, max_rounds + 1):
        t_start = time.time()
        if DUAL_NPZ.exists():
            DUAL_NPZ.unlink()
        cert_mtime_before = CERT_JSON.stat().st_mtime if CERT_JSON.exists() else 0.0

        n_eps = 4 + len(list(EXP.glob("joint_HBI_ep*_dw.npz")))
        print(f"\n================ DW ROUND {rnd}/{max_rounds} (M={n_eps} certified EPs) [{time.time()-t0:.1f}s] ================", flush=True)
        subprocess.run(["nice", "-n", "10", sys.executable, str(EXP / "step2u_clean_hb0_sparse_close.py")], check=True)

        if CERT_JSON.exists() and CERT_JSON.stat().st_mtime > cert_mtime_before + 0.1:
            print(f"\n*** AUTOMATED DW+STEP2U COMPLETE VICTORY IN {time.time()-t0:.1f}s ({rnd} DW rounds)!! ***", flush=True)
            return

        if not DUAL_NPZ.exists():
            print("step2u exited without writing cert or dual_support — stopping.", flush=True)
            sys.exit(2)

        d_sup = np.load(DUAL_NPZ)
        z_pure = float(d_sup["z_pure"])
        import re
        ep_nums = [int(m.group(1)) for p in EXP.glob("joint_HBI_ep*_dw.npz") if (m := re.match(r"joint_HBI_ep(\d+)_dw\.npz$", p.name))]
        next_idx = max(ep_nums, default=4) + 1
        ep_name = f"joint_HBI_ep{next_idx:02d}_dw.npz"
        print(f"\n--- DW ROUND {rnd}: z_pure={z_pure:+.6f} -> pricing {ep_name} ---", flush=True)
        subprocess.run(["nice", "-n", "10", sys.executable, str(EXP / "solve_I_fast_dw_pricing.py"), ep_name], check=True)

        ep_npz = np.load(EXP / ep_name)
        rc = float(ep_npz["dw_rc"])
        print(f"--- DW ROUND {rnd}: {ep_name} certified with RC = {rc:+.6f} [{time.time()-t_start:.1f}s] ---", flush=True)
        if rc >= -1e-4:
            print(f"*** DW PRICING CONVERGED (RC={rc:+.6f} >= -1e-4) AT z_pure={z_pure:+.6f}!! ***", flush=True)
            return

    print(f"Reached max_rounds={max_rounds}.", flush=True)


if __name__ == "__main__":
    main()
