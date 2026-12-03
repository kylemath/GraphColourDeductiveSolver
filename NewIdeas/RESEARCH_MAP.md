# Research Map — Focused Working Set (`main`)

> **For Agents & Contributors (`3 Dec 2026`):** Read this file, [`STATUS.md`](../STATUS.md), and [`barriers_and_dead_ends/BARRIERS_CATALOG.md`](barriers_and_dead_ends/BARRIERS_CATALOG.md) **first**. Do **not** read `archive/` unless you need a specific historical witness — `archive/` contains superseded round logs and intermediate search scripts.

## Repository Layout

- **`FourColor/` & `SimpleGraph/`** — Locked, freshly rebuilt Lean 4 Four-Colour Theorem baseline (`633` RSST configs, `0 sorry`, `0 native_decide`, `referee_kit/run_kernel_audit.sh` `EXIT 0`). Do not break.
- **`NewIdeas/active_spine/`** — Active & completed frontier directories (`0` broken `.lean` files anywhere):
  - **`route2_sub586_extremal/`** — **Strictly `585`-config Lean 4 kernel proof (`Main585.lean`, `48` below RSST)** + **`584`-config `2-for-1` super-swap** + **`44`-sphere `I6C` packing lower bounds**.
  - **`route1_586_kernel/`** — **Strictly `586`-config Lean 4 kernel proof (`Main586.lean`, `47` below RSST)**, shared read-only kernel base for `lean585/`.
  - **`route3_steinberger_r14/`** — **Zero-float exact-integer (`ℤ`) proof of `{5, 6, 7}` `r ≤ 14` Pure-D unavoidability** (`verify_steinberger_567_r14_exact_int.py`, `EXIT 0` in `10.13s`).
  - **`front1_pured_zeroloop/`** — **All-degree (`d = 5..∞`) contraction-free (`0`-C) `r ≤ 14` Pure-D closure at `99.916%` (`45,189 / 45,227` words; `0` open on all `d ≠ 7`, all `d ≥ 15`, and all `deg ≥ 9`-touching words; only `8` `lmax8` + `30` `{5, 6, 7}` `d = 7` words left)**.
  - **`route4_zero_kempe_obstruction/`** — **Interface-free arbitrary-disk Zero-Kempe Impossibility Wall on `G132`** (`10,608` LOC Lean 4, `zero_kempe_deg14_unavoidability_wall`, `verify_route4.py` `EXIT 0`).
  - **`front2_symbolic_families/` & `unified_spine/`** — Repaired, kernel-compiling symbolic family & equivalence modules (`Goal2SymbolicFamilies.lean`, `SimpleEquivalencesPlus.lean`).
  - **`front3_kappa5_moonshot/`** — **Retired**; holds `verify_law3cl1_v19_counterexample.py` (`V = 19` strict `I6C` falsification).
- **`NewIdeas/barriers_and_dead_ends/`** — **Proven dead ends, falsified conjectures, and conditional mathematical walls.**

---

## Detailed Route Summaries (`active_spine/`)

### 1. Route 2 + Route 1 — Sub-`586` Kernel Proofs (`585` in Lean, `584` Super-Swap, & Packing Lower Bounds)
- **`N = 585` Pure-Kernel Lean 4 Proof (`active_spine/route2_sub586_extremal/lean585/`):**
  - Drops redundant RSST `cid = 299` (`0` forced B&B boxes under `rules281`) from both discharging and reducibility (`227 D + 358 C = 585`, `48` below RSST's `633`).
  - Entrypoints: [`Main585.lean`](active_spine/route2_sub586_extremal/lean585/Main585.lean), [`UnconditionalFourColor585.lean`](active_spine/route2_sub586_extremal/lean585/UnconditionalFourColor585.lean), [`build_585_all.py`](active_spine/route2_sub586_extremal/lean585/build_585_all.py), [`run_585_kernel_audit.py`](active_spine/route2_sub586_extremal/lean585/run_585_kernel_audit.py) (`6/6` zero-trust gates `EXIT 0`).
- **`N = 584` Beyond-RSST `2-for-1` Super-Swap & `I6C` Lower Bounds (`active_spine/route2_sub586_extremal/`):**
  - Audits & refutes the archive's old `584/670` and `573` candidates (`audit_archive_sub586.py`: `102`–`459` violated `d = 5..7` words), proves `N* = 585` is optimal on fixed `rules281` (`solve_hitting_milp.py`), certifies **`N = 584`** replacing `[167, 295]` with custom 2-cone C-config `dc_super_270_r14_m9` (`verify_sub586.py` `EXIT 0`), and certifies `44` `I6C` lower-bound spheres (`verify_i6c_lower_bound.py` `EXIT 0`).
  - Report: [`SUB586_EXTREMAL_REPORT.md`](active_spine/route2_sub586_extremal/SUB586_EXTREMAL_REPORT.md).
- **`N = 586` Pure-Kernel Base (`active_spine/route1_586_kernel/`):**
  - [`Main586.lean`](active_spine/route1_586_kernel/Main586.lean), [`build_586_all.py`](active_spine/route1_586_kernel/build_586_all.py), [`run_586_kernel_audit.py`](active_spine/route1_586_kernel/run_586_kernel_audit.py), [`ROUTE1_586_AUDIT_AND_PORT_PLAN.md`](active_spine/route1_586_kernel/ROUTE1_586_AUDIT_AND_PORT_PLAN.md).

### 2. Route 3 — Exact-Integer (`ℤ`) Proof of `{5, 6, 7}` `r ≤ 14` Pure-D Unavoidability (`active_spine/route3_steinberger_r14/`)
- **Theorem `[checked]`:** No finite `I6C` `{5, 6, 7}` planar triangulation (sphere OR flat torus) avoids the self-contained `2,893`-configuration `dred_exact`-verified `r = 5..14` Pure-D bank (`phase11_complete_567_pured_bank.txt`).
- **Key Files:** [`STEINBERGER_R14_GLUING_REPORT.md`](active_spine/route3_steinberger_r14/STEINBERGER_R14_GLUING_REPORT.md), [`verify_steinberger_567_r14_exact_int.py`](active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py) (`EXIT 0` in `10.13s`, `0` floats, `max_q = -3,037,546 ≤ -1 < 0` at `SCALE = 10^9`), `phase11_exact_int_certificate.npz` (`618 KB`), `phase9A_t_inf_refutation.json` (`T_∞` killed at `r = 13, m = 10`), `phase10_t_57_killers.txt` (`T_{5,7}` killed at `r = 12, m = 11`).

### 3. Front 1 — All-Degree Contraction-Free (`0`-C) `r ≤ 14` Closure (`active_spine/front1_pured_zeroloop/`)
- **Status `[checked]`:** Assembled **`11,648`** unique `dred_exact64`-verified `r ≤ 14` Pure-D configs (`unified_pured_r14_bank_v7.txt`) and `385` `B₂` schemas (`762` rules, `SCALE = 10`, `max_5g = 6/6`), closing **`45,189 / 45,227` (`99.916%`)** canonical words across `d = 5..∞` with `0` C-configs (`0` open on ALL `d ≠ 7`, ALL `d ≥ 15`, and ALL `deg ≥ 9`-touching words; only `30` pure-`{5, 6, 7}` + `8` `lmax8` `d = 7` words remain under pure `B₂`, ready to splice with Route 3's `{5, 6, 7}` exact-`ℤ` potential).
- **Key Files:** [`r14_full_closure/R14_PURED_CLOSURE_REPORT.md`](active_spine/front1_pured_zeroloop/r14_full_closure/R14_PURED_CLOSURE_REPORT.md), [`GOAL1_SYNTHESIS_REPORT.md`](active_spine/front1_pured_zeroloop/GOAL1_SYNTHESIS_REPORT.md), [`PureDZeroLoopSpine.lean`](active_spine/front1_pured_zeroloop/PureDZeroLoopSpine.lean) (`lean` `EXIT 0`).

### 4. Route 4 — Arbitrary-Disk Zero-Kempe Impossibility Wall on `G132` (`active_spine/route4_zero_kempe_obstruction/`)
- **Theorem `[checked]`:** `zero_kempe_deg14_unavoidability_wall` in [`G132DiskImpossibility.lean`](active_spine/route4_zero_kempe_obstruction/G132DiskImpossibility.lean) (`10,608` LOC across `4` Lean files, `39` audited theorems, `0 sorry`, `0 native_decide`, [`verify_route4.py`](active_spine/route4_zero_kempe_obstruction/verify_route4.py) `EXIT 0` in `101.74s`). Report: [`ROUTE4_ZERO_KEMPE_REPORT.md`](active_spine/route4_zero_kempe_obstruction/ROUTE4_ZERO_KEMPE_REPORT.md).

### 5. Front 2, Unified Spine, & Retired Front 3
- [`Goal2SymbolicFamilies.lean`](active_spine/front2_symbolic_families/Goal2SymbolicFamilies.lean) (`lean` `EXIT 0`) + [`GOAL2_SYNTHESIS_REPORT.md`](active_spine/front2_symbolic_families/GOAL2_SYNTHESIS_REPORT.md).
- [`SimpleEquivalencesPlus.lean`](active_spine/unified_spine/SimpleEquivalencesPlus.lean) (`lean` `EXIT 0`, honestly scoped).
- **Retired Front 3:** [`verify_law3cl1_v19_counterexample.py`](active_spine/front3_kappa5_moonshot/verify_law3cl1_v19_counterexample.py) (`0.08s`, `EXIT 0`).
