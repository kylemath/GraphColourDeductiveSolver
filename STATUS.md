# Current Research Status & Remaining Challenges (`STATUS.md`)

> **Snapshot Date:** `3 Dec 2026` (Post-Moonshot Verified State). Meso-scale snapshot of what is **Done (Verified in Lean 4 Kernel or Exact `ℤ` Arithmetic)**, what is **Live & Actively Worked**, and what is **Retired / Falsified**. For detailed file paths and scripts, see [`NewIdeas/RESEARCH_MAP.md`](NewIdeas/RESEARCH_MAP.md). Before proposing a new approach, read [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md).

---

## 1. Verified Headlines (`0 sorry`, `0 native_decide`, `0` Custom Axioms / Exact `ℤ`)

### A. Locked `633`-Configuration Baseline (`FourColor/` + `SimpleGraph/`) — DONE `[checked]`
- Freshly rebuilt from current `HEAD` source (`99 / 184` stale/downstream `.olean`s recompiled) and passed [`referee_kit/run_kernel_audit.sh`](referee_kit/run_kernel_audit.sh) (`EXIT 0`): `6 / 6` strict `Challenge.lean <-> Main.lean` `Lean.Expr.equal + levelParams` match, `80` audited theorem footprints (`0 sorryAx`, `0 native_decide`, `0` custom axioms).

### B. Route 2 + Route 1 (HEADLINE KERNEL RECORD): Strictly **`585`**-Configuration Four-Color Theorem (`Main585.lean`) + Certified **`584`** Super-Swap — DONE `[checked]`
- **Unconditional Pure-Kernel Lean 4 Proof at `N = 585` (`227 D + 358 C`, `585 ⊂ 586 ⊂ 633`, `48` below RSST's `633`):**
  - [`Main585.lean`](NewIdeas/active_spine/route2_sub586_extremal/lean585/Main585.lean) & [`UnconditionalFourColor585.lean`](NewIdeas/active_spine/route2_sub586_extremal/lean585/UnconditionalFourColor585.lean) pass all `6 / 6` zero-trust gates in [`run_585_kernel_audit.py`](NewIdeas/active_spine/route2_sub586_extremal/lean585/run_585_kernel_audit.py) (`EXIT 0`: `251` local modules, `85,925` LOC, `0` stale `.olean`s, strict `Challenge.lean` `Expr.equal + levelParams` match, `2,665` transitive kernel constants with `0` references to `633` proof constants or dropped `cid = 299`, `41` audited theorem footprints, `0` forbidden constructs). Companion strictly-`586` kernel proof also preserved in [`route1_586_kernel/Main586.lean`](NewIdeas/active_spine/route1_586_kernel/Main586.lean).
- **Beyond-RSST `2-for-1` Super-Configuration Swap Record `N = 584` (`226 D + 358 C = 583 RSST + 1 Custom C`):**
  - Replaces RSST `[167, 295]` with `dc_super_270_r14_m9` (`r = 14, m = 9`, `eq_i = [[0, 1]]`) + `295` signed rules at `SCALE = 20` (`max_cp = 12`, `tail_d0 = 15`), passing all `5 / 5` independent Python + C++ referee gates in [`verify_sub586.py`](NewIdeas/active_spine/route2_sub586_extremal/verify_sub586.py) (`EXIT 0`), alongside `44` certified `I6C` packing lower-bound spheres ([`verify_i6c_lower_bound.py`](NewIdeas/active_spine/route2_sub586_extremal/verify_i6c_lower_bound.py), `EXIT 0`: $N^*_{\text{RSST633}} \ge 9$, universal $N^*(r \le 14) \ge 2$).

### C. Route 3 (PURE-MATH BREAKTHROUGH): Zero-Float, Exact-Integer (`ℤ`) Proof of `{5, 6, 7}` `r ≤ 14` Pure-D Unavoidability — DONE `[checked]`
- **Affirmatively settles the `Δ ≤ 7` (`{5, 6, 7}`) core of Steinberger's (2010) open `r ≤ 14` D-only problem** (refuting the archive's `t* = 0.08004` wall AND both candidate flat crystals `T_∞` at `r = 13, m = 10` and `T_{5,7}` at `r = 12, m = 11`):
  - Zero-archive full universe enumeration (`396,654` dihedral `{5, 6, 7}` 2-balls) + self-contained bank of **`2,893` standalone `dred_exact`-verified `r = 5..14` Pure-D configurations** ([`phase11_complete_567_pured_bank.txt`](NewIdeas/active_spine/route3_steinberger_r14/phase11_complete_567_pured_bank.txt), `0` false positives).
  - Quintuple-coupled `crown15 + diamond12 + BF5 + BF6 + BF7 + E_BC` potential rounded at `SCALE = 10^9` ([`phase11_exact_int_certificate.npz`](NewIdeas/active_spine/route3_steinberger_r14/phase11_exact_int_certificate.npz), `618 KB`), verified in **100% pure Python `int` (`ℤ`, `0` floats)** by [`verify_steinberger_567_r14_exact_int.py`](NewIdeas/active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py) (`EXIT 0` in `10.13s` across `144,479` surviving 2-balls and `34,813,728` surviving 5-, 6-, and 7-wheels):
    $$12 \cdot 10^9 = \sum_{u \in V} 10^9(6 - \deg u) \le (-3{,}037{,}546)\cdot |V| < 0 \implies \text{CONTRADICTION (rules out spheres AND flat tori!)}.$$

### D. Route 4 (CONCEPTUAL WALL): Interface-Free Arbitrary-Disk Zero-Kempe Impossibility Theorem on `G132` — DONE `[checked]`
- Proved in `10,608` LOC of pure-kernel Lean 4 ([`route4_zero_kempe_obstruction/`](NewIdeas/active_spine/route4_zero_kempe_obstruction/), [`verify_route4.py`](NewIdeas/active_spine/route4_zero_kempe_obstruction/verify_route4.py) `EXIT 0` in `101.74s` single-core, `39` theorems strictly `<= ['Classical.choice', 'Quot.sound', 'propext']`, `0` warnings):
  - **`zero_kempe_deg14_unavoidability_wall`** ([`G132DiskImpossibility.lean`](NewIdeas/active_spine/route4_zero_kempe_obstruction/G132DiskImpossibility.lean)): in the `Internally6` spherical triangulation `G132Map` (`15^12 5^120`), **no** nonempty simple-ring topological disk patch `D : G132Deg14Disk r` of *any* ring size `r < ∞` with interior degrees `≤ 14` admits a static Zero-Kempe (`PlanarSpanFarkas`) D-reducibility Farkas certificate over `ℚ` or `ℝ`.

---

## 2. Active Research Routes & Code Health (`NewIdeas/active_spine/`)

| Track / Route | Folder | Verified Status (`3 Dec 2026`) | Next Step / Narrow Remaining Gap |
| :--- | :--- | :--- | :--- |
| **Front 1 + Route 3: Full All-Degree (`d = 5..∞`) Contraction-Free (`0`-C) `r ≤ 14` 4CT** | [`front1_pured_zeroloop/`](NewIdeas/active_spine/front1_pured_zeroloop/) & [`route3_steinberger_r14/`](NewIdeas/active_spine/route3_steinberger_r14/) | • **`99.916%` (`45,189 / 45,227`) CLOSED Pure-D (`0` C-configs!) at `r ≤ 14`** using `11,648` verified `r ≤ 14` Pure-D configs + `385` `B₂` schemas (`762` rules, `max_5g = 6/6`):<br>  – **`0` open words on ALL `d ∈ {5, 6, 8, 9, 10, 11, 12, 13, 14, ≥ 15}`**,<br>  – **`0` open words touching `deg ≥ 9`** (`d7_lmax9 = 0`),<br>  – Only **`38`** `d = 7` words remain under pure `B₂`: **`30` pure-`{5, 6, 7}` words** (100% inside Route 3's exact-`ℤ`-closed `{5, 6, 7}` regime!) + **`8` `lmax8` words** (all `max_q = 1`). | **Final 8-Word Splicing Step:** Couple Route 3's `crown15 + diamond12 + BF5/6/7 + E_BC` exact-`ℤ` `{5, 6, 7}` potential across the `{5, 6, 7} ↔ {d = 8}` interface to close those last **`8` `lmax8` + `30` `{5, 6, 7}` `d = 7` words** simultaneously (`38 → 0`), completing Steinberger's full `r ≤ 14` D-only conjecture for *all* `I6C` triangulations! |
| **Route 2: Sub-`585` Extremal Unavoidability** | [`route2_sub586_extremal/`](NewIdeas/active_spine/route2_sub586_extremal/) | • **`N = 585` in Lean 4 kernel (`EXIT 0`)**; **`N = 584` (`2-for-1` super-swap) Python+C++ referee-verified (`EXIT 0`)**; `75` additional low-residual `2-for-1` `(D ∪ C)` swaps cataloged; `44` `I6C` lower-bound spheres certified. | Port `N = 584` (and/or bundle non-interfering `2-for-1` swaps toward `~570–575`) into Lean 4; push constructive `I6C` packing lower bounds higher. |
| **Route 1: Strictly `586`-Config Kernel 4CT** | [`route1_586_kernel/`](NewIdeas/active_spine/route1_586_kernel/) | • **COMPLETE `[checked]`:** `586 = 227 D + 359 C`, `199/199` clean `.lean == .olean` cone, `build_586_all.py` + `run_586_kernel_audit.py` `EXIT 0`. | Superseded in record count by `lean585/Main585.lean` (`585 ⊂ 586`), retained intact as shared read-only kernel base. |
| **Route 4: Arbitrary-Disk Zero-Kempe Wall** | [`route4_zero_kempe_obstruction/`](NewIdeas/active_spine/route4_zero_kempe_obstruction/) | • **COMPLETE `[checked]`:** `4` Lean modules (`10,608` LOC), `39` theorems (`zero_kempe_deg14_unavoidability_wall`), `verify_route4.py` `EXIT 0`. | Ready for standalone publication. |
| **Front 2 & Unified Spine** | [`front2_symbolic_families/`](NewIdeas/active_spine/front2_symbolic_families/) & [`unified_spine/`](NewIdeas/active_spine/unified_spine/) | • **COMPLETE / REPAIRED `[checked]`:** Both `Goal2SymbolicFamilies.lean` and `SimpleEquivalencesPlus.lean` compile cleanly (`lean` `EXIT 0`, `0` warnings, `0 sorry`, `0 native_decide`). | Stable. |
| **Front 3: Primal $\kappa = 5$ `Law 3C-L1`** — **RETIRED** | [`front3_kappa5_moonshot/`](NewIdeas/active_spine/front3_kappa5_moonshot/) | • **FALSIFIED `[checked]`** at `V = 19` strict `I6C` (`verify_law3cl1_v19_counterexample.py`, `0.08s`, `EXIT 0`) and vacuous for 4CT. | **Retired — do not pursue.** |

---

## 3. Fast Active Verification Commands
```bash
# 633 locked baseline full kernel audit (0 sorry, 0 native_decide)
zsh referee_kit/run_kernel_audit.sh

# Route 2: Strictly-585 4CT 6-gate zero-trust kernel audit + 5-gate N=584/585 referee + I6C lower bounds
python3 NewIdeas/active_spine/route2_sub586_extremal/lean585/run_585_kernel_audit.py
python3 NewIdeas/active_spine/route2_sub586_extremal/verify_sub586.py
python3 NewIdeas/active_spine/route2_sub586_extremal/verify_i6c_lower_bound.py

# Route 3: Zero-float exact-integer (Z) proof of {5, 6, 7} r <= 14 Pure-D unavoidability (~10s)
python3 NewIdeas/active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py

# Route 4: Interface-free arbitrary-disk Zero-Kempe wall on G132 (~102s single-core)
python3 NewIdeas/active_spine/route4_zero_kempe_obstruction/verify_route4.py

# Retired Front 3: Pure-stdlib V=19 strict I6C falsification of Law 3C-L1 (< 0.1s)
python3 NewIdeas/active_spine/front3_kappa5_moonshot/verify_law3cl1_v19_counterexample.py
```
