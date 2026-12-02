# Research Map — Focused Working Set (`main`)

> **For Agents & Contributors:** Read this file and [`barriers_and_dead_ends/BARRIERS_CATALOG.md`](barriers_and_dead_ends/BARRIERS_CATALOG.md) **first**. Do **not** read `archive/` unless you need a specific historical witness — `archive/` contains superseded round logs and intermediate search scripts.

## Repository Layout

- **`FourColor/` & `SimpleGraph/`** — Verified Lean 4 Four-Colour Theorem baseline (`633` RSST configs, `0 sorry`). Do not break.
- **`NewIdeas/active_spine/`** — The **narrow, live working set** (3 remaining challenges + unified exposition).
- **`NewIdeas/barriers_and_dead_ends/`** — **Proven dead ends, falsified conjectures, and exact mathematical walls.** Never retry these.
- **`NewIdeas/archive/`** — Historical exploration, raw round reports, and superseded hunt scripts.

---

## The 3 Remaining Challenges (`active_spine/`)

### 0. Unified Proof Spine & Exposition (`active_spine/unified_spine/`)
- **Files:** `ExplainingTheProof_v2_Unified.md`, `SimpleEquivalencesPlus.lean` (`915` LOC, `0 sorry`), `verify_unified_four_blocks.py` (`~3.5s`).
- **Role:** Human-readable four-block spine connecting `FourColor/` to the active simplifications.

### 1. Front 1 — Pure-D, Zero-Loop Static Farkas (`active_spine/front1_pured_zeroloop/`)
- **Goal:** Eliminate all `384` C-reducibility contractions (`384 C → 0 C`) and all procedural Kempe loops using a static `w₁ + w₂ = -1, w₃ = 0` Farkas engine with `0` bytes of external certificate tables.
- **What is Proved & Kernel-Checked:**
  - `PureDZeroLoopSpine.lean` (`1,556` LOC, `Init`-only, `0 sorry`, Lean 4 kernel-checked): `synthPureDLevel 20` certifies **`249 / 249`** RSST Pure-D configs with `0` external certificate bytes.
  - `verify_goal1_master_spine.py`: certifies **`100%` (`4,704 / 4,704`) `0`-C closure** on `deg ∈ {5, 6, 11, 12, 13, 14, ≥ 15}` and **`0 / 42,894` `all-9+` shell obstructions** across `5 ≤ d ≤ 14`.
- **Remaining Narrow Challenge:** Close the remaining **`2,567` canonical words on `deg ∈ {7, 8, 9, 10}`** (`{7: 1,150, 8: 1,094, 9: 295, 10: 28}`) via 1-hop `B₃` branching + two-sided slack damping (pure `B₂` is provably impossible; see `BARRIERS_CATALOG.md`).

### 2. Front 2 — Human-Interpretable Symbolic Families & 1-Anchor Collapse (`active_spine/front2_symbolic_families/`)
- **Goal:** Replace isolated computer-checked D-patches in bulk with human-readable parameterized family proofs and low-dimensional chromatic-ghost re-abstractions.
- **What is Proved & Kernel-Checked:**
  - `Goal2SymbolicFamilies.lean` (`0 sorry`, `0 warnings`, Lean 4 kernel-checked): proves `one_anchor_chromatic_reducible` and gives uniform **1-anchor, 5-matching** proofs for `cf_0`, `cf_1`, and `cf_23` (which together close **`32,727 / 39,235` = `83.41%`** of all canonical positive-charge link words).
  - `verify_goal2_families.py` (`~4s`): certifies the `r = 6..12` chromatic-ghost collapse (`146 / 171 = 85.38%` of `r = 6..12` D-configs collapse from `4..18` Kempe rounds to `k_chrom ≤ 1`, including `28` Zero-Kempe `k_chrom = 0` configs).
- **Remaining Narrow Challenge:** Extend the `k_chrom ≤ 1` / 1-anchor template to `r = 13..14` D-configs and parameterize the `28` Zero-Kempe + `118` One-Swap configs into explicit human-readable symbolic families.

### 3. Front 3 — Primal Jordan-Disk / $\kappa(T) = 5$ Moonshot (`active_spine/front3_kappa5_moonshot/`)
- **Goal:** Prove (or falsify) `Law 3C-L1` on 5-connected ($\kappa(T) = 5$) planar triangulations — a pure primal Jordan-disk route without discharging.
- **What is Proved:** `TRACK3_FINAL_SYNTHESIS.md` & `verify_track3_moonshot_spine.py` (`~2s`): `Law 3C-L1` holds on `2,619,130 / 2,619,130` (`100%`) of tested $\kappa = 5$ triangulations and fails sharply at $\kappa = 4$ (`FaulknerYounger44`).
- **Remaining Narrow Challenge:** Find either a global (non-local) proof of `Law 3C-L1` for $\kappa = 5$ or a $\kappa = 5$ counterexample (all bounded-radius/local `m*` bounds are already refuted; see `BARRIERS_CATALOG.md`).

---

## Quick Verification Commands

```bash
# Fast active verifiers (< 10s total)
python3 NewIdeas/active_spine/unified_spine/verify_unified_four_blocks.py
python3 NewIdeas/active_spine/front2_symbolic_families/verify_goal2_families.py
python3 NewIdeas/active_spine/front3_kappa5_moonshot/verify_track3_moonshot_spine.py
```
