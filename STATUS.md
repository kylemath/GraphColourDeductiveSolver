# Current Research Status & Remaining Challenges (`STATUS.md`)

> **Zoom Level:** Meso-scale snapshot of what is **Done (Locked Baseline)**, what is **Newly Proved & Kernel-Checked**, and the **3 Narrow Open Challenges**. For detailed file paths and scripts, see [`NewIdeas/RESEARCH_MAP.md`](NewIdeas/RESEARCH_MAP.md). Before proposing a new approach, read [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md).

---

## 1. Locked Baseline (`FourColor/` + `SimpleGraph/`) — DONE
- Unconditional Lean 4 proof of the Four-Colour Theorem (`0 sorry`, `0 native_decide`, `0` custom axioms).
- Uses `35` Kirchhoff discharging schemas (`66` oriented rules) + `10/10` witness-free Circular DP (`811` `topoEmbs`) + `633` RSST configurations (`249 D + 384 C`) closed by static 2-Cone Farkas (`w₁ + w₂ = -1, w₃ = 0`).
- Plain-English exposition: [`ExplainingTheProof.md`](ExplainingTheProof.md) (baseline) and [`NewIdeas/active_spine/unified_spine/ExplainingTheProof_v2_Unified.md`](NewIdeas/active_spine/unified_spine/ExplainingTheProof_v2_Unified.md) (unified 4-block upgrade + `SimpleEquivalencesPlus.lean`).

---

## 2. The 3 Narrow Open Challenges (`NewIdeas/active_spine/`)

| Front | Folder | Proved & Verified So Far | Remaining Narrow Challenge |
| :--- | :--- | :--- | :--- |
| **Front 1: Pure-D, Zero-Loop Static Farkas (`384 C → 0 C`)** | [`front1_pured_zeroloop/`](NewIdeas/active_spine/front1_pured_zeroloop/) | • `PureDZeroLoopSpine.lean` (`1,556` LOC, Lean 4 kernel-checked): `synthPureDLevel 20` certifies `249 / 249` RSST Pure-D configs with `0` external certificate bytes.<br>• `100%` (`4,704 / 4,704`) `0`-C closure on `deg ∈ {5, 6, 11, 12, 13, 14, ≥ 15}`.<br>• `0 / 42,894` `all-9+` shell obstructions across `5 ≤ d ≤ 14`. | Close the remaining **`2,567` canonical words on `deg ∈ {7, 8, 9, 10}`** (`{7: 1,150, 8: 1,094, 9: 295, 10: 28}`) via **1-hop `B₃` branching + two-sided slack damping** (pure `B₂` is provably impossible). |
| **Front 2: Human-Interpretable Symbolic Families & 1-Anchor Collapse** | [`front2_symbolic_families/`](NewIdeas/active_spine/front2_symbolic_families/) | • `Goal2SymbolicFamilies.lean` (`0 sorry`, Lean 4 kernel-checked): uniform **1-anchor, 5-matching** proofs for `cf_0`, `cf_1`, `cf_23` (closing **`32,727 / 39,235` = `83.41%`** of all canonical positive-charge link words).<br>• Exact `r = 6..12` census (`171 / 249` D-configs): **`146 / 171` (`85.38%`)** collapse to `k_chrom ≤ 1` (`28` Zero-Kempe + `118` One-Swap). | Extend the `k_chrom ≤ 1` / 1-anchor template to **`r = 13..14` D-configs**, and re-abstract the `28` Zero-Kempe + `118` One-Swap patches into **parameterized human-readable families** (driving computer-checked residuals well below RSST's `633`). |
| **Front 3: Primal Jordan-Disk $\kappa(T) = 5$ Moonshot (`Law 3C-L1`)** | [`front3_kappa5_moonshot/`](NewIdeas/active_spine/front3_kappa5_moonshot/) | • `Law 3C-L1` holds on `2,619,130 / 2,619,130` (`100%`) of tested $\kappa = 5$ planar triangulations.<br>• Sharp failure at $\kappa = 4$ (`FaulknerYounger44`); `7` theorems + `8` falsification barriers verified in `1.55s`. | Find a **global (non-local) proof of `Law 3C-L1` for $\kappa = 5$**, or construct a $\kappa = 5$ counterexample (all bounded-radius/local `m*` bounds are already refuted). |

---

## 3. Proven Dead Ends (Never Retry)
See [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md):
1. Pure `B₂`-local skew-symmetric `0`-C discharging (44-row dual Farkas wall, `s* = +0.379`).
2. 4-term Tutte/Temperley–Lieb skein spanning of $\ker(P_r^\top)$ (`15/16` at $r=6$; needs 6-term $K_{3,3}$ syzygy).
3. `deg ≥ 8` inflow-cap discharging (`I6C` Archimedean Kleetopes $T_{30}, T_{72}$ force `[d; 5^k]` reducers through $d = 11$).
4. Open-patch `0/1` XOR shift-register beyond `cf_0` (refutes uniquely `cf_0`).
5. Bounded-radius / local `m*` primal Jordan-disk bounds & $\kappa = 4$.
6. Single-graph spectral / Catalan-ring-only / naive local Pachner attacks (`CORE_SPINE_AND_BARRIERS.md`).

---

## 4. Fast Active Health Check (`< 9s`)
```bash
python3 NewIdeas/active_spine/unified_spine/verify_unified_four_blocks.py
python3 NewIdeas/active_spine/front2_symbolic_families/verify_goal2_families.py
python3 NewIdeas/active_spine/front3_kappa5_moonshot/verify_track3_moonshot_spine.py
```
