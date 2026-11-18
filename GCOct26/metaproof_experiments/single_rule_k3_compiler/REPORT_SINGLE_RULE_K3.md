# Single-Rule `K3Program` Top-Down Pyramid Compiler & Machine-Checked Lean 4 Formalization

**Deliverables Directory**: `/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/`  
**Toolchain Verified**: Lean 4 `v4.35.0-rc3` (`exit_code = 0`, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide` compiler-trust axioms) + Python 3 (`<= 4` threads)

---

## 1. Executive Summary

Starting from **one single root triangle** `SEED_K3 = ({0, 1, 2}, {(0,1), (0,2), (1,2)})` governed by **one single proper-coloring law**
$$\text{properTri}(c_a, c_b, c_c) \iff (c_a \neq c_b) \land (c_b \neq c_c) \land (c_a \neq c_c),$$
one inductive triangle-attachment rule `GLUE_K3(p, a, b, w)` (unifying interior **Ear Snip**, boundary **1-Swap**, and **Wheel/Polygon Zip** into a single constructor), and one existential interior projection rule `FORGET_HUB(p, h)`, we construct and machine-verify the complete **5-Level Top-Down Pyramid** of the verified `C = 586` unavoidable set with **zero pre-stored lookup tables**:

```
   [Tier 0]   1 Seed Triangle K_3            (3 vertices, 3 edges, 0 lookup tables)
       │      └─ +61 GLUE_K3 / FORGET_HUB ops
       ▼
   [Tier 1]   9 Irreducible Wheel Cores      (C_01 = K_3, C_02 = W_5 .. C_09 = W_{7,6})
       │      └─ +90 GLUE_K3_EAR ops
       ▼
   [Tier 2]  25 Closed Interior Skeletons    (S_01 .. S_25; +3 bowtie placement isomers)
       │      └─ +1,156 GLUE_K3_1SWAP / ZIP ops + bounded-frontier FORGET_HUB schedule
       ▼
   [Tier 3]  91 Prime Tangle Atoms           (6 L + 37 M + 29 R + 19 P; 72 tau=0 tables = 15,557 entries synthesized from scratch!)
       │      └─ 2,749 Gluing Word AST tokens + algebraic tau-involution + 16-bit K3Prog quotient synthesis
       ▼
   [Tier 4] 586 Unavoidable Configurations   (227 Pure_D + 309 C + 50 C_merge = 586/586 certified!)
```

---

## 2. Certificate Compression Cascade (`38.9M` Classes $\to$ `0` Stored Tables + `8.49 KB`)

Every coloring table in `C = 586`—both uncontracted `Ext(K)` and 16-bit contracted `Ext(K / X)`—is synthesized on the fly from `SEED_K3`:

| Representation Level | Stored Lookup Entries | Structural Operations / Size | Compression Factor |
| :--- | ---: | ---: | ---: |
| **Monolithic Ring Basis (`586` configs, `r = 6..14`)** | `38,909,206` classes | `586` separate ring closure runs | `1.00x` (baseline) |
| **Monolithic `Ext(K)` Sets (`586` configs)** | `4,186,449` entries (`4,120,397` on `567` composites) | `15,857` flat `GLUE_K3` steps | `9.29x` vs ring basis |
| **Prime Tangle Dictionary (`72` $\tau = 0$ tables)** | `15,557` canonical arc entries | `72` tables + `567` gluing words | `264.86x` vs composite `Ext(K)` (`2,501x` vs ring basis) |
| **Single-Rule `K3Prog` Pyramid (`k3_pyramid_bytecode.json`)** | **`0` lookup tables** | **`1,308` hierarchical `K3` ops** (`1 + 61 + 90 + 1,156`) + `2,749` AST tokens | **`12.12x` fewer `K3` ops** than flat `15,857`; **`96,361 B` raw JSON / `8,696 B` (`8.49 KB`) zlib** |

### Tier-by-Tier Operation & Verification Breakdown

1. **Tier 0 (`SEED_K3`)**: `1` instruction `["SEED_K3", 0, 1, 2]`, initialized in the `S_4`-canonical zero-table evaluator to the **single** 6-bit state `(c_0, c_1, c_2) = (0, 1, 2)` (since `S_4` acts sharply transitively on ordered triples of distinct colors in `Fin 4`).
2. **Tier 1 (`1 -> 9` Wheel Cores `C_01..C_09`)**: `61` delta operations (`GLUE_K3_EAR`, `GLUE_K3_ZIP`, plus `1` 2-triangle phantom bridge `FORGET_HUB` gadget joining the two lobes of `C_08 = W_5 ⋈ W_5` across pinch hub `0`). Verified **`9 / 9`** exact undirected edge-set round-trip.
3. **Tier 2 (`9 -> 25` Closed Skeletons `S_01..S_25`)**: `90` `GLUE_K3_EAR` delta operations extending each parent Core `C_xx` (`0..m_core-1`) monotonically into `S_01..S_25` (including the `3` secondary bowtie-ear placement isomers on `S_07`, `S_12`, `S_18`). Verified **`25 / 25`** exact edge-set round-trip.
4. **Tier 3 (`25 -> 91` Prime Atoms = `6 L + 37 M + 29 R + 19 P`)**: `1,156` boundary ring-fan delta operations (`2,194` total instructions when interleaved with eager `FORGET_HUB` projections).
   - Peak active frontier width across all `91` atoms: **`15` vertices** (`max_frontier_states = 54,940` modulo `S_4`).
   - Synthesizes all **`72 / 72`** canonical ($\tau = 0$) tangle tables (**`15,557 / 15,557`** canonical entries and every labeled `12`-bit / `12x12` bitmask) in **`2.19s`**, matching `analyze_tangle_induction.py` **100% bit-for-bit (`0` mismatches)**.
   - Synthesizes `Ext(P_i)` for all **`19 / 19`** prime configurations (`P_00..P_18`).
5. **Tier 4 (`91 -> 586` Unavoidable Configurations)**:
   - Derives all $\tau = 1$ reflected operators purely algebraically (`0` extra solves).
   - Certifies all **`586 / 586`** configurations (`227 Pure_D` + `309 C` + `50 C_merge`) via sparse left-to-right tangle propagation + configuration-blind Temperley-Lieb Kempe closure (`libk3_tl_fast.dylib` on `<= 4` threads + pure-Python cross-check on all `125` `r <= 11` configs), matching `dfast` **100% (`0` mismatches)** on `(classes, ext, reached, bad, depth, D)`.
   - Synthesizes 16-bit contracted `Ext(K / X)` for all **`359 / 359`** C-configurations (`309 C` + `50 C_merge` = `3` prime + `356` composite) **purely by compiling each quotient atom `A / X_A` into a `K3Prog` and evaluating `eval_k3_prog_zero_table`** (`31.98s`, **`0` mismatches** vs direct quotient ground truth, **`leftover == 0` on all `359 / 359`**).

---

## 3. Timing & Memory Benchmarks (`compile_and_verify_k3_pyramid.py`)

| Pipeline Stage (`<= 4` Worker Threads) | Wall Time (s) | Verification Result |
| :--- | ---: | :--- |
| **Tier 0 $\to$ Tier 3 Pyramid Compilation + Zero-Table Synthesis (`91` Atoms)** | **`2.188 s`** | `9/9` Cores, `25/25` Skeletons, `91/91` Atoms exact |
| **Bit-for-Bit Reference Audit against `ati.solve_*` (`72` Tables, `15,557` Entries)** | `7.587 s` | `72/72` tables & `15,557/15,557` entries identical |
| **Tier 4 Compositional `Ext(K / X)` via `K3Prog` Quotients (`359` C / C_merge)** | **`31.977 s`** | `359/359` exact match, `leftover == 0` on all `359` |
| **Tier 4 Uncontracted `586` TL Kempe Closure + Pure-Python `r <= 11` Cross-Check** | `369.709 s` | `586/586` match `dfast`; `125/125` match Python TL |
| **External `dfast` Ground-Truth Reference Run (`586` Configs)** | `164.878 s` | `0` discrepancies across all `586` configurations |
| **Total End-to-End Verification Script Wall Time / Peak RSS** | `578.504 s` | **Peak RSS: `1,964.44 MB`** |

---

## 4. Machine-Checked Lean 4 Formalization Audit (`SingleRuleK3.lean`)

Compiled standalone with `/Users/fulkanjou/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean SingleRuleK3.lean`:
- **Exit Code**: `0` (`300.63s` wall time)
- **Warnings**: `0`
- **`sorry` Count**: `0`
- **Custom Axioms**: `0`
- **`native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` Axioms**: `0` (all computational certificates execute inside the pure Lean 4 kernel via `decide`!)

### Key Definitions & Machine-Checked Theorems

1. **Klein 4-Group & The 1-Swap Forced-Color Theorem**:
   - `Color4 := Fin 4`, `colorXor` (`a ^^^ b`), `fourthColor a b c := a ^^^ b ^^^ c`.
   - `SingleRuleK3.oneSwap_forcedColor_unique`: proves that for pairwise distinct `a, b, c : Color4`, `(d ≠ a ∧ d ≠ b ∧ d ≠ c) ↔ d = a ^^^ b ^^^ c`.
   - `SingleRuleK3.exists_color_avoiding_three`: proves `∀ a b c : Color4, ∃ z : Color4, z ≠ a ∧ z ≠ b ∧ z ≠ c`.
2. **Inductive Single-Rule `K3Prog`, Quotient Functoriality, and the Spoke Gadget**:
   - `K3Prog` constructors: `seedK3 u v w`, `glueK3 p a b w`, `forgetVertex p h`.
   - `SingleRuleK3.validProgColoring_iff_allTriangles`: equates `ValidProgColoring` on `noForget` programs with proper 4-coloring of all glued triangles.
   - `SingleRuleK3.validProgColoring_mapVerts_iff`: proves `ValidProgColoring (p.mapVerts qX) colQ ↔ ValidProgColoring p (colQ ∘ qX)` for vertex-quotient contractions `K / X`.
   - `SingleRuleK3.spokeGadget_iff`: proves `spokeGadget p a b w z := forgetVertex (glueK3 (glueK3 p a b z) a z w) z` (for fresh `z`) is logically equivalent to `ValidProgColoring p col ∧ col a ≠ col b ∧ col a ≠ col w`, explaining why `K3Prog` expresses `u_hinge` single spokes (such as `M_00`) and merged edges of `K / X` with **zero extra constructors**.
3. **Fundamental `K3Prog` Soundness & Completeness Theorems**:
   - `SingleRuleK3.forgetVertex_sound_complete`: proves existential soundness and completeness of `eraseVar h` + `dedupList` on bounded-frontier tables.
   - `SingleRuleK3.evalK3Prog_iff_validColoring`: proves `acceptsColoring p col = true ↔ ValidProgColoring p col` for **arbitrary** `K3Prog` programs (`seedK3`, `glueK3`, `forgetVertex`) by structural induction.
   - `SingleRuleK3.evalK3Prog_quotient_iff`: transfers `evalK3Prog_iff_validColoring` directly to contracted quotients `p.mapVerts qX`.
   - `SingleRuleK3.evalK3ProgCanon_iff_validColoring`: proves full soundness and completeness (modulo the `24` permutations of `S_4`) of the single-seed zero-table evaluator `evalK3ProgCanon` initialized solely at `[(w, 2), (v, 1), (u, 0)]`.
4. **Concrete Kernel `decide` Derivations from `seedK3`**:
   - `cert_C01_seedK3`: `C_01 = K_3` (`24` labeled states, `1` `S_4`-canonical state).
   - `cert_C02_wheel5`: `C_02 = W_5` with `forgetVertex` projecting out buried deg-5 hub `0` (`5` canonical 5-rim states, `120` labeled states).
   - `cert_Birkhoff_ext_exact` & `cert_Birkhoff_dReducible`: derives Birkhoff diamond (`0.7322`, `pool_id = 0`, `r = 6, m = 4`) from `seedK3`, proves exact bit-for-bit `Ext(K)` agreement (`16` classes) against monolithic backtracking `monoExtendsQ`, and certifies D-reducibility in the kernel.
   - `cert_P00_dReducible`: derives prime `W_5` configuration `P_00` (`0.79077722`, `pool_id = 7`, `r = 8, m = 6`) by extending `prog_C02` with `13` ring-fan `glueK3` steps and `5` `forgetVertex` steps, certifying `|Ext(P_00)| = 104` and `dReducibleK3Prog = true` in pure kernel `decide`.
   - `cert_L00_M00_R00_counts` & `cert_L00_R00_glued_dReducible`: synthesizes `L_00` (`29` canonical entries), `M_00` (`7` canonical entries, using `spokeGadget` on its `u_hinge` spoke), and `R_00` (`2` canonical entries) directly from `seedK3`, glues `L_00 ∘ R_00` (`2.122`, `pool_id = 1`, `r = 7, m = 4`, `|Ext| = 39`), and certifies its D-reducibility in pure kernel `decide`.

### Exact `#print axioms` Output

```text
'SingleRuleK3.oneSwap_forcedColor_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.exists_color_avoiding_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.validProgColoring_iff_allTriangles' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.validProgColoring_mapVerts_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.spokeGadget_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.forgetVertex_sound_complete' depends on axioms: [propext, Quot.sound]
'SingleRuleK3.evalK3Prog_iff_validColoring' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.evalK3Prog_quotient_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.evalK3ProgCanon_iff_validColoring' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.cert_C01_seedK3' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.cert_C02_wheel5' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.cert_Birkhoff_ext_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.cert_Birkhoff_dReducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.cert_P00_dReducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.cert_L00_M00_R00_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingleRuleK3.cert_L00_R00_glued_dReducible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Deliverable Manifest

- `/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/compile_and_verify_k3_pyramid.py` — 4-Tier Hierarchical `K3Prog` Compiler & Zero-Table Coloring Verifier (`586 / 586` configurations + `359 / 359` C-quotients).
- `/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/k3_tl_fast.cpp` & `libk3_tl_fast.dylib` — Thread-safe configuration-blind Temperley-Lieb Kempe closure engine (`<= 4` threads).
- `/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/k3_pyramid_bytecode.json` — Self-contained 4-Tier Hierarchical `K3Program` Certificate (`796,450` bytes annotated; `96,361` bytes compact / `8,696` bytes zlib).
- `/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/SingleRuleK3.lean` — Standalone machine-checked Lean 4 (`v4.35.0-rc3`) formalization (`0` `sorry`, `0` custom axioms, `0` `native_decide`).
- `/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/single_rule_k3_results.json` — Machine-readable verification, compression, timing, memory, and Lean 4 axiom audit summary.
- `/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/REPORT_SINGLE_RULE_K3.md` — Comprehensive technical report.
