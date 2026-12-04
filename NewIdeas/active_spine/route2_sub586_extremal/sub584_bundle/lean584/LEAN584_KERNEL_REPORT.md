# Pure-Kernel Lean 4 Proof of the Four-Color Theorem at `N = 584` (`226 D + 358 C`, `584 ⊂ 585 ⊂ 586 ⊂ 633`)

**Status:** `[checked]` — All `46` local Lean 4 modules compiled cleanly (`EXIT 0`) and passed all **`6 / 6` Zero-Trust Kernel Audit Gates** (`run_584_kernel_audit.py` -> `EXIT 0`).

---

## 1. Key Mathematical & Kernel Architecture

1. **Strictly `584` Pure-RSST Configurations (`49` Below RSST's `633`, `0` Custom Configs):**
   - [`Active584Data.lean`](Active584Data.lean): defines `isActive584 (cid : Nat) : Bool := Route2Sub585.isActive585 cid && !Nat.beq cid 315`, dropping both `cid = 299` (`496.22803`, `C`-reducible) and `cid = 315` (`1328.1032`, `D`-reducible, `r = 14, m = 11`), and proves `active584_card_eq_584 : ((List.range 633).filter isActive584).length = 584` in Lean 4's pure C++ kernel (`[]` axioms!).
   - [`PureCerts584_03.lean`](PureCerts584_03.lean) (`16` active configs, `cid = 315` removed) + [`FastTangleCerts584.lean`](FastTangleCerts584.lean) + [`FastTangleRegistry584.lean`](FastTangleRegistry584.lean) (`fastTangleRegistry584_strata : D.length = 226 ∧ C.length = 358`, `fastTangleRegistry584_total : 584`) + [`VerifiedRotPure584.lean`](VerifiedRotPure584.lean) + [`VerifiedRot584.lean`](VerifiedRot584.lean) (`activeCfgs584` with all `49` dropped slots explicitly `none`).

2. **`150` Mirror-Closed Schemas / `293` Oriented Rules (`Rules293Data.lean`) & `7 <-> 7` Invariance:**
   - [`Rules293Data.lean`](Rules293Data.lean): expresses the `6` pure `7 <-> 7` `Closed-B2` rule pairs from `bonus_pureRSST_rules_C584_pureRSST_drop315.txt` in their positive-weight single-endpoint orientation (`schemasExtraPos7`, `extra12_77`, weights `+2, +1, +1, +1, +1, +1` at `SCALE = 20`), satisfying `validRulePure = true`, `ruleNoR2 = true`, and `ruleOnly77 = true` (`nU = 7` and target spoke `subsU[2].sp = ⟨7, 7⟩`).
   - [`SignedH9DPSoundness584.lean`](SignedH9DPSoundness584.lean): proves the 10-line invariance theorem **`dartNet_φ293_eq_φ281_of_deg_ne_7`** — because every rule in `extra12_77` requires BOTH endpoints of a dart to have degree `7`, every vertex `v` with `deg(v) ≠ 7` has identical net charge under `rules293` and `rules281`!
   - **Zero-Recompile Reuse Outside `d = 7`:**
     - `deg_le_14_of_pos_293` (`d ≥ 15` analytical Karp tail elimination) delegates in 3 lines to `KarpPure281` (`max_cp = 12`).
     - [`SignedH9DegWrappers584.lean`](SignedH9DegWrappers584.lean) verifies via `decide +kernel` (`6.22s` total) that `0` occurrences of `299` or `315` appear in `SignedH9D05, 06, 08..14.embs`, reusing all `9 / 10` non-`d=7` degree certificates `100%` without recompiling a single shard.
     - Only `d = 7` (`522` `topoEmbs`, `5,895` canonical words, `359,640` total B&B nodes) is freshly proved across [`SignedH9Deg07_584Base.lean`](SignedH9Deg07_584Base.lean) + `32` load-balanced shards (`11,320–11,390` B&B nodes each) + [`SignedH9Deg07_584.lean`](SignedH9Deg07_584.lean) + [`SignedH9CoreSoundness584Deg7.lean`](SignedH9CoreSoundness584Deg7.lean) (`0.98s`).

3. **Top-Level Exports:**
   - [`UnconditionalFourColor584.lean`](UnconditionalFourColor584.lean): `unavoidable_active584`, `four_color_spherical_584`, `four_color_planeMap_584`, `four_color_fintype_584`.
   - [`Main584.lean`](Main584.lean): `four_color_euler_584.{u}` and `four_color_planar_584.{u}` matching `Challenge.lean` (`FourColor/Statements.lean`) by strict `Lean.Expr.equal + levelParams`.

---

## 2. 6-Gate Zero-Trust Kernel Audit Summary ([`audit_584_summary.json`](audit_584_summary.json))

| Gate | Check | Result |
|---|---|---|
| `[1/6]` | Pure-Mathlib `FourColor/Statements.lean` (`60` lines, `6` Mathlib imports) | **PASS** |
| `[2/6]` | Transitive local cone (`254` modules, `88,853` LOC), `0` missing/stale `.olean`, `0` `633`/`299`/`315` modules | **PASS** |
| `[3/6]` | `Challenge.lean <-> Main584.lean` strict `Expr.equal + levelParams` + kernel constant DFS (`2,666` constants, `0` refs to `633`, `299`, or `315`) | **PASS** |
| `[4/6]` | Untruncated `#print axioms` on `49` theorems (`active584_card_eq_584 = []`, `10/10` degree certs `<= {propext}`, top-level `= [Classical.choice, Quot.sound, propext]`) | **PASS** |
| `[5/6]` | Comment-stripped forbidden-construct scan (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `extern`, `implemented_by`, `ofReduceBool`) | **PASS (`0` hits)** |
| `[6/6]` | Git hygiene check across `FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/`, `Papers/`, `route1_586_kernel/`, `lean585/` | **PASS (`0` modified)** |

---

## 3. One-Command Reproduction

```bash
nice -n 5 python3 NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/build_584_all.py --workers 6 --nice 5
nice -n 5 python3 NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/run_584_kernel_audit.py
```
