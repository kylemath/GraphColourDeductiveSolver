# Strictly `586`-Configuration Four-Color Theorem (`0` `native_decide`, `0` `sorry`)

Self-contained, unconditionally kernel-verified Lean 4 proof of the Four-Color Theorem (`Main586.lean`, matching `Challenge.lean` via strict `Lean.Expr.equal + levelParams`) using **strictly `586` reducible configurations** (`227 D + 359 C`, dropping `47` configurations from RSST's `633`) and **`144` human-readable signed discharging schemas** (`281` oriented rules at `SCALE = 20`, weights `{-2, -1, +1, +2, +4}`, witness-free Circular FST DP).

Every theorem in the active cone is verified inside Lean 4's pure C++ kernel (`0 sorry`, `0 native_decide`, `0` custom axioms — standard `[propext, Classical.choice, Quot.sound]` only), with **ZERO dependency** on `633`'s discharging OR reducibility proofs (`H9Deg*`, `KarpPure66`, `UnconditionalDischarging633`, `DischargingSoundness`, `PureCerts00..31`, `FastTangleCerts633`, `FastTangleRegistry633`, `RotSpecs633`, `VerifiedRotPure633`, `VerifiedRot633`, `UnconditionalFourColor`, `Main`).

## Quick-Start Reproduction (2 Commands)

Run from the repository root (`/Users/kylemathewson/GraphColourDeductiveSolver`):

```bash
# 1. Incremental (or `--force`) topological build of all 199 local Lean modules + automatic 6-gate audit
python3 NewIdeas/active_spine/route1_586_kernel/build_586_all.py --workers 6

# 2. Standalone 6-gate zero-trust kernel audit (runs in ~15s on built .olean files)
python3 NewIdeas/active_spine/route1_586_kernel/run_586_kernel_audit.py
```

## Verified Proof Architecture & Numbers

| Component | Module(s) | Verified Metric |
| :--- | :--- | :--- |
| **Reducible Set (`586 ⊂ 633`)** | `PureCerts586_00..31` -> `FastTangleCerts586` -> `FastTangleRegistry586` | **`586 = 227 D + 359 C`** (`47` dropped configs excluded at cert, registry, rotation-spec, and `activeCfgs586` layers) |
| **Rotation & Immersion Gate** | `VerifiedRotPure586` -> `VerifiedRot586` | Pure-kernel rotation/coherence check (`rot586_chunk0..3_ok`) strictly on the `586` active slots (`47` dropped = `none`) |
| **Signed Discharging Rules** | `Rules281Data` (`SCALE = 20`) | **`144` `RuleSchema`s / `281` oriented rules** (weights `{-2, -1, +1, +2, +4}`, mirror-closed, `nV = 0`) |
| **Tail Elimination (`d ≥ 15`)** | `KarpPure281` | All `3,125` signed 5-grams satisfy `cp5Nat281 ≤ 12`, eliminating every `d ≥ 15` analytically (`by decide +kernel`) |
| **Witness-Free Discharging (`5 ≤ d ≤ 14`)** | `SignedH9DP586` + `SignedH9Deg05..14` (`156` files) | **`10 / 10` degrees** (`39,629 / 39,629` canonical words, `1,201` `topoEmbs`, `0` hex witness trees, all `by decide +kernel`, `<= [propext]`) |
| **Soundness & Euler Export** | `SignedH9CoreSoundness586` -> `SignedH9DPSoundness586` -> `UnconditionalFourColor586` -> `Main586` | `four_color_euler_586` & `four_color_planar_586` match `Challenge.lean` (`Lean.Expr.equal + levelParams`) |
| **Zero-Trust Audit (`6 / 6` Gates)** | `run_586_kernel_audit.py` | `249` transitive local modules (`85,802` LOC), `2,664` transitive kernel constants, `40` audited theorems, `0` forbidden constructs, `0` `633` proof dependencies, `0` baseline modifications |

For full audit derivations, per-degree metrics, and build timings, see [`ROUTE1_586_AUDIT_AND_PORT_PLAN.md`](ROUTE1_586_AUDIT_AND_PORT_PLAN.md).
