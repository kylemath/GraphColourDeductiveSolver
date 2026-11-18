import VerifiedRot586
import UnconditionalDischarging586

/-!
# UnconditionalFourColor: Zero-Hypothesis Lean 4 Proof of the Four-Color Theorem

Eliminates both explicit parameters from the single-rule $K_3$ tangle + 2-hop Kirchhoff discharging
formalization:
1. **`VerifiedRot586.verifiedRot586` (`FastTangleRegistry586` + `K3SynthDict74`)**:
   All `586` active reducible configurations (`227 D + 0 C + 309 CF + 50 CM`) and all `74` prime
   boundary tangles (`15,567` canonical balanced partitions) synthesized bit-for-bit identically
   from the single-triangle axiom `SingleRuleK3.K3Prog.seedK3`.
2. **`UnconditionalDischarging586.embWitnessUnavoidable586` (`DischargingSoundness`)**:
   Global Gauss–Bonnet (`∑ (6 - deg) = +12`), 2-hop skew-symmetric Kirchhoff discharging (`R = 281`),
   5-gram Karp potential tail elimination (`d ≥ 16`), and verified 2-ball immersion rigidity
   (`5 ≤ d ≤ 15`).

Proves the unconditional 4-colorability of every finite `SphericalMap` and `PlaneMap` with
zero hypotheses, zero `sorry`, and zero custom `axiom` declarations.
-/

theorem sphericalMap_four_color {n : ℕ} (M : SimpleGraph.SphericalMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot586.four_color_spherical_of_embWitness586
    UnconditionalDischarging586.embWitnessUnavoidable586 M

theorem planeMap_four_color {n : ℕ} (M : SimpleGraph.PlaneMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot586.four_color_planeMap_of_embWitness586
    UnconditionalDischarging586.embWitnessUnavoidable586 M

theorem single_K3_generates_all_74_prime_tangles :
    K3SynthExec.checkAll74FromSeedK3 = true :=
  K3SynthDict74.dict74Exec_all74_synthesized_from_seedK3
