import VerifiedRot633
import DischargingSoundness

/-!
# UnconditionalDischarging633: Closing `VerifiedRot633.EmbWitnessUnavoidable633`

Instantiates `SimpleGraph.SphericalMap.exists_satisfied_embPure_of_internally6` from
`DischargingSoundness` (`5 ≤ d ≤ 14` certificate shards + `d ≥ 15` closed-form 3-gram tail
elimination + 2-ball symbolic walk evaluation + skew-symmetric Kirchhoff conservation over `66`
oriented / `35` mirror-paired rules at `scale = 10`) to prove
`embWitnessUnavoidable633 : VerifiedRot633.EmbWitnessUnavoidable633` with zero `sorry` and zero
custom axioms.
-/

namespace UnconditionalDischarging633

open SimpleGraph SimpleGraph.SphericalMap

theorem embWitnessUnavoidable633 : VerifiedRot633.EmbWitnessUnavoidable633 := by
  intro m T hI6 hI6M
  obtain ⟨T', hT', _hI6', D0, hd14, ec, reqs, hpure, hreqs⟩ :=
    exists_satisfied_embPure_of_internally6 T hI6 hI6M
  have hd100 : T'.graph.degree D0.fst ≤ 100 := Nat.le_trans hd14 (by decide)
  rcases hT' with rfl | rfl
  · exact Or.inl ⟨D0, ec, reqs, hd100, hpure, hreqs⟩
  · exact Or.inr ⟨D0, ec, reqs, hd100, hpure, hreqs⟩

end UnconditionalDischarging633
