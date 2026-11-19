import VerifiedRot586
import UnconditionalDischarging586

/-!
# UnconditionalFourColor: Zero-Hypothesis Lean 4 Proof of the Four-Color Theorem

Eliminates all explicit parameters from the single-rule `K₃` tangle + 2-hop Kirchhoff discharging
formalization directly over `Mathlib.Combinatorics.SimpleGraph`:
1. **`VerifiedRot586.verifiedRot586` (`FastTangleRegistry586` + `K3SynthDict74`)**:
   All `586` active reducible configurations (`227 D + 309 CF + 50 CM`) derive prime dictionary
   validity deductively from `SingleRuleK3.K3Prog.seedK3` (`K3SynthDict74.dict74Exec_valid_from_seedK3`,
   `74` prime boundary tangles, `15,567` canonical balanced partitions).
2. **`UnconditionalDischarging586.embWitnessUnavoidable586` (`DischargingSoundness`)**:
   Global Gauss–Bonnet (`∑ (6 - deg) = +12`), 2-hop skew-symmetric Kirchhoff discharging (`R = 281`),
   zero-axiom 5-gram Karp tail elimination (`d ≥ 16`), and verified 2-ball immersion rigidity
   (`5 ≤ d ≤ 15`).

Exports both `Fin n` and universe-polymorphic `[Fintype V]` theorems with zero hypotheses,
zero `sorry`, and zero custom `axiom` declarations.
-/

/-- **Unconditional Four-Color Theorem for Homological `SphericalMap`s (`Fin n`)**. -/
theorem sphericalMap_four_color {n : ℕ} (M : SimpleGraph.SphericalMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot586.four_color_spherical_of_embWitness586
    UnconditionalDischarging586.embWitnessUnavoidable586 M

/-- **Unconditional Four-Color Theorem for Constructive `PlaneMap`s (`Fin n`)**. -/
theorem planeMap_four_color {n : ℕ} (M : SimpleGraph.PlaneMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot586.four_color_planeMap_of_embWitness586
    UnconditionalDischarging586.embWitnessUnavoidable586 M

/-- **Universe-Polymorphic Four-Color Theorem via Graph Isomorphism to a `SphericalMap`**. -/
theorem spherical_four_color_of_iso {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (M : SimpleGraph.SphericalMap n) (iso : G ≃g M.graph) :
    G.Colorable 4 := by
  obtain ⟨c⟩ := sphericalMap_four_color M
  exact ⟨c.comp iso.toHom⟩

/-- **Universe-Polymorphic Four-Color Theorem via Graph Isomorphism to a `PlaneMap`**. -/
theorem plane_four_color_of_iso {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (M : SimpleGraph.PlaneMap n) (iso : G ≃g M.graph) :
    G.Colorable 4 := by
  obtain ⟨c⟩ := planeMap_four_color M
  exact ⟨c.comp iso.toHom⟩

/-- **Universe-Polymorphic `[Fintype V]` Four-Color Theorem**:
Any finite simple graph `G : SimpleGraph V` whose `Fintype.equivFin V` pushforward carries a
face-filling rotation system (`R.Fills`) is properly 4-colorable. -/
theorem spherical_four_color_fintype {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (R : SimpleGraph.RotationSystem (G.map (Fintype.equivFin V).toEmbedding))
    (hFills : R.Fills) :
    G.Colorable 4 :=
  spherical_four_color_of_iso G
    ⟨G.map (Fintype.equivFin V).toEmbedding, R, hFills⟩
    (SimpleGraph.Iso.map (Fintype.equivFin V) G)

/-- **Companion Certificate 1**: All `74` prime tangle tables (`15,567` canonical entries) are
synthesized bit-for-bit identically from `SingleRuleK3.K3Prog.seedK3`. -/
theorem single_K3_generates_all_74_prime_tangles :
    K3SynthExec.checkAll74FromSeedK3 = true :=
  K3SynthDict74.dict74Exec_all74_synthesized_from_seedK3

/-- **Companion Certificate 2 (`0` reflection axioms)**: Pure-kernel proof that all `74` `K3Prog`
programs start at `seedK3` and cover every boundary and interior edge of their prime atoms. -/
theorem all_74_k3progs_cover_atom_graphs :
    K3SynthExec.checkAll74ProgCover = true :=
  K3SynthDict74.all74_progs_cover_atom_graphs
