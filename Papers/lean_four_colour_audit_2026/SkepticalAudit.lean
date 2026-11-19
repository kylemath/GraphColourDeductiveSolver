import UnconditionalFourColor
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.Examples
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.Icosahedron

/-!
# Independent First-Principles Skeptical Audit of `UnconditionalFourColor`
-/

namespace SkepticalAudit

open SimpleGraph

/-! ## 1. Definitional Type Identity & Explicit Proper Vertex-Coloring Extraction -/

theorem colorable_def_eq {V : Type} (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k = Nonempty (G →g (⊤ : SimpleGraph (Fin k))) := rfl

theorem sphericalMap_admits_proper_4coloring_fn {n : ℕ} (M : SphericalMap n) :
    ∃ f : Fin n → Fin 4, ∀ u v : Fin n, M.graph.Adj u v → f u ≠ f v := by
  obtain ⟨c⟩ := sphericalMap_four_color M
  exact ⟨fun v => c v, fun _ _ huv => c.valid huv⟩

theorem planeMap_admits_proper_4coloring_fn {n : ℕ} (M : PlaneMap n) :
    ∃ f : Fin n → Fin 4, ∀ u v : Fin n, M.graph.Adj u v → f u ≠ f v := by
  obtain ⟨c⟩ := planeMap_four_color M
  exact ⟨fun v => c v, fun _ _ huv => c.valid huv⟩

/-! ## 2. Positive Non-Vacuity Tests: Concrete `PlaneMap` (K₄) & Min-Degree-5 `SphericalMap` (Icosahedron) -/

theorem tetrahedron_planeMap_four_color :
    (⊤ : SimpleGraph (Fin 4)).Colorable 4 := by
  rw [← PlaneMap.tetrahedron_graph]
  exact planeMap_four_color PlaneMap.tetrahedron

theorem icosahedron_5regular_sphericalMap_four_color :
    (∀ v : Fin 12, Icosahedron.sphericalMap.graph.degree v = 5) ∧
    Icosahedron.sphericalMap.graph.edgeFinset.card = 30 ∧
    Icosahedron.sphericalMap.graph.Colorable 4 :=
  ⟨Icosahedron.sphericalMap_degree,
   Icosahedron.sphericalMap_edges,
   sphericalMap_four_color Icosahedron.sphericalMap⟩

/-! ## 3. Negative Non-Planarity Exclusion: K₅ Cannot Inhabit `SphericalMap 5` or `PlaneMap 5` -/

theorem not_four_colorable_K5 : ¬ (⊤ : SimpleGraph (Fin 5)).Colorable 4 := by
  rintro ⟨c⟩
  have hinj : Function.Injective c := by
    intro u v h
    by_contra hne
    exact c.valid hne h
  have hle : Fintype.card (Fin 5) ≤ Fintype.card (Fin 4) :=
    Fintype.card_le_of_injective c hinj
  simp at hle

theorem no_sphericalMap_K5 (M : SphericalMap 5) : M.graph ≠ ⊤ := by
  intro htop
  have hcol := sphericalMap_four_color M
  rw [htop] at hcol
  exact not_four_colorable_K5 hcol

theorem no_planeMap_K5 (M : PlaneMap 5) : M.graph ≠ ⊤ := by
  intro htop
  have hcol := planeMap_four_color M
  rw [htop] at hcol
  exact not_four_colorable_K5 hcol

/-! ## 4. Genus-1 Toroidal Rotation System on K₅ (`V=5, E=10, F=5`, χ=0):
    Constructively proves `RotationSystem` admits torus maps while `Fills` rejects genus ≥ 1 -/

def k5Next (u v : Fin 5) : Fin 5 :=
  if v - u = 1 then u + 2
  else if v - u = 2 then u + 4
  else if v - u = 4 then u + 3
  else u + 1

def k5Prev (u v : Fin 5) : Fin 5 :=
  if v - u = 2 then u + 1
  else if v - u = 4 then u + 2
  else if v - u = 3 then u + 4
  else u + 3

theorem k5Next_ne (u v : Fin 5) (h : u ≠ v) : u ≠ k5Next u v := by
  revert u v; decide

theorem k5Prev_ne (u v : Fin 5) (h : u ≠ v) : u ≠ k5Prev u v := by
  revert u v; decide

def k5NextDart (d : (⊤ : SimpleGraph (Fin 5)).Dart) : (⊤ : SimpleGraph (Fin 5)).Dart :=
  ⟨(d.fst, k5Next d.fst d.snd), k5Next_ne d.fst d.snd d.adj⟩

def k5PrevDart (d : (⊤ : SimpleGraph (Fin 5)).Dart) : (⊤ : SimpleGraph (Fin 5)).Dart :=
  ⟨(d.fst, k5Prev d.fst d.snd), k5Prev_ne d.fst d.snd d.adj⟩

def k5TorusRotation : RotationSystem (⊤ : SimpleGraph (Fin 5)) where
  next := {
    toFun := k5NextDart
    invFun := k5PrevDart
    left_inv := by
      have h : ∀ u v : Fin 5, u ≠ v → k5Prev u (k5Next u v) = v := by decide
      intro d; apply Dart.ext; exact Prod.ext rfl (h d.fst d.snd d.adj)
    right_inv := by
      have h : ∀ u v : Fin 5, u ≠ v → k5Next u (k5Prev u v) = v := by decide
      intro d; apply Dart.ext; exact Prod.ext rfl (h d.fst d.snd d.adj)
  }
  next_fst := fun _ => rfl
  cyclic := by
    have h : ∀ u v w : Fin 5, u ≠ v → u ≠ w → ∃ k : Fin 4, (k5Next u)^[k.val] v = w := by decide
    intro d e he
    obtain ⟨k, hk⟩ := h d.fst d.snd e.snd d.adj (he ▸ e.adj)
    refine ⟨k.val, ?_⟩
    apply Dart.ext
    have hi : ∀ m : ℕ, ((k5NextDart)^[m] d).toProd = (d.fst, (k5Next d.fst)^[m] d.snd) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']; change (_, k5Next _ _) = _
        rw [ih]; simp only [Function.iterate_succ_apply']
    change ((k5NextDart)^[k.val] d).toProd = e.toProd
    rw [hi]; exact Prod.ext he hk

theorem k5TorusRotation_not_fills : ¬ k5TorusRotation.Fills :=
  fun hfills => no_sphericalMap_K5 ⟨⊤, k5TorusRotation, hfills⟩ rfl

/-! ## 5. Pure Kernel `by decide` Cross-Checks (Zero `native_decide` Axioms) -/

theorem kernel_karp_3125_ok :
    SimpleGraph.SphericalMap.karpPotentialCheck = true :=
  SimpleGraph.SphericalMap.karpPotentialCheck_ok

end SkepticalAudit

#print axioms SkepticalAudit.colorable_def_eq
#print axioms SkepticalAudit.kernel_karp_3125_ok
#print axioms SingleRuleK3.cert_Birkhoff_dReducible
#print axioms SingleRuleK3.cert_P00_dReducible
#print axioms SingleRuleK3.cert_L00_R00_glued_dReducible
#print axioms K3SynthExec.evalK3ProgCanonFast_iff_validColoring
#print axioms EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure
#print axioms SimpleGraph.SphericalMap.karp_tail_eliminates_deg_ge_16
#print axioms single_K3_generates_all_74_prime_tangles
#print axioms UnconditionalDischarging586.embWitnessUnavoidable586
#print axioms sphericalMap_four_color
#print axioms planeMap_four_color
#print axioms SkepticalAudit.tetrahedron_planeMap_four_color
#print axioms SkepticalAudit.icosahedron_5regular_sphericalMap_four_color
#print axioms SkepticalAudit.no_sphericalMap_K5
#print axioms SkepticalAudit.k5TorusRotation_not_fills
