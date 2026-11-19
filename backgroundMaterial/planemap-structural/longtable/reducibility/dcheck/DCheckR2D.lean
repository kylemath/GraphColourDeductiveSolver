import Mathlib.Combinatorics.SimpleGraph.PlaneMap.RingChains
import DCheckR2A
import DCheckR2C
import DCheckS1T
import DCheckTEq

/-!
# DCheckR2D: θ-chain / two-colour chain equivalence and ring colour sequence helpers
-/

namespace SimpleGraph.SphericalMap
open VacancySlide VacancyShortFill DCheck DCheck.R2

variable {n : ℕ}

/-- XOR of a colour with `θ < 4`. -/
def fx (θ : ℕ) (hθ : θ < 4) (a : Fin 4) : Fin 4 := ⟨a.val ^^^ θ, xor_lt4 _ _ a.isLt hθ⟩

/-- The θ-edge graph: edges of `G` off the hole whose end colours differ by `θ`. -/
def thetaGraph (G : SimpleGraph (Fin n)) (h : Fin n) (c : Fin n → Fin 4) (θ : ℕ) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ≠ h ∧ v ≠ h ∧ (c u).val ^^^ (c v).val = θ
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.2.1, e.2.1, by rw [Nat.xor_comm]; exact e.2.2.2⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cls_xor' : ∀ θ, θ < 4 → ∀ x, x < 4 → cls θ (x ^^^ θ) = cls θ x := by decide

theorem cls_xor (θ x : ℕ) (hθ : θ < 4) (hx : x < 4) : cls θ (x ^^^ θ) = cls θ x :=
  cls_xor' θ hθ x hx

theorem xor_back (x y θ : ℕ) (h : x ^^^ y = θ) : x = y ^^^ θ := by
  rw [← h, Nat.xor_comm x y, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem theta_cls_walk {G : SimpleGraph (Fin n)} {h : Fin n} {c : Fin n → Fin 4} {θ : ℕ} (hθ : θ < 4) :
    ∀ {u v : Fin n} (_ : (thetaGraph G h c θ).Walk u v), cls θ (c u).val = cls θ (c v).val
  | _, _, .nil => rfl
  | _, _, .cons e q => by
    rw [← theta_cls_walk hθ q, xor_back _ _ _ e.2.2.2, cls_xor _ _ hθ (c _).isLt]

theorem theta_cls {G : SimpleGraph (Fin n)} {h : Fin n} {c : Fin n → Fin 4} {θ : ℕ} (hθ : θ < 4)
    {u v : Fin n} (huv : (thetaGraph G h c θ).Reachable u v) : cls θ (c u).val = cls θ (c v).val := by
  obtain ⟨p⟩ := huv; exact theta_cls_walk hθ p

theorem theta_to_pair_walk {G : SimpleGraph (Fin n)} {h : Fin n} {c : Fin n → Fin 4} {θ : ℕ}
    (hθ : θ < 4) (a : Fin 4) : ∀ {w v : Fin n} (_ : (thetaGraph G h c θ).Walk w v), w ≠ h →
      (c w = a ∨ c w = fx θ hθ a) → (pairGraph G h c a (fx θ hθ a)).Reachable w v
  | _, _, .nil, _, _ => Reachable.refl _
  | _, _, @SimpleGraph.Walk.cons _ _ x b _ e q, ha, hca => by
    have hb : (c b).val = (c x).val ^^^ θ := xor_back _ _ _ (by rw [Nat.xor_comm]; exact e.2.2.2)
    have hcb : c b = a ∨ c b = fx θ hθ a := by
      rcases hca with h1 | h1
      · right; apply Fin.ext; rw [hb, h1]; rfl
      · left; apply Fin.ext; rw [hb, h1]; simp [fx, Nat.xor_assoc]
    exact (SimpleGraph.Adj.reachable (G := pairGraph G h c a (fx θ hθ a))
      ⟨e.1, ⟨ha, hca⟩, ⟨e.2.2.1, hcb⟩⟩).trans (theta_to_pair_walk hθ a q e.2.2.1 hcb)

theorem theta_to_pair {G : SimpleGraph (Fin n)} {h : Fin n} {c : Fin n → Fin 4} {θ : ℕ}
    (hθ : θ < 4) {u v : Fin n} (hu : u ≠ h) (huv : (thetaGraph G h c θ).Reachable u v) :
    (pairGraph G h c (c u) (fx θ hθ (c u))).Reachable u v := by
  obtain ⟨p⟩ := huv; exact theta_to_pair_walk hθ (c u) p hu (Or.inl rfl)

theorem pair_to_theta_walk {G : SimpleGraph (Fin n)} {h : Fin n} {c : Fin n → Fin 4} {θ : ℕ}
    (hθ : θ < 4) (hc : ProperOff G h c) (a : Fin 4) :
    ∀ {u v : Fin n} (_ : (pairGraph G h c a (fx θ hθ a)).Walk u v), (thetaGraph G h c θ).Reachable u v
  | _, _, .nil => Reachable.refl _
  | _, _, .cons e q => by
    refine (SimpleGraph.Adj.reachable (G := thetaGraph G h c θ)
      ⟨e.1, e.2.1.1, e.2.2.1, ?_⟩).trans (pair_to_theta_walk hθ hc a q)
    have hne := hc e.1 e.2.1.1 e.2.2.1
    rcases e.2.1.2 with h1 | h1 <;> rcases e.2.2.2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]; simp only [fx]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · rw [h1, h2]; simp only [fx]; rw [Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · exact absurd (h1.trans h2.symm) hne

theorem pair_to_theta {G : SimpleGraph (Fin n)} {h : Fin n} {c : Fin n → Fin 4} {θ : ℕ}
    (hθ : θ < 4) (hc : ProperOff G h c) {a : Fin 4} {u v : Fin n}
    (huv : (pairGraph G h c a (fx θ hθ a)).Reachable u v) : (thetaGraph G h c θ).Reachable u v := by
  obtain ⟨p⟩ := huv; exact pair_to_theta_walk hθ hc a p

theorem pairGraph_comm (G : SimpleGraph (Fin n)) (h : Fin n) (c : Fin n → Fin 4) (a b : Fin 4) :
    pairGraph G h c a b = pairGraph G h c b a := by
  ext u v
  simp only [pairGraph, Active]
  constructor <;> rintro ⟨e, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨e, ⟨h1, h2.symm⟩, ⟨h3, h4.symm⟩⟩

theorem fx_fx (θ : ℕ) (hθ : θ < 4) (a : Fin 4) : fx θ hθ (fx θ hθ a) = a := by
  apply Fin.ext; simp [fx, Nat.xor_assoc]

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cls_eq_cases' : ∀ θ, θ < 4 → ∀ x, x < 4 → ∀ y, y < 4 →
    (cls θ x = cls θ y → (y = x ∨ y = x ^^^ θ)) ∧ ((y = x ∨ y = x ^^^ θ) → cls θ x = cls θ y) := by
  decide

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
theorem disj_pairs' : ∀ θ, θ < 4 → ∀ x, x < 4 → ∀ y, y < 4 → ∀ z, z < 4 →
    (cls θ x ≠ cls θ y ∧ (z = x ∨ z = x ^^^ θ) ∧ (z = y ∨ z = y ^^^ θ)) → False := by
  decide

def ringSeq (ρ : ℕ → Fin n) (c : Fin n → Fin 4) : ℕ → ℕ := fun t => (c (ρ t)).val

theorem ringSeq_lt (ρ : ℕ → Fin n) (c : Fin n → Fin 4) (t : ℕ) : ringSeq ρ c t < 4 := (c (ρ t)).isLt

theorem code_congr (f g : ℕ → ℕ) : ∀ r, (∀ t, t < r → f t = g t) → code f r = code g r
  | 0, _ => rfl
  | r + 1, h => by
    show code f r ||| (f r <<< (2 * r)) = code g r ||| (g r <<< (2 * r))
    rw [code_congr f g r (fun t ht => h t (by omega)), h r (by omega)]

def intAdjOf (cf : Conf) (a b : Fin cf.m) : Bool := decide (b.val ∈ cf.intAdj[a.val]!)
def ringAdjOf (cf : Conf) (a : Fin cf.m) (t : ℕ) : Bool := decide (t ∈ cf.ringAdj[a.val]!)

end SimpleGraph.SphericalMap
