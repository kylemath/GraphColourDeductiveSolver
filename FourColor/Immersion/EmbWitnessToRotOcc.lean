import EmbWitnessB2Geometry
import GenericRotOccGlue

/-!
# EmbWitnessToRotOcc: Pure 2-Ball Embedding Witness -> `RotOcc` / `VerifiedRotRegistry.HasRotOcc`

Completes Workstream C of the unconditional Four-Color Theorem formalization:
Given an internally 6-connected spherical triangulation `T' : SphericalMap n` (`Internally6 T'`),
a center dart `D0 : T'.Dart` with `T'.graph.degree D0.fst ≤ 100`, and a pure 2-ball embedding
certificate `ec : EmbCert` accepted by `EmbWitnessPure.verifyEmbPure` whose degree requirements
`reqs` hold on `T'` (`b2VarDeg`), constructs a genuine `RotOcc T' ρ ι rot` (when `ec.sigma = -1`)
or `RotOcc T'.mirror ρ ι rot` (when `ec.sigma = 1`).

Combined with `rotOcc_mirror_mirror` (`RotOcc T.mirror.mirror ρ ι rot ↔ RotOcc T ρ ι rot`) and
`checkActiveCfgsMatch`, this proves `V.HasRotOcc T` for any `T` where either `T` or `T.mirror`
admits a satisfied `EmbWitnessPure.verifyEmbPure` certificate!

Zero `sorry`, zero custom axioms.
-/

noncomputable section

namespace EmbWitnessToRotOcc

open SimpleGraph SimpleGraph.SphericalMap RotationSystem
open SimpleGraph.SphericalMap.ClaimGlue (Internally6)
open Window2BallRigidity EmbWitnessPure EmbWitnessB2Geometry DischargingExec

variable {n : ℕ}

/-! ## 1. Double-Mirror Involution for `RotOcc` and `VerifiedRotRegistry.HasRotOcc` -/

theorem rotOcc_mirror_mirror {T : SphericalMap n} {m : ℕ} {ρ : ℕ → Fin n} {ι : Fin m → Fin n}
    {rot : Fin m → List (Fin m ⊕ ℕ)} :
    RotOcc T.mirror.mirror ρ ι rot ↔ RotOcc T ρ ι rot := by
  constructor <;> intro R <;> refine ⟨R.ιinj, R.disj, R.deg, fun a k hk => ?_⟩
  · have h := R.nx a k hk
    rwa [nx_mirror, nx_mirror] at h
  · rw [nx_mirror, nx_mirror]
    exact R.nx a k hk

theorem hasOrientedRotOcc_mirror_mirror {R : TangleEngine.TangleRegistry}
    (V : VerifiedRotRegistry R) (T : SphericalMap n) :
    V.HasOrientedRotOcc T.mirror.mirror ↔ V.HasOrientedRotOcc T := by
  unfold VerifiedRotRegistry.HasOrientedRotOcc
  constructor <;> intro h
  · rcases h with ⟨e, he, raw, hraw, ρ, ι, hR⟩ | ⟨e, he, raw, hraw, ρ, ι, hR⟩ |
        ⟨e, he, raw, hraw, ρ, ι, hR⟩
    · exact Or.inl ⟨e, he, raw, hraw, ρ, ι, rotOcc_mirror_mirror.mp hR⟩
    · exact Or.inr (Or.inl ⟨e, he, raw, hraw, ρ, ι, rotOcc_mirror_mirror.mp hR⟩)
    · exact Or.inr (Or.inr ⟨e, he, raw, hraw, ρ, ι, rotOcc_mirror_mirror.mp hR⟩)
  · rcases h with ⟨e, he, raw, hraw, ρ, ι, hR⟩ | ⟨e, he, raw, hraw, ρ, ι, hR⟩ |
        ⟨e, he, raw, hraw, ρ, ι, hR⟩
    · exact Or.inl ⟨e, he, raw, hraw, ρ, ι, rotOcc_mirror_mirror.mpr hR⟩
    · exact Or.inr (Or.inl ⟨e, he, raw, hraw, ρ, ι, rotOcc_mirror_mirror.mpr hR⟩)
    · exact Or.inr (Or.inr ⟨e, he, raw, hraw, ρ, ι, rotOcc_mirror_mirror.mpr hR⟩)

theorem hasRotOcc_of_mirror {R : TangleEngine.TangleRegistry}
    (V : VerifiedRotRegistry R) {T : SphericalMap n}
    (h : V.HasRotOcc T.mirror) : V.HasRotOcc T := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl ((hasOrientedRotOcc_mirror_mirror V T).mp h2)

/-! ## 2. `slotIdxPure` Modular Arithmetic & Small List Helpers -/

theorem slotIdxPure_eq_hmod (sh g : ℕ) (sigma : ℤ) (k : ℕ) :
    slotIdxPure sh g sigma k = (((sh : ℤ) + sigma * (k : ℤ)) % (g : ℤ)).toNat := rfl

theorem slotIdxPure_lt {sh g : ℕ} (hg : 0 < g) (sigma : ℤ) (k : ℕ) :
    slotIdxPure sh g sigma k < g := by
  rw [slotIdxPure_eq_hmod]
  set x : ℤ := (sh : ℤ) + sigma * (k : ℤ)
  have h0 : 0 ≤ x % (g : ℤ) := Int.emod_nonneg x (by omega)
  have hlt : x % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos x (by omega)
  omega

theorem slotIdxPure_step_pos {sh g : ℕ} (hg : 0 < g) (k : ℕ) :
    (slotIdxPure sh g 1 k + 1) % g = slotIdxPure sh g 1 ((k + 1) % g) := by
  rw [slotIdxPure_eq_hmod, slotIdxPure_eq_hmod]
  set x : ℤ := (sh : ℤ) + 1 * (k : ℤ)
  set y : ℤ := (sh : ℤ) + 1 * (((k + 1) % g : ℕ) : ℤ)
  have hx0 : 0 ≤ x % (g : ℤ) := Int.emod_nonneg x (by omega)
  have hy0 : 0 ≤ y % (g : ℤ) := Int.emod_nonneg y (by omega)
  have hmod_eq : (x % (g : ℤ) + 1) % (g : ℤ) = y % (g : ℤ) := by
    have hk : (((k + 1) % g : ℕ) : ℤ) = ((k : ℤ) + 1) % (g : ℤ) := Int.natCast_emod (k + 1) g
    have hy_eq : y = (sh : ℤ) + ((k : ℤ) + 1) % (g : ℤ) := by simp [y, hk]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, hy_eq,
        Int.add_emod (sh : ℤ), Int.emod_emod, ← Int.add_emod]
    congr 1; omega
  have hlhs : ((((x % (g : ℤ)).toNat + 1) % g : ℕ) : ℤ) = (x % (g : ℤ) + 1) % (g : ℤ) := by
    rw [Int.natCast_emod]
    congr 1; try omega
  have hrhs : (((y % (g : ℤ)).toNat : ℕ) : ℤ) = y % (g : ℤ) := by omega
  exact Int.ofNat.inj (hlhs.trans (hmod_eq.trans hrhs.symm))

theorem slotIdxPure_step_neg {sh g : ℕ} (hg : 0 < g) (k : ℕ) :
    (slotIdxPure sh g (-1) ((k + 1) % g) + 1) % g = slotIdxPure sh g (-1) k := by
  rw [slotIdxPure_eq_hmod, slotIdxPure_eq_hmod]
  set x : ℤ := (sh : ℤ) + (-1) * (((k + 1) % g : ℕ) : ℤ)
  set y : ℤ := (sh : ℤ) + (-1) * (k : ℤ)
  have hx0 : 0 ≤ x % (g : ℤ) := Int.emod_nonneg x (by omega)
  have hy0 : 0 ≤ y % (g : ℤ) := Int.emod_nonneg y (by omega)
  have hmod_eq : (x % (g : ℤ) + 1) % (g : ℤ) = y % (g : ℤ) := by
    have hk : (((k + 1) % g : ℕ) : ℤ) = ((k : ℤ) + 1) % (g : ℤ) := Int.natCast_emod (k + 1) g
    have hx_eq : x = (sh : ℤ) - ((k : ℤ) + 1) % (g : ℤ) := by simp [x, hk]; omega
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, hx_eq,
        show (sh : ℤ) - ((k : ℤ) + 1) % (g : ℤ) + 1 = ((sh : ℤ) + 1) - ((k : ℤ) + 1) % (g : ℤ) by omega,
        Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    congr 1; omega
  have hlhs : ((((x % (g : ℤ)).toNat + 1) % g : ℕ) : ℤ) = (x % (g : ℤ) + 1) % (g : ℤ) := by
    rw [Int.natCast_emod]
    congr 1; try omega
  have hrhs : (((y % (g : ℤ)).toNat : ℕ) : ℤ) = y % (g : ℤ) := by omega
  exact Int.ofNat.inj (hlhs.trans (hmod_eq.trans hrhs.symm))

theorem findIdxPure_of_nodup_getD {xs : List ℕ} (hnd : xs.Nodup) {t v : ℕ}
    (ht : t < xs.length) (hval : xs.getD t 999999 = v) :
    findIdxPure xs v = some t := by
  cases hf : findIdxPure xs v with
  | none =>
    exfalso
    unfold findIdxPure at hf
    have hall := List.find?_eq_none.mp hf t (List.mem_range.mpr ht)
    rw [List.getD_eq_getElem?_getD] at hval
    simp [hval] at hall
  | some t' =>
    obtain ⟨ht', hval'⟩ := findIdxPure_mem hf
    exact congrArg some (nodup_getD_inj hnd ht' ht (hval'.trans hval.symm))

theorem walkRightPure_lt {M : ℕ} (hM : 0 < M) (isPinch : ℕ → Bool) :
    ∀ (fuel : ℕ) {u : ℕ}, u < M → walkRightPure M isPinch fuel u < M
  | 0, _, hu => hu
  | fuel + 1, u, hu => by
    unfold walkRightPure
    dsimp only
    by_cases hp : isPinch ((u + 1) % M) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hp h)]
      exact walkRightPure_lt hM isPinch fuel (Nat.mod_lt _ hM)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hp)]
      exact hu

theorem buildZSector_length_le_five (d i L : ℕ) (hL : L ≤ 9) :
    (buildZSector d i L).length ≤ 5 := by
  unfold buildZSector
  split_ifs <;> (simp; try omega)

theorem flatMap_range_length_le (S : ℕ → List ℕ) (c : ℕ) :
    ∀ k, (∀ i < k, (S i).length ≤ c) → ((List.range k).flatMap S).length ≤ c * k
  | 0, _ => by simp
  | k + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
    have h1 := flatMap_range_length_le S c k (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    have hmul : c * (k + 1) = c * k + c := Nat.mul_succ c k
    omega

theorem buildZPure_length_lt_1000 {T' : SphericalMap n} (D0 : T'.Dart)
    (hd150 : T'.graph.degree D0.fst ≤ 150) :
    let d := T'.graph.degree D0.fst
    let link := (List.range d).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9
    (buildZPure d link).length < 1000 := by
  dsimp only
  set d := T'.graph.degree D0.fst
  set link := (List.range d).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9
  have hle : (buildZPure d link).length ≤ 5 * d := by
    apply flatMap_range_length_le (fun i => buildZSector d i (link.getD i 0)) 5 d
    intro i hi
    have hget : link.getD i 0 = min (T'.graph.degree (oneRing T' D0 i)) 9 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
          Option.map_some, Option.getD_some]
    rw [hget]
    exact buildZSector_length_le_five d i _ (Nat.min_le_right _ 9)
  omega

theorem hostB2_ring_idx (T' : SphericalMap n) (D0 : T'.Dart) {i : ℕ}
    (hi : i < T'.graph.degree D0.fst) :
    hostB2 T' D0 (1 + i) = oneRing T' D0 i := by
  rw [hostB2_oneRing T' D0 (by omega) (by omega)]
  congr 1; omega

theorem validB2Code_lt_2000 {T' : SphericalMap n} {D0 : T'.Dart} {fv : ℕ}
    (hV : ValidB2Code T' D0 fv) : fv < 2000 := by
  obtain ⟨hd150, hc⟩ := hV
  rcases hc with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hhi, _⟩ | ⟨_, hhi, _⟩ <;> omega

/-! ## 3. `outerApex`, Anchor Darts, and Pinch Walk Invariance -/

/-- The unique vertex on the outer facial triangle across the directed boundary step `(Z[u], Z[(u+1)%M])`,
defined so that `Nx T' zR zL (outerApex T' D0 Z u)` whenever `T'.Adj zR zL`. -/
def outerApex (T' : SphericalMap n) (D0 : T'.Dart) (Z : List ℕ) (u : ℕ) : Fin n :=
  let M := Z.length
  let zL := hostB2 T' D0 (Z.getD u 999999)
  let zR := hostB2 T' D0 (Z.getD ((u + 1) % M) 999999)
  if h : T'.Adj zR zL then
    (T'.rotation.next ⟨(zR, zL), h⟩).snd
  else
    D0.fst

theorem list_getD_eq_getElem {α : Type*} (xs : List α) {k : ℕ} (d : α) (hk : k < xs.length) :
    xs.getD k d = xs[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem outerApex_nx (T' : SphericalMap n) (D0 : T'.Dart) (Z : List ℕ) (u : ℕ)
    (hadj : T'.Adj (hostB2 T' D0 (Z.getD ((u + 1) % Z.length) 999999))
                   (hostB2 T' D0 (Z.getD u 999999))) :
    Nx T' (hostB2 T' D0 (Z.getD ((u + 1) % Z.length) 999999))
          (hostB2 T' D0 (Z.getD u 999999))
          (outerApex T' D0 Z u) := by
  refine ⟨hadj, ?_⟩
  unfold outerApex
  dsimp only
  rw [dif_pos hadj]

/-- Anchor dart `(s_i, rotW T' D0 ((i+1)%d) 3)` at the shared apex `s_i = rotW T' D0 ((i+1)%d) 2`. -/
def sharedDart (T' : SphericalMap n) (htri : T'.Triangulated) (D0 : T'.Dart) (i : ℕ) : T'.Dart :=
  let i1 := (i + 1) % T'.graph.degree D0.fst
  ⟨(rotW T' D0 i1 2, rotW T' D0 i1 3),
   nx_adj_left (nx_tri htri (rotW_nx T' D0 i1 2)).2⟩

/-- Anchor dart `(p, rotW T' D0 i (k+1))` at the private fan vertex `p = rotW T' D0 i k`. -/
def privDart (T' : SphericalMap n) (htri : T'.Triangulated) (D0 : T'.Dart) (i k : ℕ) : T'.Dart :=
  ⟨(rotW T' D0 i k, rotW T' D0 i (k + 1)),
   nx_adj_left (nx_tri htri (rotW_nx T' D0 i k)).2⟩

theorem sharedDart_prefix {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd150 : T'.graph.degree D0.fst ≤ 150) {i t : ℕ} (hi : i < T'.graph.degree D0.fst)
    (hf : findIdxPure (buildZPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9))
      (1 + T'.graph.degree D0.fst + i) = some t) :
    let htri := hI6.triangulated
    let d := T'.graph.degree D0.fst
    let link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
    let Z := buildZPure d link
    let M := Z.length
    let i1 := (i + 1) % d
    let gi := T'.graph.degree (oneRing T' D0 i)
    let Ds := sharedDart T' htri D0 i
    let uPrev := (t + M - 1) % M
    t < M ∧
    oneRing T' Ds 0 = rotW T' D0 i1 3 ∧
    oneRing T' Ds 1 = oneRing T' D0 i1 ∧
    oneRing T' Ds 2 = oneRing T' D0 i ∧
    oneRing T' Ds 3 = rotW T' D0 i (gi - 3) ∧
    oneRing T' Ds 4 = outerApex T' D0 Z uPrev ∧
    hostB2 T' D0 (Z.getD ((t + 1) % M) 999999) = rotW T' D0 i1 3 ∧
    hostB2 T' D0 (Z.getD uPrev 999999) = rotW T' D0 i (gi - 3) := by
  dsimp only
  let htri := hI6.triangulated
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  set link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
  set Z := buildZPure d link
  set M := Z.length
  set i1 := (i + 1) % d
  set gi := T'.graph.degree (oneRing T' D0 i)
  have hgi5 : 5 ≤ gi := hI6.minDeg _
  set Ds := sharedDart T' htri D0 i
  set uPrev := (t + M - 1) % M
  obtain ⟨ht_lt, _, _, _, hZprev, hZnext⟩ :=
    findIdxPure_shared_neighbors hI6 D0 hd150 (hv := 1 + d + i) (by omega) (by omega) hf
  change t < M at ht_lt
  change hostB2 T' D0 (Z.getD uPrev 999999) = rotW T' D0 ((1 + d + i - 1 - d)) _ at hZprev
  change hostB2 T' D0 (Z.getD ((t + 1) % M) 999999) = rotW T' D0 (((1 + d + i - 1 - d) + 1) % d) 3 at hZnext
  rw [show 1 + d + i - 1 - d = i by omega] at hZprev hZnext
  have h0 : oneRing T' Ds 0 = rotW T' D0 i1 3 := by
    simp [oneRing, Ds, sharedDart, i1, d]
  have hnx01 : Nx T' Ds.fst (rotW T' D0 i1 3) (oneRing T' D0 i1) :=
    (nx_tri htri (rotW_nx T' D0 i1 2)).2
  have h1 : oneRing T' Ds 1 = oneRing T' D0 i1 := by
    have hstep := oneRing_nx T' Ds 0
    rw [h0] at hstep
    exact nx_func hstep hnx01
  have hrot1 : rotW T' D0 i1 1 = oneRing T' D0 i := by
    rw [rotW_one htri D0 i1 (by omega)]
    congr 1
    have hm := mod_succ_pred (by omega : 0 < d) i
    rwa [Nat.mod_eq_of_lt hi] at hm
  have hnx12 : Nx T' Ds.fst (oneRing T' D0 i1) (oneRing T' D0 i) := by
    have h := (nx_tri htri (rotW_nx T' D0 i1 1)).1
    rwa [hrot1] at h
  have h2 : oneRing T' Ds 2 = oneRing T' D0 i := by
    have hstep := oneRing_nx T' Ds 1
    rw [h1] at hstep
    exact nx_func hstep hnx12
  have hsh : rotW T' D0 i (gi - 2) = Ds.fst :=
    (rotW_shared_apex htri D0 i (by omega) (by omega)).symm
  have hnx23 : Nx T' Ds.fst (oneRing T' D0 i) (rotW T' D0 i (gi - 3)) := by
    have h := (nx_tri htri (rotW_nx T' D0 i (gi - 3))).1
    rwa [show gi - 3 + 1 = gi - 2 by omega, hsh] at h
  have h3 : oneRing T' Ds 3 = rotW T' D0 i (gi - 3) := by
    have hstep := oneRing_nx T' Ds 2
    rw [h2] at hstep
    exact nx_func hstep hnx23
  have huPrev_succ : (uPrev + 1) % M = t := by
    have hm := mod_pred_succ (by omega : 0 < M) t
    rwa [Nat.mod_eq_of_lt ht_lt] at hm
  obtain ⟨hZ_nd, _⟩ := buildZPure_props hI6 D0 hd150
  obtain ⟨_, hZt⟩ := findIdxPure_mem hf
  have hZt_ev : hostB2 T' D0 (Z.getD t 999999) = Ds.fst := by
    rw [hZt]; exact hostB2_shared T' D0 hi
  have hadj_prev : T'.Adj (hostB2 T' D0 (Z.getD ((uPrev + 1) % M) 999999))
                          (hostB2 T' D0 (Z.getD uPrev 999999)) := by
    rw [huPrev_succ, hZt_ev, hZprev]
    exact (nx_adj_left (nx_tri htri hnx23).1).symm
  have hnx34 : Nx T' Ds.fst (rotW T' D0 i (gi - 3)) (outerApex T' D0 Z uPrev) := by
    have h := outerApex_nx T' D0 Z uPrev hadj_prev
    rwa [huPrev_succ, hZt_ev, hZprev] at h
  have h4 : oneRing T' Ds 4 = outerApex T' D0 Z uPrev := by
    have hstep := oneRing_nx T' Ds 3
    rw [h3] at hstep
    exact nx_func hstep hnx34
  exact ⟨ht_lt, h0, h1, h2, h3, h4, hZnext, hZprev⟩

theorem privDart_prefix {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd150 : T'.graph.degree D0.fst ≤ 150) {hv t : ℕ}
    (hlo : 1 + 2 * T'.graph.degree D0.fst ≤ hv) (hhi : hv < 1 + 5 * T'.graph.degree D0.fst)
    (hf : findIdxPure (buildZPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9))
      hv = some t) :
    let htri := hI6.triangulated
    let d := T'.graph.degree D0.fst
    let link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
    let Z := buildZPure d link
    let M := Z.length
    let q := hv - 1 - 2 * d
    let i := q / 3
    let k := privFanIdx T' D0 i (q % 3)
    let Dp := privDart T' htri D0 i k
    let uPrev := (t + M - 1) % M
    t < M ∧ 3 ≤ k ∧ k + 3 ≤ T'.graph.degree (oneRing T' D0 i) ∧
    oneRing T' Dp 0 = rotW T' D0 i (k + 1) ∧
    oneRing T' Dp 1 = oneRing T' D0 i ∧
    oneRing T' Dp 2 = rotW T' D0 i (k - 1) ∧
    oneRing T' Dp 3 = outerApex T' D0 Z uPrev ∧
    hostB2 T' D0 (Z.getD ((t + 1) % M) 999999) = rotW T' D0 i (k + 1) ∧
    hostB2 T' D0 (Z.getD uPrev 999999) = rotW T' D0 i (k - 1) := by
  dsimp only
  let htri := hI6.triangulated
  set d := T'.graph.degree D0.fst
  set link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
  set Z := buildZPure d link
  set M := Z.length
  set q := hv - 1 - 2 * d with hq_def
  set i := q / 3 with hi_def
  set r := q % 3 with hr_def
  have hi : i < d := by omega
  have hr : r < 3 := by omega
  set k := privFanIdx T' D0 i r
  set Dp := privDart T' htri D0 i k
  set uPrev := (t + M - 1) % M
  obtain ⟨ht_lt, hk_lo, hk_hi, _, _, _, hZprev, hZnext⟩ :=
    findIdxPure_priv_neighbors hI6 D0 hd150 hlo hhi hf
  change t < M at ht_lt
  change 3 ≤ k at hk_lo
  change k + 3 ≤ T'.graph.degree (oneRing T' D0 i) at hk_hi
  have h0 : oneRing T' Dp 0 = rotW T' D0 i (k + 1) := by
    simp [oneRing, Dp, privDart]
  have hnx01 : Nx T' Dp.fst (rotW T' D0 i (k + 1)) (oneRing T' D0 i) :=
    (nx_tri htri (rotW_nx T' D0 i k)).2
  have h1 : oneRing T' Dp 1 = oneRing T' D0 i := by
    have hstep := oneRing_nx T' Dp 0
    rw [h0] at hstep
    exact nx_func hstep hnx01
  have hnx12 : Nx T' Dp.fst (oneRing T' D0 i) (rotW T' D0 i (k - 1)) := by
    have h := (nx_tri htri (rotW_nx T' D0 i (k - 1))).1
    rwa [show k - 1 + 1 = k by omega] at h
  have h2 : oneRing T' Dp 2 = rotW T' D0 i (k - 1) := by
    have hstep := oneRing_nx T' Dp 1
    rw [h1] at hstep
    exact nx_func hstep hnx12
  have huPrev_succ : (uPrev + 1) % M = t := by
    have hm := mod_pred_succ (by omega : 0 < M) t
    rwa [Nat.mod_eq_of_lt ht_lt] at hm
  obtain ⟨_, hZt⟩ := findIdxPure_mem hf
  have hZt_ev : hostB2 T' D0 (Z.getD t 999999) = Dp.fst := by
    rw [hZt, show hv = 1 + 2 * d + 3 * i + r by omega]
    exact hostB2_priv T' D0 hi hr
  have hadj_prev : T'.Adj (hostB2 T' D0 (Z.getD ((uPrev + 1) % M) 999999))
                          (hostB2 T' D0 (Z.getD uPrev 999999)) := by
    rw [huPrev_succ, hZt_ev, hZprev]
    exact (nx_adj_left (nx_tri htri hnx12).1).symm
  have hnx23 : Nx T' Dp.fst (rotW T' D0 i (k - 1)) (outerApex T' D0 Z uPrev) := by
    have h := outerApex_nx T' D0 Z uPrev hadj_prev
    rwa [huPrev_succ, hZt_ev, hZprev] at h
  have h3 : oneRing T' Dp 3 = outerApex T' D0 Z uPrev := by
    have hstep := oneRing_nx T' Dp 2
    rw [h2] at hstep
    exact nx_func hstep hnx23
  exact ⟨ht_lt, hk_lo, hk_hi, h0, h1, h2, h3, hZnext, hZprev⟩

theorem outerApex_pinch {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd150 : T'.graph.degree D0.fst ≤ 150) {phi deg : List ℕ} {m u : ℕ}
    (hpinch_deg : ∀ a < m, 1 + T'.graph.degree D0.fst ≤ phi.getD a 999999 →
      phi.getD a 999999 < 1 + 2 * T'.graph.degree D0.fst →
      deg.getD a 0 = 5 →
      T'.graph.degree (rotW T' D0 (((phi.getD a 999999 - 1 - T'.graph.degree D0.fst) + 1) %
        T'.graph.degree D0.fst) 2) = 5)
    (hu : u < (buildZPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)).length)
    (hp : isPinchPure (T'.graph.degree D0.fst)
      (buildZPure (T'.graph.degree D0.fst)
        ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9))
      phi deg m ((u + 1) % (buildZPure (T'.graph.degree D0.fst)
        ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)).length) = true) :
    let d := T'.graph.degree D0.fst
    let link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
    let Z := buildZPure d link
    let M := Z.length
    outerApex T' D0 Z ((u + 1) % M) = outerApex T' D0 Z u := by
  dsimp only
  let htri := hI6.triangulated
  set d := T'.graph.degree D0.fst
  set link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
  set Z := buildZPure d link
  set M := Z.length
  set u1 := (u + 1) % M
  have hu1 : u1 < M := Nat.mod_lt _ (by omega)
  unfold isPinchPure at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    beq_iff_eq] at hp
  obtain ⟨⟨hlo, hhi⟩, a, ha, hphi_a, hdeg_a⟩ := hp
  set hv := Z.getD u1 999999
  set i := hv - 1 - d
  have hi : i < d := by omega
  have hhv_eq : hv = 1 + d + i := by omega
  obtain ⟨hZ_nd, _⟩ := buildZPure_props hI6 D0 hd150
  have hf : findIdxPure Z (1 + d + i) = some u1 :=
    findIdxPure_of_nodup_getD hZ_nd hu1 hhv_eq
  obtain ⟨_, h0, _, _, _, h4, hZnext, _⟩ := sharedDart_prefix hI6 D0 hd150 hi hf
  set Ds := sharedDart T' htri D0 i
  set i1 := (i + 1) % d
  have hdeg5 : T'.graph.degree Ds.fst = 5 := by
    have hd_a := hpinch_deg a ha (by rw [hphi_a]; exact hlo) (by rw [hphi_a]; exact hhi) hdeg_a
    rw [hphi_a] at hd_a
    exact hd_a
  have huPrev_eq : (u1 + M - 1) % M = u := by
    have hm := mod_succ_pred (by omega : 0 < M) u
    rwa [Nat.mod_eq_of_lt hu] at hm
  rw [huPrev_eq] at h4
  have hnx40 : Nx T' Ds.fst (outerApex T' D0 Z u) (rotW T' D0 i1 3) := by
    have hstep := oneRing_nx T' Ds 4
    have h5 : oneRing T' Ds 5 = oneRing T' Ds 0 := by
      rw [show (5 : ℕ) = 0 + T'.graph.degree Ds.fst by omega, oneRing_per]
    rwa [h4, h5, h0] at hstep
  have hZu1_ev : hostB2 T' D0 (Z.getD u1 999999) = Ds.fst := by
    change hostB2 T' D0 hv = rotW T' D0 i1 2
    rw [hhv_eq]; exact hostB2_shared T' D0 hi
  have hadj_u1 : T'.Adj (hostB2 T' D0 (Z.getD ((u1 + 1) % M) 999999))
                        (hostB2 T' D0 (Z.getD u1 999999)) := by
    rw [hZnext, hZu1_ev]
    exact Ds.adj.symm
  have hnx_u1 : Nx T' Ds.fst (outerApex T' D0 Z u1) (rotW T' D0 i1 3) := by
    have h := (nx_tri htri (outerApex_nx T' D0 Z u1 hadj_u1)).2
    rwa [hZu1_ev, hZnext] at h
  exact nx_inj hnx_u1 hnx40

theorem outerApex_walkRightPure {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd150 : T'.graph.degree D0.fst ≤ 150) {phi deg : List ℕ} {m : ℕ}
    (hpinch_deg : ∀ a < m, 1 + T'.graph.degree D0.fst ≤ phi.getD a 999999 →
      phi.getD a 999999 < 1 + 2 * T'.graph.degree D0.fst →
      deg.getD a 0 = 5 →
      T'.graph.degree (rotW T' D0 (((phi.getD a 999999 - 1 - T'.graph.degree D0.fst) + 1) %
        T'.graph.degree D0.fst) 2) = 5) :
    let d := T'.graph.degree D0.fst
    let link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
    let Z := buildZPure d link
    let M := Z.length
    let isPinch := isPinchPure d Z phi deg m
    ∀ (fuel u : ℕ), u < M →
      outerApex T' D0 Z (walkRightPure M isPinch fuel u) = outerApex T' D0 Z u := by
  dsimp only
  set d := T'.graph.degree D0.fst
  set link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
  set Z := buildZPure d link
  set M := Z.length
  set isPinch := isPinchPure d Z phi deg m
  intro fuel
  induction fuel with
  | zero => intro u _; rfl
  | succ fuel ih =>
    intro u hu
    unfold walkRightPure
    dsimp only
    by_cases hp : isPinch ((u + 1) % M) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hp h)]
      rw [ih ((u + 1) % M) (Nat.mod_lt _ (by omega))]
      exact outerApex_pinch hI6 D0 hd150 hpinch_deg hu hp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hp)]

/-! ## 4. Unified `anchorDart`, `hostFull`, and `rfRowPure_props` -/

def anchorDart (T' : SphericalMap n) (htri : T'.Triangulated) (D0 : T'.Dart)
    (phi : List ℕ) (a : ℕ) : T'.Dart :=
  let d := T'.graph.degree D0.fst
  let hv := phi.getD a 999999
  if hv = 0 then D0
  else if 1 ≤ hv ∧ hv ≤ d then dartW T' D0 (hv - 1)
  else if 1 + d ≤ hv ∧ hv < 1 + 2 * d then sharedDart T' htri D0 (hv - 1 - d)
  else
    let q := hv - 1 - 2 * d
    privDart T' htri D0 (q / 3) (privFanIdx T' D0 (q / 3) (q % 3))

def hostFull (T' : SphericalMap n) (htri : T'.Triangulated) (D0 : T'.Dart)
    (Z phi : List ℕ) (fv : ℕ) : Fin n :=
  let d := T'.graph.degree D0.fst
  if fv < 2000 then
    hostB2 T' D0 fv
  else if fv < 3000 then
    outerApex T' D0 Z (fv - 2000)
  else
    let a := (fv - 3000) / 10
    let s := (fv - 3000) % 10
    let hv := phi.getD a 999999
    let baseIdx := if 1 + d ≤ hv ∧ hv < 1 + 2 * d then 5 else 4
    oneRing T' (anchorDart T' htri D0 phi a) (baseIdx + s)

theorem anchorDart_fst {T' : SphericalMap n} (htri : T'.Triangulated) (D0 : T'.Dart)
    (phi : List ℕ) (a : ℕ) (hhi : phi.getD a 999999 < 1 + 5 * T'.graph.degree D0.fst) :
    (anchorDart T' htri D0 phi a).fst = hostB2 T' D0 (phi.getD a 999999) := by
  set d := T'.graph.degree D0.fst
  set hv := phi.getD a 999999
  unfold anchorDart
  change (if hv = 0 then D0
    else if 1 ≤ hv ∧ hv ≤ d then dartW T' D0 (hv - 1)
    else if 1 + d ≤ hv ∧ hv < 1 + 2 * d then sharedDart T' htri D0 (hv - 1 - d)
    else privDart T' htri D0 ((hv - 1 - 2 * d) / 3)
      (privFanIdx T' D0 ((hv - 1 - 2 * d) / 3) ((hv - 1 - 2 * d) % 3))).fst = hostB2 T' D0 hv
  by_cases h0 : hv = 0
  · rw [h0]; simp [hostB2]
  rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
  by_cases h1 : 1 ≤ hv ∧ hv ≤ d
  · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)]
    unfold hostB2
    rw [ite_eq_right_iff.mpr (fun h => absurd h h0),
        ite_eq_left_iff.mpr (fun h => absurd h1 h)]
    rfl
  rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
  by_cases h2 : 1 + d ≤ hv ∧ hv < 1 + 2 * d
  · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
    have hi : hv - 1 - d < d := by omega
    have hhv : hv = 1 + d + (hv - 1 - d) := by omega
    conv_rhs => rw [hhv]
    rw [hostB2_shared T' D0 hi]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
    set q := hv - 1 - 2 * d
    have hi : q / 3 < d := by omega
    have hr : q % 3 < 3 := by omega
    have hhv : hv = 1 + 2 * d + 3 * (q / 3) + q % 3 := by omega
    conv_rhs => rw [hhv]
    rw [hostB2_priv T' D0 hi hr]
    rfl

theorem rfRowPure_props {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd100 : T'.graph.degree D0.fst ≤ 100) {phi : List ℕ} {rep : ℕ → ℕ}
    {a g : ℕ} {rfa : List ℕ}
    (hrep_lt : ∀ u < (buildZPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)).length,
      rep u < 1000)
    (hrep_apex : ∀ u < (buildZPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)).length,
      outerApex T' D0 (buildZPure (T'.graph.degree D0.fst)
        ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9))
        (rep u) =
      outerApex T' D0 (buildZPure (T'.graph.degree D0.fst)
        ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)) u)
    (hreq_sat : ∀ vc gr, reqOfHvPure (T'.graph.degree D0.fst) (phi.getD a 999999) g = some (vc, gr) →
      b2VarDeg T' D0 vc = gr)
    (hrf : rfRowPure (T'.graph.degree D0.fst)
      (buildZPure (T'.graph.degree D0.fst)
        ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)).length
      ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)
      (buildZPure (T'.graph.degree D0.fst)
        ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9))
      rep a (phi.getD a 999999) g = some rfa) :
    let htri := hI6.triangulated
    let Z := buildZPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)
    let hv := phi.getD a 999999
    let Da := anchorDart T' htri D0 phi a
    hv < 1 + 5 * T'.graph.degree D0.fst ∧
    ValidB2Code T' D0 hv ∧
    T'.graph.degree (hostB2 T' D0 hv) = g ∧
    rfa.length = g ∧
    0 < g ∧
    (∀ idx < g,
      hostFull T' htri D0 Z phi (rfa.getD idx 999999) = oneRing T' Da idx ∧
      ((rfa.getD idx 999999 < 2000 ∧ ValidB2Code T' D0 (rfa.getD idx 999999)) ∨
       (2000 ≤ rfa.getD idx 999999 ∧
        ∀ fv_b, ValidB2Code T' D0 fv_b → oneRing T' Da idx ≠ hostB2 T' D0 fv_b))) := by
  dsimp only
  let htri := hI6.triangulated
  have hd150 : T'.graph.degree D0.fst ≤ 150 := by omega
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  set link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
  set Z := buildZPure d link
  set M := Z.length
  set hv := phi.getD a 999999
  set Da := anchorDart T' htri D0 phi a
  have hlink_getD : ∀ j < d, link.getD j 0 = min (T'.graph.degree (oneRing T' D0 j)) 9 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some]
  unfold rfRowPure at hrf
  -- Case 1: hv = 0
  by_cases hc0 : (hv == 0) = true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc0 h)] at hrf
    have hhv0 : hv = 0 := beq_iff_eq.mp hc0
    by_cases hdg : (d == g) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hdg h)] at hrf
      have hg_eq : d = g := beq_iff_eq.mp hdg
      injection hrf with hrfa_eq
      have hDa : Da = D0 := by
        unfold Da anchorDart
        change (if hv = 0 then D0 else _) = D0
        simp [hhv0]
      refine ⟨by omega, ⟨hd150, Or.inl hhv0⟩, ?_, ?_, by omega, ?_⟩
      · rw [hhv0, hostB2_zero]; exact hg_eq
      · rw [← hrfa_eq, List.length_map, List.length_range, hg_eq]
      · intro idx hidx
        have hidx_d : idx < d := by omega
        have hval : rfa.getD idx 999999 = 1 + idx := by
          rw [← hrfa_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hidx_d, Option.map_some, Option.getD_some]
        rw [hval, hDa]
        have hlt2000 : 1 + idx < 2000 := by omega
        refine ⟨?_, Or.inl ⟨hlt2000, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
        unfold hostFull
        rw [ite_eq_left_iff.mpr (fun h => absurd hlt2000 h), hostB2_ring_idx T' D0 hidx_d]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdg)] at hrf; cases hrf
  rw [ite_eq_right_iff.mpr (fun h => absurd h hc0)] at hrf
  have hhv_ne0 : hv ≠ 0 := fun h => hc0 (beq_iff_eq.mpr h)
  -- Case 2: 1 ≤ hv ≤ d
  by_cases hc1 : (1 ≤ hv && hv ≤ d) = true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h)] at hrf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
    set i := hv - 1
    have hi : i < d := by omega
    have hhv_eq : hv = 1 + i := by omega
    have hL_eq : link.getD i 0 = min (T'.graph.degree (oneRing T' D0 i)) 9 := hlink_getD i hi
    set gi := T'.graph.degree (oneRing T' D0 i)
    have hgi5 : 5 ≤ gi := hI6.minDeg _
    by_cases hLg : (link.getD i 0 ≤ 8 && link.getD i 0 == g) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hLg h)] at hrf
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLg
      have hgi_le8 : gi ≤ 8 := by omega
      have hgi_g : gi = g := by omega
      injection hrf with hrfa_eq
      have hDa : Da = dartW T' D0 i := by
        unfold Da anchorDart
        change (if hv = 0 then D0 else if 1 ≤ hv ∧ hv ≤ d then dartW T' D0 (hv - 1) else _) = _
        rw [ite_eq_right_iff.mpr (fun h => absurd h hhv_ne0),
            ite_eq_left_iff.mpr (fun h => absurd hc1 h)]
      refine ⟨by omega, ⟨hd150, Or.inr (Or.inl hc1)⟩, ?_, ?_, by omega, ?_⟩
      · rw [hhv_eq, hostB2_ring_idx T' D0 hi]; exact hgi_g
      · rw [← hrfa_eq, hLg.2]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range]
        omega
      · intro idx hidx
        rw [hDa, ← hrfa_eq, hLg.2]
        set ip := (i + d - 1) % d
        set i1 := (i + 1) % d
        have hip : ip < d := Nat.mod_lt _ (by omega)
        have hi1 : i1 < d := Nat.mod_lt _ (by omega)
        have hip_succ : (ip + 1) % d = i := by
          have hm := mod_pred_succ (by omega : 0 < d) i
          rwa [Nat.mod_eq_of_lt hi] at hm
        have h_eval_b2 : ∀ fv < 2000, ValidB2Code T' D0 fv → hostB2 T' D0 fv = rotW T' D0 i idx →
            hostFull T' htri D0 Z phi fv = oneRing T' (dartW T' D0 i) idx ∧
            ((fv < 2000 ∧ ValidB2Code T' D0 fv) ∨
             (2000 ≤ fv ∧ ∀ fv_b, ValidB2Code T' D0 fv_b → oneRing T' (dartW T' D0 i) idx ≠ hostB2 T' D0 fv_b)) := by
          intro fv hlt hV hev
          refine ⟨?_, Or.inl ⟨hlt, hV⟩⟩
          unfold hostFull
          rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), hev]; rfl
        rcases (show g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 by omega) with rfl | rfl | rfl | rfl
        · rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with
            rfl | rfl | rfl | rfl | rfl
          · exact h_eval_b2 0 (by omega) ⟨hd150, Or.inl rfl⟩ (by simp [hostB2, rotW_zero])
          · exact h_eval_b2 (1 + ip) (by omega) ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
              ((hostB2_ring_idx T' D0 hip).trans (rotW_one htri D0 i (by omega)).symm)
          · exact h_eval_b2 (1 + d + ip) (by omega) ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
              ((hostB2_shared T' D0 hip).trans (congrArg (fun c => rotW T' D0 c 2) hip_succ))
          · exact h_eval_b2 (1 + d + i) (by omega) ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
              ((hostB2_shared T' D0 hi).trans
                ((rotW_shared_apex htri D0 i (by omega) (by omega)).trans
                  (congrArg (rotW T' D0 i) (by omega))))
          · exact h_eval_b2 (1 + i1) (by omega) ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
              ((hostB2_ring_idx T' D0 hi1).trans
                ((rotW_last htri D0 i (by omega)).symm.trans
                  (congrArg (rotW T' D0 i) (by omega))))
        · simp only [show 6 - 5 = 1 by rfl, List.range_one, List.map_singleton]
          rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact h_eval_b2 0 (by omega) ⟨hd150, Or.inl rfl⟩ (by simp [hostB2, rotW_zero])
          · exact h_eval_b2 (1 + ip) (by omega) ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
              ((hostB2_ring_idx T' D0 hip).trans (rotW_one htri D0 i (by omega)).symm)
          · exact h_eval_b2 (1 + d + ip) (by omega) ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
              ((hostB2_shared T' D0 hip).trans (congrArg (fun c => rotW T' D0 c 2) hip_succ))
          · refine h_eval_b2 (1 + 2 * d + 3 * i + 0) (by omega)
              ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))⟩ ?_
            · rw [show (1 + 2 * d + 3 * i + 0 - 1 - 2 * d) / 3 = i by omega,
                  show (1 + 2 * d + 3 * i + 0 - 1 - 2 * d) % 3 = 0 by omega]
              simp [hgi_le8]; omega
            · simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 0) (by omega)
          · exact h_eval_b2 (1 + d + i) (by omega) ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
              ((hostB2_shared T' D0 hi).trans
                ((rotW_shared_apex htri D0 i (by omega) (by omega)).trans
                  (congrArg (rotW T' D0 i) (by omega))))
          · exact h_eval_b2 (1 + i1) (by omega) ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
              ((hostB2_ring_idx T' D0 hi1).trans
                ((rotW_last htri D0 i (by omega)).symm.trans
                  (congrArg (rotW T' D0 i) (by omega))))
        · simp only [show 7 - 5 = 2 by rfl, List.range_succ, List.range_one, List.map_append,
            List.map_singleton]
          rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h_eval_b2 0 (by omega) ⟨hd150, Or.inl rfl⟩ (by simp [hostB2, rotW_zero])
          · exact h_eval_b2 (1 + ip) (by omega) ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
              ((hostB2_ring_idx T' D0 hip).trans (rotW_one htri D0 i (by omega)).symm)
          · exact h_eval_b2 (1 + d + ip) (by omega) ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
              ((hostB2_shared T' D0 hip).trans (congrArg (fun c => rotW T' D0 c 2) hip_succ))
          · refine h_eval_b2 (1 + 2 * d + 3 * i + 0) (by omega)
              ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))⟩ ?_
            · rw [show (1 + 2 * d + 3 * i + 0 - 1 - 2 * d) / 3 = i by omega,
                  show (1 + 2 * d + 3 * i + 0 - 1 - 2 * d) % 3 = 0 by omega]
              simp [hgi_le8]; omega
            · simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 0) (by omega)
          · refine h_eval_b2 (1 + 2 * d + 3 * i + 1) (by omega)
              ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))⟩ ?_
            · rw [show (1 + 2 * d + 3 * i + 1 - 1 - 2 * d) / 3 = i by omega,
                  show (1 + 2 * d + 3 * i + 1 - 1 - 2 * d) % 3 = 1 by omega]
              simp [hgi_le8]; omega
            · simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 1) (by omega)
          · exact h_eval_b2 (1 + d + i) (by omega) ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
              ((hostB2_shared T' D0 hi).trans
                ((rotW_shared_apex htri D0 i (by omega) (by omega)).trans
                  (congrArg (rotW T' D0 i) (by omega))))
          · exact h_eval_b2 (1 + i1) (by omega) ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
              ((hostB2_ring_idx T' D0 hi1).trans
                ((rotW_last htri D0 i (by omega)).symm.trans
                  (congrArg (rotW T' D0 i) (by omega))))
        · simp only [show 8 - 5 = 3 by rfl, List.range_succ, List.range_one, List.map_append,
            List.map_singleton]
          rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h_eval_b2 0 (by omega) ⟨hd150, Or.inl rfl⟩ (by simp [hostB2, rotW_zero])
          · exact h_eval_b2 (1 + ip) (by omega) ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
              ((hostB2_ring_idx T' D0 hip).trans (rotW_one htri D0 i (by omega)).symm)
          · exact h_eval_b2 (1 + d + ip) (by omega) ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
              ((hostB2_shared T' D0 hip).trans (congrArg (fun c => rotW T' D0 c 2) hip_succ))
          · refine h_eval_b2 (1 + 2 * d + 3 * i + 0) (by omega)
              ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))⟩ ?_
            · rw [show (1 + 2 * d + 3 * i + 0 - 1 - 2 * d) / 3 = i by omega,
                  show (1 + 2 * d + 3 * i + 0 - 1 - 2 * d) % 3 = 0 by omega]
              simp [hgi_le8]; omega
            · simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 0) (by omega)
          · refine h_eval_b2 (1 + 2 * d + 3 * i + 1) (by omega)
              ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))⟩ ?_
            · rw [show (1 + 2 * d + 3 * i + 1 - 1 - 2 * d) / 3 = i by omega,
                  show (1 + 2 * d + 3 * i + 1 - 1 - 2 * d) % 3 = 1 by omega]
              simp [hgi_le8]; omega
            · simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 1) (by omega)
          · refine h_eval_b2 (1 + 2 * d + 3 * i + 2) (by omega)
              ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))⟩ ?_
            · rw [show (1 + 2 * d + 3 * i + 2 - 1 - 2 * d) / 3 = i by omega,
                  show (1 + 2 * d + 3 * i + 2 - 1 - 2 * d) % 3 = 2 by omega]
              simp [hgi_le8]; omega
            · have hp2 := hostB2_priv T' D0 hi (r := 2) (by omega)
              rw [show privFanIdx T' D0 i 2 = gi - 3 by simp [privFanIdx, gi],
                  show gi - 3 = 5 by omega] at hp2
              exact hp2
          · exact h_eval_b2 (1 + d + i) (by omega) ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
              ((hostB2_shared T' D0 hi).trans
                ((rotW_shared_apex htri D0 i (by omega) (by omega)).trans
                  (congrArg (rotW T' D0 i) (by omega))))
          · exact h_eval_b2 (1 + i1) (by omega) ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
              ((hostB2_ring_idx T' D0 hi1).trans
                ((rotW_last htri D0 i (by omega)).symm.trans
                  (congrArg (rotW T' D0 i) (by omega))))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hLg)] at hrf; cases hrf
  rw [ite_eq_right_iff.mpr (fun h => absurd h hc1)] at hrf
  have hnot1 : ¬ (1 ≤ hv ∧ hv ≤ d) := fun h => hc1 (by simp [h.1, h.2])
  -- Case 3: 1 + d ≤ hv < 1 + 2 * d
  by_cases hc2 : (1 + d ≤ hv && hv < 1 + 2 * d) = true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc2 h)] at hrf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    by_cases hg58 : (5 ≤ g && g ≤ 8) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hg58 h)] at hrf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg58
      set i := hv - 1 - d
      have hi : i < d := by omega
      have hhv_eq : hv = 1 + d + i := by omega
      cases hf : findIdxPure Z hv with
      | none => rw [hf] at hrf; cases hrf
      | some t =>
        rw [hf] at hrf
        dsimp only at hrf
        have hf' : findIdxPure Z (1 + d + i) = some t := hhv_eq ▸ hf
        obtain ⟨ht_lt, h0, h1, h2, h3, h4, hZnext, hZprev⟩ :=
          sharedDart_prefix hI6 D0 hd150 hi hf'
        change t < M at ht_lt
        obtain ⟨_, hV_hv, hV_prev, hV_next, _, _⟩ :=
          findIdxPure_shared_neighbors hI6 D0 hd150 hc2.1 hc2.2 hf
        set i1 := (i + 1) % d
        have hi1 : i1 < d := Nat.mod_lt _ (by omega)
        set gi := T'.graph.degree (oneRing T' D0 i)
        set Ds := sharedDart T' htri D0 i
        set uPrev := (t + M - 1) % M
        change oneRing T' Ds 0 = rotW T' D0 i1 3 at h0
        change oneRing T' Ds 1 = oneRing T' D0 i1 at h1
        change oneRing T' Ds 2 = oneRing T' D0 i at h2
        change oneRing T' Ds 3 = rotW T' D0 i (gi - 3) at h3
        change hostB2 T' D0 (Z.getD ((t + 1) % M) 999999) = rotW T' D0 i1 3 at hZnext
        change hostB2 T' D0 (Z.getD uPrev 999999) = rotW T' D0 i (gi - 3) at hZprev
        have huPrev_lt : uPrev < M := Nat.mod_lt _ (by omega)
        have hDa : Da = Ds := by
          unfold Da anchorDart
          change (if hv = 0 then D0 else if 1 ≤ hv ∧ hv ≤ d then dartW T' D0 (hv - 1)
            else if 1 + d ≤ hv ∧ hv < 1 + 2 * d then sharedDart T' htri D0 (hv - 1 - d) else _) = Ds
          rw [ite_eq_right_iff.mpr (fun h => absurd h hhv_ne0),
              ite_eq_right_iff.mpr (fun h => absurd h hnot1),
              ite_eq_left_iff.mpr (fun h => absurd hc2 h)]
        have hdeg_s : T'.graph.degree Ds.fst = g := by
          have hreq : reqOfHvPure d hv g = some (100 + i, g) := by
            unfold reqOfHvPure
            rw [ite_eq_left_iff.mpr (fun h => absurd (by simp [hc2.1, hc2.2]) h)]
          have hb2 := hreq_sat (100 + i) g hreq
          unfold b2VarDeg at hb2
          have hi100 : 100 ≤ 100 + i ∧ 100 + i < 200 := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hi100 h),
              show 100 + i - 100 = i by omega] at hb2
          exact hb2
        have hdeg_host : T'.graph.degree (hostB2 T' D0 hv) = g := by
          rw [hhv_eq, hostB2_shared T' D0 hi]; exact hdeg_s
        -- Non-B2 property for idx ≥ 4 around Ds
        have hnonB2 : ∀ idx, 4 ≤ idx → idx < g →
            ∀ fv_b, ValidB2Code T' D0 fv_b → oneRing T' Ds idx ≠ hostB2 T' D0 fv_b := by
          intro idx h4le hlt fv_b hVb heq
          have hadj_b : T'.Adj Ds.fst (hostB2 T' D0 fv_b) := by
            rw [← heq]; exact oneRing_adj_center T' Ds idx
          rcases b2_nbr_of_shared_apex hI6 D0 hi hVb hadj_b with hb | hb | hb | hb
          · rw [← heq, ← h1] at hb
            have := oneRing_inj T' Ds (by omega) (by omega) hb; omega
          · rw [← heq, ← h2] at hb
            have := oneRing_inj T' Ds (by omega) (by omega) hb; omega
          · rw [← heq, ← h3] at hb
            have := oneRing_inj T' Ds (by omega) (by omega) hb; omega
          · rw [← heq, ← h0] at hb
            have := oneRing_inj T' Ds (by omega) (by omega) hb; omega
        -- Outer apex at t equals idx (g - 1) when g ≥ 6
        have hapex_last : oneRing T' Ds (g - 1) = outerApex T' D0 Z t := by
          obtain ⟨_, hZt⟩ := findIdxPure_mem hf
          have hZt_ev : hostB2 T' D0 (Z.getD t 999999) = Ds.fst := by
            rw [hZt, hhv_eq]; exact hostB2_shared T' D0 hi
          have hadj_t : T'.Adj (hostB2 T' D0 (Z.getD ((t + 1) % M) 999999))
                               (hostB2 T' D0 (Z.getD t 999999)) := by
            rw [hZnext, hZt_ev]; exact Ds.adj.symm
          have hnx_t : Nx T' Ds.fst (outerApex T' D0 Z t) (rotW T' D0 i1 3) := by
            have h := (nx_tri htri (outerApex_nx T' D0 Z t hadj_t)).2
            rwa [hZt_ev, hZnext] at h
          have hnx_last : Nx T' Ds.fst (oneRing T' Ds (g - 1)) (rotW T' D0 i1 3) := by
            have hstep := oneRing_nx T' Ds (g - 1)
            have hwrap : oneRing T' Ds (g - 1 + 1) = oneRing T' Ds 0 := by
              rw [show g - 1 + 1 = 0 + T'.graph.degree Ds.fst by omega, oneRing_per]
            rwa [hwrap, h0] at hstep
          exact nx_inj hnx_last hnx_t
        have hZprev_lt : Z.getD uPrev 999999 < 2000 := validB2Code_lt_2000 hV_prev
        have hZnext_lt : Z.getD ((t + 1) % M) 999999 < 2000 := validB2Code_lt_2000 hV_next
        have h_rep_prev_ev : hostFull T' htri D0 Z phi (2000 + rep uPrev) = oneRing T' Ds 4 := by
          have hrl := hrep_lt uPrev huPrev_lt
          unfold hostFull
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
              show 2000 + rep uPrev - 2000 = rep uPrev by omega,
              hrep_apex uPrev huPrev_lt, ← h4]
        have h_rep_t_ev : hostFull T' htri D0 Z phi (2000 + rep t) = oneRing T' Ds (g - 1) := by
          have hrl := hrep_lt t ht_lt
          unfold hostFull
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
              show 2000 + rep t - 2000 = rep t by omega,
              hrep_apex t ht_lt, ← hapex_last]
        have h_priv_ev : ∀ s < 2, hostFull T' htri D0 Z phi (3000 + 10 * a + s) = oneRing T' Ds (5 + s) := by
          intro s hs
          unfold hostFull
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          dsimp only
          rw [show (3000 + 10 * a + s - 3000) / 10 = a by omega,
              show (3000 + 10 * a + s - 3000) % 10 = s by omega,
              ite_eq_left_iff.mpr (fun h => absurd hc2 h), ← hDa]
        by_cases hg5 : (g == 5) = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd hg5 h)] at hrf
          have hg_eq5 : g = 5 := beq_iff_eq.mp hg5
          injection hrf with hrfa_eq
          refine ⟨by omega, hV_hv, hdeg_host, by rw [← hrfa_eq, hg_eq5]; rfl, by omega, ?_⟩
          intro idx hidx
          rw [hDa, ← hrfa_eq]
          rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with
            rfl | rfl | rfl | rfl | rfl <;>
            simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
          · refine ⟨?_, Or.inl ⟨hZnext_lt, hV_next⟩⟩
            unfold hostFull
            rw [ite_eq_left_iff.mpr (fun h => absurd hZnext_lt h), hZnext, ← h0]
          · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
            unfold hostFull
            rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi1, ← h1]
          · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
            unfold hostFull
            rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi, ← h2]
          · refine ⟨?_, Or.inl ⟨hZprev_lt, hV_prev⟩⟩
            unfold hostFull
            rw [ite_eq_left_iff.mpr (fun h => absurd hZprev_lt h), hZprev, ← h3]
          · exact ⟨h_rep_prev_ev, Or.inr ⟨by omega, hnonB2 4 (by omega) (by omega)⟩⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hg5)] at hrf
          have hg_ne5 : g ≠ 5 := fun h => hg5 (beq_iff_eq.mpr h)
          injection hrf with hrfa_eq
          refine ⟨by omega, hV_hv, hdeg_host, ?_, by omega, ?_⟩
          · rw [← hrfa_eq]
            simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
              List.length_range]
            omega
          · intro idx hidx
            rw [hDa, ← hrfa_eq]
            rcases (show g = 6 ∨ g = 7 ∨ g = 8 by omega) with rfl | rfl | rfl
            · simp only [show 6 - 6 = 0 by rfl, List.range_zero, List.map_nil, List.append_nil]
              rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
              · refine ⟨?_, Or.inl ⟨hZnext_lt, hV_next⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZnext_lt h), hZnext, ← h0]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi1, ← h1]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi, ← h2]
              · refine ⟨?_, Or.inl ⟨hZprev_lt, hV_prev⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZprev_lt h), hZprev, ← h3]
              · exact ⟨h_rep_prev_ev, Or.inr ⟨by omega, hnonB2 4 (by omega) (by omega)⟩⟩
              · exact ⟨h_rep_t_ev, Or.inr ⟨by omega, hnonB2 5 (by omega) (by omega)⟩⟩
            · simp only [show 7 - 6 = 1 by rfl, List.range_one, List.map_singleton]
              rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
              · refine ⟨?_, Or.inl ⟨hZnext_lt, hV_next⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZnext_lt h), hZnext, ← h0]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi1, ← h1]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi, ← h2]
              · refine ⟨?_, Or.inl ⟨hZprev_lt, hV_prev⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZprev_lt h), hZprev, ← h3]
              · exact ⟨h_rep_prev_ev, Or.inr ⟨by omega, hnonB2 4 (by omega) (by omega)⟩⟩
              · exact ⟨h_priv_ev 0 (by omega), Or.inr ⟨by omega, hnonB2 5 (by omega) (by omega)⟩⟩
              · exact ⟨h_rep_t_ev, Or.inr ⟨by omega, hnonB2 6 (by omega) (by omega)⟩⟩
            · simp only [show 8 - 6 = 2 by rfl, List.range_succ, List.range_zero,
                List.map_append, List.map_singleton, List.map_nil, List.nil_append]
              rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
              · refine ⟨?_, Or.inl ⟨hZnext_lt, hV_next⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZnext_lt h), hZnext, ← h0]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi1, ← h1]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi, ← h2]
              · refine ⟨?_, Or.inl ⟨hZprev_lt, hV_prev⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZprev_lt h), hZprev, ← h3]
              · exact ⟨h_rep_prev_ev, Or.inr ⟨by omega, hnonB2 4 (by omega) (by omega)⟩⟩
              · exact ⟨h_priv_ev 0 (by omega), Or.inr ⟨by omega, hnonB2 5 (by omega) (by omega)⟩⟩
              · exact ⟨h_priv_ev 1 (by omega), Or.inr ⟨by omega, hnonB2 6 (by omega) (by omega)⟩⟩
              · exact ⟨h_rep_t_ev, Or.inr ⟨by omega, hnonB2 7 (by omega) (by omega)⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hg58)] at hrf; cases hrf
  rw [ite_eq_right_iff.mpr (fun h => absurd h hc2)] at hrf
  have hnot2 : ¬ (1 + d ≤ hv ∧ hv < 1 + 2 * d) := fun h => hc2 (by simp [h.1, h.2])
  -- Case 4: 1 + 2 * d ≤ hv < 1 + 5 * d
  by_cases hc3 : (1 + 2 * d ≤ hv && hv < 1 + 5 * d) = true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc3 h)] at hrf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
    by_cases hg58 : (5 ≤ g && g ≤ 8) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hg58 h)] at hrf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg58
      set q := hv - 1 - 2 * d with hq_def
      set i := q / 3 with hi_def
      set r := q % 3 with hr_def
      have hi : i < d := by omega
      have hr : r < 3 := by omega
      have hhv_eq : hv = 1 + 2 * d + 3 * i + r := by omega
      dsimp only at hrf
      rw [← hi_def, ← hr_def] at hrf
      by_cases hbad : (link.getD i 0 ≥ 9 && r + 1 == 2) = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd hbad h)] at hrf; cases hrf
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hbad)] at hrf
        cases hf : findIdxPure Z hv with
        | none => rw [hf] at hrf; cases hrf
        | some t =>
          rw [hf] at hrf
          dsimp only at hrf
          injection hrf with hrfa_eq
          obtain ⟨ht_lt, hk_lo, hk_hi, h0, h1, h2, h3, hZnext, hZprev⟩ :=
            privDart_prefix hI6 D0 hd150 hc3.1 hc3.2 hf
          change t < M at ht_lt
          obtain ⟨_, _, _, hV_hv, hV_prev, hV_next, _, _⟩ :=
            findIdxPure_priv_neighbors hI6 D0 hd150 hc3.1 hc3.2 hf
          set k := privFanIdx T' D0 i r
          set Dp := privDart T' htri D0 i k
          set uPrev := (t + M - 1) % M
          change 3 ≤ k at hk_lo
          change k + 3 ≤ T'.graph.degree (oneRing T' D0 i) at hk_hi
          change oneRing T' Dp 0 = rotW T' D0 i (k + 1) at h0
          change oneRing T' Dp 1 = oneRing T' D0 i at h1
          change oneRing T' Dp 2 = rotW T' D0 i (k - 1) at h2
          change hostB2 T' D0 (Z.getD ((t + 1) % M) 999999) = rotW T' D0 i (k + 1) at hZnext
          change hostB2 T' D0 (Z.getD uPrev 999999) = rotW T' D0 i (k - 1) at hZprev
          have huPrev_lt : uPrev < M := Nat.mod_lt _ (by omega)
          have hDa : Da = Dp := by
            unfold Da anchorDart
            change (if hv = 0 then D0 else if 1 ≤ hv ∧ hv ≤ d then dartW T' D0 (hv - 1)
              else if 1 + d ≤ hv ∧ hv < 1 + 2 * d then sharedDart T' htri D0 (hv - 1 - d) else _) = Dp
            rw [ite_eq_right_iff.mpr (fun h => absurd h hhv_ne0),
                ite_eq_right_iff.mpr (fun h => absurd h hnot1),
                ite_eq_right_iff.mpr (fun h => absurd h hnot2)]
          have hdeg_p : T'.graph.degree Dp.fst = g := by
            have hreq : reqOfHvPure d hv g = some (200 + q, g) := by
              unfold reqOfHvPure
              rw [ite_eq_right_iff.mpr (fun h => absurd (by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h) hnot2),
                  ite_eq_left_iff.mpr (fun h => absurd (by simp [hc3.1, hc3.2]) h)]
            have hb2 := hreq_sat (200 + q) g hreq
            unfold b2VarDeg at hb2
            have hnot100 : ¬ (100 ≤ 200 + q ∧ 200 + q < 200) := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot100)] at hb2
            dsimp only at hb2
            rw [show 200 + q - 200 = q by omega] at hb2
            exact hb2
          have hdeg_host : T'.graph.degree (hostB2 T' D0 hv) = g := by
            rw [hhv_eq, hostB2_priv T' D0 hi hr]; exact hdeg_p
          have hnonB2 : ∀ idx, 3 ≤ idx → idx < g →
              ∀ fv_b, ValidB2Code T' D0 fv_b → oneRing T' Dp idx ≠ hostB2 T' D0 fv_b := by
            intro idx h3le hlt fv_b hVb heq
            have hadj_b : T'.Adj Dp.fst (hostB2 T' D0 fv_b) := by
              rw [← heq]; exact oneRing_adj_center T' Dp idx
            rcases b2_nbr_of_priv_fan hI6 D0 hi hk_lo hk_hi hVb hadj_b with hb | hb | hb
            · rw [← heq, ← h1] at hb
              have := oneRing_inj T' Dp (by omega) (by omega) hb; omega
            · rw [← heq, ← h2] at hb
              have := oneRing_inj T' Dp (by omega) (by omega) hb; omega
            · rw [← heq, ← h0] at hb
              have := oneRing_inj T' Dp (by omega) (by omega) hb; omega
          have hapex_last : oneRing T' Dp (g - 1) = outerApex T' D0 Z t := by
            obtain ⟨_, hZt⟩ := findIdxPure_mem hf
            have hZt_ev : hostB2 T' D0 (Z.getD t 999999) = Dp.fst := by
              rw [hZt, hhv_eq]; exact hostB2_priv T' D0 hi hr
            have hadj_t : T'.Adj (hostB2 T' D0 (Z.getD ((t + 1) % M) 999999))
                                 (hostB2 T' D0 (Z.getD t 999999)) := by
              rw [hZnext, hZt_ev]; exact Dp.adj.symm
            have hnx_t : Nx T' Dp.fst (outerApex T' D0 Z t) (rotW T' D0 i (k + 1)) := by
              have h := (nx_tri htri (outerApex_nx T' D0 Z t hadj_t)).2
              rwa [hZt_ev, hZnext] at h
            have hnx_last : Nx T' Dp.fst (oneRing T' Dp (g - 1)) (rotW T' D0 i (k + 1)) := by
              have hstep := oneRing_nx T' Dp (g - 1)
              have hwrap : oneRing T' Dp (g - 1 + 1) = oneRing T' Dp 0 := by
                rw [show g - 1 + 1 = 0 + T'.graph.degree Dp.fst by omega, oneRing_per]
              rwa [hwrap, h0] at hstep
            exact nx_inj hnx_last hnx_t
          have hZprev_lt : Z.getD uPrev 999999 < 2000 := validB2Code_lt_2000 hV_prev
          have hZnext_lt : Z.getD ((t + 1) % M) 999999 < 2000 := validB2Code_lt_2000 hV_next
          have h_rep_prev_ev : hostFull T' htri D0 Z phi (2000 + rep uPrev) = oneRing T' Dp 3 := by
            have hrl := hrep_lt uPrev huPrev_lt
            unfold hostFull
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
                show 2000 + rep uPrev - 2000 = rep uPrev by omega,
                hrep_apex uPrev huPrev_lt, ← h3]
          have h_rep_t_ev : hostFull T' htri D0 Z phi (2000 + rep t) = oneRing T' Dp (g - 1) := by
            have hrl := hrep_lt t ht_lt
            unfold hostFull
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
                show 2000 + rep t - 2000 = rep t by omega,
                hrep_apex t ht_lt, ← hapex_last]
          have h_priv_ev : ∀ s < 3, hostFull T' htri D0 Z phi (3000 + 10 * a + s) = oneRing T' Dp (4 + s) := by
            intro s hs
            unfold hostFull
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            dsimp only
            rw [show (3000 + 10 * a + s - 3000) / 10 = a by omega,
                show (3000 + 10 * a + s - 3000) % 10 = s by omega,
                ite_eq_right_iff.mpr (fun h => absurd h hnot2), ← hDa]
          refine ⟨by omega, hV_hv, hdeg_host, ?_, by omega, ?_⟩
          · rw [← hrfa_eq]
            simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
              List.length_range]
            omega
          · intro idx hidx
            rw [hDa, ← hrfa_eq]
            rcases (show g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 by omega) with rfl | rfl | rfl | rfl
            · simp only [show 5 - 5 = 0 by rfl, List.range_zero, List.map_nil, List.append_nil]
              rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by omega) with
                rfl | rfl | rfl | rfl | rfl <;>
                simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
              · refine ⟨?_, Or.inl ⟨hZnext_lt, hV_next⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZnext_lt h), hZnext, ← h0]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi, ← h1]
              · refine ⟨?_, Or.inl ⟨hZprev_lt, hV_prev⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZprev_lt h), hZprev, ← h2]
              · exact ⟨h_rep_prev_ev, Or.inr ⟨by omega, hnonB2 3 (by omega) (by omega)⟩⟩
              · exact ⟨h_rep_t_ev, Or.inr ⟨by omega, hnonB2 4 (by omega) (by omega)⟩⟩
            · simp only [show 6 - 5 = 1 by rfl, List.range_one, List.map_singleton]
              rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
              · refine ⟨?_, Or.inl ⟨hZnext_lt, hV_next⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZnext_lt h), hZnext, ← h0]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi, ← h1]
              · refine ⟨?_, Or.inl ⟨hZprev_lt, hV_prev⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZprev_lt h), hZprev, ← h2]
              · exact ⟨h_rep_prev_ev, Or.inr ⟨by omega, hnonB2 3 (by omega) (by omega)⟩⟩
              · exact ⟨h_priv_ev 0 (by omega), Or.inr ⟨by omega, hnonB2 4 (by omega) (by omega)⟩⟩
              · exact ⟨h_rep_t_ev, Or.inr ⟨by omega, hnonB2 5 (by omega) (by omega)⟩⟩
            · simp only [show 7 - 5 = 2 by rfl, List.range_succ, List.range_zero,
                List.map_append, List.map_singleton, List.map_nil, List.nil_append]
              rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
              · refine ⟨?_, Or.inl ⟨hZnext_lt, hV_next⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZnext_lt h), hZnext, ← h0]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi, ← h1]
              · refine ⟨?_, Or.inl ⟨hZprev_lt, hV_prev⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZprev_lt h), hZprev, ← h2]
              · exact ⟨h_rep_prev_ev, Or.inr ⟨by omega, hnonB2 3 (by omega) (by omega)⟩⟩
              · exact ⟨h_priv_ev 0 (by omega), Or.inr ⟨by omega, hnonB2 4 (by omega) (by omega)⟩⟩
              · exact ⟨h_priv_ev 1 (by omega), Or.inr ⟨by omega, hnonB2 5 (by omega) (by omega)⟩⟩
              · exact ⟨h_rep_t_ev, Or.inr ⟨by omega, hnonB2 6 (by omega) (by omega)⟩⟩
            · simp only [show 8 - 5 = 3 by rfl, List.range_succ, List.range_zero,
                List.map_append, List.map_singleton, List.map_nil, List.nil_append]
              rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
              · refine ⟨?_, Or.inl ⟨hZnext_lt, hV_next⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZnext_lt h), hZnext, ← h0]
              · refine ⟨?_, Or.inl ⟨by omega, ⟨hd150, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (by omega), hostB2_ring_idx T' D0 hi, ← h1]
              · refine ⟨?_, Or.inl ⟨hZprev_lt, hV_prev⟩⟩
                unfold hostFull; rw [ite_eq_left_iff.mpr (fun h => absurd hZprev_lt h), hZprev, ← h2]
              · exact ⟨h_rep_prev_ev, Or.inr ⟨by omega, hnonB2 3 (by omega) (by omega)⟩⟩
              · exact ⟨h_priv_ev 0 (by omega), Or.inr ⟨by omega, hnonB2 4 (by omega) (by omega)⟩⟩
              · exact ⟨h_priv_ev 1 (by omega), Or.inr ⟨by omega, hnonB2 5 (by omega) (by omega)⟩⟩
              · exact ⟨h_priv_ev 2 (by omega), Or.inr ⟨by omega, hnonB2 6 (by omega) (by omega)⟩⟩
              · exact ⟨h_rep_t_ev, Or.inr ⟨by omega, hnonB2 7 (by omega) (by omega)⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hg58)] at hrf; cases hrf
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc3)] at hrf; cases hrf

/-! ## 5. Main Theorem: `verifyEmbPure` -> `RotOcc T' ∨ RotOcc T'.mirror` -> `V.HasRotOcc` -/

theorem findSome_range_mem {α : Type*} {m : ℕ} {f : ℕ → Option α} {x : α}
    (h : (List.range m).findSome? f = some x) :
    ∃ a < m, f a = some x := by
  obtain ⟨a, ha_mem, hfa⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨a, List.mem_range.mp ha_mem, hfa⟩

theorem rotOcc_of_verifyEmbPure {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd100 : T'.graph.degree D0.fst ≤ 100)
    {cfgsById : Array (Option ConfigSpec)} {ec : EmbCert} {reqs : List (ℕ × ℕ)}
    (hemb : verifyEmbPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)
      cfgsById ec = some reqs)
    (hreqs : ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr) :
    ∃ cfg, cfgsById[ec.cfgId]? = some (some cfg) ∧
      ∃ (ρ : ℕ → Fin n) (ι : Fin cfg.m → Fin n),
        let raw : RawRot := cfg.rot.map Array.toList
        RotOcc T' ρ ι (rotOfRaw cfg.m raw) ∨
        RotOcc T'.mirror ρ ι (rotOfRaw cfg.m raw) := by
  let htri := hI6.triangulated
  have hd150 : T'.graph.degree D0.fst ≤ 150 := by omega
  set d := T'.graph.degree D0.fst
  set link := (List.range d).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9
  unfold verifyEmbPure at hemb
  cases hcfg : cfgsById[ec.cfgId]? with
  | none => rw [hcfg] at hemb; cases hemb
  | some optCfg =>
    rw [hcfg] at hemb
    cases optCfg with
    | none => cases hemb
    | some cfg =>
      dsimp only at hemb
      set m := cfg.m
      set ring := cfg.ring
      set phi := ec.phi.toList
      set shifts := ec.shifts.toList
      set deg := cfg.deg.toList
      set rotLists := cfg.rot.toList.map Array.toList
      set Z := buildZPure d link
      set M := Z.length
      set isPinch := isPinchPure d Z phi deg m
      set rep := walkRightPure M isPinch M
      set rfOpts := (List.range m).map fun a =>
        rfRowPure d M link Z rep a (phi.getD a 999999) (deg.getD a 0)
      set rfRows := rfOpts.map fun o => o.getD []
      set rhoLookup := findRingFvPure m deg shifts ec.sigma rotLists rfRows
      split_ifs at hemb with hok
      injection hemb with hreqs_eq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.all_eq_true, List.mem_range] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hring_pos⟩, hm_pos⟩, hphi_len⟩, hsh_len⟩, hdeg_len⟩,
        hrot_len⟩, hsigma⟩, hphi_nd⟩, hM_pos⟩, _⟩, hrows_ok⟩, hrho_ok⟩, hslots_ok⟩ := hok
      -- Every `(vc, gr)` returned by `reqOfHvPure` for `a < m` is in `reqs`
      have hreq_a : ∀ a < m, ∀ vc gr,
          reqOfHvPure d (phi.getD a 999999) (deg.getD a 0) = some (vc, gr) →
          b2VarDeg T' D0 vc = gr := by
        intro a ha vc gr hrq
        apply hreqs vc gr
        rw [← hreqs_eq, List.mem_filterMap]
        exact ⟨a, List.mem_range.mpr ha, hrq⟩
      -- Pinch degree hypothesis
      have hpinch_deg : ∀ a < m, 1 + d ≤ phi.getD a 999999 → phi.getD a 999999 < 1 + 2 * d →
          deg.getD a 0 = 5 →
          T'.graph.degree (rotW T' D0 (((phi.getD a 999999 - 1 - d) + 1) % d) 2) = 5 := by
        intro a ha hlo hhi hdeg5
        have hc_bool : (decide (1 + d ≤ phi.getD a 999999) && decide (phi.getD a 999999 < 1 + 2 * d)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hlo, hhi⟩
        have hrq : reqOfHvPure d (phi.getD a 999999) (deg.getD a 0) =
            some (100 + (phi.getD a 999999 - 1 - d), 5) := by
          rw [hdeg5]; unfold reqOfHvPure
          rw [ite_eq_left_iff.mpr (fun h => absurd hc_bool h)]
        have hb2 := hreq_a a ha _ 5 hrq
        unfold b2VarDeg at hb2
        have hi100 : 100 ≤ 100 + (phi.getD a 999999 - 1 - d) ∧
            100 + (phi.getD a 999999 - 1 - d) < 200 := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hi100 h),
            show 100 + (phi.getD a 999999 - 1 - d) - 100 = phi.getD a 999999 - 1 - d by omega] at hb2
        exact hb2
      have hM_lt1000 : M < 1000 := buildZPure_length_lt_1000 D0 hd150
      have hrep_lt : ∀ u < M, rep u < 1000 := fun u hu =>
        Nat.lt_trans (walkRightPure_lt hM_pos isPinch M hu) hM_lt1000
      have hrep_apex : ∀ u < M, outerApex T' D0 Z (rep u) = outerApex T' D0 Z u :=
        fun u hu => outerApex_walkRightPure hI6 D0 hd150 hpinch_deg M u hu
      -- Extract `rfRowPure = some (rfRows.getD a [])` for every `a < m`
      have hrf_some : ∀ a < m,
          rfRowPure d M link Z rep a (phi.getD a 999999) (deg.getD a 0) =
            some (rfRows.getD a []) := by
        intro a ha
        have h1 := (hrows_ok a ha).1.1.1.1
        have hopt : rfOpts.getD a none =
            rfRowPure d M link Z rep a (phi.getD a 999999) (deg.getD a 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
              Option.map_some, Option.getD_some]
        have hrow : rfRows.getD a [] = (rfOpts.getD a none).getD [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases hge : rfOpts[a]? with
          | none =>
            have : a < rfOpts.length := by simp [rfOpts, ha]
            exact absurd hge (List.getElem?_eq_none_iff.not.mpr (by omega))
          | some o =>
            simp [List.getD_eq_getElem?_getD, hge]
        rw [hopt] at h1 hrow
        cases hval : rfRowPure d M link Z rep a (phi.getD a 999999) (deg.getD a 0) with
        | none => rw [hval] at h1; simp at h1
        | some l =>
          rw [hval, Option.getD_some] at hrow
          exact congrArg some hrow.symm
      -- Assemble row properties for every `a < m`
      have hrow_props : ∀ a < m,
          phi.getD a 999999 < 1 + 5 * d ∧
          ValidB2Code T' D0 (phi.getD a 999999) ∧
          T'.graph.degree (hostB2 T' D0 (phi.getD a 999999)) = deg.getD a 0 ∧
          (rfRows.getD a []).length = deg.getD a 0 ∧
          0 < deg.getD a 0 ∧
          (∀ idx < deg.getD a 0,
            hostFull T' htri D0 Z phi ((rfRows.getD a []).getD idx 999999) =
              oneRing T' (anchorDart T' htri D0 phi a) idx ∧
            (((rfRows.getD a []).getD idx 999999 < 2000 ∧
              ValidB2Code T' D0 ((rfRows.getD a []).getD idx 999999)) ∨
             (2000 ≤ (rfRows.getD a []).getD idx 999999 ∧
              ∀ fv_b, ValidB2Code T' D0 fv_b →
                oneRing T' (anchorDart T' htri D0 phi a) idx ≠ hostB2 T' D0 fv_b))) :=
        fun a ha => rfRowPure_props hI6 D0 hd100 hrep_lt hrep_apex (hreq_a a ha) (hrf_some a ha)
      -- Define `ι`, `ρ`, and `rot`
      let raw : RawRot := cfg.rot.map Array.toList
      let rot := rotOfRaw m raw
      let hfull := hostFull T' htri D0 Z phi
      let ι : Fin m → Fin n := fun a => hostB2 T' D0 (phi.getD a.val 999999)
      let ρ : ℕ → Fin n := fun t => hfull ((rhoLookup (t % ring)).getD 0)
      -- 1. `ιinj`
      have hι_inj : Function.Injective ι := by
        intro a b hab
        have hVa := (hrow_props a.val a.isLt).2.1
        have hVb := (hrow_props b.val b.isLt).2.1
        have hcode := hostB2_inj hI6 D0 hVa hVb hab
        have ha_len : a.val < phi.length := by omega
        have hb_len : b.val < phi.length := by omega
        exact Fin.ext (nodup_getD_inj hphi_nd ha_len hb_len hcode)
      -- 2. `disj`
      have hdisj : ∀ (t : ℕ) (b : Fin m), ρ t ≠ ι b := by
        intro t b
        set t0 := t % ring
        have ht0 : t0 < ring := Nat.mod_lt _ hring_pos
        have hisSome := hrho_ok t0 ht0
        cases hrl : rhoLookup t0 with
        | none => rw [hrl] at hisSome; simp at hisSome
        | some fv =>
          change hfull ((rhoLookup t0).getD 0) ≠ hostB2 T' D0 (phi.getD b.val 999999)
          rw [hrl, Option.getD_some]
          obtain ⟨a, ha, hfa⟩ := findSome_range_mem hrl
          obtain ⟨k, hk, hfk⟩ := findSome_range_mem hfa
          simp only at hfk
          split_ifs at hfk with hp_match
          injection hfk with hfv_def
          simp only [Bool.and_eq_true, beq_iff_eq] at hp_match
          have hsl := hslots_ok a ha k hk
          have hp_eq : ((rotLists.getD a []).getD k (true, 999999)).1 = true ∧
              ((rotLists.getD a []).getD k (true, 999999)).2 = t0 := by
            have hrot_len_a : (rotLists.getD a []).length = deg.getD a 0 := (hrows_ok a ha).2
            have hk_lt : k < (rotLists.getD a []).length := by omega
            rw [list_getD_eq_getElem (rotLists.getD a []) (false, 0) hk_lt] at hp_match
            rw [list_getD_eq_getElem (rotLists.getD a []) (true, 999999) hk_lt]
            exact hp_match
          rw [hp_eq.1] at hsl
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hsl
          have hfv_not_phi : fv ∉ phi := by rw [← hfv_def]; exact hsl.1.2
          have hg_pos : 0 < deg.getD a 0 := (hrow_props a ha).2.2.2.2.1
          set idx := slotIdxPure (shifts.getD a 0) (deg.getD a 0) ec.sigma k
          have hidx_lt : idx < deg.getD a 0 := slotIdxPure_lt hg_pos ec.sigma k
          obtain ⟨h_ev_idx, h_cases_idx⟩ := (hrow_props a ha).2.2.2.2.2 idx hidx_lt
          rw [← hfv_def]
          have hVb : ValidB2Code T' D0 (phi.getD b.val 999999) := (hrow_props b.val b.isLt).2.1
          rcases h_cases_idx with ⟨hlt2000, hV_fv⟩ | ⟨_, h_neq_b2⟩
          · intro heq
            have heq_b2 : hostB2 T' D0 ((rfRows.getD a []).getD idx 999999) =
                hostB2 T' D0 (phi.getD b.val 999999) := by
              unfold hfull hostFull at heq
              rwa [ite_eq_left_iff.mpr (fun h => absurd hlt2000 h)] at heq
            have hcode_eq := hostB2_inj hI6 D0 hV_fv hVb heq_b2
            rw [hfv_def] at hcode_eq
            have hb_mem : phi.getD b.val 999999 ∈ phi := by
              have hbl : b.val < phi.length := by omega
              rw [getD_eq_getElem_nat phi b.val hbl]
              exact List.getElem_mem hbl
            exact hfv_not_phi (hcode_eq ▸ hb_mem)
          · unfold hfull
            rw [h_ev_idx]
            exact h_neq_b2 (phi.getD b.val 999999) hVb
      -- Helper connecting `raw.getD a []` and `rotLists.getD a []`
      have hraw_eq : ∀ a < m, raw.getD a [] = rotLists.getD a [] := by
        intro a ha
        have hsz : cfg.rot.size = m := by
          have : rotLists.length = cfg.rot.size := by simp [rotLists]
          omega
        have ha_sz : a < cfg.rot.size := by omega
        simp [raw, rotLists, Array.getD, List.getD_eq_getElem?_getD, ha_sz]
      -- 3. `deg`
      have hdeg_rot : ∀ (a : Fin m), T'.graph.degree (ι a) = (rot a).length := by
        intro a
        have hd_a := (hrow_props a.val a.isLt).2.2.1
        have hrl_a := (hrows_ok a.val a.isLt).2
        unfold rot rotOfRaw
        rw [List.length_map, hraw_eq a.val a.isLt, hrl_a]
        exact hd_a
      -- 4. Slot evaluation: `slotV ρ ι ((rot a)[k]) = oneRing T' Da (slotIdxPure ... k)`
      have hslot_eval : ∀ (a : Fin m) (k : ℕ), k < deg.getD a.val 0 →
          slotV ρ ι ((rot a).getD k (.inr 0)) =
            oneRing T' (anchorDart T' htri D0 phi a.val)
              (slotIdxPure (shifts.getD a.val 0) (deg.getD a.val 0) ec.sigma k) := by
        intro a k hk
        set g := deg.getD a.val 0
        set sh := shifts.getD a.val 0
        set rc := rotLists.getD a.val []
        set rfa := rfRows.getD a.val []
        have hrc_len : rc.length = g := (hrows_ok a.val a.isLt).2
        have hk_rc : k < rc.length := by omega
        set p := rc.getD k (true, 999999) with hp_def
        have hsl := hslots_ok a.val a.isLt k hk
        set idx := slotIdxPure sh g ec.sigma k
        change (if (!p.1) = true then
            decide (p.2 < m) && rfa.getD idx 999999 == phi.getD p.2 999999
          else
            decide (p.2 < ring) && !decide (rfa.getD idx 999999 ∈ phi) &&
              rhoLookup p.2 == some (rfa.getD idx 999999)) = true at hsl
        have hg_pos : 0 < g := (hrow_props a.val a.isLt).2.2.2.2.1
        have hidx_lt : idx < g := slotIdxPure_lt hg_pos ec.sigma k
        have h_ev_idx := ((hrow_props a.val a.isLt).2.2.2.2.2 idx hidx_lt).1
        have hrot_get : (rot a).getD k (.inr 0) =
            if p.1 then .inr p.2
            else if hv : p.2 < m then .inl ⟨p.2, hv⟩
            else .inr 0 := by
          unfold rot rotOfRaw
          rw [hraw_eq a.val a.isLt]
          let fn : Bool × ℕ → Fin m ⊕ ℕ := fun x =>
            if x.1 then Sum.inr x.2
            else if hv : x.2 < m then Sum.inl ⟨x.2, hv⟩
            else Sum.inr 0
          change (rc.map fn).getD k (Sum.inr 0) = _
          have hk_map : k < (rc.map fn).length := by simp [hk_rc]
          rw [list_getD_eq_getElem (rc.map fn) (Sum.inr 0) hk_map,
              hp_def, list_getD_eq_getElem rc (true, 999999) hk_rc, List.getElem_map]
        rw [hrot_get]
        by_cases hp1 : p.1 = true
        · -- Ring slot `(true, t_r)`
          rw [hp1] at hsl ⊢
          simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq] at hsl ⊢
          obtain ⟨⟨ht_lt, _⟩, hrho_eq⟩ := hsl
          change ρ p.2 = _
          unfold ρ
          rw [Nat.mod_eq_of_lt ht_lt, hrho_eq, Option.getD_some]
          exact h_ev_idx
        · -- Interior slot `(false, b)`
          have hp1_f : p.1 = false := Bool.eq_false_iff.mpr hp1
          rw [hp1_f] at hsl ⊢
          simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
            Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsl ⊢
          obtain ⟨hb_lt, hfv_phi⟩ := hsl
          rw [dif_pos hb_lt]
          change ι ⟨p.2, hb_lt⟩ = _
          rw [← h_ev_idx]
          change _ = hostFull T' htri D0 Z phi (rfa.getD idx 999999)
          rw [hfv_phi]
          have hlt2000 : phi.getD p.2 999999 < 2000 := by
            have := (hrow_props p.2 hb_lt).1; omega
          unfold hostFull
          rw [ite_eq_left_iff.mpr (fun h => absurd hlt2000 h)]
      -- Anchor dart base vertex and degree
      have hDa_fst : ∀ (a : Fin m), (anchorDart T' htri D0 phi a.val).fst = ι a :=
        fun a => anchorDart_fst htri D0 phi a.val (hrow_props a.val a.isLt).1
      have hDa_deg : ∀ (a : Fin m),
          T'.graph.degree (anchorDart T' htri D0 phi a.val).fst = deg.getD a.val 0 := by
        intro a
        rw [hDa_fst a]
        exact (hrow_props a.val a.isLt).2.2.1
      refine ⟨cfg, rfl, ρ, ι, ?_⟩
      rcases hsigma with hsig1 | hsig_neg1
      · -- `ec.sigma = 1`: `RotOcc T'.mirror ρ ι rot`
        right
        refine ⟨hι_inj, hdisj, hdeg_rot, fun a k hk => ?_⟩
        change k < (rot a).length at hk
        have hlen_eq : (rot a).length = deg.getD a.val 0 := by
          rw [← hdeg_rot a]; exact (hrow_props a.val a.isLt).2.2.1
        have hk_g : k < deg.getD a.val 0 := by omega
        have hk1_g : (k + 1) % (rot a).length < deg.getD a.val 0 := by
          rw [hlen_eq]; exact Nat.mod_lt _ (by omega)
        rw [nx_mirror, hslot_eval a k hk_g, hslot_eval a ((k + 1) % (rot a).length) hk1_g,
            hlen_eq, hsig1]
        set Da := anchorDart T' htri D0 phi a.val
        set g := deg.getD a.val 0
        set sh := shifts.getD a.val 0
        have hg_pos : 0 < g := by omega
        have hdeg_Da : T'.graph.degree Da.fst = g := hDa_deg a
        have hstep_idx := slotIdxPure_step_pos (sh := sh) hg_pos k
        have hone_eq : oneRing T' Da (slotIdxPure sh g 1 ((k + 1) % g)) =
            oneRing T' Da (slotIdxPure sh g 1 k + 1) := by
          rw [← hstep_idx, ← hdeg_Da, oneRing_mod]
        rw [hone_eq, ← hDa_fst a]
        exact oneRing_nx T' Da (slotIdxPure sh g 1 k)
      · -- `ec.sigma = -1`: `RotOcc T' ρ ι rot`
        left
        refine ⟨hι_inj, hdisj, hdeg_rot, fun a k hk => ?_⟩
        change k < (rot a).length at hk
        have hlen_eq : (rot a).length = deg.getD a.val 0 := by
          rw [← hdeg_rot a]; exact (hrow_props a.val a.isLt).2.2.1
        have hk_g : k < deg.getD a.val 0 := by omega
        have hk1_g : (k + 1) % (rot a).length < deg.getD a.val 0 := by
          rw [hlen_eq]; exact Nat.mod_lt _ (by omega)
        rw [hslot_eval a ((k + 1) % (rot a).length) hk1_g, hslot_eval a k hk_g,
            hlen_eq, hsig_neg1]
        set Da := anchorDart T' htri D0 phi a.val
        set g := deg.getD a.val 0
        set sh := shifts.getD a.val 0
        have hg_pos : 0 < g := by omega
        have hdeg_Da : T'.graph.degree Da.fst = g := hDa_deg a
        have hstep_idx := slotIdxPure_step_neg (sh := sh) hg_pos k
        have hone_eq : oneRing T' Da (slotIdxPure sh g (-1) k) =
            oneRing T' Da (slotIdxPure sh g (-1) ((k + 1) % g) + 1) := by
          rw [← hstep_idx, ← hdeg_Da, oneRing_mod]
        rw [hone_eq, ← hDa_fst a]
        exact oneRing_nx T' Da (slotIdxPure sh g (-1) ((k + 1) % g))

/-! ## 6. Decidable Bridge from `cfgsById` (`activeCfgs633`) to `VerifiedRotRegistry.HasRotOcc` -/

def checkActiveCfgsMatch (cfgsById : Array (Option ConfigSpec))
    (R : TangleEngine.TangleRegistry) (specs : List (ℕ × RawRot)) : Bool :=
  (List.range cfgsById.size).all fun cid =>
    match cfgsById[cid]? with
    | some (some cfg) =>
      let raw : RawRot := cfg.rot.map Array.toList
      (lookupRawRot specs cid == some raw) &&
      (R.D.any (fun e => e.poolId == cid && e.cf.m == cfg.m) ||
       R.CF.any (fun e => e.poolId == cid && e.cf.m == cfg.m) ||
       R.CM.any (fun e => e.poolId == cid && e.cf.m == cfg.m))
    | _ => true

private theorem cast_rotOcc {T : SphericalMap n} {ρ : ℕ → Fin n} {m1 m2 : ℕ}
    (hm : m1 = m2) {ι : Fin m2 → Fin n} {raw : RawRot}
    (hR : RotOcc T ρ ι (rotOfRaw m2 raw)) :
    ∃ (ι' : Fin m1 → Fin n), RotOcc T ρ ι' (rotOfRaw m1 raw) := by
  subst hm
  exact ⟨ι, hR⟩

theorem hasOrientedRotOcc_of_cfg_match {R : TangleEngine.TangleRegistry}
    (V : VerifiedRotRegistry R) {cfgsById : Array (Option ConfigSpec)}
    (hmatch : checkActiveCfgsMatch cfgsById R V.specs = true)
    {cid : ℕ} {cfg : ConfigSpec} (hcfg : cfgsById[cid]? = some (some cfg))
    {T : SphericalMap n} {ρ : ℕ → Fin n} {ι : Fin cfg.m → Fin n}
    (hR : RotOcc T ρ ι (rotOfRaw cfg.m (cfg.rot.map Array.toList))) :
    V.HasOrientedRotOcc T := by
  have hcid_lt : cid < cfgsById.size := by
    by_contra hge
    have hnone : cfgsById[cid]? = none := Array.getElem?_eq_none (by omega)
    rw [hnone] at hcfg; cases hcfg
  unfold checkActiveCfgsMatch at hmatch
  simp only [List.all_eq_true, List.mem_range] at hmatch
  have hm := hmatch cid hcid_lt
  rw [hcfg] at hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hm
  obtain ⟨hlookup, hstrata⟩ := hm
  rcases hstrata with (⟨e, he, hid, hm_eq⟩ | ⟨e, he, hid, hm_eq⟩) | ⟨e, he, hid, hm_eq⟩
  · left
    refine ⟨e, he, cfg.rot.map Array.toList, ?_, ρ, cast_rotOcc hm_eq hR⟩
    rwa [hid]
  · right; left
    refine ⟨e, he, cfg.rot.map Array.toList, ?_, ρ, cast_rotOcc hm_eq hR⟩
    rwa [hid]
  · right; right
    refine ⟨e, he, cfg.rot.map Array.toList, ?_, ρ, cast_rotOcc hm_eq hR⟩
    rwa [hid]

/-- **Master Pure 2-Ball Immersion Theorem (`verifyEmbPure` -> `V.HasRotOcc`)**:
Whenever `verifyEmbPure` accepts `(d, link, cfgsById, ec)` on an `Internally6` map `T'`
(`d ≤ 100`) and every degree requirement `(vc, gr) ∈ reqs` holds on `T'` via `b2VarDeg`,
`V.HasRotOcc T'` holds! -/
theorem hasRotOcc_of_verifyEmbPure {R : TangleEngine.TangleRegistry}
    (V : VerifiedRotRegistry R) {cfgsById : Array (Option ConfigSpec)}
    (hmatch : checkActiveCfgsMatch cfgsById R V.specs = true)
    {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd100 : T'.graph.degree D0.fst ≤ 100)
    {ec : EmbCert} {reqs : List (ℕ × ℕ)}
    (hemb : verifyEmbPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun j => min (T'.graph.degree (oneRing T' D0 j)) 9)
      cfgsById ec = some reqs)
    (hreqs : ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr) :
    V.HasRotOcc T' := by
  obtain ⟨cfg, hcfg, ρ, ι, hR⟩ := rotOcc_of_verifyEmbPure hI6 D0 hd100 hemb hreqs
  rcases hR with hOr | hMir
  · exact Or.inl (hasOrientedRotOcc_of_cfg_match V hmatch hcfg hOr)
  · exact Or.inr (hasOrientedRotOcc_of_cfg_match V hmatch hcfg hMir)

end EmbWitnessToRotOcc

#print axioms EmbWitnessToRotOcc.rotOcc_mirror_mirror
#print axioms EmbWitnessToRotOcc.rotOcc_of_verifyEmbPure
#print axioms EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure
