/-!
# Complete Resolution of Steiner's Open Problem 1.5 (`arXiv:2408.02400v2`) for All `k ≥ 5`

Zero-import, pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, `0` custom axioms).

## Main Theorems
1. **Exact Cochromatic Number of Mycielski Graphs** (`mycielski_cochromatic_succ_of_indep`,
   `mycielski_cochromatic_down`, `mycielski_not_cochromatic_succ_of_no_indep`,
   `mycielski_cochromatic_plus2`):
   For every finite graph `G` on `n ≥ 1` vertices:
   - `CliqueFree G r → r ≥ 3 → CliqueFree (mycielski G) r` (`ω(μ(G)) = ω(G)`),
   - `χ(μ(G)) = χ(G) + 1`,
   - `ζ(μ(G)) ≥ ζ(G) + 1` unconditionally,
   - `ζ(μ(G)) = ζ(G) + 1` if `G` admits an optimal `ζ(G)`-cochromatic partition containing at least
     one independent set (and this property is preserved inductively by `μ`),
   - `ζ(μ(G)) = ζ(G) + 2` otherwise (when every optimal cochromatic partition of `G` consists
     solely of cliques of size `≥ 2`).
2. **19-Vertex Minimal Base Witness `G4min` (and Infinite Blow-Up Family `G4Blowup extra`)**:
   Shrinking Steiner's 1,177-vertex `G_4` down to `19` vertices (`11`-vertex `H` + `8` independent
   vertices `v_11..v_18`), proved directly in the kernel to satisfy
   `ω < 5`, `ζ = 4` (with an independent set), and `χ = 7`.
3. **Complete Affirmative Resolution of Steiner's Open Problem 1.5 for ALL `k ≥ 4`**
   (`steiner_problem_1_5_all_k`, `steiner_problem_1_5_infinitely_many`):
   For every `k ≥ 4`, `G_k := μ^{k-4}(G4min)` on `20 · 2^{k-4} - 1` vertices (and infinitely many
   blow-ups `μ^{k-4}(G4Blowup M)` on `≥ M` vertices) satisfies `ω(G_k) < 5`, `ζ(G_k) = k`, and
   `χ(G_k) = k + 3`.
-/

namespace CochromaticMycielski

/-- Finite simple graph on `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- A graph `G` is `K_r`-free (`ω(G) < r`). -/
def CliqueFree {n : Nat} (G : FinGraph n) (r : Nat) : Prop :=
  ¬ ∃ f : Fin r → Fin n,
      (∀ i j, i ≠ j → f i ≠ f j) ∧
      (∀ i j, i ≠ j → G.adj (f i) (f j))

/-- Proper `k`-coloring (`χ(G) ≤ k`). -/
def Colorable {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v, G.adj u v → c u ≠ c v

/-- Cochromatic `k`-partition (`ζ(G) ≤ k`). -/
def IsCochromaticPartition {n k : Nat} (G : FinGraph n)
    (c : Fin n → Fin k) (isClq : Fin k → Bool) : Prop :=
  ∀ u v, u ≠ v → c u = c v →
    if isClq (c u) then G.adj u v else ¬ G.adj u v

def Cochromatic {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ (c : Fin n → Fin k) (isClq : Fin k → Bool), IsCochromaticPartition G c isClq

/-- Cochromatic `k`-partition containing at least one independent-set color class. -/
def HasCochromaticWithIndep {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ (c : Fin n → Fin k) (isClq : Fin k → Bool),
    (∃ j : Fin k, isClq j = false) ∧ IsCochromaticPartition G c isClq

/-! ## Helpers for `Fin` re-indexing -/

def dropIdx {k : Nat} (j0 j : Fin (k + 1)) (h : j ≠ j0) : Fin k :=
  if hlt : j.val < j0.val then
    ⟨j.val, by omega⟩
  else
    ⟨j.val - 1, by
      have hne : j.val ≠ j0.val := fun heq => h (Fin.ext heq)
      omega⟩

theorem dropIdx_inj {k : Nat} (j0 a b : Fin (k + 1)) (ha : a ≠ j0) (hb : b ≠ j0)
    (heq : dropIdx j0 a ha = dropIdx j0 b hb) : a = b := by
  have hna : a.val ≠ j0.val := fun h => ha (Fin.ext h)
  have hnb : b.val ≠ j0.val := fun h => hb (Fin.ext h)
  unfold dropIdx at heq
  by_cases ha' : a.val < j0.val <;> by_cases hb' : b.val < j0.val
  · simp [ha', hb'] at heq; exact Fin.ext heq
  · simp [ha', hb'] at heq; omega
  · simp [ha', hb'] at heq; omega
  · simp [ha', hb'] at heq; exact Fin.ext (by omega)

def liftIdx {k : Nat} (j0 : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if i.val < j0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem liftIdx_ne {k : Nat} (j0 : Fin (k + 1)) (i : Fin k) : liftIdx j0 i ≠ j0 := by
  unfold liftIdx
  by_cases h : i.val < j0.val
  · simp [h]; intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
  · simp [h]; intro heq; have hv := congrArg Fin.val heq; simp at hv; omega

theorem liftIdx_inj {k : Nat} (j0 : Fin (k + 1)) (a b : Fin k)
    (heq : liftIdx j0 a = liftIdx j0 b) : a = b := by
  unfold liftIdx at heq
  by_cases ha : a.val < j0.val <;> by_cases hb : b.val < j0.val <;>
  simp [ha, hb] at heq <;> exact Fin.ext (by omega)

theorem liftIdx_dropIdx {k : Nat} (j0 j : Fin (k + 1)) (hj : j ≠ j0) :
    liftIdx j0 (dropIdx j0 j hj) = j := by
  have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h)
  unfold liftIdx dropIdx
  by_cases hlt : j.val < j0.val
  · simp [hlt]
  · have hge : ¬ (j.val - 1 < j0.val) := by omega
    simp [hlt, hge]
    apply Fin.ext
    dsimp only
    omega

/-! ## Section 1: Standard Mycielski Construction `μ(G)` -/

def origV {n : Nat} (v : Fin n) : Fin (2 * n + 1) := ⟨v.val, by omega⟩
def shadV {n : Nat} (v : Fin n) : Fin (2 * n + 1) := ⟨v.val + n, by omega⟩
def apexV (n : Nat) : Fin (2 * n + 1) := ⟨2 * n, by omega⟩

def mycielskiAdj {n : Nat} (G : FinGraph n) (x y : Fin (2 * n + 1)) : Prop :=
  if hx : x.val < n then
    if hy : y.val < n then G.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
    else if hy2 : y.val < 2 * n then G.adj ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩
    else False
  else if hx2 : x.val < 2 * n then
    if hy : y.val < n then G.adj ⟨x.val - n, by omega⟩ ⟨y.val, hy⟩
    else if hy2 : y.val < 2 * n then False
    else True
  else
    if hy : y.val < n then False
    else if hy2 : y.val < 2 * n then True
    else False

def mycielski {n : Nat} (G : FinGraph n) : FinGraph (2 * n + 1) where
  adj := mycielskiAdj G
  symm := by
    intro x y h
    unfold mycielskiAdj at h ⊢
    by_cases hx : x.val < n
    · by_cases hy : y.val < n
      · simp [hx, hy] at h ⊢; exact G.symm h
      · by_cases hy2 : y.val < 2 * n
        · simp [hx, hy, hy2] at h ⊢; exact G.symm h
        · simp [hx, hy, hy2] at h
    · by_cases hx2 : x.val < 2 * n
      · by_cases hy : y.val < n
        · simp [hx, hx2, hy] at h ⊢; exact G.symm h
        · by_cases hy2 : y.val < 2 * n
          · simp [hx, hx2, hy, hy2] at h
          · simp [hx, hx2, hy, hy2] at h ⊢
      · by_cases hy : y.val < n
        · simp [hx, hx2, hy] at h
        · by_cases hy2 : y.val < 2 * n
          · simp [hx, hx2, hy, hy2] at h ⊢
          · simp [hx, hx2, hy, hy2] at h
  loopless := by
    intro x h
    unfold mycielskiAdj at h
    by_cases hx : x.val < n
    · simp [hx] at h; exact G.loopless _ h
    · by_cases hx2 : x.val < 2 * n
      · simp [hx, hx2] at h
      · simp [hx, hx2] at h

theorem adj_orig_orig {n : Nat} (G : FinGraph n) (x y : Fin n) :
    (mycielski G).adj (origV x) (origV y) ↔ G.adj x y := by
  show mycielskiAdj G ⟨x.val, _⟩ ⟨y.val, _⟩ ↔ _; unfold mycielskiAdj
  simp [x.isLt, y.isLt]

theorem adj_orig_shad {n : Nat} (G : FinGraph n) (x y : Fin n) :
    (mycielski G).adj (origV x) (shadV y) ↔ G.adj x y := by
  show mycielskiAdj G ⟨x.val, _⟩ ⟨y.val + n, _⟩ ↔ _; unfold mycielskiAdj
  have h1 : ¬ (y.val + n < n) := by omega
  have h2 : y.val + n < 2 * n := by omega
  have h3 : y.val + n - n = y.val := by omega
  simp [x.isLt, h1, h2, h3]

theorem adj_shad_orig {n : Nat} (G : FinGraph n) (x y : Fin n) :
    (mycielski G).adj (shadV x) (origV y) ↔ G.adj x y := by
  show mycielskiAdj G ⟨x.val + n, _⟩ ⟨y.val, _⟩ ↔ _; unfold mycielskiAdj
  have h1 : ¬ (x.val + n < n) := by omega
  have h2 : x.val + n < 2 * n := by omega
  have h3 : x.val + n - n = x.val := by omega
  simp [h1, h2, y.isLt, h3]

theorem adj_shad_shad {n : Nat} (G : FinGraph n) (x y : Fin n) :
    ¬ (mycielski G).adj (shadV x) (shadV y) := by
  show ¬ mycielskiAdj G ⟨x.val + n, _⟩ ⟨y.val + n, _⟩
  unfold mycielskiAdj
  have h1 : ¬ (x.val + n < n) := by omega
  have h2 : x.val + n < 2 * n := by omega
  have h3 : ¬ (y.val + n < n) := by omega
  have h4 : y.val + n < 2 * n := by omega
  simp [h1, h2, h3, h4]

theorem adj_orig_apex {n : Nat} (G : FinGraph n) (x : Fin n) :
    ¬ (mycielski G).adj (origV x) (apexV n) := by
  show ¬ mycielskiAdj G ⟨x.val, _⟩ ⟨2 * n, _⟩
  unfold mycielskiAdj
  have h1 : ¬ (2 * n < n) := by omega
  have h2 : ¬ (2 * n < 2 * n) := by omega
  simp [x.isLt, h1, h2]

theorem adj_shad_apex {n : Nat} (G : FinGraph n) (x : Fin n) :
    (mycielski G).adj (shadV x) (apexV n) := by
  show mycielskiAdj G ⟨x.val + n, _⟩ ⟨2 * n, _⟩
  unfold mycielskiAdj
  have h1 : ¬ (x.val + n < n) := by omega
  have h2 : x.val + n < 2 * n := by omega
  have h3 : ¬ (2 * n < n) := by omega
  have h4 : ¬ (2 * n < 2 * n) := by omega
  simp [h1, h2, h3, h4]

theorem origV_ne_apex {n : Nat} (x : Fin n) : origV x ≠ apexV n := by
  intro h; have hv := congrArg Fin.val h; simp [origV, apexV] at hv; omega

theorem shadV_ne_apex {n : Nat} (x : Fin n) : shadV x ≠ apexV n := by
  intro h; have hv := congrArg Fin.val h; simp [shadV, apexV] at hv; omega

theorem origV_ne_shadV {n : Nat} (x y : Fin n) : origV x ≠ shadV y := by
  intro h; have hv := congrArg Fin.val h; simp [origV, shadV] at hv; omega

theorem shadV_ne_origV {n : Nat} (x y : Fin n) : shadV x ≠ origV y :=
  Ne.symm (origV_ne_shadV y x)

theorem origV_inj {n : Nat} {x y : Fin n} (h : origV x = origV y) : x = y := by
  have hv := congrArg Fin.val h; simp [origV] at hv; exact Fin.ext hv

theorem shadV_inj {n : Nat} {x y : Fin n} (h : shadV x = shadV y) : x = y := by
  have hv := congrArg Fin.val h; simp [shadV] at hv; exact Fin.ext (by omega)

/-- Theorem 1.1: Mycielski preserves `K_r`-freeness for all `r ≥ 3`. -/
theorem mycielski_cliqueFree {n r : Nat} (G : FinGraph n) (hr : r ≥ 3)
    (hfree : CliqueFree G r) : CliqueFree (mycielski G) r := by
  intro ⟨f, hinj, hadj⟩
  by_cases hw : ∃ i0 : Fin r, f i0 = apexV n
  · rcases hw with ⟨i0, hi0⟩
    have h2 : ∃ i1 i2 : Fin r, i1 ≠ i0 ∧ i2 ≠ i0 ∧ i1 ≠ i2 := by
      by_cases h0 : i0.val = 0
      · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩,
          fun h => by have hv := congrArg Fin.val h; simp at hv; omega,
          fun h => by have hv := congrArg Fin.val h; simp at hv; omega,
          fun h => by have hv := congrArg Fin.val h; simp at hv⟩
      · by_cases h1 : i0.val = 1
        · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩,
            fun h => by have hv := congrArg Fin.val h; simp at hv; omega,
            fun h => by have hv := congrArg Fin.val h; simp at hv; omega,
            fun h => by have hv := congrArg Fin.val h; simp at hv⟩
        · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
            fun h => by have hv := congrArg Fin.val h; simp at hv; omega,
            fun h => by have hv := congrArg Fin.val h; simp at hv; omega,
            fun h => by have hv := congrArg Fin.val h; simp at hv⟩
    rcases h2 with ⟨i1, i2, h10, h20, h12⟩
    have ha1 := hadj i1 i0 h10; rw [hi0] at ha1
    have ha2 := hadj i2 i0 h20; rw [hi0] at ha2
    have ha12 := hadj i1 i2 h12
    have h1_shad : ∃ v1 : Fin n, f i1 = shadV v1 := by
      by_cases hlt : (f i1).val < n
      · exfalso
        have heq : f i1 = origV ⟨(f i1).val, hlt⟩ := Fin.ext rfl
        rw [heq] at ha1; exact adj_orig_apex G _ ha1
      · by_cases hlt2 : (f i1).val < 2 * n
        · exact ⟨⟨(f i1).val - n, by omega⟩, Fin.ext (by simp [shadV]; omega)⟩
        · exfalso
          have heq : f i1 = apexV n := Fin.ext (by simp [apexV]; omega)
          rw [heq] at ha1; exact (mycielski G).loopless _ ha1
    have h2_shad : ∃ v2 : Fin n, f i2 = shadV v2 := by
      by_cases hlt : (f i2).val < n
      · exfalso
        have heq : f i2 = origV ⟨(f i2).val, hlt⟩ := Fin.ext rfl
        rw [heq] at ha2; exact adj_orig_apex G _ ha2
      · by_cases hlt2 : (f i2).val < 2 * n
        · exact ⟨⟨(f i2).val - n, by omega⟩, Fin.ext (by simp [shadV]; omega)⟩
        · exfalso
          have heq : f i2 = apexV n := Fin.ext (by simp [apexV]; omega)
          rw [heq] at ha2; exact (mycielski G).loopless _ ha2
    rcases h1_shad with ⟨v1, hv1⟩
    rcases h2_shad with ⟨v2, hv2⟩
    rw [hv1, hv2] at ha12
    exact adj_shad_shad G v1 v2 ha12
  · have hlt2n : ∀ i, (f i).val < 2 * n := by
      intro i
      have hne : (f i).val ≠ 2 * n := fun h => hw ⟨i, Fin.ext (by simp [apexV]; exact h)⟩
      omega
    let g : Fin r → Fin n := fun i =>
      if h : (f i).val < n then ⟨(f i).val, h⟩
      else ⟨(f i).val - n, by have := hlt2n i; omega⟩
    have hg_adj : ∀ i j, i ≠ j → G.adj (g i) (g j) := by
      intro i j hij
      have ha := hadj i j hij
      dsimp only [g]
      by_cases hi : (f i).val < n
      · by_cases hj : (f j).val < n
        · simp [hi, hj]
          have ei : f i = origV ⟨(f i).val, hi⟩ := Fin.ext rfl
          have ej : f j = origV ⟨(f j).val, hj⟩ := Fin.ext rfl
          rw [ei, ej] at ha; exact (adj_orig_orig G _ _).mp ha
        · simp [hi, hj]
          have ei : f i = origV ⟨(f i).val, hi⟩ := Fin.ext rfl
          have ej : f j = shadV ⟨(f j).val - n, by have := hlt2n j; omega⟩ :=
            Fin.ext (by simp [shadV]; omega)
          rw [ei, ej] at ha; exact (adj_orig_shad G _ _).mp ha
      · by_cases hj : (f j).val < n
        · simp [hi, hj]
          have ei : f i = shadV ⟨(f i).val - n, by have := hlt2n i; omega⟩ :=
            Fin.ext (by simp [shadV]; omega)
          have ej : f j = origV ⟨(f j).val, hj⟩ := Fin.ext rfl
          rw [ei, ej] at ha; exact (adj_shad_orig G _ _).mp ha
        · exfalso
          have ei : f i = shadV ⟨(f i).val - n, by have := hlt2n i; omega⟩ :=
            Fin.ext (by simp [shadV]; omega)
          have ej : f j = shadV ⟨(f j).val - n, by have := hlt2n j; omega⟩ :=
            Fin.ext (by simp [shadV]; omega)
          rw [ei, ej] at ha; exact adj_shad_shad G _ _ ha
    have hg_inj : ∀ i j, i ≠ j → g i ≠ g j := by
      intro i j hij heq
      have ha := hg_adj i j hij; rw [heq] at ha; exact G.loopless _ ha
    exact hfree ⟨g, hg_inj, hg_adj⟩

/-- Theorem 1.2a: `χ(μ(G)) ≤ χ(G) + 1`. -/
theorem mycielski_colorable_succ {n k : Nat} (G : FinGraph n)
    (hcol : Colorable G k) : Colorable (mycielski G) (k + 1) := by
  rcases hcol with ⟨c, hc⟩
  let c' : Fin (2 * n + 1) → Fin (k + 1) := fun x =>
    if hx : x.val < n then ⟨(c ⟨x.val, hx⟩).val, by omega⟩
    else if hx2 : x.val < 2 * n then ⟨(c ⟨x.val - n, by omega⟩).val, by omega⟩
    else ⟨k, by omega⟩
  refine ⟨c', ?_⟩
  intro x y hxy
  simp only [mycielski, mycielskiAdj] at hxy
  dsimp only [c']
  by_cases hx : x.val < n
  · by_cases hy : y.val < n
    · simp [hx, hy] at hxy ⊢
      intro h; exact hc _ _ hxy (Fin.ext h)
    · by_cases hy2 : y.val < 2 * n
      · simp [hx, hy, hy2] at hxy ⊢
        intro h; exact hc _ _ hxy (Fin.ext h)
      · simp [hx, hy, hy2] at hxy
  · by_cases hx2 : x.val < 2 * n
    · by_cases hy : y.val < n
      · simp [hx, hx2, hy] at hxy ⊢
        intro h; exact hc _ _ hxy (Fin.ext h)
      · by_cases hy2 : y.val < 2 * n
        · simp [hx, hx2, hy, hy2] at hxy
        · simp [hx, hx2, hy, hy2] at hxy ⊢
          have hlt := (c ⟨x.val - n, by omega⟩).isLt; omega
    · by_cases hy : y.val < n
      · simp [hx, hx2, hy] at hxy
      · by_cases hy2 : y.val < 2 * n
        · simp [hx, hx2, hy, hy2] at hxy ⊢
          have hlt := (c ⟨y.val - n, by omega⟩).isLt; omega
        · simp [hx, hx2, hy, hy2] at hxy

/-- Theorem 1.2b: `χ(μ(G)) ≥ χ(G) + 1`. -/
theorem mycielski_not_colorable {n k : Nat} (G : FinGraph n)
    (hnot : ¬ Colorable G k) : ¬ Colorable (mycielski G) (k + 1) := by
  intro ⟨c, hc⟩
  let cw := c (apexV n)
  have hu_ne : ∀ v : Fin n, c (shadV v) ≠ cw :=
    fun v => hc (shadV v) (apexV n) (adj_shad_apex G v)
  let c0 : Fin n → Fin (k + 1) := fun v =>
    if c (origV v) = cw then c (shadV v) else c (origV v)
  have hc0_ne : ∀ v : Fin n, c0 v ≠ cw := by
    intro v; dsimp only [c0]; split; exact hu_ne v; assumption
  let c' : Fin n → Fin k := fun v => dropIdx cw (c0 v) (hc0_ne v)
  apply hnot
  refine ⟨c', ?_⟩
  intro x y hxy heq
  have h0eq : c0 x = c0 y := dropIdx_inj cw _ _ (hc0_ne x) (hc0_ne y) heq
  dsimp only [c0] at h0eq
  by_cases hx : c (origV x) = cw
  · by_cases hy : c (origV y) = cw
    · exact hc (origV x) (origV y) ((adj_orig_orig G x y).mpr hxy) (hx.trans hy.symm)
    · simp [hx, hy] at h0eq
      exact hc (shadV x) (origV y) ((adj_shad_orig G x y).mpr hxy) h0eq
  · by_cases hy : c (origV y) = cw
    · simp [hx, hy] at h0eq
      exact hc (origV x) (shadV y) ((adj_orig_shad G x y).mpr hxy) h0eq
    · simp [hx, hy] at h0eq
      exact hc (origV x) (origV y) ((adj_orig_orig G x y).mpr hxy) h0eq

/-- Theorem 1.3a: If `G` has a `k`-cochromatic partition with an independent set, then `μ(G)`
    has a `(k + 1)`-cochromatic partition with an independent set. -/
theorem mycielski_cochromatic_succ_of_indep {n k : Nat} (G : FinGraph n)
    (h : HasCochromaticWithIndep G k) : HasCochromaticWithIndep (mycielski G) (k + 1) := by
  rcases h with ⟨c, isClq, ⟨j0, hj0⟩, hpart⟩
  let c' : Fin (2 * n + 1) → Fin (k + 1) := fun x =>
    if hx : x.val < n then ⟨(c ⟨x.val, hx⟩).val, by omega⟩
    else if hx2 : x.val < 2 * n then ⟨k, by omega⟩
    else ⟨j0.val, by omega⟩
  let isClq' : Fin (k + 1) → Bool := fun j =>
    if hj : j.val < k then isClq ⟨j.val, hj⟩ else false
  refine ⟨c', isClq', ⟨⟨k, by omega⟩, by simp [isClq']⟩, ?_⟩
  intro x y hxy hceq
  by_cases hx : x.val < n
  · by_cases hy : y.val < n
    · have hcxy : c ⟨x.val, hx⟩ = c ⟨y.val, hy⟩ := by
        dsimp only [c'] at hceq; simp [hx, hy] at hceq; exact Fin.ext hceq
      have hne : (⟨x.val, hx⟩ : Fin n) ≠ ⟨y.val, hy⟩ := fun h => hxy (Fin.ext (by injection h))
      have hp := hpart _ _ hne hcxy
      have hclq : isClq' (c' x) = isClq (c ⟨x.val, hx⟩) := by
        dsimp only [c', isClq']; simp [hx, (c ⟨x.val, hx⟩).isLt]
      rw [hclq]
      show (if isClq (c ⟨x.val, hx⟩) then mycielskiAdj G x y else ¬ mycielskiAdj G x y)
      unfold mycielskiAdj; simp [hx, hy]; exact hp
    · by_cases hy2 : y.val < 2 * n
      · exfalso; dsimp only [c'] at hceq; simp [hx, hy, hy2] at hceq
        have := (c ⟨x.val, hx⟩).isLt; omega
      · have hclq : isClq' (c' x) = false := by
          rw [hceq]; dsimp only [c', isClq']; simp [hy, hy2, j0.isLt, hj0]
        rw [hclq]; simp only [Bool.false_eq_true, ↓reduceIte]
        show ¬ mycielskiAdj G x y; unfold mycielskiAdj; simp [hx, hy, hy2]
  · by_cases hx2 : x.val < 2 * n
    · by_cases hy : y.val < n
      · exfalso; dsimp only [c'] at hceq; simp [hx, hx2, hy] at hceq
        have := (c ⟨y.val, hy⟩).isLt; omega
      · by_cases hy2 : y.val < 2 * n
        · have hclq : isClq' (c' x) = false := by dsimp only [c', isClq']; simp [hx, hx2]
          rw [hclq]; simp only [Bool.false_eq_true, ↓reduceIte]
          show ¬ mycielskiAdj G x y; unfold mycielskiAdj; simp [hx, hx2, hy, hy2]
        · exfalso; dsimp only [c'] at hceq; simp [hx, hx2, hy, hy2] at hceq
          have := j0.isLt; omega
    · by_cases hy : y.val < n
      · have hclq : isClq' (c' x) = false := by
          dsimp only [c', isClq']; simp [hx, hx2, j0.isLt, hj0]
        rw [hclq]; simp only [Bool.false_eq_true, ↓reduceIte]
        show ¬ mycielskiAdj G x y; unfold mycielskiAdj; simp [hx, hx2, hy]
      · by_cases hy2 : y.val < 2 * n
        · exfalso; dsimp only [c'] at hceq; simp [hx, hx2, hy, hy2] at hceq
          have := j0.isLt; omega
        · exfalso; exact hxy (Fin.ext (by omega))

/-- Core reduction lemma (shared by both Theorem 1.3b and Theorem 1.4):
    Given a `(k + 1)`-cochromatic partition `(c, isClq)` of `μ(G)` with apex class `cw := c (apexV n)`:
    - If `isClq cw = true`, dropping `cw` gives a `k`-cochromatic partition of `G` using `isClq ∘ liftIdx cw`.
    - If `isClq cw = false`, recoloring `origV v` in class `cw` to `c (shadV v)` and dropping `cw`
      gives a `k`-cochromatic partition of `G` using `isClq ∘ liftIdx cw`. -/
theorem mycielski_recolor_partition {n k : Nat} (G : FinGraph n)
    (c : Fin (2 * n + 1) → Fin (k + 1)) (isClq : Fin (k + 1) → Bool)
    (hpart : IsCochromaticPartition (mycielski G) c isClq) :
    let cw := c (apexV n)
    let isClq' : Fin k → Bool := fun i => isClq (liftIdx cw i)
    ∃ c' : Fin n → Fin k, IsCochromaticPartition G c' isClq' ∧
      (isClq cw = true → ∀ v : Fin n, c (origV v) ≠ cw) ∧
      (isClq cw = false → ∀ v : Fin n, c (shadV v) ≠ cw) := by
  intro cw isClq'
  by_cases hclq : isClq cw = true
  · have hv_ne : ∀ v : Fin n, c (origV v) ≠ cw := by
      intro v heq
      have hp := hpart (origV v) (apexV n) (origV_ne_apex v) heq
      rw [heq, hclq] at hp; simp only [↓reduceIte] at hp
      exact adj_orig_apex G v hp
    let c' : Fin n → Fin k := fun v => dropIdx cw (c (origV v)) (hv_ne v)
    refine ⟨c', ?_, fun _ => hv_ne, fun hf => by rw [hclq] at hf; cases hf⟩
    intro x y hxy hceq
    have hcxy := dropIdx_inj cw _ _ (hv_ne x) (hv_ne y) hceq
    have hp := hpart (origV x) (origV y) (fun h => hxy (origV_inj h)) hcxy
    have hclq_eq : isClq' (c' x) = isClq (c (origV x)) := by
      dsimp only [c', isClq']; rw [liftIdx_dropIdx]
    rw [hclq_eq]
    by_cases ht : isClq (c (origV x)) = true
    · simp [ht] at hp ⊢; exact (adj_orig_orig G x y).mp hp
    · simp [ht] at hp ⊢; intro h; exact hp ((adj_orig_orig G x y).mpr h)
  · have hclq_f : isClq cw = false := Bool.eq_false_iff.mpr hclq
    have hu_ne : ∀ v : Fin n, c (shadV v) ≠ cw := by
      intro v heq
      have hp := hpart (shadV v) (apexV n) (shadV_ne_apex v) heq
      rw [heq, hclq_f] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
      exact hp (adj_shad_apex G v)
    let c0 : Fin n → Fin (k + 1) := fun v =>
      if c (origV v) = cw then c (shadV v) else c (origV v)
    have hc0_ne : ∀ v : Fin n, c0 v ≠ cw := by
      intro v; dsimp only [c0]; split; exact hu_ne v; assumption
    let c' : Fin n → Fin k := fun v => dropIdx cw (c0 v) (hc0_ne v)
    refine ⟨c', ?_, (fun ht => by rw [hclq_f] at ht; cases ht), fun _ => hu_ne⟩
    intro x y hxy hceq
    have h0eq := dropIdx_inj cw _ _ (hc0_ne x) (hc0_ne y) hceq
    have hclq_eq : isClq' (c' x) = isClq (c0 x) := by
      dsimp only [c', isClq']; rw [liftIdx_dropIdx]
    rw [hclq_eq]; dsimp only [c0] at h0eq ⊢
    by_cases hx : c (origV x) = cw
    · by_cases hy : c (origV y) = cw
      · simp [hx, hy] at h0eq ⊢
        have hpu := hpart (shadV x) (shadV y) (fun h => hxy (shadV_inj h)) h0eq
        have his_f : isClq (c (shadV x)) = false := by
          by_cases ht : isClq (c (shadV x)) = true
          · simp [ht] at hpu; exact False.elim (adj_shad_shad G x y hpu)
          · exact Bool.eq_false_iff.mpr ht
        rw [his_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hpxy := hpart (origV x) (origV y) (fun h => hxy (origV_inj h)) (hx.trans hy.symm)
        rw [hx, hclq_f] at hpxy; simp only [Bool.false_eq_true, ↓reduceIte] at hpxy
        intro hadj; exact hpxy ((adj_orig_orig G x y).mpr hadj)
      · simp [hx, hy] at h0eq ⊢
        have hp := hpart (shadV x) (origV y) (shadV_ne_origV x y) h0eq
        by_cases ht : isClq (c (shadV x)) = true
        · simp [ht] at hp ⊢; exact (adj_shad_orig G x y).mp hp
        · simp [ht] at hp ⊢; intro h; exact hp ((adj_shad_orig G x y).mpr h)
    · by_cases hy : c (origV y) = cw
      · simp [hx, hy] at h0eq ⊢
        have hp := hpart (origV x) (shadV y) (origV_ne_shadV x y) h0eq
        by_cases ht : isClq (c (origV x)) = true
        · simp [ht] at hp ⊢; exact (adj_orig_shad G x y).mp hp
        · simp [ht] at hp ⊢; intro h; exact hp ((adj_orig_shad G x y).mpr h)
      · simp [hx, hy] at h0eq ⊢
        have hp := hpart (origV x) (origV y) (fun h => hxy (origV_inj h)) h0eq
        by_cases ht : isClq (c (origV x)) = true
        · simp [ht] at hp ⊢; exact (adj_orig_orig G x y).mp hp
        · simp [ht] at hp ⊢; intro h; exact hp ((adj_orig_orig G x y).mpr h)

/-- Theorem 1.3b: `ζ(μ(G)) ≥ ζ(G) + 1` unconditionally for every finite graph `G`! -/
theorem mycielski_cochromatic_down {n k : Nat} (G : FinGraph n)
    (h : Cochromatic (mycielski G) (k + 1)) : Cochromatic G k := by
  rcases h with ⟨c, isClq, hpart⟩
  rcases mycielski_recolor_partition G c isClq hpart with ⟨c', hpart', _, _⟩
  exact ⟨c', fun i => isClq (liftIdx (c (apexV n)) i), hpart'⟩

theorem mycielski_not_cochromatic {n k : Nat} (G : FinGraph n)
    (h : ¬ Cochromatic G k) : ¬ Cochromatic (mycielski G) (k + 1) :=
  fun hμ => h (mycielski_cochromatic_down G hμ)

/-- Pigeonhole principle: an injection `Fin a → Fin b` implies `a ≤ b`. -/
theorem fin_card_le_of_inj {a b : Nat} (f : Fin a → Fin b)
    (hinj : ∀ x y, f x = f y → x = y) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
    cases b with
    | zero => exact Fin.elim0 (f ⟨0, by omega⟩)
    | succ b =>
      let last : Fin (a + 1) := ⟨a, by omega⟩
      let g : Fin a → Fin b := fun i =>
        dropIdx (f last) (f ⟨i.val, by omega⟩) (fun heq => by
          have h := hinj ⟨i.val, by omega⟩ last heq
          have hv := congrArg Fin.val h; simp [last] at hv; omega)
      have hginj : ∀ x y, g x = g y → x = y := by
        intro x y heq
        have h1 := dropIdx_inj (f last) _ _ _ _ heq
        have h2 := hinj _ _ h1
        have hv := congrArg Fin.val h2; simp at hv; exact Fin.ext hv
      exact Nat.succ_le_succ (ih g hginj)

/-- If every fiber of `f : Fin a → Fin b` has size `≥ 2`, then `2 * b ≤ a`. -/
theorem two_mul_le_of_fiber_ge_two {a b : Nat} (f : Fin a → Fin b)
    (hfiber : ∀ j : Fin b, ∃ x y : Fin a, x ≠ y ∧ f x = j ∧ f y = j) : 2 * b ≤ a := by
  have hex : ∀ j : Fin b, ∃ p : Fin a × Fin a, p.1 ≠ p.2 ∧ f p.1 = j ∧ f p.2 = j := by
    intro j; rcases hfiber j with ⟨x, y, hxy, hx, hy⟩; exact ⟨(x, y), hxy, hx, hy⟩
  let pick : Fin b → Fin a × Fin a := fun j => Classical.choose (hex j)
  have hpick : ∀ j, (pick j).1 ≠ (pick j).2 ∧ f (pick j).1 = j ∧ f (pick j).2 = j :=
    fun j => Classical.choose_spec (hex j)
  let emb : Fin (2 * b) → Fin a := fun idx =>
    if h : idx.val < b then (pick ⟨idx.val, h⟩).1 else (pick ⟨idx.val - b, by omega⟩).2
  apply fin_card_le_of_inj emb
  intro x y heq
  dsimp only [emb] at heq
  by_cases hx : x.val < b
  · by_cases hy : y.val < b
    · simp [hx, hy] at heq
      have hf := congrArg f heq
      rw [(hpick ⟨x.val, hx⟩).2.1, (hpick ⟨y.val, hy⟩).2.1] at hf
      have hv := congrArg Fin.val hf; simp at hv; exact Fin.ext hv
    · simp [hx, hy] at heq
      have hf := congrArg f heq
      rw [(hpick ⟨x.val, hx⟩).2.1, (hpick ⟨y.val - b, by omega⟩).2.2] at hf
      rw [hf] at heq
      exact False.elim ((hpick ⟨y.val - b, by omega⟩).1 heq)
  · by_cases hy : y.val < b
    · simp [hx, hy] at heq
      have hf := congrArg f heq
      rw [(hpick ⟨x.val - b, by omega⟩).2.2, (hpick ⟨y.val, hy⟩).2.1] at hf
      rw [← hf] at heq
      exact False.elim ((hpick ⟨x.val - b, by omega⟩).1 heq.symm)
    · simp [hx, hy] at heq
      have hf := congrArg f heq
      rw [(hpick ⟨x.val - b, by omega⟩).2.2, (hpick ⟨y.val - b, by omega⟩).2.2] at hf
      have hv := congrArg Fin.val hf; simp at hv; exact Fin.ext (by omega)

theorem every_class_ge_two_of_no_indep {n k : Nat} (G : FinGraph n)
    (hno : ¬ HasCochromaticWithIndep G k)
    (c : Fin n → Fin k) (isClq : Fin k → Bool) (hpart : IsCochromaticPartition G c isClq) :
    (∀ j, isClq j = true) ∧ (∀ j, ∃ x y : Fin n, x ≠ y ∧ c x = j ∧ c y = j) := by
  have hall_clq : ∀ j, isClq j = true := by
    intro j
    by_cases ht : isClq j = true
    · exact ht
    · exfalso; exact hno ⟨c, isClq, ⟨j, Bool.eq_false_iff.mpr ht⟩, hpart⟩
  refine ⟨hall_clq, ?_⟩
  intro j
  exact Classical.byContradiction fun hlt2 => hno (by
    let isClq' : Fin k → Bool := fun i => if i = j then false else isClq i
    refine ⟨c, isClq', ⟨j, by simp [isClq']⟩, ?_⟩
    intro u v huv hceq
    by_cases hcj : c u = j
    · exfalso; exact hlt2 ⟨u, v, huv, hcj, hceq.symm.trans hcj⟩
    · have hp := hpart u v huv hceq
      dsimp only [isClq']; simp [hcj]; exact hp)

/-- Theorem 1.4 (Exact Dichotomy — Second Branch):
    If `k ≥ 1` and `G` admits NO `k`-cochromatic partition with an independent set,
    then `ζ(μ(G)) ≥ k + 2` (i.e., `¬ Cochromatic (mycielski G) (k + 1)`)! -/
theorem mycielski_not_cochromatic_succ_of_no_indep {n k : Nat} (G : FinGraph n) (hk : k ≥ 1)
    (hno : ¬ HasCochromaticWithIndep G k) : ¬ Cochromatic (mycielski G) (k + 1) := by
  intro ⟨c, isClq, hpart⟩
  let cw := c (apexV n)
  let isClq' : Fin k → Bool := fun i => isClq (liftIdx cw i)
  rcases mycielski_recolor_partition G c isClq hpart with ⟨c', hpart', hv_ne_of_clq, hu_ne_of_ind⟩
  have ⟨hall_clq', hfiber'⟩ := every_class_ge_two_of_no_indep G hno c' isClq' hpart'
  have h2k_le : 2 * k ≤ n := two_mul_le_of_fiber_ge_two c' hfiber'
  by_cases hclq : isClq cw = true
  · -- Case A: w is in clique class cw -> ALL k + 1 classes of μ(G) are cliques!
    have hv_ne := hv_ne_of_clq hclq
    have hall_clq : ∀ j : Fin (k + 1), isClq j = true := by
      intro j
      by_cases hj : j = cw
      · rw [hj]; exact hclq
      · have h1 := hall_clq' (dropIdx cw j hj)
        dsimp only [isClq'] at h1; rw [liftIdx_dropIdx] at h1; exact h1
    have hu_inj : ∀ x y : Fin n, c (shadV x) = c (shadV y) → x = y := by
      intro x y heq
      exact Classical.byContradiction fun hne => by
        have hp := hpart (shadV x) (shadV y) (fun h => hne (shadV_inj h)) heq
        rw [hall_clq _] at hp; simp only [↓reduceIte] at hp
        exact adj_shad_shad G x y hp
    have hn_le : n ≤ k + 1 := fin_card_le_of_inj (fun v : Fin n => c (shadV v)) hu_inj
    have hk1 : k = 1 := by omega
    have hn2 : n = 2 := by omega
    -- Remaining case k = 1, n = 2: one of u_0, u_1 lands in the unique non-cw class together with v_0, v_1!
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have hu_hits_v : ∃ v : Fin n, c (shadV v) = c (origV v) := by
      by_cases hu0 : c (shadV v0) = cw
      · have hu1_ne : c (shadV v1) ≠ cw := fun h => by
          have h01 := hu_inj v0 v1 (hu0.trans h.symm)
          have hv := congrArg Fin.val h01; simp [v0, v1] at hv
        refine ⟨v1, Fin.ext ?_⟩
        have h1v : (c (shadV v1)).val ≠ cw.val := fun h => hu1_ne (Fin.ext h)
        have h2v : (c (origV v1)).val ≠ cw.val := fun h => hv_ne v1 (Fin.ext h)
        have := (c (shadV v1)).isLt; have := (c (origV v1)).isLt; have := cw.isLt
        omega
      · refine ⟨v0, Fin.ext ?_⟩
        have h1v : (c (shadV v0)).val ≠ cw.val := fun h => hu0 (Fin.ext h)
        have h2v : (c (origV v0)).val ≠ cw.val := fun h => hv_ne v0 (Fin.ext h)
        have := (c (shadV v0)).isLt; have := (c (origV v0)).isLt; have := cw.isLt
        omega
    rcases hu_hits_v with ⟨v, hv⟩
    have hp := hpart (shadV v) (origV v) (shadV_ne_origV v v) hv
    rw [hall_clq _] at hp; simp only [↓reduceIte] at hp
    exact G.loopless v ((adj_shad_orig G v v).mp hp)
  · -- Case B: w is in independent class cw -> U embeds injectively into the k clique classes!
    have hu_ne := hu_ne_of_ind (Bool.eq_false_iff.mpr hclq)
    have hu_inj : ∀ x y : Fin n,
        dropIdx cw (c (shadV x)) (hu_ne x) = dropIdx cw (c (shadV y)) (hu_ne y) → x = y := by
      intro x y heq
      have hceq := dropIdx_inj cw _ _ (hu_ne x) (hu_ne y) heq
      exact Classical.byContradiction fun hne => by
        have hp := hpart (shadV x) (shadV y) (fun h => hne (shadV_inj h)) hceq
        have hclq_u : isClq (c (shadV x)) = true := by
          have h1 := hall_clq' (dropIdx cw (c (shadV x)) (hu_ne x))
          dsimp only [isClq'] at h1; rw [liftIdx_dropIdx] at h1; exact h1
        rw [hclq_u] at hp; simp only [↓reduceIte] at hp
        exact adj_shad_shad G x y hp
    have hn_le : n ≤ k := fin_card_le_of_inj
      (fun v : Fin n => dropIdx cw (c (shadV v)) (hu_ne v)) hu_inj
    omega

/-- Upper bound `ζ(μ(G)) ≤ ζ(G) + 2` unconditionally for every graph `G`. -/
theorem mycielski_cochromatic_plus2 {n k : Nat} (G : FinGraph n)
    (h : Cochromatic G k) : Cochromatic (mycielski G) (k + 2) := by
  rcases h with ⟨c, isClq, hpart⟩
  let c' : Fin (2 * n + 1) → Fin (k + 2) := fun x =>
    if hx : x.val < n then ⟨(c ⟨x.val, hx⟩).val, by omega⟩
    else if hx2 : x.val < 2 * n then ⟨k, by omega⟩
    else ⟨k + 1, by omega⟩
  let isClq' : Fin (k + 2) → Bool := fun j =>
    if hj : j.val < k then isClq ⟨j.val, hj⟩ else false
  refine ⟨c', isClq', ?_⟩
  intro x y hxy hceq
  by_cases hx : x.val < n
  · by_cases hy : y.val < n
    · have hcxy : c ⟨x.val, hx⟩ = c ⟨y.val, hy⟩ := by
        dsimp only [c'] at hceq; simp [hx, hy] at hceq; exact Fin.ext hceq
      have hp := hpart ⟨x.val, hx⟩ ⟨y.val, hy⟩ (fun h => hxy (Fin.ext (by injection h))) hcxy
      have hclq : isClq' (c' x) = isClq (c ⟨x.val, hx⟩) := by
        dsimp only [c', isClq']; simp [hx, (c ⟨x.val, hx⟩).isLt]
      rw [hclq]; show (if isClq _ then mycielskiAdj G x y else ¬ mycielskiAdj G x y)
      unfold mycielskiAdj; simp [hx, hy]; exact hp
    · exfalso; dsimp only [c'] at hceq
      by_cases hy2 : y.val < 2 * n <;> simp [hx, hy, hy2] at hceq
      · have := (c ⟨x.val, hx⟩).isLt; omega
      · have := (c ⟨x.val, hx⟩).isLt; omega
  · by_cases hx2 : x.val < 2 * n
    · by_cases hy : y.val < n
      · exfalso; dsimp only [c'] at hceq; simp [hx, hx2, hy] at hceq
        have := (c ⟨y.val, hy⟩).isLt; omega
      · by_cases hy2 : y.val < 2 * n
        · have hclq : isClq' (c' x) = false := by dsimp only [c', isClq']; simp [hx, hx2]
          rw [hclq]; simp only [Bool.false_eq_true, ↓reduceIte]
          show ¬ mycielskiAdj G x y; unfold mycielskiAdj; simp [hx, hx2, hy, hy2]
        · exfalso; dsimp only [c'] at hceq; simp [hx, hx2, hy, hy2] at hceq
    · by_cases hy : y.val < n
      · exfalso; dsimp only [c'] at hceq; simp [hx, hx2, hy] at hceq
        have := (c ⟨y.val, hy⟩).isLt; omega
      · by_cases hy2 : y.val < 2 * n
        · exfalso; dsimp only [c'] at hceq; simp [hx, hx2, hy, hy2] at hceq
        · exfalso; exact hxy (Fin.ext (by omega))

/-! ## Section 2: Iterated Mycielskian Gap Persistence -/

def iterSize : Nat → Nat → Nat
  | 0, n => n
  | m + 1, n => 2 * iterSize m n + 1

def iterMycielski {n : Nat} : (m : Nat) → FinGraph n → FinGraph (iterSize m n)
  | 0, G => G
  | m + 1, G => mycielski (iterMycielski m G)

/-- General Persistence Theorem: any `K_r`-free graph (`r ≥ 3`) with `ζ(G) = k0 + 1` (attained
    with at least one independent set) and `χ(G) = k0 + 1 + d` generates `μ^m(G)` (`m ≥ 0`)
    with `ω < r`, `ζ = k0 + 1 + m`, and `χ = k0 + 1 + m + d`! -/
theorem iterMycielski_persists {n r k0 d : Nat} (G : FinGraph n) (hr : r ≥ 3)
    (hfree : CliqueFree G r)
    (hz_up : HasCochromaticWithIndep G (k0 + 1))
    (hz_lo : ¬ Cochromatic G k0)
    (hc_up : Colorable G (k0 + 1 + d))
    (hc_lo : ¬ Colorable G (k0 + d)) :
    ∀ m : Nat,
      CliqueFree (iterMycielski m G) r ∧
      HasCochromaticWithIndep (iterMycielski m G) (k0 + 1 + m) ∧
      ¬ Cochromatic (iterMycielski m G) (k0 + m) ∧
      Colorable (iterMycielski m G) (k0 + 1 + m + d) ∧
      ¬ Colorable (iterMycielski m G) (k0 + m + d) := by
  intro m
  induction m with
  | zero => exact ⟨hfree, hz_up, hz_lo, hc_up, hc_lo⟩
  | succ m ih =>
    rcases ih with ⟨ih_f, ih_zu, ih_zl, ih_cu, ih_cl⟩
    refine ⟨mycielski_cliqueFree _ hr ih_f, ?_, ?_, ?_, ?_⟩
    · have h1 := mycielski_cochromatic_succ_of_indep _ ih_zu
      have heq : k0 + 1 + m + 1 = k0 + 1 + (m + 1) := by omega
      rw [← heq]; exact h1
    · have h1 := mycielski_not_cochromatic _ ih_zl
      have heq : k0 + m + 1 = k0 + (m + 1) := by omega
      rw [← heq]; exact h1
    · have h1 := mycielski_colorable_succ _ ih_cu
      have heq : k0 + 1 + m + d + 1 = k0 + 1 + (m + 1) + d := by omega
      rw [← heq]; exact h1
    · have h1 := mycielski_not_colorable _ ih_cl
      have heq : k0 + m + d + 1 = k0 + (m + 1) + d := by omega
      rw [← heq]; exact h1

/-! ## Section 3: 19-Vertex Minimal Steiner Witness `G4min` (and Infinite Family `G4Blowup`) -/

def c5Adj (a b : Nat) : Bool :=
  (a + 1) % 5 == b || (b + 1) % 5 == a

def steinerHAdj (a b : Nat) : Bool :=
  if a < 5 && b < 5 then c5Adj a b
  else if 5 ≤ a && a < 10 && 5 ≤ b && b < 10 then c5Adj (a - 5) (b - 5)
  else if a < 5 && 5 ≤ b && b < 10 then true
  else if 5 ≤ a && a < 10 && b < 5 then true
  else if a == 10 && (b == 0 || b == 5) then true
  else if b == 10 && (a == 0 || a == 5) then true
  else false

def i1Neigh (idx u : Nat) : Bool :=
  match idx with
  | 0 => u < 5 || u == 10 || u == 5 || u == 7
  | 1 => u < 5 || u == 10 || u == 5 || u == 8
  | 2 => u < 5 || u == 10 || u == 6 || u == 8
  | 3 => u < 5 || u == 10 || u == 7 || u == 9
  | 4 => (5 ≤ u && u < 10) || u == 10 || u == 0 || u == 2
  | 5 => (5 ≤ u && u < 10) || u == 10 || u == 0 || u == 3
  | 6 => (5 ≤ u && u < 10) || u == 10 || u == 1 || u == 3
  | 7 => (5 ≤ u && u < 10) || u == 10 || u == 2 || u == 4
  | _ => u < 5 || u == 10 || u == 5 || u == 7

def g4BlowupAdj (a b : Nat) : Bool :=
  if a < 11 && b < 11 then steinerHAdj a b
  else if a < 11 && 11 ≤ b then i1Neigh (b - 11) a
  else if 11 ≤ a && b < 11 then i1Neigh (a - 11) b
  else false

theorem i1Neigh_mod (idx u : Nat) : i1Neigh idx u = i1Neigh (if idx < 8 then idx else 0) u := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

/-- Pure-kernel finite verification on `Fin 11` / `Fin 8` / `Fin 5` (no `native_decide`!). -/
theorem steinerHAdj_symm_fin : ∀ a b : Fin 11, steinerHAdj a.val b.val = steinerHAdj b.val a.val := by
  decide

theorem steinerHAdj_irrefl_fin : ∀ a : Fin 11, steinerHAdj a.val a.val = false := by
  decide

theorem c5_no_k3_fin :
    ∀ a b c : Fin 5, c5Adj a.val b.val = true → c5Adj a.val c.val = true →
      c5Adj b.val c.val = true → False := by decide

theorem steinerH_no_k3_c1_fin :
    ∀ a b c : Fin 5, steinerHAdj a.val b.val = true → steinerHAdj a.val c.val = true →
      steinerHAdj b.val c.val = true → False := by decide

theorem steinerH_no_k3_c2_fin :
    ∀ a b c : Fin 5, steinerHAdj (a.val + 5) (b.val + 5) = true →
      steinerHAdj (a.val + 5) (c.val + 5) = true →
      steinerHAdj (b.val + 5) (c.val + 5) = true → False := by decide

theorem steinerH_no_k4_with_10_fin :
    ∀ a b c : Fin 11, a ≠ b → a ≠ c → b ≠ c →
      steinerHAdj 10 a.val = true → steinerHAdj 10 b.val = true →
      steinerHAdj 10 c.val = true → False := by decide

theorem i1Neigh_c2_indep_fin :
    ∀ idx : Fin 4, ∀ a b : Fin 5,
      i1Neigh idx.val (a.val + 5) = true → i1Neigh idx.val (b.val + 5) = true →
      steinerHAdj (a.val + 5) (b.val + 5) = true → False := by decide

theorem i1Neigh_c1_indep_fin :
    ∀ idx : Fin 4, ∀ a b : Fin 5,
      i1Neigh (idx.val + 4) a.val = true → i1Neigh (idx.val + 4) b.val = true →
      steinerHAdj a.val b.val = true → False := by decide

theorem steinerH_no_k5_fin :
    ∀ a b c d e : Fin 11,
      steinerHAdj a.val b.val = true → steinerHAdj a.val c.val = true →
      steinerHAdj a.val d.val = true → steinerHAdj a.val e.val = true →
      steinerHAdj b.val c.val = true → steinerHAdj b.val d.val = true →
      steinerHAdj b.val e.val = true → steinerHAdj c.val d.val = true →
      steinerHAdj c.val e.val = true → steinerHAdj d.val e.val = true → False := by
  intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
  have hne : ∀ x y : Fin 11, steinerHAdj x.val y.val = true → x ≠ y := by
    intro x y hxy heq; subst heq; rw [steinerHAdj_irrefl_fin x] at hxy; cases hxy
  have hsym : ∀ x y : Fin 11, steinerHAdj x.val y.val = true → steinerHAdj y.val x.val = true := by
    intro x y h; rw [steinerHAdj_symm_fin y x]; exact h
  have hne10 : ∀ x : Fin 11, x.val = 10 →
      ∀ y z w : Fin 11, steinerHAdj x.val y.val = true → steinerHAdj x.val z.val = true →
        steinerHAdj x.val w.val = true → steinerHAdj y.val z.val = true →
        steinerHAdj y.val w.val = true → steinerHAdj z.val w.val = true → False := by
    intro x hx y z w hxy hxz hxw hyz hyw hzw
    rw [hx] at hxy hxz hxw
    exact steinerH_no_k4_with_10_fin y z w (hne _ _ hyz) (hne _ _ hyw) (hne _ _ hzw) hxy hxz hxw
  have ha10 : a.val < 10 := by
    have := a.isLt
    exact Classical.byContradiction fun h => hne10 a (by omega) b c d hab hac had hbc hbd hcd
  have hb10 : b.val < 10 := by
    have := b.isLt
    exact Classical.byContradiction fun h => hne10 b (by omega) a c d (hsym _ _ hab) hbc hbd hac had hcd
  have hc10 : c.val < 10 := by
    have := c.isLt
    exact Classical.byContradiction fun h => hne10 c (by omega) a b d (hsym _ _ hac) (hsym _ _ hbc) hcd hab had hbd
  have hd10 : d.val < 10 := by
    have := d.isLt
    exact Classical.byContradiction fun h => hne10 d (by omega) a b c (hsym _ _ had) (hsym _ _ hbd) (hsym _ _ hcd) hab hac hbc
  have he10 : e.val < 10 := by
    have := e.isLt
    exact Classical.byContradiction fun h => hne10 e (by omega) a b c (hsym _ _ hae) (hsym _ _ hbe) (hsym _ _ hce) hab hac hbc
  have hc1 : ∀ x y z : Fin 11, x.val < 5 → y.val < 5 → z.val < 5 →
      steinerHAdj x.val y.val = true → steinerHAdj x.val z.val = true →
      steinerHAdj y.val z.val = true → False :=
    fun x y z hx hy hz h1 h2 h3 => steinerH_no_k3_c1_fin ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val, hz⟩ h1 h2 h3
  have hc2 : ∀ x y z : Fin 11, ¬ (x.val < 5) → x.val < 10 → ¬ (y.val < 5) → y.val < 10 →
      ¬ (z.val < 5) → z.val < 10 →
      steinerHAdj x.val y.val = true → steinerHAdj x.val z.val = true →
      steinerHAdj y.val z.val = true → False := by
    intro x y z hx1 hx2 hy1 hy2 hz1 hz2 h1 h2 h3
    have ex : x.val - 5 + 5 = x.val := by omega
    have ey : y.val - 5 + 5 = y.val := by omega
    have ez : z.val - 5 + 5 = z.val := by omega
    exact steinerH_no_k3_c2_fin ⟨x.val - 5, by omega⟩ ⟨y.val - 5, by omega⟩ ⟨z.val - 5, by omega⟩
      (by simp only [ex, ey]; exact h1)
      (by simp only [ex, ez]; exact h2)
      (by simp only [ey, ez]; exact h3)
  by_cases ha5 : a.val < 5 <;> by_cases hb5 : b.val < 5 <;> by_cases hc5 : c.val < 5 <;>
  by_cases hd5 : d.val < 5 <;> by_cases he5 : e.val < 5
  all_goals first
    | exact hc1 a b c ha5 hb5 hc5 hab hac hbc
    | exact hc1 a b d ha5 hb5 hd5 hab had hbd
    | exact hc1 a b e ha5 hb5 he5 hab hae hbe
    | exact hc1 a c d ha5 hc5 hd5 hac had hcd
    | exact hc1 a c e ha5 hc5 he5 hac hae hce
    | exact hc1 a d e ha5 hd5 he5 had hae hde
    | exact hc1 b c d hb5 hc5 hd5 hbc hbd hcd
    | exact hc1 b c e hb5 hc5 he5 hbc hbe hce
    | exact hc1 b d e hb5 hd5 he5 hbd hbe hde
    | exact hc1 c d e hc5 hd5 he5 hcd hce hde
    | exact hc2 a b c ha5 ha10 hb5 hb10 hc5 hc10 hab hac hbc
    | exact hc2 a b d ha5 ha10 hb5 hb10 hd5 hd10 hab had hbd
    | exact hc2 a b e ha5 ha10 hb5 hb10 he5 he10 hab hae hbe
    | exact hc2 a c d ha5 ha10 hc5 hc10 hd5 hd10 hac had hcd
    | exact hc2 a c e ha5 ha10 hc5 hc10 he5 he10 hac hae hce
    | exact hc2 a d e ha5 ha10 hd5 hd10 he5 he10 had hae hde
    | exact hc2 b c d hb5 hb10 hc5 hc10 hd5 hd10 hbc hbd hcd
    | exact hc2 b c e hb5 hb10 hc5 hc10 he5 he10 hbc hbe hce
    | exact hc2 b d e hb5 hb10 hd5 hd10 he5 he10 hbd hbe hde
    | exact hc2 c d e hc5 hc10 hd5 hd10 he5 he10 hcd hce hde

theorem i1Neigh_no_k4_fin :
    ∀ idx : Fin 8, ∀ a b c d : Fin 11,
      i1Neigh idx.val a.val = true → i1Neigh idx.val b.val = true →
      i1Neigh idx.val c.val = true → i1Neigh idx.val d.val = true →
      steinerHAdj a.val b.val = true → steinerHAdj a.val c.val = true →
      steinerHAdj a.val d.val = true → steinerHAdj b.val c.val = true →
      steinerHAdj b.val d.val = true → steinerHAdj c.val d.val = true → False := by
  intro idx a b c d h1 h2 h3 h4 hab hac had hbc hbd hcd
  have hne : ∀ x y : Fin 11, steinerHAdj x.val y.val = true → x ≠ y := by
    intro x y hxy heq; subst heq; rw [steinerHAdj_irrefl_fin x] at hxy; cases hxy
  have hsym : ∀ x y : Fin 11, steinerHAdj x.val y.val = true → steinerHAdj y.val x.val = true := by
    intro x y h; rw [steinerHAdj_symm_fin y x]; exact h
  have hne10 : ∀ x : Fin 11, x.val = 10 →
      ∀ y z w : Fin 11, steinerHAdj x.val y.val = true → steinerHAdj x.val z.val = true →
        steinerHAdj x.val w.val = true → steinerHAdj y.val z.val = true →
        steinerHAdj y.val w.val = true → steinerHAdj z.val w.val = true → False := by
    intro x hx y z w hxy hxz hxw hyz hyw hzw
    rw [hx] at hxy hxz hxw
    exact steinerH_no_k4_with_10_fin y z w (hne _ _ hyz) (hne _ _ hyw) (hne _ _ hzw) hxy hxz hxw
  have ha10 : a.val < 10 := by
    have := a.isLt
    exact Classical.byContradiction fun h => hne10 a (by omega) b c d hab hac had hbc hbd hcd
  have hb10 : b.val < 10 := by
    have := b.isLt
    exact Classical.byContradiction fun h => hne10 b (by omega) a c d (hsym _ _ hab) hbc hbd hac had hcd
  have hc10 : c.val < 10 := by
    have := c.isLt
    exact Classical.byContradiction fun h => hne10 c (by omega) a b d (hsym _ _ hac) (hsym _ _ hbc) hcd hab had hbd
  have hd10 : d.val < 10 := by
    have := d.isLt
    exact Classical.byContradiction fun h => hne10 d (by omega) a b c (hsym _ _ had) (hsym _ _ hbd) (hsym _ _ hcd) hab hac hbc
  have hc1 : ∀ x y z : Fin 11, x.val < 5 → y.val < 5 → z.val < 5 →
      steinerHAdj x.val y.val = true → steinerHAdj x.val z.val = true →
      steinerHAdj y.val z.val = true → False :=
    fun x y z hx hy hz p1 p2 p3 => steinerH_no_k3_c1_fin ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val, hz⟩ p1 p2 p3
  have hc2 : ∀ x y z : Fin 11, ¬ (x.val < 5) → x.val < 10 → ¬ (y.val < 5) → y.val < 10 →
      ¬ (z.val < 5) → z.val < 10 →
      steinerHAdj x.val y.val = true → steinerHAdj x.val z.val = true →
      steinerHAdj y.val z.val = true → False := by
    intro x y z hx1 hx2 hy1 hy2 hz1 hz2 p1 p2 p3
    have ex : x.val - 5 + 5 = x.val := by omega
    have ey : y.val - 5 + 5 = y.val := by omega
    have ez : z.val - 5 + 5 = z.val := by omega
    exact steinerH_no_k3_c2_fin ⟨x.val - 5, by omega⟩ ⟨y.val - 5, by omega⟩ ⟨z.val - 5, by omega⟩
      (by simp only [ex, ey]; exact p1)
      (by simp only [ex, ez]; exact p2)
      (by simp only [ey, ez]; exact p3)
  have hno_c2_e : idx.val < 4 → ∀ x y : Fin 11, ¬ (x.val < 5) → x.val < 10 → ¬ (y.val < 5) → y.val < 10 →
      i1Neigh idx.val x.val = true → i1Neigh idx.val y.val = true → steinerHAdj x.val y.val = true → False := by
    intro hidx x y hx1 hx2 hy1 hy2 hix hiy hxy
    have ex : x.val - 5 + 5 = x.val := by omega
    have ey : y.val - 5 + 5 = y.val := by omega
    exact i1Neigh_c2_indep_fin ⟨idx.val, hidx⟩ ⟨x.val - 5, by omega⟩ ⟨y.val - 5, by omega⟩
      (by simp only [ex]; exact hix)
      (by simp only [ey]; exact hiy)
      (by simp only [ex, ey]; exact hxy)
  have hno_c1_e : ¬ (idx.val < 4) → ∀ x y : Fin 11, x.val < 5 → y.val < 5 →
      i1Neigh idx.val x.val = true → i1Neigh idx.val y.val = true → steinerHAdj x.val y.val = true → False := by
    intro hidx x y hx hy hix hiy hxy
    have ei : idx.val - 4 + 4 = idx.val := by omega
    exact i1Neigh_c1_indep_fin ⟨idx.val - 4, by have := idx.isLt; omega⟩ ⟨x.val, hx⟩ ⟨y.val, hy⟩
      (by simp only [ei]; exact hix)
      (by simp only [ei]; exact hiy) hxy
  by_cases ha5 : a.val < 5 <;> by_cases hb5 : b.val < 5 <;> by_cases hc5 : c.val < 5 <;> by_cases hd5 : d.val < 5
  all_goals first
    | exact hc1 a b c ha5 hb5 hc5 hab hac hbc
    | exact hc1 a b d ha5 hb5 hd5 hab had hbd
    | exact hc1 a c d ha5 hc5 hd5 hac had hcd
    | exact hc1 b c d hb5 hc5 hd5 hbc hbd hcd
    | exact hc2 a b c ha5 ha10 hb5 hb10 hc5 hc10 hab hac hbc
    | exact hc2 a b d ha5 ha10 hb5 hb10 hd5 hd10 hab had hbd
    | exact hc2 a c d ha5 ha10 hc5 hc10 hd5 hd10 hac had hcd
    | exact hc2 b c d hb5 hb10 hc5 hc10 hd5 hd10 hbc hbd hcd
    | (by_cases hidx : idx.val < 4
       · first
         | exact hno_c2_e hidx a b ha5 ha10 hb5 hb10 h1 h2 hab
         | exact hno_c2_e hidx a c ha5 ha10 hc5 hc10 h1 h3 hac
         | exact hno_c2_e hidx a d ha5 ha10 hd5 hd10 h1 h4 had
         | exact hno_c2_e hidx b c hb5 hb10 hc5 hc10 h2 h3 hbc
         | exact hno_c2_e hidx b d hb5 hb10 hd5 hd10 h2 h4 hbd
         | exact hno_c2_e hidx c d hc5 hc10 hd5 hd10 h3 h4 hcd
       · first
         | exact hno_c1_e hidx a b ha5 hb5 h1 h2 hab
         | exact hno_c1_e hidx a c ha5 hc5 h1 h3 hac
         | exact hno_c1_e hidx a d ha5 hd5 h1 h4 had
         | exact hno_c1_e hidx b c hb5 hc5 h2 h3 hbc
         | exact hno_c1_e hidx b d hb5 hd5 h2 h4 hbd
         | exact hno_c1_e hidx c d hc5 hd5 h3 h4 hcd)

theorem h_indep_0_9_le_2_fin :
    ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      steinerHAdj a.val b.val = false → steinerHAdj a.val c.val = false →
      steinerHAdj b.val c.val = false → False := by
  decide

theorem h_clq10_le_2_fin :
    ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      steinerHAdj 10 a.val = true → steinerHAdj 10 b.val = true →
      steinerHAdj 10 c.val = true → False := by
  decide

def G4Blowup (extra : Nat) : FinGraph (19 + extra) where
  adj u v := g4BlowupAdj u.val v.val = true
  symm := by
    intro u v h
    unfold g4BlowupAdj at h ⊢
    by_cases hu : u.val < 11
    · by_cases hv : v.val < 11
      · simp [hu, hv] at h ⊢
        rw [steinerHAdj_symm_fin ⟨v.val, hv⟩ ⟨u.val, hu⟩]; exact h
      · have hv11 : 11 ≤ v.val := by omega
        simp [hu, hv, hv11] at h ⊢; exact h
    · have hu11 : 11 ≤ u.val := by omega
      by_cases hv : v.val < 11
      · simp [hu, hu11, hv] at h ⊢; exact h
      · simp [hu, hv] at h
  loopless := by
    intro u h
    unfold g4BlowupAdj at h
    by_cases hu : u.val < 11
    · simp [hu, steinerHAdj_irrefl_fin ⟨u.val, hu⟩] at h
    · simp [hu] at h

/-- Property (1): `G4Blowup extra` is `K_5`-free (`ω < 5`). -/
theorem G4Blowup_cliqueFree5 (extra : Nat) : CliqueFree (G4Blowup extra) 5 := by
  intro ⟨f, _, hadj⟩
  by_cases hi1 : ∃ i0 : Fin 5, 11 ≤ (f i0).val
  · rcases hi1 with ⟨i0, hi0⟩
    let d : Fin 4 → Fin 5 := fun j => liftIdx i0 j
    have hd_lt : ∀ j : Fin 4, (f (d j)).val < 11 := by
      intro j
      have ha := hadj i0 (d j) (Ne.symm (liftIdx_ne i0 j))
      change g4BlowupAdj (f i0).val (f (d j)).val = true at ha
      unfold g4BlowupAdj at ha
      have h1 : ¬ ((f i0).val < 11) := by omega
      by_cases h2 : (f (d j)).val < 11
      · exact h2
      · simp [h1, h2] at ha
    have hd_nb : ∀ j : Fin 4, i1Neigh (if (f i0).val - 11 < 8 then (f i0).val - 11 else 0) (f (d j)).val = true := by
      intro j
      have ha := hadj i0 (d j) (Ne.symm (liftIdx_ne i0 j))
      change g4BlowupAdj (f i0).val (f (d j)).val = true at ha
      unfold g4BlowupAdj at ha
      have h1 : ¬ ((f i0).val < 11) := by omega
      have h2 := hd_lt j
      simp [h1, hi0, h2] at ha
      rw [← i1Neigh_mod]; exact ha
    have hd_adj : ∀ a b : Fin 4, a ≠ b → steinerHAdj (f (d a)).val (f (d b)).val = true := by
      intro a b hab
      have ha := hadj (d a) (d b) (fun heq => hab (liftIdx_inj i0 a b heq))
      change g4BlowupAdj (f (d a)).val (f (d b)).val = true at ha
      unfold g4BlowupAdj at ha; simp [hd_lt a, hd_lt b] at ha; exact ha
    let idx8 : Fin 8 := ⟨if (f i0).val - 11 < 8 then (f i0).val - 11 else 0, by split <;> omega⟩
    exact i1Neigh_no_k4_fin idx8
      ⟨(f (d 0)).val, hd_lt 0⟩ ⟨(f (d 1)).val, hd_lt 1⟩
      ⟨(f (d 2)).val, hd_lt 2⟩ ⟨(f (d 3)).val, hd_lt 3⟩
      (hd_nb 0) (hd_nb 1) (hd_nb 2) (hd_nb 3)
      (hd_adj 0 1 (by decide)) (hd_adj 0 2 (by decide)) (hd_adj 0 3 (by decide))
      (hd_adj 1 2 (by decide)) (hd_adj 1 3 (by decide)) (hd_adj 2 3 (by decide))
  · have hlt11 : ∀ i : Fin 5, (f i).val < 11 := by
      intro i
      exact Classical.byContradiction fun h => hi1 ⟨i, by omega⟩
    have hadjH : ∀ i j : Fin 5, i ≠ j → steinerHAdj (f i).val (f j).val = true := by
      intro i j hij
      have ha := hadj i j hij
      change g4BlowupAdj (f i).val (f j).val = true at ha
      unfold g4BlowupAdj at ha; simp [hlt11 i, hlt11 j] at ha; exact ha
    exact steinerH_no_k5_fin
      ⟨(f 0).val, hlt11 0⟩ ⟨(f 1).val, hlt11 1⟩ ⟨(f 2).val, hlt11 2⟩
      ⟨(f 3).val, hlt11 3⟩ ⟨(f 4).val, hlt11 4⟩
      (hadjH 0 1 (by decide)) (hadjH 0 2 (by decide)) (hadjH 0 3 (by decide)) (hadjH 0 4 (by decide))
      (hadjH 1 2 (by decide)) (hadjH 1 3 (by decide)) (hadjH 1 4 (by decide))
      (hadjH 2 3 (by decide)) (hadjH 2 4 (by decide)) (hadjH 3 4 (by decide))

/-- Explicit 3-clique partition of `steinerH` verified in-kernel by `decide`. -/
def hClq3 (v : Nat) : Fin 4 :=
  match v with
  | 0 | 5 | 10 => 0
  | 1 | 2 | 6 | 7 => 1
  | 3 | 4 | 8 | 9 => 2
  | _ => 3

theorem hClq3_valid : ∀ u v : Fin 11, u ≠ v → hClq3 u.val = hClq3 v.val →
    steinerHAdj u.val v.val = true := by decide

theorem hClq3_lt3 : ∀ u : Fin 11, (hClq3 u.val).val < 3 := by decide

/-- Property (2a): `G4Blowup extra` admits a 4-cochromatic partition (3 cliques + 1 independent set). -/
theorem G4Blowup_cochromatic4_with_indep (extra : Nat) :
    HasCochromaticWithIndep (G4Blowup extra) 4 := by
  let c : Fin (19 + extra) → Fin 4 := fun v =>
    if v.val < 11 then hClq3 v.val else 3
  let isClq : Fin 4 → Bool := fun j => j.val < 3
  refine ⟨c, isClq, ⟨3, by decide⟩, ?_⟩
  intro u v huv hceq
  by_cases hu : u.val < 11
  · by_cases hv : v.val < 11
    · have hcu : c u = hClq3 u.val := by simp [c, hu]
      have hcv : c v = hClq3 v.val := by simp [c, hv]
      rw [hcu, hcv] at hceq
      have hlt3 := hClq3_lt3 ⟨u.val, hu⟩
      rw [hcu]; simp only [isClq, hlt3, decide_true, ↓reduceIte]
      change g4BlowupAdj u.val v.val = true
      unfold g4BlowupAdj; simp [hu, hv]
      exact hClq3_valid ⟨u.val, hu⟩ ⟨v.val, hv⟩ (fun h => huv (Fin.ext (by injection h))) hceq
    · exfalso
      have hcu : c u = hClq3 u.val := by simp [c, hu]
      have hcv : c v = 3 := by simp [c, hv]
      rw [hcu, hcv] at hceq
      have hlt3 : (hClq3 u.val).val < 3 := hClq3_lt3 ⟨u.val, hu⟩
      have hv3 := congrArg Fin.val hceq; change (hClq3 u.val).val = 3 at hv3; omega
  · by_cases hv : v.val < 11
    · exfalso
      have hcu : c u = 3 := by simp [c, hu]
      have hcv : c v = hClq3 v.val := by simp [c, hv]
      rw [hcu, hcv] at hceq
      have hlt3 : (hClq3 v.val).val < 3 := hClq3_lt3 ⟨v.val, hv⟩
      have hv3 := congrArg Fin.val hceq; change 3 = (hClq3 v.val).val at hv3; omega
    · have hcu : c u = 3 := by simp [c, hu]
      rw [hcu]; simp only [isClq, show ¬ ((3 : Fin 4).val < 3) by decide, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      change ¬ (g4BlowupAdj u.val v.val = true)
      unfold g4BlowupAdj; simp [hu, hv]

/-! ### Counting helpers for `ζ(G4Blowup extra) ≥ 4` -/

def countFin (m : Nat) (P : Fin m → Bool) : Nat :=
  match m with
  | 0 => 0
  | m + 1 => (if P ⟨m, by omega⟩ then 1 else 0) + countFin m (fun i => P ⟨i.val, by omega⟩)

theorem countFin_extract (r : Nat) : ∀ (k : Nat) (Q : Fin k → Bool), countFin k Q ≥ r →
    ∃ f : Fin r → Fin k, (∀ i j, i ≠ j → f i ≠ f j) ∧ (∀ i, Q (f i) = true) := by
  induction r with
  | zero => intro k Q _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ihr =>
    intro k
    induction k with
    | zero => intro Q h; simp [countFin] at h
    | succ k ihk =>
      intro Q h
      unfold countFin at h
      by_cases hlast : Q ⟨k, by omega⟩ = true
      · simp [hlast] at h
        rcases ihr k (fun i => Q ⟨i.val, by omega⟩) (by omega) with ⟨f, hf_inj, hf_Q⟩
        let f' : Fin (r + 1) → Fin (k + 1) := fun i =>
          if hi : i.val < r then ⟨(f ⟨i.val, hi⟩).val, by omega⟩ else ⟨k, by omega⟩
        refine ⟨f', ?_, ?_⟩
        · intro a b hab heq
          dsimp only [f'] at heq
          by_cases ha : a.val < r <;> by_cases hb : b.val < r <;> simp [ha, hb] at heq
          · have h1 := hf_inj ⟨a.val, ha⟩ ⟨b.val, hb⟩ (fun h => hab (Fin.ext (by injection h)))
            exact h1 (Fin.ext heq)
          · have := (f ⟨a.val, ha⟩).isLt; omega
          · have := (f ⟨b.val, hb⟩).isLt; omega
          · exact hab (Fin.ext (by omega))
        · intro i; dsimp only [f']
          by_cases hi : i.val < r
          · simp [hi]; exact hf_Q ⟨i.val, hi⟩
          · simp [hi]; exact hlast
      · simp [hlast] at h
        rcases ihk (fun i => Q ⟨i.val, by omega⟩) h with ⟨f, hf_inj, hf_Q⟩
        exact ⟨fun i => ⟨(f i).val, by omega⟩,
          fun a b hab heq => hf_inj a b hab (Fin.ext (by injection heq)),
          fun i => hf_Q i⟩

theorem countFin_le_of_no_r (r m : Nat) (P : Fin m → Bool)
    (hno : ∀ f : Fin r → Fin m, (∀ i j, i ≠ j → f i ≠ f j) → (∀ i, P (f i) = true) → False) :
    countFin m P ≤ r - 1 :=
  Classical.byContradiction fun hgt => by
    rcases countFin_extract r m P (by omega) with ⟨f, hf_inj, hf_P⟩
    exact hno f hf_inj hf_P

theorem countFin_sum3 (m : Nat) (c : Fin m → Fin 3) :
    countFin m (fun i => c i == 0) + countFin m (fun i => c i == 1) + countFin m (fun i => c i == 2) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold countFin
    have hrec := ih (fun i => c ⟨i.val, by omega⟩)
    match hc : c ⟨m, by omega⟩ with
    | ⟨0, _⟩ => simp [hc]; omega
    | ⟨1, _⟩ => simp [hc]; omega
    | ⟨2, _⟩ => simp [hc]; omega

/-- Property (2b): `ζ(G4Blowup extra) ≥ 4` (no 3-cochromatic partition exists). -/
theorem G4Blowup_not_cochromatic3 (extra : Nat) : ¬ Cochromatic (G4Blowup extra) 3 := by
  intro ⟨c, isClq, hpart⟩
  have hclq_le4_all : ∀ j : Fin 3, isClq j = true →
      countFin (19 + extra) (fun v => c v == j) ≤ 4 := by
    intro j hj
    apply countFin_le_of_no_r 5
    intro f hfinj hfP
    apply G4Blowup_cliqueFree5 extra
    refine ⟨f, hfinj, ?_⟩
    intro a b hab
    have hca : c (f a) = j := eq_of_beq (hfP a)
    have hcb : c (f b) = j := eq_of_beq (hfP b)
    have hp := hpart (f a) (f b) (hfinj a b hab) (hca.trans hcb.symm)
    rw [hca, hj] at hp; exact hp
  have hclq_le4_10 : ∀ j : Fin 3, isClq j = true →
      countFin 10 (fun v => c ⟨v.val, by omega⟩ == j) ≤ 4 := by
    intro j hj
    apply countFin_le_of_no_r 5
    intro f hfinj hfP
    apply G4Blowup_cliqueFree5 extra
    refine ⟨fun i => ⟨(f i).val, by omega⟩,
      fun a b hab heq => hfinj a b hab (Fin.ext (by injection heq)), ?_⟩
    intro a b hab
    have hca : c ⟨(f a).val, by omega⟩ = j := eq_of_beq (hfP a)
    have hcb : c ⟨(f b).val, by omega⟩ = j := eq_of_beq (hfP b)
    have hp := hpart _ _ (fun h => hfinj a b hab (Fin.ext (by injection h))) (hca.trans hcb.symm)
    rw [hca, hj] at hp; exact hp
  have hind_le2_10 : ∀ j : Fin 3, isClq j = false →
      countFin 10 (fun v => c ⟨v.val, by omega⟩ == j) ≤ 2 := by
    intro j hj
    apply countFin_le_of_no_r 3
    intro f hfinj hfP
    have hno : ∀ a b : Fin 3, a ≠ b → steinerHAdj (f a).val (f b).val = false := by
      intro a b hab
      have hca : c ⟨(f a).val, by omega⟩ = j := eq_of_beq (hfP a)
      have hcb : c ⟨(f b).val, by omega⟩ = j := eq_of_beq (hfP b)
      have hp := hpart ⟨(f a).val, by omega⟩ ⟨(f b).val, by omega⟩
        (fun h => hfinj a b hab (Fin.ext (by injection h))) (hca.trans hcb.symm)
      rw [hca, hj] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
      change ¬ (g4BlowupAdj (f a).val (f b).val = true) at hp
      unfold g4BlowupAdj at hp
      have ha11 : (f a).val < 11 := by omega
      have hb11 : (f b).val < 11 := by omega
      simp [ha11, hb11] at hp
      exact hp
    exact h_indep_0_9_le_2_fin (f 0) (f 1) (f 2)
      (hfinj 0 1 (by decide)) (hfinj 0 2 (by decide)) (hfinj 1 2 (by decide))
      (hno 0 1 (by decide)) (hno 0 2 (by decide)) (hno 1 2 (by decide))
  have hclq10_le2 : ∀ j : Fin 3, isClq j = true → c ⟨10, by omega⟩ = j →
      countFin 10 (fun v => c ⟨v.val, by omega⟩ == j) ≤ 2 := by
    intro j hj hc10
    apply countFin_le_of_no_r 3
    intro f hfinj hfP
    have hadj10 : ∀ i : Fin 3, steinerHAdj 10 (f i).val = true := by
      intro i
      have hci : c ⟨(f i).val, by omega⟩ = j := eq_of_beq (hfP i)
      have hp := hpart ⟨10, by omega⟩ ⟨(f i).val, by omega⟩
        (fun h => by have hv := congrArg Fin.val h; simp at hv; omega) (hc10.trans hci.symm)
      rw [hc10, hj] at hp; simp only [↓reduceIte] at hp
      change g4BlowupAdj 10 (f i).val = true at hp
      unfold g4BlowupAdj at hp; simp [show (f i).val < 11 by omega] at hp; exact hp
    exact h_clq10_le_2_fin (f 0) (f 1) (f 2)
      (hfinj 0 1 (by decide)) (hfinj 0 2 (by decide)) (hfinj 1 2 (by decide))
      (hadj10 0) (hadj10 1) (hadj10 2)
  have hind10_empty_i1 : ∀ j : Fin 3, isClq j = false → c ⟨10, by omega⟩ = j →
      ∀ v : Fin (19 + extra), 11 ≤ v.val → c v ≠ j := by
    intro j hj hc10 v hv hcv
    have hp := hpart ⟨10, by omega⟩ v
      (fun h => by have hv' := congrArg Fin.val h; simp at hv'; omega) (hc10.trans hcv.symm)
    rw [hc10, hj] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
    apply hp; change g4BlowupAdj 10 v.val = true; unfold g4BlowupAdj
    have hnv : ¬ (v.val < 11) := by omega
    simp [hv, hnv]
    rw [i1Neigh_mod]
    let idx8 : Fin 8 := ⟨if v.val - 11 < 8 then v.val - 11 else 0, by split <;> omega⟩
    have h10_all : ∀ i : Fin 8, i1Neigh i.val 10 = true := by decide
    exact h10_all idx8
  have hind10_le3_all : ∀ j : Fin 3, isClq j = false → c ⟨10, by omega⟩ = j →
      countFin (19 + extra) (fun v => c v == j) ≤ 3 := by
    intro j hj hc10
    have hsplit : ∀ k (hk : k ≤ 19 + extra), k ≥ 11 →
        countFin k (fun v => c ⟨v.val, by omega⟩ == j) =
        countFin 11 (fun v => c ⟨v.val, by omega⟩ == j) := by
      intro k hk h11
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases heq : k = 10
        · subst heq; rfl
        · have hk11 : 11 ≤ k := by omega
          have hne := hind10_empty_i1 j hj hc10 ⟨k, by omega⟩ hk11
          have hbf : (c ⟨k, by omega⟩ == j) = false := beq_false_of_ne hne
          change (if (c ⟨k, by omega⟩ == j) then 1 else 0) +
              countFin k (fun i => c ⟨i.val, by omega⟩ == j) = _
          rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih (by omega) hk11
    have heq11 := hsplit (19 + extra) (Nat.le_refl _) (by omega)
    have h11 : countFin 11 (fun v => c ⟨v.val, by omega⟩ == j) =
        (if (c ⟨10, by omega⟩ == j) then 1 else 0) + countFin 10 (fun v => c ⟨v.val, by omega⟩ == j) := rfl
    have h10_le := hind_le2_10 j hj
    have heq_all : countFin (19 + extra) (fun v => c v == j) =
        countFin (19 + extra) (fun v => c ⟨v.val, by omega⟩ == j) := rfl
    rw [heq_all, heq11, h11]
    split <;> omega
  have hsum10 := countFin_sum3 10 (fun v => c ⟨v.val, by omega⟩)
  have hsumAll := countFin_sum3 (19 + extra) c
  cases h0 : isClq 0 <;> cases h1 : isClq 1 <;> cases h2 : isClq 2
  · have := hind_le2_10 0 h0; have := hind_le2_10 1 h1; have := hind_le2_10 2 h2; omega
  · have := hind_le2_10 0 h0; have := hind_le2_10 1 h1; have := hclq_le4_10 2 h2; omega
  · have := hind_le2_10 0 h0; have := hclq_le4_10 1 h1; have := hind_le2_10 2 h2; omega
  · match hc10 : c ⟨10, by omega⟩ with
    | ⟨0, _⟩ => have := hind10_le3_all 0 h0 hc10; have := hclq_le4_all 1 h1; have := hclq_le4_all 2 h2; omega
    | ⟨1, _⟩ => have := hind_le2_10 0 h0; have := hclq10_le2 1 h1 hc10; have := hclq_le4_10 2 h2; omega
    | ⟨2, _⟩ => have := hind_le2_10 0 h0; have := hclq_le4_10 1 h1; have := hclq10_le2 2 h2 hc10; omega
  · have := hclq_le4_10 0 h0; have := hind_le2_10 1 h1; have := hind_le2_10 2 h2; omega
  · match hc10 : c ⟨10, by omega⟩ with
    | ⟨0, _⟩ => have := hclq10_le2 0 h0 hc10; have := hind_le2_10 1 h1; have := hclq_le4_10 2 h2; omega
    | ⟨1, _⟩ => have := hclq_le4_all 0 h0; have := hind10_le3_all 1 h1 hc10; have := hclq_le4_all 2 h2; omega
    | ⟨2, _⟩ => have := hclq_le4_10 0 h0; have := hind_le2_10 1 h1; have := hclq10_le2 2 h2 hc10; omega
  · match hc10 : c ⟨10, by omega⟩ with
    | ⟨0, _⟩ => have := hclq10_le2 0 h0 hc10; have := hclq_le4_10 1 h1; have := hind_le2_10 2 h2; omega
    | ⟨1, _⟩ => have := hclq_le4_10 0 h0; have := hclq10_le2 1 h1 hc10; have := hind_le2_10 2 h2; omega
    | ⟨2, _⟩ => have := hclq_le4_all 0 h0; have := hclq_le4_all 1 h1; have := hind10_le3_all 2 h2 hc10; omega
  · have := hclq_le4_all 0 h0; have := hclq_le4_all 1 h1; have := hclq_le4_all 2 h2; omega

/-- Explicit 6-coloring of `steinerH` verified in-kernel by `decide`. -/
def hCol6 (v : Nat) : Fin 7 :=
  match v with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2
  | 5 => 3 | 6 => 4 | 7 => 5 | 8 => 4 | 9 => 5
  | 10 => 1
  | _ => 6

theorem hCol6_valid : ∀ u v : Fin 11, steinerHAdj u.val v.val = true → hCol6 u.val ≠ hCol6 v.val := by
  decide

theorem hCol6_ne6 : ∀ u : Fin 11, hCol6 u.val ≠ 6 := by decide

/-- Property (3a): `G4Blowup extra` is properly 7-colorable (`χ ≤ 7`). -/
theorem G4Blowup_colorable7 (extra : Nat) : Colorable (G4Blowup extra) 7 := by
  let c : Fin (19 + extra) → Fin 7 := fun v =>
    if v.val < 11 then hCol6 v.val else 6
  refine ⟨c, ?_⟩
  intro u v huv
  change g4BlowupAdj u.val v.val = true at huv
  unfold g4BlowupAdj at huv
  by_cases hu : u.val < 11
  · by_cases hv : v.val < 11
    · simp [hu, hv] at huv; simp [c, hu, hv]
      exact hCol6_valid ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
    · simp [c, hu, hv]; exact hCol6_ne6 ⟨u.val, hu⟩
  · by_cases hv : v.val < 11
    · simp [c, hu, hv]; exact Ne.symm (hCol6_ne6 ⟨v.val, hv⟩)
    · simp [hu, hv] at huv

/-- Clean 4-pairs lemma for proper 3-colorings of `C_5`: if `f 0 = a`, one of the 4 non-adjacent
    pairs `(0,2), (0,3), (1,3), (2,4)` achieves `{a, b}`! -/
theorem c5_four_pairs_hit {α : Type} (f : Fin 5 → α) (a b t : α)
    (hf0 : f 0 = a)
    (he01 : f 0 ≠ f 1) (he12 : f 1 ≠ f 2) (he23 : f 2 ≠ f 3)
    (he34 : f 3 ≠ f 4) (he40 : f 4 ≠ f 0)
    (hrange : ∀ i : Fin 5, f i = a ∨ f i = b ∨ f i = t) :
    ((f 0 = a ∧ f 2 = b) ∨ (f 0 = b ∧ f 2 = a)) ∨
    ((f 0 = a ∧ f 3 = b) ∨ (f 0 = b ∧ f 3 = a)) ∨
    ((f 1 = a ∧ f 3 = b) ∨ (f 1 = b ∧ f 3 = a)) ∨
    ((f 2 = a ∧ f 4 = b) ∨ (f 2 = b ∧ f 4 = a)) := by
  rcases hrange 1 with h1 | h1 | h1
  · exact False.elim (he01 (hf0.trans h1.symm))
  · rcases hrange 2 with h2 | h2 | h2
    · rcases hrange 3 with h3 | h3 | h3
      · exact False.elim (he23 (h2.trans h3.symm))
      · right; left; left; exact ⟨hf0, h3⟩
      · rcases hrange 4 with h4 | h4 | h4
        · exact False.elim (he40 (h4.trans hf0.symm))
        · right; right; right; left; exact ⟨h2, h4⟩
        · exact False.elim (he34 (h3.trans h4.symm))
    · exact False.elim (he12 (h1.trans h2.symm))
    · rcases hrange 3 with h3 | h3 | h3
      · right; right; left; right; exact ⟨h1, h3⟩
      · right; left; left; exact ⟨hf0, h3⟩
      · exact False.elim (he23 (h2.trans h3.symm))
  · rcases hrange 2 with h2 | h2 | h2
    · rcases hrange 3 with h3 | h3 | h3
      · exact False.elim (he23 (h2.trans h3.symm))
      · right; left; left; exact ⟨hf0, h3⟩
      · rcases hrange 4 with h4 | h4 | h4
        · exact False.elim (he40 (h4.trans hf0.symm))
        · right; right; right; left; exact ⟨h2, h4⟩
        · exact False.elim (he34 (h3.trans h4.symm))
    · left; left; exact ⟨hf0, h2⟩
    · exact False.elim (he12 (h1.trans h2.symm))

theorem c5_needs_3_colors {α : Type} (f : Fin 5 → α)
    (he01 : f 0 ≠ f 1) (he12 : f 1 ≠ f 2) (he23 : f 2 ≠ f 3)
    (he34 : f 3 ≠ f 4) (he40 : f 4 ≠ f 0) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∃ i : Fin 5, f i = a) ∧ (∃ i : Fin 5, f i = b) ∧ (∃ i : Fin 5, f i = c) := by
  by_cases h02 : f 0 = f 2
  · by_cases h13 : f 1 = f 3
    · refine ⟨f 0, f 1, f 4, he01, Ne.symm he40, fun h => he34 (h13.symm.trans h),
        ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨4, rfl⟩⟩
    · refine ⟨f 0, f 1, f 3, he01, fun h => he23 (h02.symm.trans h), h13,
        ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩⟩
  · exact ⟨f 0, f 1, f 2, he01, h02, he12, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩

theorem fin6_exhaustive (a1 a2 a3 b1 b2 b3 x : Fin 6)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (h45 : b1 ≠ b2) (h46 : b1 ≠ b3) (h56 : b2 ≠ b3)
    (h14 : a1 ≠ b1) (h15 : a1 ≠ b2) (h16 : a1 ≠ b3)
    (h24 : a2 ≠ b1) (h25 : a2 ≠ b2) (h26 : a2 ≠ b3)
    (h34 : a3 ≠ b1) (h35 : a3 ≠ b2) (h36 : a3 ≠ b3) :
    x = a1 ∨ x = a2 ∨ x = a3 ∨ x = b1 ∨ x = b2 ∨ x = b3 :=
  Classical.byContradiction fun hnone => by
  have hx1 : x ≠ a1 := fun h => hnone (Or.inl h)
  have hx2 : x ≠ a2 := fun h => hnone (Or.inr (Or.inl h))
  have hx3 : x ≠ a3 := fun h => hnone (Or.inr (Or.inr (Or.inl h)))
  have hx4 : x ≠ b1 := fun h => hnone (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hx5 : x ≠ b2 := fun h => hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hx6 : x ≠ b3 := fun h => hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  let emb : Fin 7 → Fin 6 := fun i =>
    match i.val with
    | 0 => a1 | 1 => a2 | 2 => a3 | 3 => b1 | 4 => b2 | 5 => b3 | _ => x
  have hle : 7 ≤ 6 := fin_card_le_of_inj emb (by
    intro i j heq
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
    | ⟨4, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨6, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (h12 heq)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (h13 heq)
    | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (h14 heq)
    | ⟨0, _⟩, ⟨4, _⟩ => exact False.elim (h15 heq)
    | ⟨0, _⟩, ⟨5, _⟩ => exact False.elim (h16 heq)
    | ⟨0, _⟩, ⟨6, _⟩ => exact False.elim (hx1 heq.symm)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (h12 heq.symm)
    | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (h23 heq)
    | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (h24 heq)
    | ⟨1, _⟩, ⟨4, _⟩ => exact False.elim (h25 heq)
    | ⟨1, _⟩, ⟨5, _⟩ => exact False.elim (h26 heq)
    | ⟨1, _⟩, ⟨6, _⟩ => exact False.elim (hx2 heq.symm)
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (h13 heq.symm)
    | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (h23 heq.symm)
    | ⟨2, _⟩, ⟨3, _⟩ => exact False.elim (h34 heq)
    | ⟨2, _⟩, ⟨4, _⟩ => exact False.elim (h35 heq)
    | ⟨2, _⟩, ⟨5, _⟩ => exact False.elim (h36 heq)
    | ⟨2, _⟩, ⟨6, _⟩ => exact False.elim (hx3 heq.symm)
    | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim (h14 heq.symm)
    | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (h24 heq.symm)
    | ⟨3, _⟩, ⟨2, _⟩ => exact False.elim (h34 heq.symm)
    | ⟨3, _⟩, ⟨4, _⟩ => exact False.elim (h45 heq)
    | ⟨3, _⟩, ⟨5, _⟩ => exact False.elim (h46 heq)
    | ⟨3, _⟩, ⟨6, _⟩ => exact False.elim (hx4 heq.symm)
    | ⟨4, _⟩, ⟨0, _⟩ => exact False.elim (h15 heq.symm)
    | ⟨4, _⟩, ⟨1, _⟩ => exact False.elim (h25 heq.symm)
    | ⟨4, _⟩, ⟨2, _⟩ => exact False.elim (h35 heq.symm)
    | ⟨4, _⟩, ⟨3, _⟩ => exact False.elim (h45 heq.symm)
    | ⟨4, _⟩, ⟨5, _⟩ => exact False.elim (h56 heq)
    | ⟨4, _⟩, ⟨6, _⟩ => exact False.elim (hx5 heq.symm)
    | ⟨5, _⟩, ⟨0, _⟩ => exact False.elim (h16 heq.symm)
    | ⟨5, _⟩, ⟨1, _⟩ => exact False.elim (h26 heq.symm)
    | ⟨5, _⟩, ⟨2, _⟩ => exact False.elim (h36 heq.symm)
    | ⟨5, _⟩, ⟨3, _⟩ => exact False.elim (h46 heq.symm)
    | ⟨5, _⟩, ⟨4, _⟩ => exact False.elim (h56 heq.symm)
    | ⟨5, _⟩, ⟨6, _⟩ => exact False.elim (hx6 heq.symm)
    | ⟨6, _⟩, ⟨0, _⟩ => exact False.elim (hx1 heq)
    | ⟨6, _⟩, ⟨1, _⟩ => exact False.elim (hx2 heq)
    | ⟨6, _⟩, ⟨2, _⟩ => exact False.elim (hx3 heq)
    | ⟨6, _⟩, ⟨3, _⟩ => exact False.elim (hx4 heq)
    | ⟨6, _⟩, ⟨4, _⟩ => exact False.elim (hx5 heq)
    | ⟨6, _⟩, ⟨5, _⟩ => exact False.elim (hx6 heq))
  omega

/-- Property (3b): `G4Blowup extra` is NOT 6-colorable (`χ ≥ 7`). -/
theorem G4Blowup_not_colorable6 (extra : Nat) : ¬ Colorable (G4Blowup extra) 6 := by
  intro ⟨c, hc⟩
  let f1 : Fin 5 → Fin 6 := fun i => c ⟨i.val, by omega⟩
  let f2 : Fin 5 → Fin 6 := fun i => c ⟨i.val + 5, by omega⟩
  let cv : Fin 6 := c ⟨10, by omega⟩
  have hE : ∀ a b : Nat, (ha : a < 19 + extra) → (hb : b < 19 + extra) →
      g4BlowupAdj a b = true → c ⟨a, ha⟩ ≠ c ⟨b, hb⟩ :=
    fun a b ha hb h => hc ⟨a, ha⟩ ⟨b, hb⟩ h
  have h1_3 := c5_needs_3_colors f1
    (hE 0 1 (by omega) (by omega) rfl) (hE 1 2 (by omega) (by omega) rfl)
    (hE 2 3 (by omega) (by omega) rfl) (hE 3 4 (by omega) (by omega) rfl)
    (hE 4 0 (by omega) (by omega) rfl)
  have h2_3 := c5_needs_3_colors f2
    (hE 5 6 (by omega) (by omega) rfl) (hE 6 7 (by omega) (by omega) rfl)
    (hE 7 8 (by omega) (by omega) rfl) (hE 8 9 (by omega) (by omega) rfl)
    (hE 9 5 (by omega) (by omega) rfl)
  rcases h1_3 with ⟨a1, a2, a3, ha12, ha13, ha23, ⟨ia1, hia1⟩, ⟨ia2, hia2⟩, ⟨ia3, hia3⟩⟩
  rcases h2_3 with ⟨b1, b2, b3, hb12, hb13, hb23, ⟨ib1, hib1⟩, ⟨ib2, hib2⟩, ⟨ib3, hib3⟩⟩
  have hdisj : ∀ i j : Fin 5, f1 i ≠ f2 j := by
    intro i j
    apply hE i.val (j.val + 5) (by omega) (by omega)
    have hjoin : ∀ p q : Fin 5, g4BlowupAdj p.val (q.val + 5) = true := by decide
    exact hjoin i j
  have h14 : a1 ≠ b1 := hia1 ▸ hib1 ▸ hdisj ia1 ib1
  have h15 : a1 ≠ b2 := hia1 ▸ hib2 ▸ hdisj ia1 ib2
  have h16 : a1 ≠ b3 := hia1 ▸ hib3 ▸ hdisj ia1 ib3
  have h24 : a2 ≠ b1 := hia2 ▸ hib1 ▸ hdisj ia2 ib1
  have h25 : a2 ≠ b2 := hia2 ▸ hib2 ▸ hdisj ia2 ib2
  have h26 : a2 ≠ b3 := hia2 ▸ hib3 ▸ hdisj ia2 ib3
  have h34 : a3 ≠ b1 := hia3 ▸ hib1 ▸ hdisj ia3 ib1
  have h35 : a3 ≠ b2 := hia3 ▸ hib2 ▸ hdisj ia3 ib2
  have h36 : a3 ≠ b3 := hia3 ▸ hib3 ▸ hdisj ia3 ib3
  have hexh := fun x => fin6_exhaustive a1 a2 a3 b1 b2 b3 x
    ha12 ha13 ha23 hb12 hb13 hb23 h14 h15 h16 h24 h25 h26 h34 h35 h36
  have hf1_range : ∀ i : Fin 5, f1 i = a1 ∨ f1 i = a2 ∨ f1 i = a3 := by
    intro i
    rcases hexh (f1 i) with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact False.elim (hdisj i ib1 (h.trans hib1.symm))
    · exact False.elim (hdisj i ib2 (h.trans hib2.symm))
    · exact False.elim (hdisj i ib3 (h.trans hib3.symm))
  have hf2_range : ∀ j : Fin 5, f2 j = b1 ∨ f2 j = b2 ∨ f2 j = b3 := by
    intro j
    rcases hexh (f2 j) with h | h | h | h | h | h
    · exact False.elim (hdisj ia1 j (hia1.trans h.symm))
    · exact False.elim (hdisj ia2 j (hia2.trans h.symm))
    · exact False.elim (hdisj ia3 j (hia3.trans h.symm))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hcv_ne0 : cv ≠ f1 0 := hE 10 0 (by omega) (by omega) rfl
  have hcv_ne5 : cv ≠ f2 0 := hE 10 5 (by omega) (by omega) rfl
  have hkill : ∀ w : Fin (19 + extra),
      (∃ u, (G4Blowup extra).adj w u ∧ c u = a1) →
      (∃ u, (G4Blowup extra).adj w u ∧ c u = a2) →
      (∃ u, (G4Blowup extra).adj w u ∧ c u = a3) →
      (∃ u, (G4Blowup extra).adj w u ∧ c u = b1) →
      (∃ u, (G4Blowup extra).adj w u ∧ c u = b2) →
      (∃ u, (G4Blowup extra).adj w u ∧ c u = b3) → False := by
    intro w ⟨u1, hu1, hc1⟩ ⟨u2, hu2, hc2⟩ ⟨u3, hu3, hc3⟩ ⟨u4, hu4, hc4⟩ ⟨u5, hu5, hc5⟩ ⟨u6, hu6, hc6⟩
    rcases hexh (c w) with h | h | h | h | h | h
    · exact hc w u1 hu1 (h.trans hc1.symm)
    · exact hc w u2 hu2 (h.trans hc2.symm)
    · exact hc w u3 hu3 (h.trans hc3.symm)
    · exact hc w u4 hu4 (h.trans hc4.symm)
    · exact hc w u5 hu5 (h.trans hc5.symm)
    · exact hc w u6 hu6 (h.trans hc6.symm)
  have hside1 : ∀ a b t : Fin 6,
      (∀ x, x = a1 ∨ x = a2 ∨ x = a3 ↔ x = a ∨ x = b ∨ x = t) →
      f1 0 = a → cv = t → False := by
    intro a b t hperm hf10 hcvt
    have hrange1 : ∀ i : Fin 5, f1 i = a ∨ f1 i = b ∨ f1 i = t := fun i => (hperm _).mp (hf1_range i)
    have hhit := c5_four_pairs_hit f1 a b t hf10
      (hE 0 1 (by omega) (by omega) rfl) (hE 1 2 (by omega) (by omega) rfl)
      (hE 2 3 (by omega) (by omega) rfl) (hE 3 4 (by omega) (by omega) rfl)
      (hE 4 0 (by omega) (by omega) rfl) hrange1
    have hfinish : ∀ (wIdx p q : Nat) (hw : wIdx < 19 + extra),
        g4BlowupAdj wIdx 10 = true →
        (∀ j : Fin 5, g4BlowupAdj wIdx (j.val + 5) = true) →
        g4BlowupAdj wIdx p = true → g4BlowupAdj wIdx q = true →
        (hp : p < 5) → (hq : q < 5) →
        ((f1 ⟨p, hp⟩ = a ∧ f1 ⟨q, hq⟩ = b) ∨ (f1 ⟨p, hp⟩ = b ∧ f1 ⟨q, hq⟩ = a)) → False := by
      intro wIdx p q hw hw10 hwc2 hwp hwq hp hq hpq
      have hhas_abt : ∀ z : Fin 6, (z = a ∨ z = b ∨ z = t) →
          ∃ u, (G4Blowup extra).adj ⟨wIdx, hw⟩ u ∧ c u = z := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · rcases hpq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨⟨p, by omega⟩, hwp, h1⟩
          · exact ⟨⟨q, by omega⟩, hwq, h2⟩
        · rcases hpq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨⟨q, by omega⟩, hwq, h2⟩
          · exact ⟨⟨p, by omega⟩, hwp, h1⟩
        · exact ⟨⟨10, by omega⟩, hw10, hcvt⟩
      exact hkill ⟨wIdx, hw⟩
        (hhas_abt a1 ((hperm a1).mp (Or.inl rfl)))
        (hhas_abt a2 ((hperm a2).mp (Or.inr (Or.inl rfl))))
        (hhas_abt a3 ((hperm a3).mp (Or.inr (Or.inr rfl))))
        ⟨⟨ib1.val + 5, by omega⟩, hwc2 ib1, hib1⟩
        ⟨⟨ib2.val + 5, by omega⟩, hwc2 ib2, hib2⟩
        ⟨⟨ib3.val + 5, by omega⟩, hwc2 ib3, hib3⟩
    rcases hhit with h02 | h03 | h13 | h24
    · exact hfinish 15 0 2 (by omega) rfl (by decide) rfl rfl (by omega) (by omega) h02
    · exact hfinish 16 0 3 (by omega) rfl (by decide) rfl rfl (by omega) (by omega) h03
    · exact hfinish 17 1 3 (by omega) rfl (by decide) rfl rfl (by omega) (by omega) h13
    · exact hfinish 18 2 4 (by omega) rfl (by decide) rfl rfl (by omega) (by omega) h24
  have hside2 : ∀ a b t : Fin 6,
      (∀ x, x = b1 ∨ x = b2 ∨ x = b3 ↔ x = a ∨ x = b ∨ x = t) →
      f2 0 = a → cv = t → False := by
    intro a b t hperm hf20 hcvt
    have hrange2 : ∀ j : Fin 5, f2 j = a ∨ f2 j = b ∨ f2 j = t := fun j => (hperm _).mp (hf2_range j)
    have hhit := c5_four_pairs_hit f2 a b t hf20
      (hE 5 6 (by omega) (by omega) rfl) (hE 6 7 (by omega) (by omega) rfl)
      (hE 7 8 (by omega) (by omega) rfl) (hE 8 9 (by omega) (by omega) rfl)
      (hE 9 5 (by omega) (by omega) rfl) hrange2
    have hfinish : ∀ (wIdx p q : Nat) (hw : wIdx < 19 + extra),
        g4BlowupAdj wIdx 10 = true →
        (∀ i : Fin 5, g4BlowupAdj wIdx i.val = true) →
        g4BlowupAdj wIdx (p + 5) = true → g4BlowupAdj wIdx (q + 5) = true →
        (hp : p < 5) → (hq : q < 5) →
        ((f2 ⟨p, hp⟩ = a ∧ f2 ⟨q, hq⟩ = b) ∨ (f2 ⟨p, hp⟩ = b ∧ f2 ⟨q, hq⟩ = a)) → False := by
      intro wIdx p q hw hw10 hwc1 hwp hwq hp hq hpq
      have hhas_abt : ∀ z : Fin 6, (z = a ∨ z = b ∨ z = t) →
          ∃ u, (G4Blowup extra).adj ⟨wIdx, hw⟩ u ∧ c u = z := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · rcases hpq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨⟨p + 5, by omega⟩, hwp, h1⟩
          · exact ⟨⟨q + 5, by omega⟩, hwq, h2⟩
        · rcases hpq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨⟨q + 5, by omega⟩, hwq, h2⟩
          · exact ⟨⟨p + 5, by omega⟩, hwp, h1⟩
        · exact ⟨⟨10, by omega⟩, hw10, hcvt⟩
      exact hkill ⟨wIdx, hw⟩
        ⟨⟨ia1.val, by omega⟩, hwc1 ia1, hia1⟩
        ⟨⟨ia2.val, by omega⟩, hwc1 ia2, hia2⟩
        ⟨⟨ia3.val, by omega⟩, hwc1 ia3, hia3⟩
        (hhas_abt b1 ((hperm b1).mp (Or.inl rfl)))
        (hhas_abt b2 ((hperm b2).mp (Or.inr (Or.inl rfl))))
        (hhas_abt b3 ((hperm b3).mp (Or.inr (Or.inr rfl))))
    rcases hhit with h02 | h03 | h13 | h24
    · exact hfinish 11 0 2 (by omega) rfl (by decide) rfl rfl (by omega) (by omega) h02
    · exact hfinish 12 0 3 (by omega) rfl (by decide) rfl rfl (by omega) (by omega) h03
    · exact hfinish 13 1 3 (by omega) rfl (by decide) rfl rfl (by omega) (by omega) h13
    · exact hfinish 14 2 4 (by omega) rfl (by decide) rfl rfl (by omega) (by omega) h24
  rcases hexh cv with hcv | hcv | hcv | hcv | hcv | hcv
  · rcases hf1_range 0 with h0 | h0 | h0
    · exact hcv_ne0 (hcv.trans h0.symm)
    · exact hside1 a2 a3 a1 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
    · exact hside1 a3 a2 a1 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
  · rcases hf1_range 0 with h0 | h0 | h0
    · exact hside1 a1 a3 a2 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
    · exact hcv_ne0 (hcv.trans h0.symm)
    · exact hside1 a3 a1 a2 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
  · rcases hf1_range 0 with h0 | h0 | h0
    · exact hside1 a1 a2 a3 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
    · exact hside1 a2 a1 a3 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
    · exact hcv_ne0 (hcv.trans h0.symm)
  · rcases hf2_range 0 with h0 | h0 | h0
    · exact hcv_ne5 (hcv.trans h0.symm)
    · exact hside2 b2 b3 b1 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
    · exact hside2 b3 b2 b1 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
  · rcases hf2_range 0 with h0 | h0 | h0
    · exact hside2 b1 b3 b2 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
    · exact hcv_ne5 (hcv.trans h0.symm)
    · exact hside2 b3 b1 b2 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
  · rcases hf2_range 0 with h0 | h0 | h0
    · exact hside2 b1 b2 b3 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
    · exact hside2 b2 b1 b3 (fun x => by constructor <;> intro h <;> rcases h with rfl | rfl | rfl <;> simp) h0 hcv
    · exact hcv_ne5 (hcv.trans h0.symm)

/-! ## Section 4: Complete Resolution of Steiner's Open Problem 1.5 for All `k ≥ 4` -/

/-- Headline Theorem A: Complete affirmative resolution of Steiner's Open Problem 1.5
    (`arXiv:2408.02400v2`, p. 2) for EVERY `k ≥ 4` (in particular every `k ≥ 5`). -/
theorem steiner_problem_1_5_all_k (k : Nat) (hk : k ≥ 4) :
    ∃ (n : Nat) (G : FinGraph n),
      CliqueFree G 5 ∧
      Cochromatic G k ∧ ¬ Cochromatic G (k - 1) ∧
      Colorable G (k + 3) ∧ ¬ Colorable G (k + 2) := by
  let m := k - 4
  have hspec := iterMycielski_persists (k0 := 3) (d := 3) (G4Blowup 0) (by omega)
    (G4Blowup_cliqueFree5 0)
    (G4Blowup_cochromatic4_with_indep 0)
    (G4Blowup_not_cochromatic3 0)
    (G4Blowup_colorable7 0)
    (G4Blowup_not_colorable6 0) m
  rcases hspec with ⟨hf, ⟨c, isClq, _, hp⟩, hzl, hcu, hcl⟩
  have hzu : Cochromatic (iterMycielski m (G4Blowup 0)) (3 + 1 + m) := ⟨c, isClq, hp⟩
  have h1 : 3 + 1 + m = k := by omega
  have h2 : 3 + m = k - 1 := by omega
  have h3 : 3 + 1 + m + 3 = k + 3 := by omega
  have h4 : 3 + m + 3 = k + 2 := by omega
  rw [h1] at hzu; rw [h2] at hzl; rw [h3] at hcu; rw [h4] at hcl
  exact ⟨iterSize m 19, iterMycielski m (G4Blowup 0), hf, hzu, hzl, hcu, hcl⟩

/-- Headline Theorem B: Infinitely many graphs `G_k` (of arbitrarily large order `n ≥ M`) for
    EVERY `k ≥ 4` with `ω(G_k) < 5`, `ζ(G_k) = k`, and `χ(G_k) = k + 3`. -/
theorem steiner_problem_1_5_infinitely_many (k M : Nat) (hk : k ≥ 4) :
    ∃ (n : Nat) (G : FinGraph n), n ≥ M ∧
      CliqueFree G 5 ∧
      Cochromatic G k ∧ ¬ Cochromatic G (k - 1) ∧
      Colorable G (k + 3) ∧ ¬ Colorable G (k + 2) := by
  let m := k - 4
  have hspec := iterMycielski_persists (k0 := 3) (d := 3) (G4Blowup M) (by omega)
    (G4Blowup_cliqueFree5 M)
    (G4Blowup_cochromatic4_with_indep M)
    (G4Blowup_not_cochromatic3 M)
    (G4Blowup_colorable7 M)
    (G4Blowup_not_colorable6 M) m
  rcases hspec with ⟨hf, ⟨c, isClq, _, hp⟩, hzl, hcu, hcl⟩
  have hzu : Cochromatic (iterMycielski m (G4Blowup M)) (3 + 1 + m) := ⟨c, isClq, hp⟩
  have h1 : 3 + 1 + m = k := by omega
  have h2 : 3 + m = k - 1 := by omega
  have h3 : 3 + 1 + m + 3 = k + 3 := by omega
  have h4 : 3 + m + 3 = k + 2 := by omega
  rw [h1] at hzu; rw [h2] at hzl; rw [h3] at hcu; rw [h4] at hcl
  have hsize : iterSize m (19 + M) ≥ M := by
    have hmono : ∀ t a, iterSize t a ≥ a := by
      intro t; induction t with
      | zero => intro a; exact Nat.le_refl a
      | succ t ih => intro a; unfold iterSize; have := ih a; omega
    have := hmono m (19 + M); omega
  exact ⟨iterSize m (19 + M), iterMycielski m (G4Blowup M), hsize, hf, hzu, hzl, hcu, hcl⟩

#print axioms mycielski_cliqueFree
#print axioms mycielski_colorable_succ
#print axioms mycielski_not_colorable
#print axioms mycielski_cochromatic_succ_of_indep
#print axioms mycielski_cochromatic_down
#print axioms mycielski_not_cochromatic_succ_of_no_indep
#print axioms mycielski_cochromatic_plus2
#print axioms iterMycielski_persists
#print axioms steiner_problem_1_5_all_k
#print axioms steiner_problem_1_5_infinitely_many

end CochromaticMycielski
