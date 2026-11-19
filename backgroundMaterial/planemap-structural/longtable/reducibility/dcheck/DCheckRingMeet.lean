import DCheckSound
/-!
# DCheckRingMeet: Kempe-Closed Ring-Colouring Intersection on 4- and 5-Rings (Zero `native_decide`)

Proves by pure kernel reduction (`decide +kernel`, zero reflection axioms) that any two
Kempe-closed sets of canonical ring-colouring classes satisfying the smaller-map chord/fan facts
on `r = 4` (`K = 4`) or `r = 5` (`K = 10`) share a common class (`meet4`, `meet5`).
-/
namespace DCheck.Meet
open DCheck

/-- Membership of a code in the class set `g`. -/
def mem (r : Nat) (K : Nat) (g : Fin K → Bool) (x : Nat) : Bool :=
  (List.finRange K).any fun i => (ringColourings r)[i.val]! == x && g i

/-- Kempe closure of a class set, with the matching table `matchTableN 3` (p ≤ 2, rings ≤ 5). -/
def closedB (r K : Nat) (g : Fin K → Bool) : Bool :=
  (List.finRange K).all fun i =>
    let k := (ringColourings r)[i.val]!
    !g i || [1, 2, 3].all fun th =>
      let T := transitions r k th
      T.size == 0 || ((matchTableN 3)[T.size / 2]!).any fun lab =>
        (List.range (2 ^ (T.size / 2))).all fun s => mem r K g (canon r (k ^^^ flipMask r k th lab s))

def has (r K : Nat) (g : Fin K → Bool) (P : Nat → Bool) : Bool :=
  (List.finRange K).any fun i => g i && P (ringColourings r)[i.val]!

def facts4 (g : Fin 4 → Bool) : Bool :=
  has 4 4 g (fun k => col k 0 != col k 2) && has 4 4 g (fun k => col k 1 != col k 3)

def facts5 (g : Fin 10 → Bool) : Bool :=
  has 5 10 g (fun k => (List.range 4).any fun x => (List.range 5).all fun t => col k t != x) &&
  (List.range 5).all fun v =>
    has 5 10 g (fun k => col k v != col k ((v + 2) % 5) && col k v != col k ((v + 3) % 5))

theorem size4 : (ringColourings 4).size = 4 := by decide +kernel
theorem size5 : (ringColourings 5).size = 10 := by decide +kernel

/-- Precomputed index table: avoids recomputing `ringColourings`, `transitions`, `matchTableN`,
`flipMask`, and `canon` across the `2^K` masks. -/
private def stepIdx (r K : Nat) : List (Fin K × List (List (List (List (Fin K))))) :=
  (List.finRange K).map fun i =>
    let k := (ringColourings r)[i.val]!
    (i, [1, 2, 3].map fun th =>
      let T := transitions r k th
      if T.size == 0 then [[]]
      else ((matchTableN 3)[T.size / 2]!).toList.map fun lab =>
        (List.range (2 ^ (T.size / 2))).map fun s =>
          (List.finRange K).filter fun j =>
            (ringColourings r)[j.val]! == canon r (k ^^^ flipMask r k th lab s))

private def closedIdx {K : Nat} (tbl : List (Fin K × List (List (List (List (Fin K)))))) (g : Fin K → Bool) : Bool :=
  tbl.all fun p => !g p.1 || p.2.all fun labs => labs.any fun ss => ss.all fun js => js.any g

private def predIdx (r K : Nat) (P : Nat → Bool) : List (Fin K) :=
  (List.finRange K).filter fun i => P (ringColourings r)[i.val]!

private theorem filter_any_eq {α : Type} (l : List α) (p g : α → Bool) :
    (l.filter p).any g = l.any (fun x => p x && g x) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases hp : p a = true <;> simp [hp, ih]

private theorem closedIdx_eq (r K : Nat) (g : Fin K → Bool) :
    closedIdx (stepIdx r K) g = closedB r K g := by
  unfold closedIdx stepIdx closedB
  rw [List.all_map]
  apply List.all_congr rfl
  intro i
  dsimp only [Function.comp]
  congr 1
  rw [List.all_map]
  apply List.all_congr rfl
  intro th
  dsimp only [Function.comp]
  cases h0 : (transitions r (ringColourings r)[i.val]! th).size == 0
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, List.any_map, ← Array.any_toList]
    apply List.any_congr rfl
    intro lab
    dsimp only [Function.comp]
    rw [List.all_map]
    apply List.all_congr rfl
    intro s
    dsimp only [Function.comp]
    unfold mem
    exact filter_any_eq _ _ _
  · simp

private theorem has_eq_predIdx (r K : Nat) (g : Fin K → Bool) (P : Nat → Bool) :
    has r K g P = (predIdx r K P).any g := by
  unfold has predIdx
  rw [filter_any_eq]
  apply List.any_congr rfl
  intro i; exact Bool.and_comm _ _

/-- A class set as a bit mask. -/
def gOf (K m : Nat) : Fin K → Bool := fun i => m.testBit i.val

def check4Fast : Bool :=
  let tbl := stepIdx 4 4
  let p02 := predIdx 4 4 (fun k => col k 0 != col k 2)
  let p13 := predIdx 4 4 (fun k => col k 1 != col k 3)
  let good := (List.range 16).filter fun m =>
    let g := gOf 4 m
    p02.any g && p13.any g && closedIdx tbl g
  good.all fun mA => good.all fun mB =>
    (List.finRange 4).any fun i => gOf 4 mA i && gOf 4 mB i

def check5Fast : Bool :=
  let tbl := stepIdx 5 10
  let pStar := predIdx 5 10 (fun k => (List.range 4).any fun x => (List.range 5).all fun t => col k t != x)
  let pFans := (List.range 5).map fun v =>
    predIdx 5 10 (fun k => col k v != col k ((v + 2) % 5) && col k v != col k ((v + 3) % 5))
  let good := (List.range 1024).filter fun m =>
    let g := gOf 10 m
    pStar.any g && pFans.all (fun pf => pf.any g) && closedIdx tbl g
  good.all fun mA => good.all fun mB =>
    (List.finRange 10).any fun i => gOf 10 mA i && gOf 10 mB i

theorem check4Fast_true : check4Fast = true := by decide +kernel
theorem check5Fast_true : check5Fast = true := by decide +kernel

/-- The mask of the first `K` values of `f`. -/
def maskOf (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | K + 1 => maskOf f K + (if f K then 2 ^ K else 0)

theorem maskOf_lt (f : Nat → Bool) : ∀ K, maskOf f K < 2 ^ K := by
  intro K
  induction K with
  | zero => simp [maskOf]
  | succ K ih =>
    simp only [maskOf]; split <;> rw [Nat.pow_succ] <;> omega

theorem maskOf_testBit (f : Nat → Bool) : ∀ K i, i < K → (maskOf f K).testBit i = f i := by
  intro K
  induction K with
  | zero => intro i h; omega
  | succ K ih =>
    intro i hi
    simp only [maskOf]
    have hlt := maskOf_lt f K
    by_cases hK : f K = true
    · rw [ite_eq_left hK, Nat.add_comm]
      by_cases hiK : i = K
      · subst hiK; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hK]; rfl
      · rw [Nat.testBit_two_pow_add_gt (by omega), ih i (by omega)]
    · rw [ite_eq_right hK, Nat.add_zero]
      by_cases hiK : i = K
      · subst hiK; rw [Nat.testBit_lt_two_pow hlt]; simpa using hK
      · exact ih i (by omega)

theorem gOf_maskOf (K : Nat) (g : Fin K → Bool) :
    gOf K (maskOf (fun i => if h : i < K then g ⟨i, h⟩ else false) K) = g := by
  funext i
  unfold gOf
  rw [maskOf_testBit _ K i.val i.isLt]
  simp [i.isLt]

/-- **Ring 4**, for arbitrary class predicates. -/
theorem meet4 (gA gB : Fin 4 → Bool) (hA : closedB 4 4 gA = true) (fA : facts4 gA = true)
    (hB : closedB 4 4 gB = true) (fB : facts4 gB = true) : ∃ i, gA i = true ∧ gB i = true := by
  have h := check4Fast_true
  unfold check4Fast at h
  dsimp only at h
  rw [List.all_eq_true] at h
  generalize hmA : maskOf (fun i => if h : i < 4 then gA ⟨i, h⟩ else false) 4 = mA
  generalize hmB : maskOf (fun i => if h : i < 4 then gB ⟨i, h⟩ else false) 4 = mB
  have gA' : gOf 4 mA = gA := hmA ▸ gOf_maskOf 4 gA
  have gB' : gOf 4 mB = gB := hmB ▸ gOf_maskOf 4 gB
  have ltA : mA < 2 ^ 4 := hmA ▸ maskOf_lt _ 4
  have ltB : mB < 2 ^ 4 := hmB ▸ maskOf_lt _ 4
  unfold facts4 at fA fB
  rw [has_eq_predIdx, has_eq_predIdx] at fA fB
  have memA : mA ∈ (List.range 16).filter (fun m =>
      (predIdx 4 4 (fun k => col k 0 != col k 2)).any (gOf 4 m) &&
      (predIdx 4 4 (fun k => col k 1 != col k 3)).any (gOf 4 m) &&
      closedIdx (stepIdx 4 4) (gOf 4 m)) := by
    rw [List.mem_filter, gA', closedIdx_eq]
    exact ⟨List.mem_range.2 ltA, by simp [fA, hA]⟩
  have memB : mB ∈ (List.range 16).filter (fun m =>
      (predIdx 4 4 (fun k => col k 0 != col k 2)).any (gOf 4 m) &&
      (predIdx 4 4 (fun k => col k 1 != col k 3)).any (gOf 4 m) &&
      closedIdx (stepIdx 4 4) (gOf 4 m)) := by
    rw [List.mem_filter, gB', closedIdx_eq]
    exact ⟨List.mem_range.2 ltB, by simp [fB, hB]⟩
  have h1 := h mA memA
  rw [List.all_eq_true] at h1
  have h2 := h1 mB memB
  rw [gA', gB'] at h2
  simp only [List.any_eq_true, Bool.and_eq_true] at h2
  obtain ⟨i, -, hi⟩ := h2
  exact ⟨i, hi⟩

/-- **Ring 5**, for arbitrary class predicates. -/
theorem meet5 (gA gB : Fin 10 → Bool) (hA : closedB 5 10 gA = true) (fA : facts5 gA = true)
    (hB : closedB 5 10 gB = true) (fB : facts5 gB = true) : ∃ i, gA i = true ∧ gB i = true := by
  have h := check5Fast_true
  unfold check5Fast at h
  dsimp only at h
  rw [List.all_eq_true] at h
  generalize hmA : maskOf (fun i => if h : i < 10 then gA ⟨i, h⟩ else false) 10 = mA
  generalize hmB : maskOf (fun i => if h : i < 10 then gB ⟨i, h⟩ else false) 10 = mB
  have gA' : gOf 10 mA = gA := hmA ▸ gOf_maskOf 10 gA
  have gB' : gOf 10 mB = gB := hmB ▸ gOf_maskOf 10 gB
  have ltA : mA < 2 ^ 10 := hmA ▸ maskOf_lt _ 10
  have ltB : mB < 2 ^ 10 := hmB ▸ maskOf_lt _ 10
  have hfan : ∀ g : Fin 10 → Bool,
      ((List.range 5).map fun v => predIdx 5 10
        (fun k => col k v != col k ((v + 2) % 5) && col k v != col k ((v + 3) % 5))).all (fun pf => pf.any g) =
      (List.range 5).all fun v =>
        has 5 10 g (fun k => col k v != col k ((v + 2) % 5) && col k v != col k ((v + 3) % 5)) := by
    intro g; rw [List.all_map]; apply List.all_congr rfl; intro v; exact (has_eq_predIdx _ _ _ _).symm
  unfold facts5 at fA fB
  rw [has_eq_predIdx, ← hfan] at fA fB
  have memA : mA ∈ (List.range 1024).filter (fun m =>
      (predIdx 5 10 (fun k => (List.range 4).any fun x => (List.range 5).all fun t => col k t != x)).any (gOf 10 m) &&
      ((List.range 5).map fun v => predIdx 5 10
        (fun k => col k v != col k ((v + 2) % 5) && col k v != col k ((v + 3) % 5))).all (fun pf => pf.any (gOf 10 m)) &&
      closedIdx (stepIdx 5 10) (gOf 10 m)) := by
    rw [List.mem_filter, gA', closedIdx_eq]
    exact ⟨List.mem_range.2 ltA, by rw [fA, hA]; rfl⟩
  have memB : mB ∈ (List.range 1024).filter (fun m =>
      (predIdx 5 10 (fun k => (List.range 4).any fun x => (List.range 5).all fun t => col k t != x)).any (gOf 10 m) &&
      ((List.range 5).map fun v => predIdx 5 10
        (fun k => col k v != col k ((v + 2) % 5) && col k v != col k ((v + 3) % 5))).all (fun pf => pf.any (gOf 10 m)) &&
      closedIdx (stepIdx 5 10) (gOf 10 m)) := by
    rw [List.mem_filter, gB', closedIdx_eq]
    exact ⟨List.mem_range.2 ltB, by rw [fB, hB]; rfl⟩
  have h1 := h mA memA
  rw [List.all_eq_true] at h1
  have h2 := h1 mB memB
  rw [gA', gB'] at h2
  simp only [List.any_eq_true, Bool.and_eq_true] at h2
  obtain ⟨i, -, hi⟩ := h2
  exact ⟨i, hi⟩

end DCheck.Meet
