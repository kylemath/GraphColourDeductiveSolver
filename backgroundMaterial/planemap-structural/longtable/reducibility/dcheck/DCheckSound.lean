import DCheck
/-!
# DCheckSound: Declarative D-Closure (`GoodT`) and Combinatorial Soundness (`good_soundT`)
-/
namespace DCheck

/-- θ-transitions of the ring code `k`: ring edges `(v, v+1)` whose ends lie in different
θ-classes. -/
def transitions (r k th : Nat) : Array Nat :=
  (Array.range r).filter fun v =>
    let x := col k v ^^^ col k ((v + 1) % r)
    x != 0 && x != th

/-- Arc of ring vertex `v` (arc `j` runs from transition `j` (exclusive) to `j+1`). -/
def arcOf (T : Array Nat) (v : Nat) : Nat := ((T.filter (· < v)).size + T.size - 1) % T.size

/-- XOR mask flipping (by `θ`) the regions `b+1` for the bits `b` of `s`, for the region labelling
`lab` of the arcs. -/
def flipMask (r k th : Nat) (lab : Array Nat) (s : Nat) : Nat :=
  let T := transitions r k th
  (List.range r).foldl (fun acc v =>
    let g := lab[arcOf T v]!
    if g != 0 && (s >>> (g - 1)) % 2 == 1 then acc ||| (th <<< (2 * v)) else acc) 0

/-- The declarative D-closure (least fixpoint) parametrised by matching table `mt`. -/
inductive GoodT (mt : Array (Array (Array Nat))) (cf : Conf) : Nat → Prop
  | base (k : Nat) : extendsQ cf k = true → GoodT mt cf k
  | step (k th : Nat) : 1 ≤ th → th ≤ 3 → (transitions cf.r k th).size ≠ 0 →
      (w : Array Nat → Nat) → (∀ lab ∈ mt[(transitions cf.r k th).size / 2]!, 0 < w lab) →
      (∀ lab ∈ mt[(transitions cf.r k th).size / 2]!,
        GoodT mt cf (canon cf.r (k ^^^ flipMask cf.r k th lab (w lab)))) →
      GoodT mt cf k

/-- The geometric Kempe-matching property parametrised by matching table `mt`. -/
def KempeMatchingT (mt : Array (Array (Array Nat))) (cf : Conf) (P : Nat → Prop) : Prop :=
  ∀ k th, P k → 1 ≤ th → th ≤ 3 → (transitions cf.r k th).size ≠ 0 →
    ∃ lab ∈ mt[(transitions cf.r k th).size / 2]!,
      ∀ s, P (k ^^^ flipMask cf.r k th lab s)

/-- **(S2) Combinatorial core.** -/
theorem good_soundT (mt : Array (Array (Array Nat))) (cf : Conf) (P : Nat → Prop)
    (hcanon : ∀ k, P k → P (canon cf.r k)) (hK : KempeMatchingT mt cf P) :
    ∀ k, GoodT mt cf k → P k → ∃ k', P k' ∧ extendsQ cf k' = true := by
  intro k hk
  induction hk with
  | base k h => exact fun hP => ⟨k, hP, h⟩
  | step k th h1 h3 hT w _ _ ih =>
    intro hP
    obtain ⟨lab, hlab, hflip⟩ := hK k th hP h1 h3 hT
    exact ih lab hlab (hcanon _ (hflip (w lab)))

end DCheck
