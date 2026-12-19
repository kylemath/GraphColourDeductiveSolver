namespace KleinV4FourArcObstructionAndBlindness

abbrev Color := Fin 4

def allColors : List Color := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

def v4Class (mode : Fin 3) (c : Color) : Bool :=
  match mode.val with
  | 0 => decide (c.val = 0 ∨ c.val = 1)
  | 1 => decide (c.val = 0 ∨ c.val = 2)
  | _ => decide (c.val = 0 ∨ c.val = 3)

def isAlternating4Arc (mode : Fin 3) (c0 c1 c2 c3 : Color) : Bool :=
  let b0 := v4Class mode c0
  let b1 := v4Class mode c1
  let b2 := v4Class mode c2
  let b3 := v4Class mode c3
  decide (b0 ≠ b1) && decide (b1 ≠ b2) && decide (b2 ≠ b3)

def allPermutations4 : List (Color × Color × Color × Color) :=
  allColors.flatMap fun c0 =>
    (allColors.filter (fun c1 => decide (c1 ≠ c0))).flatMap fun c1 =>
      (allColors.filter (fun c2 => decide (c2 ≠ c0 ∧ c2 ≠ c1))).flatMap fun c2 =>
        (allColors.filter (fun c3 => decide (c3 ≠ c0 ∧ c3 ≠ c1 ∧ c3 ≠ c2))).map fun c3 =>
          (c0, c1, c2, c3)

def alternatingModeCount (c0 c1 c2 c3 : Color) : Nat :=
  (if isAlternating4Arc ⟨0, by decide⟩ c0 c1 c2 c3 then 1 else 0) +
  (if isAlternating4Arc ⟨1, by decide⟩ c0 c1 c2 c3 then 1 else 0) +
  (if isAlternating4Arc ⟨2, by decide⟩ c0 c1 c2 c3 then 1 else 0)

def Statement : Prop :=
  (∀ (arcClass : Fin 4 → Bool) (sameComp : Fin 4 → Fin 4 → Bool),
    arcClass ⟨0, by decide⟩ ≠ arcClass ⟨1, by decide⟩ →
    (∀ i j : Fin 4, sameComp i j = true → arcClass i = arcClass j) →
    (sameComp ⟨0, by decide⟩ ⟨2, by decide⟩ = true →
     sameComp ⟨1, by decide⟩ ⟨3, by decide⟩ = true →
     sameComp ⟨0, by decide⟩ ⟨1, by decide⟩ = true) →
    ¬ (sameComp ⟨0, by decide⟩ ⟨2, by decide⟩ = true ∧
       sameComp ⟨1, by decide⟩ ⟨3, by decide⟩ = true)) ∧
  (∀ (c0 c1 c2 c3 : Color),
    c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
    alternatingModeCount c0 c1 c2 c3 = 1) ∧
  (allPermutations4.length = 24 ∧
   (allPermutations4.filter fun (c0, c1, c2, c3) => isAlternating4Arc ⟨0, by decide⟩ c0 c1 c2 c3).length = 8 ∧
   (allPermutations4.filter fun (c0, c1, c2, c3) => isAlternating4Arc ⟨1, by decide⟩ c0 c1 c2 c3).length = 8 ∧
   (allPermutations4.filter fun (c0, c1, c2, c3) => isAlternating4Arc ⟨2, by decide⟩ c0 c1 c2 c3).length = 8 ∧
   (allPermutations4.filter fun (c0, c1, c2, c3) =>
     !(isAlternating4Arc ⟨0, by decide⟩ c0 c1 c2 c3 || isAlternating4Arc ⟨1, by decide⟩ c0 c1 c2 c3)).length = 8 ∧
   isAlternating4Arc ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ = false ∧
   isAlternating4Arc ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ = false ∧
   isAlternating4Arc ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ = true) ∧
  (∀ {n m : Nat} (compat : Fin n → Fin n → Bool),
    (∀ i j : Fin n, i ≠ j → compat i j = false) →
    ∀ (cover : Fin n → Fin m),
    (∀ i j : Fin n, cover i = cover j → compat i j = true) →
    n ≤ m)

end KleinV4FourArcObstructionAndBlindness
