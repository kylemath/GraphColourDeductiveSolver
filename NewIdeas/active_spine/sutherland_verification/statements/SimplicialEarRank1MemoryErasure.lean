namespace SimplicialEarRank1MemoryErasure

abbrev Color := Fin 4

def allColors : List Color := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

def allProperEdges : List (Color × Color) :=
  allColors.flatMap fun c1 =>
    (allColors.filter fun c2 => decide (c1 ≠ c2)).map fun c2 => (c1, c2)

def validHubColors (bound : List Color) (e : Color × Color) : List Color :=
  allColors.filter fun c =>
    decide (c ≠ e.1) && decide (c ≠ e.2) && bound.all (fun b => decide (c ≠ b))

def earSurvives (bound : List Color) (e : Color × Color) : Bool :=
  !(validHubColors bound e).isEmpty

def survivingEdgeCount (bound : List Color) : Nat :=
  (allProperEdges.filter (earSurvives bound)).length

def maxHubBranches (bound : List Color) : Nat :=
  allProperEdges.foldl (fun acc e => Nat.max acc (validHubColors bound e).length) 0

def earStepLeft (bound : List Color) (eIn eOut : Color × Color) : Bool :=
  decide (eIn.1 ≠ eIn.2) &&
  decide (eOut.2 = eIn.2) &&
  decide (eOut.1 ≠ eIn.1) &&
  decide (eOut.1 ≠ eIn.2) &&
  bound.all (fun b => decide (eOut.1 ≠ b))

def earCompose (R1 R2 : Color × Color → Color × Color → Bool)
    (eIn eOut : Color × Color) : Bool :=
  allProperEdges.any fun eMid => R1 eIn eMid && R2 eMid eOut

def Statement : Prop :=
  (survivingEdgeCount [] = 12 ∧
   survivingEdgeCount [⟨0, by decide⟩] = 12 ∧
   survivingEdgeCount [⟨0, by decide⟩, ⟨1, by decide⟩] = 10 ∧
   survivingEdgeCount [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] = 6 ∧
   survivingEdgeCount [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] = 0) ∧
  (∀ (b1 b2 b3 x1 x2 y : Color) (Q : Color × Color → Color × Color → Bool) (eOut : Color × Color),
    b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 → x1 ≠ y → x2 ≠ y →
    earSurvives [b1, b2, b3] (x1, y) = true →
    earSurvives [b1, b2, b3] (x2, y) = true →
    earCompose (earStepLeft [b1, b2, b3]) Q (x1, y) eOut =
      earCompose (earStepLeft [b1, b2, b3]) Q (x2, y) eOut) ∧
  (∀ (d : Nat), 6 ≤ d → ∀ (p1 p2 h1 h2 h3 : Color),
    p1 ≠ p2 → h1 ≠ h2 → h1 ≠ h3 → h2 ≠ h3 →
    d - (d - 3) = 3 ∧
    survivingEdgeCount [p1, p2] = 10 ∧
    maxHubBranches [p1, p2] = 2 ∧
    survivingEdgeCount [h1, h2, h3] = 6 ∧
    maxHubBranches [h1, h2, h3] = 1)

end SimplicialEarRank1MemoryErasure
