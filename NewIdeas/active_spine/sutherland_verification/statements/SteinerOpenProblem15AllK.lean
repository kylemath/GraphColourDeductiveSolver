namespace SteinerOpenProblem15AllK

structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

def CliqueFree {n : Nat} (G : FinGraph n) (r : Nat) : Prop :=
  ¬ ∃ f : Fin r → Fin n,
      (∀ i j, i ≠ j → f i ≠ f j) ∧
      (∀ i j, i ≠ j → G.adj (f i) (f j))

def Colorable {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v, G.adj u v → c u ≠ c v

def IsCochromaticPartition {n k : Nat} (G : FinGraph n)
    (c : Fin n → Fin k) (isClq : Fin k → Bool) : Prop :=
  ∀ u v, u ≠ v → c u = c v →
    if isClq (c u) then G.adj u v else ¬ G.adj u v

def Cochromatic {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ (c : Fin n → Fin k) (isClq : Fin k → Bool), IsCochromaticPartition G c isClq

def HasCochromaticWithIndep {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ (c : Fin n → Fin k) (isClq : Fin k → Bool),
    (∃ j : Fin k, isClq j = false) ∧ IsCochromaticPartition G c isClq

def mycielskiAdj {n : Nat} (G : FinGraph n) (x y : Fin (2 * n + 1)) : Prop :=
  if hx : x.val < n then
    if hy : y.val < n then G.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
    else if hy2 : y.val < 2 * n then G.adj ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩
    else False
  else if hx2 : x.val < 2 * n then
    if hy : y.val < n then G.adj ⟨x.val - n, by omega⟩ ⟨y.val, hy⟩
    else if _ : y.val < 2 * n then False
    else True
  else
    if _ : y.val < n then False
    else if _ : y.val < 2 * n then True
    else False

def Statement : Prop :=
  (∀ (k : Nat), k ≥ 4 →
    ∃ (n : Nat) (G : FinGraph n),
      CliqueFree G 5 ∧
      Cochromatic G k ∧ ¬ Cochromatic G (k - 1) ∧
      Colorable G (k + 3) ∧ ¬ Colorable G (k + 2)) ∧
  (∀ (k M : Nat), k ≥ 4 →
    ∃ (n : Nat) (G : FinGraph n), n ≥ M ∧
      CliqueFree G 5 ∧
      Cochromatic G k ∧ ¬ Cochromatic G (k - 1) ∧
      Colorable G (k + 3) ∧ ¬ Colorable G (k + 2)) ∧
  (∀ {n k : Nat} (G : FinGraph n),
    HasCochromaticWithIndep G k →
    ∃ (c : Fin (2 * n + 1) → Fin (k + 1)) (isClq : Fin (k + 1) → Bool),
      (∃ j, isClq j = false) ∧
      ∀ u v, u ≠ v → c u = c v →
        if isClq (c u) then mycielskiAdj G u v else ¬ mycielskiAdj G u v)

end SteinerOpenProblem15AllK
