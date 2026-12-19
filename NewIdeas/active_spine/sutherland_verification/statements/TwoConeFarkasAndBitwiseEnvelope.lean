namespace TwoConeFarkasAndBitwiseEnvelope

def sumList {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumList f xs

def cubePairing {n : Nat} (Q : List (List (Fin n))) (α : List (Fin n) → Int) (w : Fin n → Int) : Int :=
  sumList (fun q => α q * sumList w q) Q

def Statement : Prop :=
  (∀ {n : Nat} (U : List (Fin n)) (T : Fin n → Bool) (Q1 Q2 : List (List (Fin n))) (w1 w2 : Fin n → Int),
    (∀ q, q ∈ Q1 → 0 ≤ sumList w1 q) →
    (∀ q, q ∈ Q2 → 0 ≤ sumList w2 q) →
    (∀ k, k ∈ U → T k = false → w1 k + w2 k ≤ 0) →
    (∀ k, k ∈ U → T k = true  → w1 k + w2 k ≤ -1) →
    ∀ (X : Fin n → Int), (∀ k, k ∈ U → 0 ≤ X k) →
    ∀ (α1 α2 : List (Fin n) → Int),
    (∀ q, q ∈ Q1 → 0 ≤ α1 q) →
    (∀ q, q ∈ Q2 → 0 ≤ α2 q) →
    sumList (fun k => X k * w1 k) U = cubePairing Q1 α1 w1 →
    sumList (fun k => X k * w2 k) U = cubePairing Q2 α2 w2 →
    ∀ k, k ∈ U → T k = true → X k = 0) ∧
  (∀ {n : Nat} (U : List (Fin n)) (T : Fin n → Bool) (τ : Fin n → Fin n),
    (∀ k, τ (τ k) = k) →
    ∀ (Q1 : List (List (Fin n))) (w1 : Fin n → Int),
    (∀ q, q ∈ Q1 → 0 ≤ sumList w1 q) →
    (∀ k, k ∈ U → T k = false → w1 k + w1 (τ k) ≤ 0) →
    (∀ k, k ∈ U → T k = true  → w1 k + w1 (τ k) ≤ -1) →
    ∀ (X : Fin n → Int), (∀ k, k ∈ U → 0 ≤ X k) →
    ∀ (α1 α2 : List (Fin n) → Int),
    (∀ q, q ∈ Q1 → 0 ≤ α1 q) →
    (∀ q, q ∈ Q1.map (List.map τ) → 0 ≤ α2 q) →
    sumList (fun k => X k * w1 k) U = cubePairing Q1 α1 w1 →
    sumList (fun k => X k * w1 (τ k)) U = cubePairing (Q1.map (List.map τ)) α2 (fun k => w1 (τ k)) →
    ∀ k, k ∈ U → T k = true → X k = 0) ∧
  (∀ {n : Nat} (envMask uMask : Fin n → Bool),
    (∀ k : Fin n, (uMask k && !envMask k) = false) →
    ∀ (Q1_E Q2_E Q1_C Q2_C : List (List (Fin n))),
    (∀ q, q ∈ Q1_C → q ∈ Q1_E) →
    (∀ q, q ∈ Q2_C → q ∈ Q2_E) →
    ∀ (w1 w2 : Fin n → Int),
    (∀ q, q ∈ Q1_E → 0 ≤ sumList w1 q) →
    (∀ q, q ∈ Q2_E → 0 ≤ sumList w2 q) →
    (∀ k, k ∈ (List.finRange n).filter envMask → w1 k + w2 k ≤ -1) →
    ∀ (X : Fin n → Int), (∀ k, k ∈ (List.finRange n).filter uMask → 0 ≤ X k) →
    ∀ (α1 α2 : List (Fin n) → Int),
    (∀ q, q ∈ Q1_C → 0 ≤ α1 q) →
    (∀ q, q ∈ Q2_C → 0 ≤ α2 q) →
    sumList (fun k => X k * w1 k) ((List.finRange n).filter uMask) = cubePairing Q1_C α1 w1 →
    sumList (fun k => X k * w2 k) ((List.finRange n).filter uMask) = cubePairing Q2_C α2 w2 →
    ∀ k, uMask k = true → X k = 0)

end TwoConeFarkasAndBitwiseEnvelope
