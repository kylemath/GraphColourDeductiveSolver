namespace TwoConeSinglePassAndDecKHopRelay

def twoConeF2 {α : Type} (F1 : (α → Bool) → (α → Bool)) (τ : α → α) (U : α → Bool) (x : α) : Bool :=
  F1 (fun y => U (τ y)) (τ x)

def twoConeStep {α : Type} (F1 : (α → Bool) → (α → Bool)) (τ : α → α) (U : α → Bool) (x : α) : Bool :=
  F1 U x && twoConeF2 F1 τ U x

def twoConeIter {α : Type} (F1 : (α → Bool) → (α → Bool)) (τ : α → α) (U0 : α → Bool) : Nat → (α → Bool)
  | 0 => U0
  | t + 1 => twoConeStep F1 τ (twoConeIter F1 τ U0 t)

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def applyZeroSplashRelays (w : Int) : List Int → List Int
  | [] => []
  | r :: rs => ((r + w) - w) :: applyZeroSplashRelays w rs

def Statement : Prop :=
  (∀ {α : Type} (F1 : (α → Bool) → (α → Bool)) (τ : α → α),
    (∀ x : α, τ (τ x) = x) →
    (∀ (A B : α → Bool), (∀ y, A y = B y) → ∀ z, F1 A z = F1 B z) →
    ∀ (U0 : α → Bool), (∀ x : α, U0 (τ x) = U0 x) →
    ∀ (t : Nat) (x : α),
      twoConeIter F1 τ U0 t (τ x) = twoConeIter F1 τ U0 t x ∧
      twoConeIter F1 τ U0 (t + 1) x = (F1 (twoConeIter F1 τ U0 t) x && F1 (twoConeIter F1 τ U0 t) (τ x))) ∧
  (∀ (chgSrc chgSnk w : Int) (relays : List Int),
    let src' := chgSrc - w
    let relays' := applyZeroSplashRelays w relays
    let snk' := chgSnk + w
    relays' = relays ∧ src' + listSum relays' + snk' = chgSrc + listSum relays + chgSnk)

end TwoConeSinglePassAndDecKHopRelay
