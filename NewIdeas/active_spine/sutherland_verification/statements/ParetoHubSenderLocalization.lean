namespace ParetoHubSenderLocalization

def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f (Fin.last n)

structure DartRule (V : Nat) where
  sender : Fin V
  receiver : Fin V
  weight : Int

def ruleDelta {V : Nat} (r : DartRule V) (v : Fin V) : Int :=
  (if v = r.receiver then r.weight else 0) - (if v = r.sender then r.weight else 0)

def rulesDelta {V : Nat} : List (DartRule V) → Fin V → Int
  | [], _ => 0
  | r :: rs, v => ruleDelta r v + rulesDelta rs v

def initCharge {V : Nat} (M : Int) (deg : Fin V → Nat) (v : Fin V) : Int :=
  M * (6 - Int.ofNat (deg v))

def dischargedCharge {V : Nat} (M : Int) (deg : Fin V → Nat)
    (rules : List (DartRule V)) (v : Fin V) : Int :=
  initCharge M deg v + rulesDelta rules v

def isHub78ToGe7Rule {V : Nat} (deg : Fin V → Nat) (r : DartRule V) : Prop :=
  0 ≤ r.weight ∧ 7 ≤ deg r.sender ∧ deg r.sender ≤ 8 ∧ 7 ≤ deg r.receiver

def Statement : Prop :=
  (∀ {V : Nat} (M : Int) (deg : Fin V → Nat) (rules : List (DartRule V)),
    sumFinInt V (dischargedCharge M deg rules) = sumFinInt V (initCharge M deg)) ∧
  (∀ {V : Nat} (M : Int) (deg : Fin V → Nat) (coreRules hubRules : List (DartRule V)),
    (∀ r ∈ hubRules, isHub78ToGe7Rule deg r) →
    (∀ v : Fin V, deg v ≤ 6 →
      dischargedCharge M deg coreRules v = dischargedCharge M deg (coreRules ++ hubRules) v) ∧
    (∀ v : Fin V, 9 ≤ deg v →
      dischargedCharge M deg coreRules v ≤ dischargedCharge M deg (coreRules ++ hubRules) v) ∧
    (∀ v : Fin V, 5 ≤ deg v →
      dischargedCharge M deg (coreRules ++ hubRules) v ≤ 0 →
      0 < dischargedCharge M deg coreRules v →
      deg v = 7 ∨ deg v = 8))

end ParetoHubSenderLocalization
