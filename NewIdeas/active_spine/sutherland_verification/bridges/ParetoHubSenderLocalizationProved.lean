import ParetoHubSenderLocalization
import Course2HumanProofClosure

open ParetoHubSenderLocalization

private def toRule {V : Nat} (r : DartRule V) : Course2HumanProofClosure.DartRule V :=
  ⟨r.sender, r.receiver, r.weight⟩

private theorem rulesDelta_eq {V : Nat} :
    ∀ (rs : List (DartRule V)) (v : Fin V),
      Course2HumanProofClosure.rulesDelta (rs.map toRule) v = rulesDelta rs v
  | [], _ => rfl
  | _ :: tl, v => congrArg (_ + ·) (rulesDelta_eq tl v)

private theorem sumFinInt_eq :
    ∀ (n : Nat) (f g : Fin n → Int), (∀ i, f i = g i) →
      Course2HumanProofClosure.sumFinInt n f = sumFinInt n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    dsimp [Course2HumanProofClosure.sumFinInt, sumFinInt]
    rw [sumFinInt_eq n _ _ (fun i => h i.castSucc), h (Fin.last n)]

private theorem discharged_eq {V : Nat} (M : Int) (deg : Fin V → Nat)
    (rs : List (DartRule V)) (v : Fin V) :
    Course2HumanProofClosure.dischargedCharge M deg (rs.map toRule) v =
      dischargedCharge M deg rs v :=
  congrArg (_ + ·) (rulesDelta_eq rs v)

theorem ParetoHubSenderLocalizationProved.theoremProved :
    ParetoHubSenderLocalization.Statement := by
  refine ⟨?_, ?_⟩
  · intro V M deg rules
    have h1 := sumFinInt_eq V _ _ (discharged_eq M deg rules)
    have h2 := sumFinInt_eq V (Course2HumanProofClosure.initCharge M deg) (initCharge M deg) (fun _ => rfl)
    exact h1.symm.trans ((Course2HumanProofClosure.dischargedCharge_total_conserved M deg (rules.map toRule)).trans h2)
  · intro V M deg core hub hHub
    have hHub' : ∀ r ∈ hub.map toRule, Course2HumanProofClosure.isHub78ToGe7Rule deg r := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      exact hHub r0 hr0
    have h := Course2HumanProofClosure.pareto_hub_sender_drop_localization M deg (core.map toRule) (hub.map toRule) hHub'
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have e1 := discharged_eq M deg core v
      have e2 := discharged_eq M deg (core ++ hub) v
      rw [List.map_append] at e2
      exact e1.symm.trans ((h.1 v hv).trans e2)
    · intro v hv
      have e1 := discharged_eq M deg core v
      have e2 := discharged_eq M deg (core ++ hub) v
      rw [List.map_append] at e2
      rw [← e1, ← e2]
      exact h.2.1 v hv
    · intro v hv hle hpos
      have e1 := discharged_eq M deg core v
      have e2 := discharged_eq M deg (core ++ hub) v
      rw [List.map_append] at e2
      rw [← e2] at hle
      rw [← e1] at hpos
      exact h.2.2 v hv hle hpos
