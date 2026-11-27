import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 5] 24 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true ∧
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true ∧
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true ∧
    enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true ∧
    enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true ∧
    enumTryVal 11 50 7 [5, 5, 5] 6 9 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 7 [5, 5, 6] 5 9 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 9 [5] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true ∧
    enumTryVal 11 50 10 [] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true := by
  decide +kernel

theorem ok_5555559 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 5] 24 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  pruned_ok.1

theorem ok_55555659 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true :=
  pruned_ok.2.1

theorem ok_5555568 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  pruned_ok.2.2.1

theorem ok_555559 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  pruned_ok.2.2.2.1

theorem ok_555568 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_55559 :
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_555659 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_55569 :
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true :=
  pruned_ok.2.2.2.2.2.2.2.1

theorem ok_5559 :
    enumTryVal 11 50 7 [5, 5, 5] 6 9 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.1

theorem ok_556569 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.1

theorem ok_5569 :
    enumTryVal 11 50 7 [5, 5, 6] 5 9 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.1

theorem ok_58 :
    enumTryVal 11 50 9 [5] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem ok_8 :
    enumTryVal 11 50 10 [] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2

private theorem p_555555555 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 5] 36 5 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555556 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 5] 36 6 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555557 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 5] 36 7 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555558 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 5] 36 8 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555559 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 5] 36 9 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem aux_55555555 :
    enumDegDPAux 11 outR inBClq embReqs 50 3 [5, 5, 5, 5, 5, 5, 5, 5] 36 = true :=
  enumDegDPAux_of_vals p_555555555 p_555555556 p_555555557 p_555555558 p_555555559

private theorem p_555555565 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 6] 35 5 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555566 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 6] 35 6 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555567 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 6] 35 7 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555568 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 6] 35 8 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555555569 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 5, 5, 6] 35 9 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem aux_55555556 :
    enumDegDPAux 11 outR inBClq embReqs 50 3 [5, 5, 5, 5, 5, 5, 5, 6] 35 = true :=
  enumDegDPAux_of_vals p_555555565 p_555555566 p_555555567 p_555555568 p_555555569

private theorem p_55555557 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 5] 30 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555558 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 5] 30 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555559 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 5] 30 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555555 :
    enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 5, 5, 5, 5, 5] 30 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55555555) (enumTryVal_of_cont aux_55555556) p_55555557 p_55555558 p_55555559

theorem ok_5555555 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 5] 24 5 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  (enumTryVal_of_cont aux_5555555)

theorem ok_5555558 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 5] 24 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

theorem ok_5555567 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

theorem ok_55558 :
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 8 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by
  decide +kernel

theorem ok_5556557 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

theorem ok_5556558 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556655 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 5 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556656 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556657 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556658 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556659 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555665 :
    enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 5, 6, 6, 5] 21 = true :=
  enumDegDPAux_of_vals p_5556655 p_5556656 p_5556657 p_5556658 p_5556659

private theorem p_555666 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_555667 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_555668 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_555669 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55566 :
    enumDegDPAux 11 outR inBClq embReqs 50 6 [5, 5, 5, 6, 6] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555665) p_555666 p_555667 p_555668 p_555669

theorem ok_55566 :
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 6 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true :=
  (enumTryVal_of_cont aux_55566)

theorem ok_5557 :
    enumTryVal 11 50 7 [5, 5, 5] 6 7 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true := by
  decide +kernel

private theorem p_5565655 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 5 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565656 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565657 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565658 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565659 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem aux_556565 :
    enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 6, 5, 6, 5] 21 = true :=
  enumDegDPAux_of_vals p_5565655 p_5565656 p_5565657 p_5565658 p_5565659

theorem ok_556565 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 5 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  (enumTryVal_of_cont aux_556565)

private theorem p_5565665 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 6] 20 5 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565666 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 6] 20 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565667 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 6] 20 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565668 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 6] 20 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565669 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 6] 20 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem aux_556566 :
    enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 6, 5, 6, 6] 20 = true :=
  enumDegDPAux_of_vals p_5565665 p_5565666 p_5565667 p_5565668 p_5565669

theorem ok_556566 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  (enumTryVal_of_cont aux_556566)

end H9D11
