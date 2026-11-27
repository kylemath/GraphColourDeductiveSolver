import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 5] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true ∧
    enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 6 [5, 5, 5] 6 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 6 [5, 5, 6] 5 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 6 [5, 6, 5] 6 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 7 [5, 6] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true ∧
    enumTryVal 10 40 9 [] 0 6 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true := by
  decide +kernel

theorem ok_5555559 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 5] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  pruned_ok.1

theorem ok_555559 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.2.1

theorem ok_55559 :
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  pruned_ok.2.2.1

theorem ok_55578 :
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  pruned_ok.2.2.2.1

theorem ok_55579 :
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_5559 :
    enumTryVal 10 40 6 [5, 5, 5] 6 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_556555 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_556559 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.2.2.2.2.2.2.2.1

theorem ok_556578 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.1

theorem ok_556659 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.1

theorem ok_5569 :
    enumTryVal 10 40 6 [5, 5, 6] 5 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.1

theorem ok_565668 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1

theorem ok_5659 :
    enumTryVal 10 40 6 [5, 6, 5] 6 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ok_568 :
    enumTryVal 10 40 7 [5, 6] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ok_6 :
    enumTryVal 10 40 9 [] 0 6 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true :=
  pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_555558 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555655755 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 7, 5] 32 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655756 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 7, 5] 32 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655757 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 7, 5] 32 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655758 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 7, 5] 32 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555655759 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 5, 7, 5] 32 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55565575 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 5, 5, 7, 5] 32 = true :=
  enumDegDPAux_of_vals p_555655755 p_555655756 p_555655757 p_555655758 p_555655759

private theorem p_55565576 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 7] 26 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565577 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 7] 26 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565578 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 7] 26 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565579 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 7] 26 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556557 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 5, 5, 7] 26 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55565575) p_55565576 p_55565577 p_55565578 p_55565579

theorem ok_5556557 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 5] 22 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5556557)

theorem ok_5556659 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 5] 21 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

theorem ok_555667 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_5557555 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557556 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557557 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557558 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557559 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 5] 20 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555755 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 7, 5, 5] 20 = true :=
  enumDegDPAux_of_vals p_5557555 p_5557556 p_5557557 p_5557558 p_5557559

private theorem p_5557565 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557566 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557567 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557568 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5557569 :
    enumTryVal 10 40 3 [5, 5, 5, 7, 5, 6] 19 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555756 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 7, 5, 6] 19 = true :=
  enumDegDPAux_of_vals p_5557565 p_5557566 p_5557567 p_5557568 p_5557569

private theorem p_555757 :
    enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555758 :
    enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555759 :
    enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55575 :
    enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 5, 7, 5] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555755) (enumTryVal_of_cont aux_555756) p_555757 p_555758 p_555759

theorem ok_55575 :
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 5 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true :=
  (enumTryVal_of_cont aux_55575)

private theorem p_55655655 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655656 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655657 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655658 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655659 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5565565 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 5, 5, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55655655 p_55655656 p_55655657 p_55655658 p_55655659

private theorem p_556556655 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 5, 6, 6, 5] 31 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556556656 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 5, 6, 6, 5] 31 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556556657 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 5, 6, 6, 5] 31 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556556658 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 5, 6, 6, 5] 31 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556556659 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 5, 6, 6, 5] 31 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55655665 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 6, 5, 5, 6, 6, 5] 31 = true :=
  enumDegDPAux_of_vals p_556556655 p_556556656 p_556556657 p_556556658 p_556556659

private theorem p_55655666 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 6] 26 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655667 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 6] 26 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655668 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 6] 26 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655669 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 6] 26 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5565566 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 5, 5, 6, 6] 26 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55655665) p_55655666 p_55655667 p_55655668 p_55655669

private theorem p_5565567 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 5, 6] 21 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565568 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 5, 6] 21 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565569 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 5, 6] 21 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556556 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 5, 5, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5565565) (enumTryVal_of_cont aux_5565566) p_5565567 p_5565568 p_5565569

theorem ok_556556 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_556556)

theorem ok_556557 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

theorem ok_556577 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

theorem ok_55667 :
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_5656655 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 6, 5] 20 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_56566565 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 6, 5, 6] 24 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_565665665 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 5, 6, 6] 29 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565665666 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 5, 6, 6] 29 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565665667 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 5, 6, 6] 29 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565665668 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 5, 6, 6] 29 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565665669 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 5, 6, 6] 29 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_56566566 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 6, 5, 6, 6, 5, 6, 6] 29 = true :=
  enumDegDPAux_of_vals p_565665665 p_565665666 p_565665667 p_565665668 p_565665669

private theorem p_56566567 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 6, 5, 6] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56566568 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 6, 5, 6] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56566569 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 6, 5, 6] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5656656 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 6, 5, 6, 6, 5, 6] 24 = true :=
  enumDegDPAux_of_vals p_56566565 (enumTryVal_of_cont aux_56566566) p_56566567 p_56566568 p_56566569

private theorem p_5656657 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 6, 5] 20 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656658 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 6, 5] 20 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656659 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 6, 5] 20 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_565665 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 6, 5, 6, 6, 5] 20 = true :=
  enumDegDPAux_of_vals p_5656655 (enumTryVal_of_cont aux_5656656) p_5656657 p_5656658 p_5656659

theorem ok_565665 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_565665)

end H9D10
