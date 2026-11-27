import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 6 [5, 5, 6] 5 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 6 [5, 6, 5] 6 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 7 [5, 6] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true ∧
    enumTryVal 10 40 8 [5] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true := by
  decide +kernel

theorem ok_556579 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.1

theorem ok_5568 :
    enumTryVal 10 40 6 [5, 5, 6] 5 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  pruned_ok.2.1

theorem ok_565659 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  pruned_ok.2.2.1

theorem ok_5658 :
    enumTryVal 10 40 6 [5, 6, 5] 6 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true :=
  pruned_ok.2.2.2.1

theorem ok_567 :
    enumTryVal 10 40 7 [5, 6] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_59 :
    enumTryVal 10 40 8 [5] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true :=
  pruned_ok.2.2.2.2.2

theorem ok_5555557 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 5] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_55555665 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 6, 6] 28 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_555556665 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 5, 6, 6, 6] 32 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_5555566665 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 36 5 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5555566666 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 36 6 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5555566667 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 36 7 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5555566668 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 36 8 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5555566669 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 36 9 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem aux_555556666 :
    enumDegDPAux 10 outR inBClq embReqs 40 1 [5, 5, 5, 5, 5, 6, 6, 6, 6] 36 = true :=
  enumDegDPAux_of_vals p_5555566665 p_5555566666 p_5555566667 p_5555566668 p_5555566669

private theorem p_555556667 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 5, 6, 6, 6] 32 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555556668 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 5, 6, 6, 6] 32 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555556669 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 5, 6, 6, 6] 32 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55555666 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 5, 5, 6, 6, 6] 32 = true :=
  enumDegDPAux_of_vals p_555556665 (enumTryVal_of_cont aux_555556666) p_555556667 p_555556668 p_555556669

private theorem p_55555667 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 6, 6] 28 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555668 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 6, 6] 28 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555669 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 6, 6] 28 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555566 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 5, 6, 6] 28 = true :=
  enumDegDPAux_of_vals p_55555665 (enumTryVal_of_cont aux_55555666) p_55555667 p_55555668 p_55555669

theorem ok_5555566 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 6] 23 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5555566)

private theorem p_55556555 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556556 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556557 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556558 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556559 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 5] 28 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555655 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 6, 5, 5] 28 = true :=
  enumDegDPAux_of_vals p_55556555 p_55556556 p_55556557 p_55556558 p_55556559

theorem ok_5555655 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 5] 23 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5555655)

private theorem p_55556565 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556566 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556567 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556568 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556569 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 5, 6] 27 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555656 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 6, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_55556565 p_55556566 p_55556567 p_55556568 p_55556569

theorem ok_5555656 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 5] 23 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5555656)

theorem ok_555568 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

theorem ok_5556559 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 5] 22 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_55565665 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 6] 26 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_555656665 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 6, 6] 30 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555656666 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 6, 6] 30 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555656667 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 6, 6] 30 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555656668 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 6, 6] 30 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555656669 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 5, 6, 6, 6] 30 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55565666 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 5, 6, 6, 6] 30 = true :=
  enumDegDPAux_of_vals p_555656665 p_555656666 p_555656667 p_555656668 p_555656669

private theorem p_55565667 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 6] 26 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565668 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 6] 26 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565669 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 6] 26 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556566 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 5, 6, 6] 26 = true :=
  enumDegDPAux_of_vals p_55565665 (enumTryVal_of_cont aux_55565666) p_55565667 p_55565668 p_55565669

theorem ok_5556566 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 6] 21 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5556566)

theorem ok_55568 :
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

theorem ok_556568 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_56565655 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 5, 6, 5] 26 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_565656565 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 5, 6] 30 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565656566 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 5, 6] 30 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565656567 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 5, 6] 30 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565656568 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 5, 6] 30 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565656569 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 5, 6] 30 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_56565656 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 6, 5, 6, 5, 6, 5, 6] 30 = true :=
  enumDegDPAux_of_vals p_565656565 p_565656566 p_565656567 p_565656568 p_565656569

private theorem p_56565657 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 5, 6, 5] 26 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56565658 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 5, 6, 5] 26 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56565659 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 5, 6, 5] 26 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5656565 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 6, 5, 6, 5, 6, 5] 26 = true :=
  enumDegDPAux_of_vals p_56565655 (enumTryVal_of_cont aux_56565656) p_56565657 p_56565658 p_56565659

private theorem p_565656655 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 6, 5] 30 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565656656 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 6, 5] 30 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565656657 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 6, 5] 30 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565656658 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 6, 5] 30 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565656659 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 5, 6, 6, 5] 30 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_56565665 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 6, 5, 6, 5, 6, 6, 5] 30 = true :=
  enumDegDPAux_of_vals p_565656655 p_565656656 p_565656657 p_565656658 p_565656659

private theorem p_56565666 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 5, 6, 6] 25 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56565667 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 5, 6, 6] 25 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56565668 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 5, 6, 6] 25 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56565669 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 5, 6, 6] 25 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5656566 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 6, 5, 6, 5, 6, 6] 25 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56565665) p_56565666 p_56565667 p_56565668 p_56565669

private theorem p_5656567 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 5, 6] 20 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656568 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 5, 6] 20 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656569 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 5, 6] 20 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_565656 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 6, 5, 6, 5, 6] 20 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5656565) (enumTryVal_of_cont aux_5656566) p_5656567 p_5656568 p_5656569

theorem ok_565656 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_565656)

theorem ok_5657 :
    enumTryVal 10 40 6 [5, 6, 5] 6 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by
  decide +kernel

end H9D10
