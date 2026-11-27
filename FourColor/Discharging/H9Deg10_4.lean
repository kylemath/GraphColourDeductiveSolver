import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

theorem ok_7 :
    enumTryVal 10 40 9 [] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true := by
  decide +kernel

theorem ok_5555569 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 6] 23 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_55555755 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 7, 5] 28 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555756 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 7, 5] 28 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555757 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 7, 5] 28 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555758 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 7, 5] 28 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555759 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 7, 5] 28 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555575 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 5, 7, 5] 28 = true :=
  enumDegDPAux_of_vals p_55555755 p_55555756 p_55555757 p_55555758 p_55555759

private theorem p_5555576 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 7] 22 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555577 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 7] 22 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555578 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 7] 22 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555579 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 7] 22 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555557 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 5, 5, 7] 22 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555575) p_5555576 p_5555577 p_5555578 p_5555579

theorem ok_555557 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_555557)

theorem ok_5555658 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 5] 23 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

theorem ok_555658 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

theorem ok_5565655 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 5] 21 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_556565655 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 5] 31 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556565656 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 5] 31 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556565657 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 5] 31 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556565658 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 5] 31 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556565659 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 5] 31 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55656565 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 6, 5, 6, 5, 6, 5] 31 = true :=
  enumDegDPAux_of_vals p_556565655 p_556565656 p_556565657 p_556565658 p_556565659

private theorem p_556565665 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 6] 30 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556565666 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 6] 30 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556565667 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 6] 30 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556565668 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 6] 30 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556565669 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 5, 6, 6] 30 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55656566 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 6, 5, 6, 5, 6, 6] 30 = true :=
  enumDegDPAux_of_vals p_556565665 p_556565666 p_556565667 p_556565668 p_556565669

private theorem p_55656567 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 6] 25 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656568 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 6] 25 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656569 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 6] 25 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5565656 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 5, 6, 5, 6] 25 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55656565) (enumTryVal_of_cont aux_55656566) p_55656567 p_55656568 p_55656569

theorem ok_5565656 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 5] 21 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5565656)

private theorem p_5565665 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 6] 20 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_556566655 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 5] 29 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556566656 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 5] 29 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556566657 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 5] 29 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556566658 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 5] 29 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556566659 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 5] 29 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55656665 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 6, 5, 6, 6, 6, 5] 29 = true :=
  enumDegDPAux_of_vals p_556566655 p_556566656 p_556566657 p_556566658 p_556566659

private theorem p_556566665 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 6] 28 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556566666 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 6] 28 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556566667 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 6] 28 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556566668 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 6] 28 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_556566669 :
    enumTryVal 10 40 1 [5, 5, 6, 5, 6, 6, 6, 6] 28 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55656666 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 6, 5, 6, 6, 6, 6] 28 = true :=
  enumDegDPAux_of_vals p_556566665 p_556566666 p_556566667 p_556566668 p_556566669

private theorem p_55656667 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 6, 6] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656668 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 6, 6] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656669 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 6, 6] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5565666 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 5, 6, 6, 6] 24 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55656665) (enumTryVal_of_cont aux_55656666) p_55656667 p_55656668 p_55656669

private theorem p_5565667 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 6] 20 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565668 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 6] 20 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565669 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 6] 20 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556566 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 5, 6, 6] 20 = true :=
  enumDegDPAux_of_vals p_5565665 (enumTryVal_of_cont aux_5565666) p_5565667 p_5565668 p_5565669

theorem ok_556566 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_556566)

theorem ok_556576 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

theorem ok_55659 :
    enumTryVal 10 40 5 [5, 5, 6, 5] 11 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

theorem ok_558 :
    enumTryVal 10 40 7 [5, 5] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true := by
  decide +kernel

private theorem p_56566655 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 6, 6, 5] 24 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_565666565 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 6, 5, 6] 28 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565666566 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 6, 5, 6] 28 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565666567 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 6, 5, 6] 28 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565666568 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 6, 5, 6] 28 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_565666569 :
    enumTryVal 10 40 1 [5, 6, 5, 6, 6, 6, 5, 6] 28 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_56566656 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 6, 5, 6, 6, 6, 5, 6] 28 = true :=
  enumDegDPAux_of_vals p_565666565 p_565666566 p_565666567 p_565666568 p_565666569

private theorem p_56566657 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 6, 6, 5] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56566658 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 6, 6, 5] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_56566659 :
    enumTryVal 10 40 2 [5, 6, 5, 6, 6, 6, 5] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5656665 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 6, 5, 6, 6, 6, 5] 24 = true :=
  enumDegDPAux_of_vals p_56566655 (enumTryVal_of_cont aux_56566656) p_56566657 p_56566658 p_56566659

private theorem p_5656666 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 6, 6] 19 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656667 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 6, 6] 19 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656668 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 6, 6] 19 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5656669 :
    enumTryVal 10 40 3 [5, 6, 5, 6, 6, 6] 19 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_565666 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 6, 5, 6, 6, 6] 19 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5656665) p_5656666 p_5656667 p_5656668 p_5656669

theorem ok_565666 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_565666)

end H9D10
