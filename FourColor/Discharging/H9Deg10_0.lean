import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem p_55555655 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 6, 5] 29 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555656 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 6, 5] 29 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555657 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 6, 5] 29 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555658 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 6, 5] 29 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555659 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 6, 5] 29 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555565 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 5, 6, 5] 29 = true :=
  enumDegDPAux_of_vals p_55555655 p_55555656 p_55555657 p_55555658 p_55555659

theorem ok_5555565 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 6] 23 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5555565)

theorem ok_5555568 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 6] 23 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555675 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555676 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555677 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555678 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555679 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 7] 20 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555567 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 5, 6, 7] 20 = true :=
  enumDegDPAux_of_vals p_5555675 p_5555676 p_5555677 p_5555678 p_5555679

theorem ok_555567 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_555567)

theorem ok_555659 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_555665655 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 5] 31 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665656 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 5] 31 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665657 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 5] 31 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665658 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 5] 31 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665659 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 5] 31 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55566565 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 6, 5, 6, 5] 31 = true :=
  enumDegDPAux_of_vals p_555665655 p_555665656 p_555665657 p_555665658 p_555665659

private theorem p_555665665 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 6] 30 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665666 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 6] 30 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665667 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 6] 30 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665668 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 6] 30 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555665669 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 5, 6, 6] 30 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55566566 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 6, 5, 6, 6] 30 = true :=
  enumDegDPAux_of_vals p_555665665 p_555665666 p_555665667 p_555665668 p_555665669

private theorem p_55566567 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 6] 25 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566568 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 6] 25 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566569 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 6] 25 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556656 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 6, 5, 6] 25 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55566565) (enumTryVal_of_cont aux_55566566) p_55566567 p_55566568 p_55566569

theorem ok_5556656 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 5] 21 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5556656)

private theorem p_55566655 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 6, 5] 25 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_555666565 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 6, 5, 6] 29 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555666566 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 6, 5, 6] 29 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555666567 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 6, 5, 6] 29 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555666568 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 6, 5, 6] 29 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555666569 :
    enumTryVal 10 40 1 [5, 5, 5, 6, 6, 6, 5, 6] 29 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55566656 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 6, 6, 6, 5, 6] 29 = true :=
  enumDegDPAux_of_vals p_555666565 p_555666566 p_555666567 p_555666568 p_555666569

private theorem p_55566657 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 6, 5] 25 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566658 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 6, 5] 25 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566659 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 6, 5] 25 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556665 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 6, 6, 5] 25 = true :=
  enumDegDPAux_of_vals p_55566655 (enumTryVal_of_cont aux_55566656) p_55566657 p_55566658 p_55566659

private theorem p_55566665 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 6, 6] 24 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566666 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 6, 6] 24 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566667 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 6, 6] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566668 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 6, 6] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566669 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 6, 6] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556666 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 6, 6, 6] 24 = true :=
  enumDegDPAux_of_vals p_55566665 p_55566666 p_55566667 p_55566668 p_55566669

private theorem p_5556667 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 6] 20 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556668 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 6] 20 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556669 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 6] 20 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555666 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 6, 6, 6] 20 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5556665) (enumTryVal_of_cont aux_5556666) p_5556667 p_5556668 p_5556669

theorem ok_555666 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_555666)

theorem ok_55577 :
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_55656575 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 7] 24 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656576 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 7] 24 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656577 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 7] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656578 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 7] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656579 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 7] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5565657 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 5, 6, 5, 7] 24 = true :=
  enumDegDPAux_of_vals p_55656575 p_55656576 p_55656577 p_55656578 p_55656579

theorem ok_5565657 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 5] 21 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5565657)

theorem ok_5565659 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 5] 21 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_55755 :
    enumTryVal 10 40 5 [5, 5, 7, 5] 10 5 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_557565 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_557566 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_557567 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_557568 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem p_557569 :
    enumTryVal 10 40 4 [5, 5, 7, 5, 6] 13 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55756 :
    enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 7, 5, 6] 13 = true :=
  enumDegDPAux_of_vals p_557565 p_557566 p_557567 p_557568 p_557569

private theorem p_55757 :
    enumTryVal 10 40 5 [5, 5, 7, 5] 10 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_55758 :
    enumTryVal 10 40 5 [5, 5, 7, 5] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem p_55759 :
    enumTryVal 10 40 5 [5, 5, 7, 5] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5575 :
    enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 5, 7, 5] 10 = true :=
  enumDegDPAux_of_vals p_55755 (enumTryVal_of_cont aux_55756) p_55757 p_55758 p_55759

private theorem p_5576 :
    enumTryVal 10 40 6 [5, 5, 7] 4 6 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by
  decide +kernel

private theorem p_5577 :
    enumTryVal 10 40 6 [5, 5, 7] 4 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by
  decide +kernel

private theorem p_5578 :
    enumTryVal 10 40 6 [5, 5, 7] 4 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by
  decide +kernel

private theorem p_5579 :
    enumTryVal 10 40 6 [5, 5, 7] 4 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by
  decide +kernel

private theorem aux_557 :
    enumDegDPAux 10 outR inBClq embReqs 40 7 [5, 5, 7] 4 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5575) p_5576 p_5577 p_5578 p_5579

theorem ok_557 :
    enumTryVal 10 40 7 [5, 5] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true :=
  (enumTryVal_of_cont aux_557)

theorem ok_565657 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

end H9D10
