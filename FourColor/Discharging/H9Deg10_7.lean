import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem p_55555555 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 5, 5] 30 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555556 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 5, 5] 30 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555557 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 5, 5] 30 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555558 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 5, 5] 30 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555559 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 5, 5] 30 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555555 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 5, 5, 5] 30 = true :=
  enumDegDPAux_of_vals p_55555555 p_55555556 p_55555557 p_55555558 p_55555559

theorem ok_5555555 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 5] 24 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5555555)

private theorem p_55555565 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 5, 6] 29 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_555555665 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 5, 5, 6, 6] 34 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_5555556665 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 38 5 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5555556666 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 38 6 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5555556667 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 38 7 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5555556668 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 38 8 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem p_5555556669 :
    enumTryVal 10 40 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 38 9 (enumDegDPAux 10 outR inBClq embReqs 40 0) = true := by
  decide +kernel

private theorem aux_555555666 :
    enumDegDPAux 10 outR inBClq embReqs 40 1 [5, 5, 5, 5, 5, 5, 6, 6, 6] 38 = true :=
  enumDegDPAux_of_vals p_5555556665 p_5555556666 p_5555556667 p_5555556668 p_5555556669

private theorem p_555555667 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 5, 5, 6, 6] 34 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555555668 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 5, 5, 6, 6] 34 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555555669 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 5, 5, 6, 6] 34 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55555566 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 5, 5, 5, 6, 6] 34 = true :=
  enumDegDPAux_of_vals p_555555665 (enumTryVal_of_cont aux_555555666) p_555555667 p_555555668 p_555555669

private theorem p_55555567 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 5, 6] 29 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555568 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 5, 6] 29 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55555569 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 5, 5, 6] 29 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555556 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 5, 5, 6] 29 = true :=
  enumDegDPAux_of_vals p_55555565 (enumTryVal_of_cont aux_55555566) p_55555567 p_55555568 p_55555569

theorem ok_5555556 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 5] 24 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5555556)

theorem ok_5555558 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 5, 5] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_55556655 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556656 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556657 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556658 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556659 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 5] 27 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555665 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 6, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55556655 p_55556656 p_55556657 p_55556658 p_55556659

private theorem p_55556665 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 6] 26 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_555566665 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 6, 6, 6, 6] 30 5 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555566666 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 6, 6, 6, 6] 30 6 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555566667 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 6, 6, 6, 6] 30 7 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555566668 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 6, 6, 6, 6] 30 8 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem p_555566669 :
    enumTryVal 10 40 1 [5, 5, 5, 5, 6, 6, 6, 6] 30 9 (enumDegDPAux 10 outR inBClq embReqs 40 1) = true := by
  decide +kernel

private theorem aux_55556666 :
    enumDegDPAux 10 outR inBClq embReqs 40 2 [5, 5, 5, 5, 6, 6, 6, 6] 30 = true :=
  enumDegDPAux_of_vals p_555566665 p_555566666 p_555566667 p_555566668 p_555566669

private theorem p_55556667 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 6] 26 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556668 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 6] 26 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55556669 :
    enumTryVal 10 40 2 [5, 5, 5, 5, 6, 6, 6] 26 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5555666 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 5, 6, 6, 6] 26 = true :=
  enumDegDPAux_of_vals p_55556665 (enumTryVal_of_cont aux_55556666) p_55556667 p_55556668 p_55556669

private theorem p_5555667 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 6] 22 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555668 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 6] 22 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5555669 :
    enumTryVal 10 40 3 [5, 5, 5, 5, 6, 6] 22 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555566 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 5, 6, 6] 22 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555665) (enumTryVal_of_cont aux_5555666) p_5555667 p_5555668 p_5555669

theorem ok_555566 :
    enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_555566)

theorem ok_5556567 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 6] 21 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

theorem ok_5556568 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 6] 21 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_55566575 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 7] 24 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566576 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 7] 24 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566577 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 7] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566578 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 7] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55566579 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 6, 5, 7] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556657 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 5, 6, 6, 5, 7] 24 = true :=
  enumDegDPAux_of_vals p_55566575 p_55566576 p_55566577 p_55566578 p_55566579

theorem ok_5556657 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 6, 5] 21 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true :=
  (enumTryVal_of_cont aux_5556657)

theorem ok_5558 :
    enumTryVal 10 40 6 [5, 5, 5] 6 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by
  decide +kernel

private theorem p_55657555 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 5] 24 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55657556 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 5] 24 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55657557 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 5] 24 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55657558 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 5] 24 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55657559 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 5] 24 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5565755 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 5, 7, 5, 5] 24 = true :=
  enumDegDPAux_of_vals p_55657555 p_55657556 p_55657557 p_55657558 p_55657559

private theorem p_55657565 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 6] 23 5 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55657566 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 6] 23 6 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55657567 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 6] 23 7 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55657568 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 6] 23 8 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem p_55657569 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 7, 5, 6] 23 9 (enumDegDPAux 10 outR inBClq embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5565756 :
    enumDegDPAux 10 outR inBClq embReqs 40 3 [5, 5, 6, 5, 7, 5, 6] 23 = true :=
  enumDegDPAux_of_vals p_55657565 p_55657566 p_55657567 p_55657568 p_55657569

private theorem p_5565757 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 7, 5] 20 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565758 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 7, 5] 20 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565759 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 7, 5] 20 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556575 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 5, 7, 5] 20 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5565755) (enumTryVal_of_cont aux_5565756) p_5565757 p_5565758 p_5565759

theorem ok_556575 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_556575)

private theorem p_5566555 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 5] 20 5 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566556 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 5] 20 6 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566557 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 5] 20 7 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566558 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 5] 20 8 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem p_5566559 :
    enumTryVal 10 40 3 [5, 5, 6, 6, 5, 5] 20 9 (enumDegDPAux 10 outR inBClq embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556655 :
    enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 6, 5, 5] 20 = true :=
  enumDegDPAux_of_vals p_5566555 p_5566556 p_5566557 p_5566558 p_5566559

theorem ok_556655 :
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true :=
  (enumTryVal_of_cont aux_556655)

theorem ok_565658 :
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by
  decide +kernel

end H9D10
