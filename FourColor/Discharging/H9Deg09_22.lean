import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_555578 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 7] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_5556577 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 7] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556657 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 5] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55567565 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 6] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567566 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 6] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567567 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 6] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567568 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 6] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567569 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 6] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556756 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 7, 5, 6] 22 = true :=
  enumDegDPAux_of_vals p_55567565 p_55567566 p_55567567 p_55567568 p_55567569

theorem ok_5556756 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 7, 5] 19 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5556756)

theorem ok_555679 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 7] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_55657565 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 6] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_556575665 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 5, 6, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556575666 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 5, 6, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556575667 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 5, 6, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556575668 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 5, 6, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556575669 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 5, 6, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55657566 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 5, 7, 5, 6, 6] 28 = true :=
  enumDegDPAux_of_vals p_556575665 p_556575666 p_556575667 p_556575668 p_556575669

private theorem p_55657567 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657568 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657569 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565756 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 7, 5, 6] 23 = true :=
  enumDegDPAux_of_vals p_55657565 (enumTryVal_of_cont aux_55657566) p_55657567 p_55657568 p_55657569

theorem ok_5565756 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 5] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565756)

private theorem p_55657575 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 7] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657576 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 7] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657577 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 7] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657578 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 7] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657579 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 7] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565757 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 7, 5, 7] 22 = true :=
  enumDegDPAux_of_vals p_55657575 p_55657576 p_55657577 p_55657578 p_55657579

theorem ok_5565757 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 5] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565757)

theorem ok_556578 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 7] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_5566558 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 5] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55665755 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 7, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_556657565 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 5, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657566 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 5, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657567 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 5, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657568 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 5, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657569 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 5, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55665756 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 5, 7, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_556657565 p_556657566 p_556657567 p_556657568 p_556657569

private theorem p_55665757 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 7, 5] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665758 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 7, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665759 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 7, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566575 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 5, 7, 5] 24 = true :=
  enumDegDPAux_of_vals p_55665755 (enumTryVal_of_cont aux_55665756) p_55665757 p_55665758 p_55665759

theorem ok_5566575 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 7] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5566575)

theorem ok_5566577 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 7] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5576655 :
    enumTryVal 9 30 2 [5, 5, 7, 6, 6, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55766565 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 6, 5, 6] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55766566 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 6, 5, 6] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55766567 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 6, 5, 6] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55766568 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 6, 5, 6] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55766569 :
    enumTryVal 9 30 1 [5, 5, 7, 6, 6, 5, 6] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5576656 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 7, 6, 6, 5, 6] 20 = true :=
  enumDegDPAux_of_vals p_55766565 p_55766566 p_55766567 p_55766568 p_55766569

private theorem p_5576657 :
    enumTryVal 9 30 2 [5, 5, 7, 6, 6, 5] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5576658 :
    enumTryVal 9 30 2 [5, 5, 7, 6, 6, 5] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5576659 :
    enumTryVal 9 30 2 [5, 5, 7, 6, 6, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_557665 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 7, 6, 6, 5] 16 = true :=
  enumDegDPAux_of_vals p_5576655 (enumTryVal_of_cont aux_5576656) p_5576657 p_5576658 p_5576659

private theorem p_557666 :
    enumTryVal 9 30 3 [5, 5, 7, 6, 6] 11 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557667 :
    enumTryVal 9 30 3 [5, 5, 7, 6, 6] 11 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557668 :
    enumTryVal 9 30 3 [5, 5, 7, 6, 6] 11 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557669 :
    enumTryVal 9 30 3 [5, 5, 7, 6, 6] 11 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55766 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 7, 6, 6] 11 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_557665) p_557666 p_557667 p_557668 p_557669

theorem ok_55766 :
    enumTryVal 9 30 4 [5, 5, 7, 6] 9 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_55766)

theorem ok_56665668 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 6, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

end H9D09
