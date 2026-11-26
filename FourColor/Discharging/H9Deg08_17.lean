import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556765 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556766 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556767 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556768 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556769 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555676 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5556765 p_5556766 p_5556767 p_5556768 p_5556769

theorem ok_555676 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555676)

private theorem p_55667655 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667656 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667657 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667658 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667659 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566765 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_55667655 p_55667656 p_55667657 p_55667658 p_55667659

private theorem p_55667665 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667666 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667667 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667668 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667669 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55667665 p_55667666 p_55667667 p_55667668 p_55667669

private theorem p_55667675 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667676 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667677 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667678 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667679 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566767 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_55667675 p_55667676 p_55667677 p_55667678 p_55667679

private theorem p_5566768 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566769 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556676 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5566765) (enumTryVal_of_cont aux_5566766) (enumTryVal_of_cont aux_5566767) p_5566768 p_5566769

theorem ok_556676 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556676)

private theorem p_56566755 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566756 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566757 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566758 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566759 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5656675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 5, 6, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56566755 p_56566756 p_56566757 p_56566758 p_56566759

private theorem p_56566765 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566766 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566767 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566768 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566769 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5656676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 5, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_56566765 p_56566766 p_56566767 p_56566768 p_56566769

private theorem p_5656677 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656678 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656679 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565667 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5656675) (enumTryVal_of_cont aux_5656676) p_5656677 p_5656678 p_5656679

theorem ok_565667 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565667)

theorem ok_56659 :
    enumTryVal 8 20 3 [5, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

theorem ok_5666668 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667655 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56676565 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676566 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676567 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676568 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676569 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667656 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_56676565 p_56676566 p_56676567 p_56676568 p_56676569

private theorem p_56676575 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676576 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676577 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676578 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676579 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667657 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_56676575 p_56676576 p_56676577 p_56676578 p_56676579

private theorem p_5667658 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667659 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566765 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5667655 (enumTryVal_of_cont aux_5667656) (enumTryVal_of_cont aux_5667657) p_5667658 p_5667659

theorem ok_566765 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566765)

private theorem p_56855 :
    enumTryVal 8 20 3 [5, 6, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_56856 :
    enumTryVal 8 20 3 [5, 6, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_568575 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568576 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568577 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568578 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568579 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56857 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_568575 p_568576 p_568577 p_568578 p_568579

private theorem p_568585 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568586 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568587 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568588 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568589 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56858 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_568585 p_568586 p_568587 p_568588 p_568589

private theorem p_568595 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568596 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568597 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568598 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568599 :
    enumTryVal 8 20 2 [5, 6, 8, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56859 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_568595 p_568596 p_568597 p_568598 p_568599

private theorem aux_5685 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_56855 p_56856 (enumTryVal_of_cont aux_56857) (enumTryVal_of_cont aux_56858) (enumTryVal_of_cont aux_56859)

theorem ok_5685 :
    enumTryVal 8 20 4 [5, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5685)

theorem ok_56865 :
    enumTryVal 8 20 3 [5, 6, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_568955 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568956 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568957 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568958 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568959 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56895 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_568955 p_568956 p_568957 p_568958 p_568959

theorem ok_56895 :
    enumTryVal 8 20 3 [5, 6, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56895)

private theorem p_569765 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569766 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569767 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569768 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569769 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56976 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_569765 p_569766 p_569767 p_569768 p_569769

theorem ok_56976 :
    enumTryVal 8 20 3 [5, 6, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56976)

private theorem p_569875 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569876 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569877 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569878 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569879 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56987 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_569875 p_569876 p_569877 p_569878 p_569879

theorem ok_56987 :
    enumTryVal 8 20 3 [5, 6, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56987)

private theorem p_575855 :
    enumTryVal 8 20 2 [5, 7, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575856 :
    enumTryVal 8 20 2 [5, 7, 5, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5758575 :
    enumTryVal 8 20 1 [5, 7, 5, 8, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5758576 :
    enumTryVal 8 20 1 [5, 7, 5, 8, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5758577 :
    enumTryVal 8 20 1 [5, 7, 5, 8, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5758578 :
    enumTryVal 8 20 1 [5, 7, 5, 8, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5758579 :
    enumTryVal 8 20 1 [5, 7, 5, 8, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_575857 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 5, 8, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5758575 p_5758576 p_5758577 p_5758578 p_5758579

private theorem p_575858 :
    enumTryVal 8 20 2 [5, 7, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575859 :
    enumTryVal 8 20 2 [5, 7, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57585 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_575855 p_575856 (enumTryVal_of_cont aux_575857) p_575858 p_575859

private theorem p_57586 :
    enumTryVal 8 20 3 [5, 7, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57587 :
    enumTryVal 8 20 3 [5, 7, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57588 :
    enumTryVal 8 20 3 [5, 7, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57589 :
    enumTryVal 8 20 3 [5, 7, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5758 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_57585) p_57586 p_57587 p_57588 p_57589

theorem ok_5758 :
    enumTryVal 8 20 4 [5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5758)

private theorem p_58985 :
    enumTryVal 8 20 3 [5, 8, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58986 :
    enumTryVal 8 20 3 [5, 8, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58987 :
    enumTryVal 8 20 3 [5, 8, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58988 :
    enumTryVal 8 20 3 [5, 8, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58989 :
    enumTryVal 8 20 3 [5, 8, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5898 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_58985 p_58986 p_58987 p_58988 p_58989

theorem ok_5898 :
    enumTryVal 8 20 4 [5, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5898)

private theorem p_6666675 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_6666676 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_6666677 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_6666678 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_6666679 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_666667 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [6, 6, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_6666675 p_6666676 p_6666677 p_6666678 p_6666679

theorem ok_666667 :
    enumTryVal 8 20 2 [6, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_666667)

end H9D08
