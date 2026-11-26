import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5557595 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557596 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557597 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557598 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557599 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555759 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_5557595 p_5557596 p_5557597 p_5557598 p_5557599

theorem ok_555759 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555759)

private theorem p_5566655 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566656 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566657 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566658 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566659 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556665 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5566655 p_5566656 p_5566657 p_5566658 p_5566659

theorem ok_556665 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556665)

theorem ok_5566759 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

theorem ok_557659 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5576655 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576656 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576657 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576658 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576659 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557665 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5576655 p_5576656 p_5576657 p_5576658 p_5576659

theorem ok_557665 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557665)

theorem ok_5599 :
    enumTryVal 8 20 4 [5, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

theorem ok_566579 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_56666755 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666756 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666757 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666758 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666759 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56666755 p_56666756 p_56666757 p_56666758 p_56666759

private theorem p_56666765 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666766 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666767 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666768 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666769 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_56666765 p_56666766 p_56666767 p_56666768 p_56666769

private theorem p_5666677 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666678 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666679 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566667 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5666675) (enumTryVal_of_cont aux_5666676) p_5666677 p_5666678 p_5666679

theorem ok_566667 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566667)

private theorem p_56667655 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667656 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667657 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667658 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667659 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666765 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_56667655 p_56667656 p_56667657 p_56667658 p_56667659

theorem ok_5666765 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5666765)

private theorem p_566965 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5669665 :
    enumTryVal 8 20 1 [5, 6, 6, 9, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5669666 :
    enumTryVal 8 20 1 [5, 6, 6, 9, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5669667 :
    enumTryVal 8 20 1 [5, 6, 6, 9, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5669668 :
    enumTryVal 8 20 1 [5, 6, 6, 9, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5669669 :
    enumTryVal 8 20 1 [5, 6, 6, 9, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566966 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 9, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5669665 p_5669666 p_5669667 p_5669668 p_5669669

private theorem p_566967 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566968 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566969 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56696 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_566965 (enumTryVal_of_cont aux_566966) p_566967 p_566968 p_566969

theorem ok_56696 :
    enumTryVal 8 20 3 [5, 6, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56696)

private theorem p_568765 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568766 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568767 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568768 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568769 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56876 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_568765 p_568766 p_568767 p_568768 p_568769

theorem ok_56876 :
    enumTryVal 8 20 3 [5, 6, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56876)

private theorem p_66765 :
    enumTryVal 8 20 3 [6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66766 :
    enumTryVal 8 20 3 [6, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_667675 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667676 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667677 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667678 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667679 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_66767 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_667675 p_667676 p_667677 p_667678 p_667679

private theorem p_667685 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667686 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667687 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667688 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667689 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_66768 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_667685 p_667686 p_667687 p_667688 p_667689

private theorem p_667695 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667696 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667697 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667698 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_667699 :
    enumTryVal 8 20 2 [6, 6, 7, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_66769 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 7, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_667695 p_667696 p_667697 p_667698 p_667699

private theorem aux_6676 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_66765 p_66766 (enumTryVal_of_cont aux_66767) (enumTryVal_of_cont aux_66768) (enumTryVal_of_cont aux_66769)

theorem ok_6676 :
    enumTryVal 8 20 4 [6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6676)

private theorem p_66865 :
    enumTryVal 8 20 3 [6, 6, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66866 :
    enumTryVal 8 20 3 [6, 6, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66867 :
    enumTryVal 8 20 3 [6, 6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66868 :
    enumTryVal 8 20 3 [6, 6, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66869 :
    enumTryVal 8 20 3 [6, 6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6686 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_66865 p_66866 p_66867 p_66868 p_66869

theorem ok_6686 :
    enumTryVal 8 20 4 [6, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6686)

private theorem p_66875 :
    enumTryVal 8 20 3 [6, 6, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66876 :
    enumTryVal 8 20 3 [6, 6, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66877 :
    enumTryVal 8 20 3 [6, 6, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66878 :
    enumTryVal 8 20 3 [6, 6, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66879 :
    enumTryVal 8 20 3 [6, 6, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6687 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_66875 p_66876 p_66877 p_66878 p_66879

theorem ok_6687 :
    enumTryVal 8 20 4 [6, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6687)

end H9D08
