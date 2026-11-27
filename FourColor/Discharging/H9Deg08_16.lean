import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_55666755 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666756 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666757 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666758 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666759 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_55666755 p_55666756 p_55666757 p_55666758 p_55666759

private theorem p_55666765 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666766 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666767 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666768 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55666769 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_55666765 p_55666766 p_55666767 p_55666768 p_55666769

private theorem p_5566677 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566678 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566679 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556667 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5566675) (enumTryVal_of_cont aux_5566676) p_5566677 p_5566678 p_5566679

theorem ok_556667 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556667)

private theorem p_55667555 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667556 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667557 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667558 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667559 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566755 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 7, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_55667555 p_55667556 p_55667557 p_55667558 p_55667559

theorem ok_5566755 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5566755)

private theorem p_55676555 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676556 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 5, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676557 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676558 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676559 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567655 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 6, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_55676555 p_55676556 p_55676557 p_55676558 p_55676559

private theorem p_5567656 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567657 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567658 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567659 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556765 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5567655) p_5567656 p_5567657 p_5567658 p_5567659

theorem ok_556765 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556765)

private theorem p_556875 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556876 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556877 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556878 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556879 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55687 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_556875 p_556876 p_556877 p_556878 p_556879

theorem ok_55687 :
    enumTryVal 8 20 3 [5, 5, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55687)

private theorem p_557555 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557556 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_55755755 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55755756 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55755757 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55755758 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55755759 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575575 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_55755755 p_55755756 p_55755757 p_55755758 p_55755759

private theorem p_5575576 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575577 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575578 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575579 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557557 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 5, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5575575) p_5575576 p_5575577 p_5575578 p_5575579

private theorem p_5575585 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575586 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575587 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575588 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575589 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557558 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_5575585 p_5575586 p_5575587 p_5575588 p_5575589

private theorem p_557559 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55755 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_557555 p_557556 (enumTryVal_of_cont aux_557557) (enumTryVal_of_cont aux_557558) p_557559

theorem ok_55755 :
    enumTryVal 8 20 3 [5, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55755)

private theorem p_5575955 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575956 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575957 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575958 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575959 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557595 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_5575955 p_5575956 p_5575957 p_5575958 p_5575959

private theorem p_557596 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557597 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557598 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557599 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55759 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 5, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_557595) p_557596 p_557597 p_557598 p_557599

theorem ok_55759 :
    enumTryVal 8 20 3 [5, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55759)

theorem ok_557669 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565795 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565796 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565797 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565798 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565799 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56579 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_565795 p_565796 p_565797 p_565798 p_565799

theorem ok_56579 :
    enumTryVal 8 20 3 [5, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56579)

private theorem p_5675755 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675756 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56757575 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757576 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757577 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757578 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757579 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5675757 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 5, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_56757575 p_56757576 p_56757577 p_56757578 p_56757579

private theorem p_5675758 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675759 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567575 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5675755 p_5675756 (enumTryVal_of_cont aux_5675757) p_5675758 p_5675759

theorem ok_567575 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_567575)

private theorem p_567895 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567896 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567897 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567898 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567899 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56789 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_567895 p_567896 p_567897 p_567898 p_567899

theorem ok_56789 :
    enumTryVal 8 20 3 [5, 6, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56789)

private theorem p_567965 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567966 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567967 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567968 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567969 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56796 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_567965 p_567966 p_567967 p_567968 p_567969

theorem ok_56796 :
    enumTryVal 8 20 3 [5, 6, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56796)

private theorem p_569865 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569866 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569867 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569868 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569869 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56986 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_569865 p_569866 p_569867 p_569868 p_569869

theorem ok_56986 :
    enumTryVal 8 20 3 [5, 6, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56986)

private theorem p_575785 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575786 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575787 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575788 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575789 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57578 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_575785 p_575786 p_575787 p_575788 p_575789

theorem ok_57578 :
    enumTryVal 8 20 3 [5, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_57578)

private theorem p_57865 :
    enumTryVal 8 20 3 [5, 7, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_578665 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578666 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578667 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578668 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578669 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57866 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_578665 p_578666 p_578667 p_578668 p_578669

private theorem p_578675 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578676 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578677 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578678 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578679 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57867 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_578675 p_578676 p_578677 p_578678 p_578679

private theorem p_578685 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578686 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578687 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578688 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578689 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57868 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_578685 p_578686 p_578687 p_578688 p_578689

private theorem p_578695 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578696 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578697 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578698 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578699 :
    enumTryVal 8 20 2 [5, 7, 8, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57869 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_578695 p_578696 p_578697 p_578698 p_578699

private theorem aux_5786 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_57865 (enumTryVal_of_cont aux_57866) (enumTryVal_of_cont aux_57867) (enumTryVal_of_cont aux_57868) (enumTryVal_of_cont aux_57869)

theorem ok_5786 :
    enumTryVal 8 20 4 [5, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5786)

end H9D08
