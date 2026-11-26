import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556655 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556656 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556657 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556658 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556659 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555665 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5556655 p_5556656 p_5556657 p_5556658 p_5556659

theorem ok_555665 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555665)

private theorem p_555955 :
    enumTryVal 8 20 2 [5, 5, 5, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555956 :
    enumTryVal 8 20 2 [5, 5, 5, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555957 :
    enumTryVal 8 20 2 [5, 5, 5, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555958 :
    enumTryVal 8 20 2 [5, 5, 5, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555959 :
    enumTryVal 8 20 2 [5, 5, 5, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55595 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_555955 p_555956 p_555957 p_555958 p_555959

private theorem p_55596 :
    enumTryVal 8 20 3 [5, 5, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55597 :
    enumTryVal 8 20 3 [5, 5, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55598 :
    enumTryVal 8 20 3 [5, 5, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55599 :
    enumTryVal 8 20 3 [5, 5, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5559 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 5, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55595) p_55596 p_55597 p_55598 p_55599

theorem ok_5559 :
    enumTryVal 8 20 4 [5, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5559)

private theorem p_5567565 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55675665 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675666 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675667 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675668 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675669 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567566 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55675665 p_55675666 p_55675667 p_55675668 p_55675669

private theorem p_5567567 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567568 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567569 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556756 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5567565 (enumTryVal_of_cont aux_5567566) p_5567567 p_5567568 p_5567569

theorem ok_556756 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556756)

theorem ok_5667577 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56676665 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676666 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676667 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676668 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676669 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56676665 p_56676666 p_56676667 p_56676668 p_56676669

theorem ok_5667666 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5667666)

private theorem p_56676675 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676676 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676677 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676678 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676679 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667667 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_56676675 p_56676676 p_56676677 p_56676678 p_56676679

theorem ok_5667667 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5667667)

theorem ok_5667669 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676665 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56766665 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766666 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766667 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766668 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766669 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5676666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56766665 p_56766666 p_56766667 p_56766668 p_56766669

private theorem p_56766675 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766676 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766677 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766678 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766679 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5676667 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_56766675 p_56766676 p_56766677 p_56766678 p_56766679

private theorem p_5676668 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676669 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567666 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5676665 (enumTryVal_of_cont aux_5676666) (enumTryVal_of_cont aux_5676667) p_5676668 p_5676669

theorem ok_567666 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_567666)

private theorem p_568985 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568986 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568987 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568988 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568989 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56898 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_568985 p_568986 p_568987 p_568988 p_568989

theorem ok_56898 :
    enumTryVal 8 20 3 [5, 6, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56898)

private theorem p_569665 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569666 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569667 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569668 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569669 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56966 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_569665 p_569666 p_569667 p_569668 p_569669

theorem ok_56966 :
    enumTryVal 8 20 3 [5, 6, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56966)

theorem ok_575769 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_57775 :
    enumTryVal 8 20 3 [5, 7, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_577765 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577766 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577767 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577768 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577769 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57776 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_577765 p_577766 p_577767 p_577768 p_577769

private theorem p_577775 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577776 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577777 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577778 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577779 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57777 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_577775 p_577776 p_577777 p_577778 p_577779

private theorem p_577785 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577786 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577787 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577788 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577789 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57778 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_577785 p_577786 p_577787 p_577788 p_577789

private theorem p_577795 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577796 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577797 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577798 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577799 :
    enumTryVal 8 20 2 [5, 7, 7, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57779 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_577795 p_577796 p_577797 p_577798 p_577799

private theorem aux_5777 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_57775 (enumTryVal_of_cont aux_57776) (enumTryVal_of_cont aux_57777) (enumTryVal_of_cont aux_57778) (enumTryVal_of_cont aux_57779)

theorem ok_5777 :
    enumTryVal 8 20 4 [5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5777)

private theorem p_67965 :
    enumTryVal 8 20 3 [6, 7, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67966 :
    enumTryVal 8 20 3 [6, 7, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67967 :
    enumTryVal 8 20 3 [6, 7, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67968 :
    enumTryVal 8 20 3 [6, 7, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67969 :
    enumTryVal 8 20 3 [6, 7, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6796 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_67965 p_67966 p_67967 p_67968 p_67969

theorem ok_6796 :
    enumTryVal 8 20 4 [6, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6796)

private theorem p_6895 :
    enumTryVal 8 20 4 [6, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6896 :
    enumTryVal 8 20 4 [6, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_68975 :
    enumTryVal 8 20 3 [6, 8, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68976 :
    enumTryVal 8 20 3 [6, 8, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68977 :
    enumTryVal 8 20 3 [6, 8, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68978 :
    enumTryVal 8 20 3 [6, 8, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68979 :
    enumTryVal 8 20 3 [6, 8, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6897 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_68975 p_68976 p_68977 p_68978 p_68979

private theorem p_68985 :
    enumTryVal 8 20 3 [6, 8, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68986 :
    enumTryVal 8 20 3 [6, 8, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68987 :
    enumTryVal 8 20 3 [6, 8, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68988 :
    enumTryVal 8 20 3 [6, 8, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68989 :
    enumTryVal 8 20 3 [6, 8, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6898 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_68985 p_68986 p_68987 p_68988 p_68989

private theorem p_68995 :
    enumTryVal 8 20 3 [6, 8, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68996 :
    enumTryVal 8 20 3 [6, 8, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68997 :
    enumTryVal 8 20 3 [6, 8, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68998 :
    enumTryVal 8 20 3 [6, 8, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68999 :
    enumTryVal 8 20 3 [6, 8, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6899 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_68995 p_68996 p_68997 p_68998 p_68999

private theorem aux_689 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_6895 p_6896 (enumTryVal_of_cont aux_6897) (enumTryVal_of_cont aux_6898) (enumTryVal_of_cont aux_6899)

theorem ok_689 :
    enumTryVal 8 20 5 [6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_689)

end H9D08
