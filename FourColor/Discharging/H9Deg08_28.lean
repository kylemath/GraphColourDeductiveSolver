import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_55559 :
    enumTryVal 8 20 3 [5, 5, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_5557585 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557586 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557587 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557588 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557589 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555758 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_5557585 p_5557586 p_5557587 p_5557588 p_5557589

theorem ok_555758 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555758)

private theorem p_5566695 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566696 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566697 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566698 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566699 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556669 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_5566695 p_5566696 p_5566697 p_5566698 p_5566699

theorem ok_556669 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556669)

private theorem p_5567595 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567596 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567597 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567598 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567599 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556759 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_5567595 p_5567596 p_5567597 p_5567598 p_5567599

theorem ok_556759 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556759)

private theorem p_5576755 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576756 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576757 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576758 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576759 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557675 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5576755 p_5576756 p_5576757 p_5576758 p_5576759

private theorem p_55767655 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55767656 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55767657 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55767658 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55767659 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5576765 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 6, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_55767655 p_55767656 p_55767657 p_55767658 p_55767659

private theorem p_5576766 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576767 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576768 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576769 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557676 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5576765) p_5576766 p_5576767 p_5576768 p_5576769

private theorem p_557677 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557678 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557679 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55767 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_557675) (enumTryVal_of_cont aux_557676) p_557677 p_557678 p_557679

theorem ok_55767 :
    enumTryVal 8 20 3 [5, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55767)

private theorem p_557765 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5577665 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577666 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577667 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577668 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577669 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557766 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5577665 p_5577666 p_5577667 p_5577668 p_5577669

private theorem p_557767 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557768 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557769 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55776 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_557765 (enumTryVal_of_cont aux_557766) p_557767 p_557768 p_557769

theorem ok_55776 :
    enumTryVal 8 20 3 [5, 5, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55776)

private theorem p_565755 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5657565 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657566 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657567 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657568 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657569 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565756 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5657565 p_5657566 p_5657567 p_5657568 p_5657569

private theorem p_5657575 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657576 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657577 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657578 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657579 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565757 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5657575 p_5657576 p_5657577 p_5657578 p_5657579

private theorem p_565758 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565759 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56575 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_565755 (enumTryVal_of_cont aux_565756) (enumTryVal_of_cont aux_565757) p_565758 p_565759

theorem ok_56575 :
    enumTryVal 8 20 3 [5, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56575)

theorem ok_566578 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_56676655 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676656 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676657 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676658 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56676659 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667665 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_56676655 p_56676656 p_56676657 p_56676658 p_56676659

theorem ok_5667665 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5667665)

private theorem p_568885 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568886 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568887 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568888 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568889 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56888 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_568885 p_568886 p_568887 p_568888 p_568889

theorem ok_56888 :
    enumTryVal 8 20 3 [5, 6, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56888)

private theorem p_569995 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569996 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569997 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569998 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569999 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56999 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_569995 p_569996 p_569997 p_569998 p_569999

theorem ok_56999 :
    enumTryVal 8 20 3 [5, 6, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56999)

private theorem p_57695 :
    enumTryVal 8 20 3 [5, 7, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_576965 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576966 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576967 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576968 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576969 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57696 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_576965 p_576966 p_576967 p_576968 p_576969

private theorem p_576975 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576976 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576977 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576978 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576979 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57697 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_576975 p_576976 p_576977 p_576978 p_576979

private theorem p_576985 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576986 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576987 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576988 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576989 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57698 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_576985 p_576986 p_576987 p_576988 p_576989

private theorem p_576995 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576996 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576997 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576998 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576999 :
    enumTryVal 8 20 2 [5, 7, 6, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57699 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_576995 p_576996 p_576997 p_576998 p_576999

private theorem aux_5769 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_57695 (enumTryVal_of_cont aux_57696) (enumTryVal_of_cont aux_57697) (enumTryVal_of_cont aux_57698) (enumTryVal_of_cont aux_57699)

theorem ok_5769 :
    enumTryVal 8 20 4 [5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5769)

theorem ok_66668 :
    enumTryVal 8 20 3 [6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67775 :
    enumTryVal 8 20 3 [6, 7, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67776 :
    enumTryVal 8 20 3 [6, 7, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67777 :
    enumTryVal 8 20 3 [6, 7, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_677785 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_677786 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_677787 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_677788 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_677789 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_67778 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 7, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_677785 p_677786 p_677787 p_677788 p_677789

private theorem p_677795 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_677796 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_677797 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_677798 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_677799 :
    enumTryVal 8 20 2 [6, 7, 7, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_67779 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 7, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_677795 p_677796 p_677797 p_677798 p_677799

private theorem aux_6777 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_67775 p_67776 p_67777 (enumTryVal_of_cont aux_67778) (enumTryVal_of_cont aux_67779)

theorem ok_6777 :
    enumTryVal 8 20 4 [6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6777)

end H9D08
