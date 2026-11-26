import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5569655 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569656 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569657 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569658 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569659 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556965 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 9, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5569655 p_5569656 p_5569657 p_5569658 p_5569659

private theorem p_5569665 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569666 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569667 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569668 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5569669 :
    enumTryVal 8 20 1 [5, 5, 6, 9, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556966 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 9, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5569665 p_5569666 p_5569667 p_5569668 p_5569669

private theorem p_556967 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556968 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556969 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55696 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556965) (enumTryVal_of_cont aux_556966) p_556967 p_556968 p_556969

theorem ok_55696 :
    enumTryVal 8 20 3 [5, 5, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55696)

private theorem p_557685 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557686 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557687 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557688 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557689 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55768 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_557685 p_557686 p_557687 p_557688 p_557689

theorem ok_55768 :
    enumTryVal 8 20 3 [5, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55768)

private theorem p_557865 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557866 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557867 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557868 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557869 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55786 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_557865 p_557866 p_557867 p_557868 p_557869

theorem ok_55786 :
    enumTryVal 8 20 3 [5, 5, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55786)

theorem ok_565679 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5657675 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657676 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657677 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657678 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657679 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565767 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5657675 p_5657676 p_5657677 p_5657678 p_5657679

theorem ok_565767 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565767)

theorem ok_565768 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

theorem ok_56666666 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667665 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667666 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667667 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667668 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667669 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56667665 p_56667666 p_56667667 p_56667668 p_56667669

theorem ok_5666766 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5666766)

private theorem p_566865 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5668665 :
    enumTryVal 8 20 1 [5, 6, 6, 8, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5668666 :
    enumTryVal 8 20 1 [5, 6, 6, 8, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5668667 :
    enumTryVal 8 20 1 [5, 6, 6, 8, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5668668 :
    enumTryVal 8 20 1 [5, 6, 6, 8, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5668669 :
    enumTryVal 8 20 1 [5, 6, 6, 8, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566866 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5668665 p_5668666 p_5668667 p_5668668 p_5668669

private theorem p_566867 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566868 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566869 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56686 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_566865 (enumTryVal_of_cont aux_566866) p_566867 p_566868 p_566869

theorem ok_56686 :
    enumTryVal 8 20 3 [5, 6, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56686)

private theorem p_566955 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566956 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566957 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566958 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566959 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56695 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_566955 p_566956 p_566957 p_566958 p_566959

theorem ok_56695 :
    enumTryVal 8 20 3 [5, 6, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56695)

private theorem p_567775 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567776 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567777 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567778 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567779 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56777 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_567775 p_567776 p_567777 p_567778 p_567779

theorem ok_56777 :
    enumTryVal 8 20 3 [5, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56777)

theorem ok_575768 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

theorem ok_6666669 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

theorem ok_66669 :
    enumTryVal 8 20 3 [6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

end H9D08
