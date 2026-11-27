import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556955 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556956 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556957 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556958 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556959 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555695 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_5556955 p_5556956 p_5556957 p_5556958 p_5556959

private theorem p_5556965 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556966 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556967 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556968 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556969 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555696 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_5556965 p_5556966 p_5556967 p_5556968 p_5556969

private theorem p_555697 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555698 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555699 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55569 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555695) (enumTryVal_of_cont aux_555696) p_555697 p_555698 p_555699

theorem ok_55569 :
    enumTryVal 8 20 3 [5, 5, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55569)

private theorem p_5565795 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565796 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565797 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565798 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565799 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556579 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_5565795 p_5565796 p_5565797 p_5565798 p_5565799

theorem ok_556579 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556579)

private theorem p_5568555 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568556 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568557 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568558 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568559 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556855 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 8, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_5568555 p_5568556 p_5568557 p_5568558 p_5568559

private theorem p_5568565 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568566 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568567 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568568 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5568569 :
    enumTryVal 8 20 1 [5, 5, 6, 8, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556856 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 8, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5568565 p_5568566 p_5568567 p_5568568 p_5568569

private theorem p_556857 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556858 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556859 :
    enumTryVal 8 20 2 [5, 5, 6, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55685 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556855) (enumTryVal_of_cont aux_556856) p_556857 p_556858 p_556859

theorem ok_55685 :
    enumTryVal 8 20 3 [5, 5, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55685)

theorem ok_557668 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

theorem ok_565769 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5666785 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666786 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666787 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666788 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666789 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566678 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_5666785 p_5666786 p_5666787 p_5666788 p_5666789

theorem ok_566678 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566678)

private theorem p_56675855 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675856 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675857 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675858 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675859 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667585 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_56675855 p_56675856 p_56675857 p_56675858 p_56675859

private theorem p_5667586 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667587 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667588 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667589 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566758 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5667585) p_5667586 p_5667587 p_5667588 p_5667589

theorem ok_566758 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566758)

private theorem p_567565 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567566 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_56756755 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56756756 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56756757 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56756758 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56756759 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5675675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 5, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56756755 p_56756756 p_56756757 p_56756758 p_56756759

private theorem p_56756765 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56756766 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56756767 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56756768 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56756769 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5675676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 5, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_56756765 p_56756766 p_56756767 p_56756768 p_56756769

private theorem p_5675677 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675678 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675679 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567567 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5675675) (enumTryVal_of_cont aux_5675676) p_5675677 p_5675678 p_5675679

private theorem p_567568 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567569 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56756 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_567565 p_567566 (enumTryVal_of_cont aux_567567) p_567568 p_567569

theorem ok_56756 :
    enumTryVal 8 20 3 [5, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56756)

private theorem p_567685 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567686 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567687 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567688 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567689 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56768 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_567685 p_567686 p_567687 p_567688 p_567689

theorem ok_56768 :
    enumTryVal 8 20 3 [5, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56768)

private theorem p_567755 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567756 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_56775755 :
    enumTryVal 8 20 0 [5, 6, 7, 7, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56775756 :
    enumTryVal 8 20 0 [5, 6, 7, 7, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56775757 :
    enumTryVal 8 20 0 [5, 6, 7, 7, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56775758 :
    enumTryVal 8 20 0 [5, 6, 7, 7, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56775759 :
    enumTryVal 8 20 0 [5, 6, 7, 7, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5677575 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 7, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56775755 p_56775756 p_56775757 p_56775758 p_56775759

private theorem p_5677576 :
    enumTryVal 8 20 1 [5, 6, 7, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5677577 :
    enumTryVal 8 20 1 [5, 6, 7, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5677578 :
    enumTryVal 8 20 1 [5, 6, 7, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5677579 :
    enumTryVal 8 20 1 [5, 6, 7, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567757 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5677575) p_5677576 p_5677577 p_5677578 p_5677579

private theorem p_567758 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567759 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56775 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_567755 p_567756 (enumTryVal_of_cont aux_567757) p_567758 p_567759

theorem ok_56775 :
    enumTryVal 8 20 3 [5, 6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56775)

private theorem p_568695 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568696 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568697 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568698 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568699 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56869 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_568695 p_568696 p_568697 p_568698 p_568699

theorem ok_56869 :
    enumTryVal 8 20 3 [5, 6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56869)

private theorem p_569975 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569976 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569977 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569978 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569979 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56997 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_569975 p_569976 p_569977 p_569978 p_569979

theorem ok_56997 :
    enumTryVal 8 20 3 [5, 6, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56997)

private theorem p_67875 :
    enumTryVal 8 20 3 [6, 7, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67876 :
    enumTryVal 8 20 3 [6, 7, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67877 :
    enumTryVal 8 20 3 [6, 7, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67878 :
    enumTryVal 8 20 3 [6, 7, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67879 :
    enumTryVal 8 20 3 [6, 7, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6787 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_67875 p_67876 p_67877 p_67878 p_67879

theorem ok_6787 :
    enumTryVal 8 20 4 [6, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6787)

private theorem p_6885 :
    enumTryVal 8 20 4 [6, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6886 :
    enumTryVal 8 20 4 [6, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_68875 :
    enumTryVal 8 20 3 [6, 8, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68876 :
    enumTryVal 8 20 3 [6, 8, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68877 :
    enumTryVal 8 20 3 [6, 8, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68878 :
    enumTryVal 8 20 3 [6, 8, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68879 :
    enumTryVal 8 20 3 [6, 8, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6887 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_68875 p_68876 p_68877 p_68878 p_68879

private theorem p_68885 :
    enumTryVal 8 20 3 [6, 8, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68886 :
    enumTryVal 8 20 3 [6, 8, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68887 :
    enumTryVal 8 20 3 [6, 8, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68888 :
    enumTryVal 8 20 3 [6, 8, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68889 :
    enumTryVal 8 20 3 [6, 8, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6888 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_68885 p_68886 p_68887 p_68888 p_68889

private theorem p_68895 :
    enumTryVal 8 20 3 [6, 8, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68896 :
    enumTryVal 8 20 3 [6, 8, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68897 :
    enumTryVal 8 20 3 [6, 8, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68898 :
    enumTryVal 8 20 3 [6, 8, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68899 :
    enumTryVal 8 20 3 [6, 8, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6889 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_68895 p_68896 p_68897 p_68898 p_68899

private theorem aux_688 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_6885 p_6886 (enumTryVal_of_cont aux_6887) (enumTryVal_of_cont aux_6888) (enumTryVal_of_cont aux_6889)

theorem ok_688 :
    enumTryVal 8 20 5 [6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_688)

end H9D08
