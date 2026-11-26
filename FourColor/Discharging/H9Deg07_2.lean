import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 7 10 3 [5, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 4 [6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true ∧
    enumTryVal 7 10 3 [6, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

theorem ok_5756 :
    enumTryVal 7 10 3 [5, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.1

theorem ok_665 :
    enumTryVal 7 10 4 [6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  pruned_ok.2.1

theorem ok_6775 :
    enumTryVal 7 10 3 [6, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.2.2

private theorem p_55875 :
    enumTryVal 7 10 2 [5, 5, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55876 :
    enumTryVal 7 10 2 [5, 5, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55877 :
    enumTryVal 7 10 2 [5, 5, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55878 :
    enumTryVal 7 10 2 [5, 5, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55879 :
    enumTryVal 7 10 2 [5, 5, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5587 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_55875 p_55876 p_55877 p_55878 p_55879

theorem ok_5587 :
    enumTryVal 7 10 3 [5, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5587)

private theorem p_55955 :
    enumTryVal 7 10 2 [5, 5, 9, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55956 :
    enumTryVal 7 10 2 [5, 5, 9, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55957 :
    enumTryVal 7 10 2 [5, 5, 9, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55958 :
    enumTryVal 7 10 2 [5, 5, 9, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55959 :
    enumTryVal 7 10 2 [5, 5, 9, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5595 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_55955 p_55956 p_55957 p_55958 p_55959

private theorem p_55965 :
    enumTryVal 7 10 2 [5, 5, 9, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55966 :
    enumTryVal 7 10 2 [5, 5, 9, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55967 :
    enumTryVal 7 10 2 [5, 5, 9, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55968 :
    enumTryVal 7 10 2 [5, 5, 9, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55969 :
    enumTryVal 7 10 2 [5, 5, 9, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5596 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_55965 p_55966 p_55967 p_55968 p_55969

private theorem p_5597 :
    enumTryVal 7 10 3 [5, 5, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5598 :
    enumTryVal 7 10 3 [5, 5, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5599 :
    enumTryVal 7 10 3 [5, 5, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_559 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5595) (enumTryVal_of_cont aux_5596) p_5597 p_5598 p_5599

theorem ok_559 :
    enumTryVal 7 10 4 [5, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_559)

private theorem p_565765 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565766 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565767 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565768 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565769 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56576 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_565765 p_565766 p_565767 p_565768 p_565769

theorem ok_56576 :
    enumTryVal 7 10 2 [5, 6, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56576)

private theorem p_566695 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5666965 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666966 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666967 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666968 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666969 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566696 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_5666965 p_5666966 p_5666967 p_5666968 p_5666969

private theorem p_5666975 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666976 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666977 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666978 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666979 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 9, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566697 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_5666975 p_5666976 p_5666977 p_5666978 p_5666979

private theorem p_566698 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566699 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56669 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_566695 (enumTryVal_of_cont aux_566696) (enumTryVal_of_cont aux_566697) p_566698 p_566699

theorem ok_56669 :
    enumTryVal 7 10 2 [5, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56669)

private theorem p_5667655 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667656 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667657 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667658 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667659 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566765 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5667655 p_5667656 p_5667657 p_5667658 p_5667659

private theorem p_5667665 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667666 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667667 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667668 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667669 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566766 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5667665 p_5667666 p_5667667 p_5667668 p_5667669

private theorem p_5667675 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667676 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667677 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667678 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5667679 :
    enumTryVal 7 10 0 [5, 6, 6, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566767 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5667675 p_5667676 p_5667677 p_5667678 p_5667679

private theorem p_566768 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566769 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56676 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_566765) (enumTryVal_of_cont aux_566766) (enumTryVal_of_cont aux_566767) p_566768 p_566769

theorem ok_56676 :
    enumTryVal 7 10 2 [5, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56676)

private theorem p_566965 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5669665 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5669666 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5669667 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5669668 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5669669 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566966 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 9, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5669665 p_5669666 p_5669667 p_5669668 p_5669669

private theorem p_566967 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566968 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566969 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56696 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_566965 (enumTryVal_of_cont aux_566966) p_566967 p_566968 p_566969

theorem ok_56696 :
    enumTryVal 7 10 2 [5, 6, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56696)

private theorem p_56995 :
    enumTryVal 7 10 2 [5, 6, 9, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56996 :
    enumTryVal 7 10 2 [5, 6, 9, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56997 :
    enumTryVal 7 10 2 [5, 6, 9, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56998 :
    enumTryVal 7 10 2 [5, 6, 9, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56999 :
    enumTryVal 7 10 2 [5, 6, 9, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5699 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_56995 p_56996 p_56997 p_56998 p_56999

theorem ok_5699 :
    enumTryVal 7 10 3 [5, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5699)

private theorem p_575795 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575796 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575797 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575798 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575799 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57579 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_575795 p_575796 p_575797 p_575798 p_575799

theorem ok_57579 :
    enumTryVal 7 10 2 [5, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57579)

private theorem p_57985 :
    enumTryVal 7 10 2 [5, 7, 9, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57986 :
    enumTryVal 7 10 2 [5, 7, 9, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57987 :
    enumTryVal 7 10 2 [5, 7, 9, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57988 :
    enumTryVal 7 10 2 [5, 7, 9, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57989 :
    enumTryVal 7 10 2 [5, 7, 9, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5798 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_57985 p_57986 p_57987 p_57988 p_57989

theorem ok_5798 :
    enumTryVal 7 10 3 [5, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5798)

private theorem p_5965 :
    enumTryVal 7 10 3 [5, 9, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5966 :
    enumTryVal 7 10 3 [5, 9, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5967 :
    enumTryVal 7 10 3 [5, 9, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5968 :
    enumTryVal 7 10 3 [5, 9, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5969 :
    enumTryVal 7 10 3 [5, 9, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_596 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_5965 p_5966 p_5967 p_5968 p_5969

theorem ok_596 :
    enumTryVal 7 10 4 [5, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_596)

end H9D07
