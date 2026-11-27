import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556665 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55566665 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566666 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566667 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566668 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566669 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5556666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 5, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55566665 p_55566666 p_55566667 p_55566668 p_55566669

private theorem p_55566675 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566676 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566677 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566678 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55566679 :
    enumTryVal 8 20 0 [5, 5, 5, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5556667 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 5, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_55566675 p_55566676 p_55566677 p_55566678 p_55566679

private theorem p_5556668 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556669 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555666 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5556665 (enumTryVal_of_cont aux_5556666) (enumTryVal_of_cont aux_5556667) p_5556668 p_5556669

theorem ok_555666 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555666)

private theorem p_5556755 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556756 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556757 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556758 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556759 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555675 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5556755 p_5556756 p_5556757 p_5556758 p_5556759

theorem ok_555675 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555675)

private theorem p_55675855 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675856 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675857 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675858 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675859 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567585 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_55675855 p_55675856 p_55675857 p_55675858 p_55675859

private theorem p_5567586 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567587 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567588 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567589 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556758 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5567585) p_5567586 p_5567587 p_5567588 p_5567589

theorem ok_556758 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556758)

private theorem p_55875 :
    enumTryVal 8 20 3 [5, 5, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55876 :
    enumTryVal 8 20 3 [5, 5, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55877 :
    enumTryVal 8 20 3 [5, 5, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55878 :
    enumTryVal 8 20 3 [5, 5, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55879 :
    enumTryVal 8 20 3 [5, 5, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5587 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_55875 p_55876 p_55877 p_55878 p_55879

theorem ok_5587 :
    enumTryVal 8 20 4 [5, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5587)

private theorem p_565785 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565786 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565787 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565788 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565789 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56578 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_565785 p_565786 p_565787 p_565788 p_565789

theorem ok_56578 :
    enumTryVal 8 20 3 [5, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56578)

private theorem p_56666655 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666656 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666657 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666658 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666659 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666665 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_56666655 p_56666656 p_56666657 p_56666658 p_56666659

theorem ok_5666665 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5666665)

private theorem p_5666955 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666956 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666957 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666958 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666959 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566695 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_5666955 p_5666956 p_5666957 p_5666958 p_5666959

private theorem p_5666965 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666966 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666967 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666968 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666969 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566696 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_5666965 p_5666966 p_5666967 p_5666968 p_5666969

private theorem p_5666975 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666976 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666977 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666978 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666979 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566697 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_5666975 p_5666976 p_5666977 p_5666978 p_5666979

private theorem p_5666985 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666986 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666987 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666988 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666989 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566698 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_5666985 p_5666986 p_5666987 p_5666988 p_5666989

private theorem p_5666995 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666996 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666997 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666998 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666999 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566699 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_5666995 p_5666996 p_5666997 p_5666998 p_5666999

private theorem aux_56669 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_566695) (enumTryVal_of_cont aux_566696) (enumTryVal_of_cont aux_566697) (enumTryVal_of_cont aux_566698) (enumTryVal_of_cont aux_566699)

theorem ok_56669 :
    enumTryVal 8 20 3 [5, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56669)

theorem ok_5667578 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_566885 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566886 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566887 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566888 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566889 :
    enumTryVal 8 20 2 [5, 6, 6, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56688 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_566885 p_566886 p_566887 p_566888 p_566889

theorem ok_56688 :
    enumTryVal 8 20 3 [5, 6, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56688)

private theorem p_567785 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567786 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567787 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567788 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567789 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56778 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_567785 p_567786 p_567787 p_567788 p_567789

theorem ok_56778 :
    enumTryVal 8 20 3 [5, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56778)

private theorem p_569895 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569896 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569897 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569898 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569899 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56989 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_569895 p_569896 p_569897 p_569898 p_569899

theorem ok_56989 :
    enumTryVal 8 20 3 [5, 6, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56989)

private theorem p_57576755 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576756 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576757 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576758 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576759 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5757675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 7, 5, 7, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_57576755 p_57576756 p_57576757 p_57576758 p_57576759

private theorem p_57576765 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576766 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576767 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576768 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576769 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5757676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 7, 5, 7, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_57576765 p_57576766 p_57576767 p_57576768 p_57576769

private theorem p_5757677 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5757678 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5757679 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_575767 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 5, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5757675) (enumTryVal_of_cont aux_5757676) p_5757677 p_5757678 p_5757679

theorem ok_575767 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_575767)

private theorem p_57965 :
    enumTryVal 8 20 3 [5, 7, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57966 :
    enumTryVal 8 20 3 [5, 7, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57967 :
    enumTryVal 8 20 3 [5, 7, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_579685 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579686 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579687 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579688 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579689 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57968 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_579685 p_579686 p_579687 p_579688 p_579689

private theorem p_579695 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579696 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579697 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579698 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_579699 :
    enumTryVal 8 20 2 [5, 7, 9, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57969 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 9, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_579695 p_579696 p_579697 p_579698 p_579699

private theorem aux_5796 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_57965 p_57966 p_57967 (enumTryVal_of_cont aux_57968) (enumTryVal_of_cont aux_57969)

theorem ok_5796 :
    enumTryVal 8 20 4 [5, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5796)

private theorem p_5985 :
    enumTryVal 8 20 4 [5, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5986 :
    enumTryVal 8 20 4 [5, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5987 :
    enumTryVal 8 20 4 [5, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5988 :
    enumTryVal 8 20 4 [5, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5989 :
    enumTryVal 8 20 4 [5, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_598 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_5985 p_5986 p_5987 p_5988 p_5989

theorem ok_598 :
    enumTryVal 8 20 5 [5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_598)

end H9D08
