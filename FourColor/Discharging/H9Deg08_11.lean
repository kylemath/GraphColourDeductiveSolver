import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_555768 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5565955 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565956 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565957 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565958 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565959 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556595 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_5565955 p_5565956 p_5565957 p_5565958 p_5565959

private theorem p_5565965 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565966 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565967 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565968 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565969 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556596 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_5565965 p_5565966 p_5565967 p_5565968 p_5565969

private theorem p_5565975 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565976 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565977 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565978 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565979 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556597 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_5565975 p_5565976 p_5565977 p_5565978 p_5565979

private theorem p_5565985 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565986 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565987 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565988 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565989 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556598 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_5565985 p_5565986 p_5565987 p_5565988 p_5565989

private theorem p_5565995 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565996 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565997 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565998 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565999 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556599 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_5565995 p_5565996 p_5565997 p_5565998 p_5565999

private theorem aux_55659 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556595) (enumTryVal_of_cont aux_556596) (enumTryVal_of_cont aux_556597) (enumTryVal_of_cont aux_556598) (enumTryVal_of_cont aux_556599)

theorem ok_55659 :
    enumTryVal 8 20 3 [5, 5, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55659)

private theorem p_5566565 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566566 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566567 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566568 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566569 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556656 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5566565 p_5566566 p_5566567 p_5566568 p_5566569

theorem ok_556656 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556656)

private theorem p_5656665 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56566665 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566666 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566667 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566668 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566669 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5656666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 5, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56566665 p_56566666 p_56566667 p_56566668 p_56566669

private theorem p_56566675 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566676 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566677 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566678 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56566679 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5656667 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 5, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_56566675 p_56566676 p_56566677 p_56566678 p_56566679

private theorem p_5656668 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656669 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565666 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5656665 (enumTryVal_of_cont aux_5656666) (enumTryVal_of_cont aux_5656667) p_5656668 p_5656669

theorem ok_565666 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565666)

private theorem p_565685 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5656865 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656866 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656867 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656868 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656869 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565686 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_5656865 p_5656866 p_5656867 p_5656868 p_5656869

private theorem p_565687 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565688 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565689 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56568 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_565685 (enumTryVal_of_cont aux_565686) p_565687 p_565688 p_565689

theorem ok_56568 :
    enumTryVal 8 20 3 [5, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56568)

private theorem p_565855 :
    enumTryVal 8 20 2 [5, 6, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5658565 :
    enumTryVal 8 20 1 [5, 6, 5, 8, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5658566 :
    enumTryVal 8 20 1 [5, 6, 5, 8, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5658567 :
    enumTryVal 8 20 1 [5, 6, 5, 8, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5658568 :
    enumTryVal 8 20 1 [5, 6, 5, 8, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5658569 :
    enumTryVal 8 20 1 [5, 6, 5, 8, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565856 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 8, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5658565 p_5658566 p_5658567 p_5658568 p_5658569

private theorem p_565857 :
    enumTryVal 8 20 2 [5, 6, 5, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565858 :
    enumTryVal 8 20 2 [5, 6, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565859 :
    enumTryVal 8 20 2 [5, 6, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56585 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_565855 (enumTryVal_of_cont aux_565856) p_565857 p_565858 p_565859

private theorem p_565865 :
    enumTryVal 8 20 2 [5, 6, 5, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565866 :
    enumTryVal 8 20 2 [5, 6, 5, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565867 :
    enumTryVal 8 20 2 [5, 6, 5, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565868 :
    enumTryVal 8 20 2 [5, 6, 5, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565869 :
    enumTryVal 8 20 2 [5, 6, 5, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56586 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_565865 p_565866 p_565867 p_565868 p_565869

private theorem p_56587 :
    enumTryVal 8 20 3 [5, 6, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_56588 :
    enumTryVal 8 20 3 [5, 6, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_56589 :
    enumTryVal 8 20 3 [5, 6, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5658 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56585) (enumTryVal_of_cont aux_56586) p_56587 p_56588 p_56589

theorem ok_5658 :
    enumTryVal 8 20 4 [5, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5658)

private theorem p_5665775 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665776 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665777 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665778 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665779 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566577 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5665775 p_5665776 p_5665777 p_5665778 p_5665779

theorem ok_566577 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566577)

theorem ok_566768 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566985 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566986 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566987 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566988 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566989 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56698 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_566985 p_566986 p_566987 p_566988 p_566989

theorem ok_56698 :
    enumTryVal 8 20 3 [5, 6, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56698)

private theorem p_568975 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568976 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568977 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568978 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568979 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56897 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_568975 p_568976 p_568977 p_568978 p_568979

theorem ok_56897 :
    enumTryVal 8 20 3 [5, 6, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56897)

private theorem p_569695 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569696 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569697 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569698 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569699 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56969 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_569695 p_569696 p_569697 p_569698 p_569699

theorem ok_56969 :
    enumTryVal 8 20 3 [5, 6, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56969)

private theorem p_57885 :
    enumTryVal 8 20 3 [5, 7, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_578865 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578866 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578867 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578868 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578869 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57886 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_578865 p_578866 p_578867 p_578868 p_578869

private theorem p_578875 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578876 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578877 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578878 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578879 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57887 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_578875 p_578876 p_578877 p_578878 p_578879

private theorem p_578885 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578886 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578887 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578888 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578889 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57888 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_578885 p_578886 p_578887 p_578888 p_578889

private theorem p_578895 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578896 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578897 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578898 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578899 :
    enumTryVal 8 20 2 [5, 7, 8, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57889 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_578895 p_578896 p_578897 p_578898 p_578899

private theorem aux_5788 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_57885 (enumTryVal_of_cont aux_57886) (enumTryVal_of_cont aux_57887) (enumTryVal_of_cont aux_57888) (enumTryVal_of_cont aux_57889)

theorem ok_5788 :
    enumTryVal 8 20 4 [5, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5788)

private theorem p_67795 :
    enumTryVal 8 20 3 [6, 7, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67796 :
    enumTryVal 8 20 3 [6, 7, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67797 :
    enumTryVal 8 20 3 [6, 7, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67798 :
    enumTryVal 8 20 3 [6, 7, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67799 :
    enumTryVal 8 20 3 [6, 7, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6779 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_67795 p_67796 p_67797 p_67798 p_67799

theorem ok_6779 :
    enumTryVal 8 20 4 [6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6779)

private theorem p_67885 :
    enumTryVal 8 20 3 [6, 7, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67886 :
    enumTryVal 8 20 3 [6, 7, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67887 :
    enumTryVal 8 20 3 [6, 7, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67888 :
    enumTryVal 8 20 3 [6, 7, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67889 :
    enumTryVal 8 20 3 [6, 7, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6788 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_67885 p_67886 p_67887 p_67888 p_67889

theorem ok_6788 :
    enumTryVal 8 20 4 [6, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6788)

end H9D08
