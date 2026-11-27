import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556775 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556776 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556777 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556778 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556779 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555677 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5556775 p_5556776 p_5556777 p_5556778 p_5556779

theorem ok_555677 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555677)

private theorem p_5567555 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55675565 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675566 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675567 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675568 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675569 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567556 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 5, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_55675565 p_55675566 p_55675567 p_55675568 p_55675569

private theorem p_55675575 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675576 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675577 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675578 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675579 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567557 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 5, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_55675575 p_55675576 p_55675577 p_55675578 p_55675579

private theorem p_5567558 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567559 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556755 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_5567555 (enumTryVal_of_cont aux_5567556) (enumTryVal_of_cont aux_5567557) p_5567558 p_5567559

theorem ok_556755 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556755)

theorem ok_557579 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557855 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557856 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557857 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557858 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557859 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55785 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_557855 p_557856 p_557857 p_557858 p_557859

theorem ok_55785 :
    enumTryVal 8 20 3 [5, 5, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55785)

private theorem p_55885 :
    enumTryVal 8 20 3 [5, 5, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55886 :
    enumTryVal 8 20 3 [5, 5, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55887 :
    enumTryVal 8 20 3 [5, 5, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55888 :
    enumTryVal 8 20 3 [5, 5, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55889 :
    enumTryVal 8 20 3 [5, 5, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5588 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_55885 p_55886 p_55887 p_55888 p_55889

theorem ok_5588 :
    enumTryVal 8 20 4 [5, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5588)

private theorem p_55975 :
    enumTryVal 8 20 3 [5, 5, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55976 :
    enumTryVal 8 20 3 [5, 5, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55977 :
    enumTryVal 8 20 3 [5, 5, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55978 :
    enumTryVal 8 20 3 [5, 5, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55979 :
    enumTryVal 8 20 3 [5, 5, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5597 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_55975 p_55976 p_55977 p_55978 p_55979

theorem ok_5597 :
    enumTryVal 8 20 4 [5, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5597)

private theorem p_565695 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5656965 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656966 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656967 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656968 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656969 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565696 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_5656965 p_5656966 p_5656967 p_5656968 p_5656969

private theorem p_565697 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565698 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_565699 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56569 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_565695 (enumTryVal_of_cont aux_565696) p_565697 p_565698 p_565699

theorem ok_56569 :
    enumTryVal 8 20 3 [5, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56569)

private theorem p_5665665 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56656665 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656666 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656667 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656668 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656669 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5665666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 5, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56656665 p_56656666 p_56656667 p_56656668 p_56656669

private theorem p_56656675 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656676 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656677 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656678 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56656679 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5665667 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 5, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_56656675 p_56656676 p_56656677 p_56656678 p_56656679

private theorem p_5665668 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665669 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566566 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5665665 (enumTryVal_of_cont aux_5665666) (enumTryVal_of_cont aux_5665667) p_5665668 p_5665669

theorem ok_566566 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566566)

theorem ok_5667579 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56757755 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757756 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757757 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757758 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757759 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5675775 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 5, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56757755 p_56757756 p_56757757 p_56757758 p_56757759

private theorem p_5675776 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675777 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675778 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675779 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567577 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5675775) p_5675776 p_5675777 p_5675778 p_5675779

theorem ok_567577 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_567577)

private theorem p_567655 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5676565 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676566 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676567 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676568 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676569 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567656 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5676565 p_5676566 p_5676567 p_5676568 p_5676569

private theorem p_56765755 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56765756 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56765757 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56765758 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56765759 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5676575 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 6, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56765755 p_56765756 p_56765757 p_56765758 p_56765759

private theorem p_56765765 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56765766 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56765767 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56765768 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56765769 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5676576 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 6, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_56765765 p_56765766 p_56765767 p_56765768 p_56765769

private theorem p_5676577 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676578 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676579 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567657 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5676575) (enumTryVal_of_cont aux_5676576) p_5676577 p_5676578 p_5676579

private theorem p_567658 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567659 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56765 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_567655 (enumTryVal_of_cont aux_567656) (enumTryVal_of_cont aux_567657) p_567658 p_567659

theorem ok_56765 :
    enumTryVal 8 20 3 [5, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56765)

private theorem p_568755 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568756 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568757 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568758 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568759 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56875 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_568755 p_568756 p_568757 p_568758 p_568759

theorem ok_56875 :
    enumTryVal 8 20 3 [5, 6, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56875)

private theorem p_568855 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568856 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568857 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568858 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568859 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56885 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_568855 p_568856 p_568857 p_568858 p_568859

theorem ok_56885 :
    enumTryVal 8 20 3 [5, 6, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56885)

private theorem p_58965 :
    enumTryVal 8 20 3 [5, 8, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58966 :
    enumTryVal 8 20 3 [5, 8, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58967 :
    enumTryVal 8 20 3 [5, 8, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58968 :
    enumTryVal 8 20 3 [5, 8, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58969 :
    enumTryVal 8 20 3 [5, 8, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5896 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_58965 p_58966 p_58967 p_58968 p_58969

theorem ok_5896 :
    enumTryVal 8 20 4 [5, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5896)

end H9D08
