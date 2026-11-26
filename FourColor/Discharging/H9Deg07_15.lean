import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_555785 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555786 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555787 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555788 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555789 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55578 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_555785 p_555786 p_555787 p_555788 p_555789

theorem ok_55578 :
    enumTryVal 7 10 2 [5, 5, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55578)

private theorem p_555855 :
    enumTryVal 7 10 1 [5, 5, 5, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555856 :
    enumTryVal 7 10 1 [5, 5, 5, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555857 :
    enumTryVal 7 10 1 [5, 5, 5, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555858 :
    enumTryVal 7 10 1 [5, 5, 5, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555859 :
    enumTryVal 7 10 1 [5, 5, 5, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55585 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_555855 p_555856 p_555857 p_555858 p_555859

private theorem p_55586 :
    enumTryVal 7 10 2 [5, 5, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55587 :
    enumTryVal 7 10 2 [5, 5, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55588 :
    enumTryVal 7 10 2 [5, 5, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55589 :
    enumTryVal 7 10 2 [5, 5, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5558 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55585) p_55586 p_55587 p_55588 p_55589

theorem ok_5558 :
    enumTryVal 7 10 3 [5, 5, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5558)

private theorem p_55595 :
    enumTryVal 7 10 2 [5, 5, 5, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55596 :
    enumTryVal 7 10 2 [5, 5, 5, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55597 :
    enumTryVal 7 10 2 [5, 5, 5, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55598 :
    enumTryVal 7 10 2 [5, 5, 5, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55599 :
    enumTryVal 7 10 2 [5, 5, 5, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5559 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_55595 p_55596 p_55597 p_55598 p_55599

theorem ok_5559 :
    enumTryVal 7 10 3 [5, 5, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5559)

private theorem p_55655 :
    enumTryVal 7 10 2 [5, 5, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_556565 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556566 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556567 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556568 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556569 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55656 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_556565 p_556566 p_556567 p_556568 p_556569

private theorem p_556575 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556576 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556577 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556578 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556579 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55657 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_556575 p_556576 p_556577 p_556578 p_556579

private theorem p_556585 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556586 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556587 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556588 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556589 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55658 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_556585 p_556586 p_556587 p_556588 p_556589

private theorem p_556595 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556596 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556597 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556598 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556599 :
    enumTryVal 7 10 1 [5, 5, 6, 5, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55659 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_556595 p_556596 p_556597 p_556598 p_556599

private theorem aux_5565 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_55655 (enumTryVal_of_cont aux_55656) (enumTryVal_of_cont aux_55657) (enumTryVal_of_cont aux_55658) (enumTryVal_of_cont aux_55659)

theorem ok_5565 :
    enumTryVal 7 10 3 [5, 5, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5565)

private theorem p_55885 :
    enumTryVal 7 10 2 [5, 5, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55886 :
    enumTryVal 7 10 2 [5, 5, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55887 :
    enumTryVal 7 10 2 [5, 5, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55888 :
    enumTryVal 7 10 2 [5, 5, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55889 :
    enumTryVal 7 10 2 [5, 5, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5588 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_55885 p_55886 p_55887 p_55888 p_55889

theorem ok_5588 :
    enumTryVal 7 10 3 [5, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5588)

private theorem p_565695 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565696 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565697 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565698 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565699 :
    enumTryVal 7 10 1 [5, 6, 5, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56569 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_565695 p_565696 p_565697 p_565698 p_565699

theorem ok_56569 :
    enumTryVal 7 10 2 [5, 6, 5, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56569)

private theorem p_567955 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567956 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567957 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567958 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567959 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56795 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_567955 p_567956 p_567957 p_567958 p_567959

private theorem p_567965 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567966 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567967 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567968 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567969 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56796 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_567965 p_567966 p_567967 p_567968 p_567969

private theorem p_567975 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567976 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567977 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567978 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567979 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56797 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_567975 p_567976 p_567977 p_567978 p_567979

private theorem p_56798 :
    enumTryVal 7 10 2 [5, 6, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_567995 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567996 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567997 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567998 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567999 :
    enumTryVal 7 10 1 [5, 6, 7, 9, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56799 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_567995 p_567996 p_567997 p_567998 p_567999

private theorem aux_5679 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56795) (enumTryVal_of_cont aux_56796) (enumTryVal_of_cont aux_56797) p_56798 (enumTryVal_of_cont aux_56799)

theorem ok_5679 :
    enumTryVal 7 10 3 [5, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5679)

private theorem p_576855 :
    enumTryVal 7 10 1 [5, 7, 6, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576856 :
    enumTryVal 7 10 1 [5, 7, 6, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576857 :
    enumTryVal 7 10 1 [5, 7, 6, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576858 :
    enumTryVal 7 10 1 [5, 7, 6, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576859 :
    enumTryVal 7 10 1 [5, 7, 6, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57685 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_576855 p_576856 p_576857 p_576858 p_576859

private theorem p_57686 :
    enumTryVal 7 10 2 [5, 7, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57687 :
    enumTryVal 7 10 2 [5, 7, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57688 :
    enumTryVal 7 10 2 [5, 7, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57689 :
    enumTryVal 7 10 2 [5, 7, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5768 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_57685) p_57686 p_57687 p_57688 p_57689

theorem ok_5768 :
    enumTryVal 7 10 3 [5, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5768)

theorem ok_5885 :
    enumTryVal 7 10 3 [5, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_66685 :
    enumTryVal 7 10 2 [6, 6, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_666865 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666866 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666867 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666868 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666869 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66686 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_666865 p_666866 p_666867 p_666868 p_666869

private theorem p_666875 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666876 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666877 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666878 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666879 :
    enumTryVal 7 10 1 [6, 6, 6, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66687 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_666875 p_666876 p_666877 p_666878 p_666879

private theorem p_66688 :
    enumTryVal 7 10 2 [6, 6, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66689 :
    enumTryVal 7 10 2 [6, 6, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6668 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_66685 (enumTryVal_of_cont aux_66686) (enumTryVal_of_cont aux_66687) p_66688 p_66689

theorem ok_6668 :
    enumTryVal 7 10 3 [6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6668)

private theorem p_67885 :
    enumTryVal 7 10 2 [6, 7, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67886 :
    enumTryVal 7 10 2 [6, 7, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67887 :
    enumTryVal 7 10 2 [6, 7, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67888 :
    enumTryVal 7 10 2 [6, 7, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67889 :
    enumTryVal 7 10 2 [6, 7, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6788 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_67885 p_67886 p_67887 p_67888 p_67889

theorem ok_6788 :
    enumTryVal 7 10 3 [6, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6788)

private theorem p_785 :
    enumTryVal 7 10 4 [7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_786 :
    enumTryVal 7 10 4 [7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_787 :
    enumTryVal 7 10 4 [7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_7885 :
    enumTryVal 7 10 3 [7, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7886 :
    enumTryVal 7 10 3 [7, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7887 :
    enumTryVal 7 10 3 [7, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7888 :
    enumTryVal 7 10 3 [7, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7889 :
    enumTryVal 7 10 3 [7, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_788 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_7885 p_7886 p_7887 p_7888 p_7889

private theorem p_789 :
    enumTryVal 7 10 4 [7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem aux_78 :
    enumDegDPAux 7 outR inBClq embReqs 10 5 [7, 8] 0 = true :=
  enumDegDPAux_of_vals p_785 p_786 p_787 (enumTryVal_of_cont aux_788) p_789

theorem ok_78 :
    enumTryVal 7 10 5 [7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true :=
  (enumTryVal_of_cont aux_78)

end H9D07
