import H9Deg06Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D06
open DampedB2Core H9CircularDP

private theorem p_5565 :
    enumTryVal 6 0 2 [5, 5, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5566 :
    enumTryVal 6 0 2 [5, 5, 6] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5567 :
    enumTryVal 6 0 2 [5, 5, 6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5568 :
    enumTryVal 6 0 2 [5, 5, 6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5569 :
    enumTryVal 6 0 2 [5, 5, 6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_556 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5565 p_5566 p_5567 p_5568 p_5569

theorem ok_556 :
    enumTryVal 6 0 3 [5, 5] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_556)

private theorem p_5655 :
    enumTryVal 6 0 2 [5, 6, 5] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5656 :
    enumTryVal 6 0 2 [5, 6, 5] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5657 :
    enumTryVal 6 0 2 [5, 6, 5] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5658 :
    enumTryVal 6 0 2 [5, 6, 5] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5659 :
    enumTryVal 6 0 2 [5, 6, 5] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_565 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5655 p_5656 p_5657 p_5658 p_5659

theorem ok_565 :
    enumTryVal 6 0 3 [5, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_565)

theorem ok_5665 :
    enumTryVal 6 0 2 [5, 6, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_56665 :
    enumTryVal 6 0 1 [5, 6, 6, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 1) = true := by
  decide +kernel

private theorem p_56666 :
    enumTryVal 6 0 1 [5, 6, 6, 6] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 1) = true := by
  decide +kernel

private theorem p_56667 :
    enumTryVal 6 0 1 [5, 6, 6, 6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 1) = true := by
  decide +kernel

private theorem p_56668 :
    enumTryVal 6 0 1 [5, 6, 6, 6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 1) = true := by
  decide +kernel

private theorem p_56669 :
    enumTryVal 6 0 1 [5, 6, 6, 6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 1) = true := by
  decide +kernel

private theorem aux_5666 :
    enumDegDPAux 6 outR inBClq embReqs 0 2 [5, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56665 p_56666 p_56667 p_56668 p_56669

theorem ok_5666 :
    enumTryVal 6 0 2 [5, 6, 6] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true :=
  (enumTryVal_of_cont aux_5666)

theorem ok_5668 :
    enumTryVal 6 0 2 [5, 6, 6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5675 :
    enumTryVal 6 0 2 [5, 6, 7] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5676 :
    enumTryVal 6 0 2 [5, 6, 7] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5677 :
    enumTryVal 6 0 2 [5, 6, 7] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5678 :
    enumTryVal 6 0 2 [5, 6, 7] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5679 :
    enumTryVal 6 0 2 [5, 6, 7] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_567 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5675 p_5676 p_5677 p_5678 p_5679

theorem ok_567 :
    enumTryVal 6 0 3 [5, 6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_567)

private theorem p_5695 :
    enumTryVal 6 0 2 [5, 6, 9] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5696 :
    enumTryVal 6 0 2 [5, 6, 9] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5697 :
    enumTryVal 6 0 2 [5, 6, 9] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5698 :
    enumTryVal 6 0 2 [5, 6, 9] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5699 :
    enumTryVal 6 0 2 [5, 6, 9] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_569 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_5695 p_5696 p_5697 p_5698 p_5699

theorem ok_569 :
    enumTryVal 6 0 3 [5, 6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_569)

private theorem p_6675 :
    enumTryVal 6 0 2 [6, 6, 7] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6676 :
    enumTryVal 6 0 2 [6, 6, 7] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6677 :
    enumTryVal 6 0 2 [6, 6, 7] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6678 :
    enumTryVal 6 0 2 [6, 6, 7] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6679 :
    enumTryVal 6 0 2 [6, 6, 7] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_667 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_6675 p_6676 p_6677 p_6678 p_6679

theorem ok_667 :
    enumTryVal 6 0 3 [6, 6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_667)

theorem ok_669 :
    enumTryVal 6 0 3 [6, 6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_675 :
    enumTryVal 6 0 3 [6, 7] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_676 :
    enumTryVal 6 0 3 [6, 7] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_6775 :
    enumTryVal 6 0 2 [6, 7, 7] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6776 :
    enumTryVal 6 0 2 [6, 7, 7] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6777 :
    enumTryVal 6 0 2 [6, 7, 7] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6778 :
    enumTryVal 6 0 2 [6, 7, 7] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6779 :
    enumTryVal 6 0 2 [6, 7, 7] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_677 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_6775 p_6776 p_6777 p_6778 p_6779

private theorem p_6785 :
    enumTryVal 6 0 2 [6, 7, 8] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6786 :
    enumTryVal 6 0 2 [6, 7, 8] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6787 :
    enumTryVal 6 0 2 [6, 7, 8] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6788 :
    enumTryVal 6 0 2 [6, 7, 8] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6789 :
    enumTryVal 6 0 2 [6, 7, 8] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_678 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_6785 p_6786 p_6787 p_6788 p_6789

private theorem p_679 :
    enumTryVal 6 0 3 [6, 7] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem aux_67 :
    enumDegDPAux 6 outR inBClq embReqs 0 4 [6, 7] 0 = true :=
  enumDegDPAux_of_vals p_675 p_676 (enumTryVal_of_cont aux_677) (enumTryVal_of_cont aux_678) p_679

theorem ok_67 :
    enumTryVal 6 0 4 [6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true :=
  (enumTryVal_of_cont aux_67)

private theorem p_685 :
    enumTryVal 6 0 3 [6, 8] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_686 :
    enumTryVal 6 0 3 [6, 8] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_687 :
    enumTryVal 6 0 3 [6, 8] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_688 :
    enumTryVal 6 0 3 [6, 8] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_689 :
    enumTryVal 6 0 3 [6, 8] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem aux_68 :
    enumDegDPAux 6 outR inBClq embReqs 0 4 [6, 8] 0 = true :=
  enumDegDPAux_of_vals p_685 p_686 p_687 p_688 p_689

theorem ok_68 :
    enumTryVal 6 0 4 [6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true :=
  (enumTryVal_of_cont aux_68)

private theorem p_75 :
    enumTryVal 6 0 4 [7] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true := by
  decide +kernel

private theorem p_76 :
    enumTryVal 6 0 4 [7] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true := by
  decide +kernel

private theorem p_775 :
    enumTryVal 6 0 3 [7, 7] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_776 :
    enumTryVal 6 0 3 [7, 7] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_777 :
    enumTryVal 6 0 3 [7, 7] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_778 :
    enumTryVal 6 0 3 [7, 7] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_779 :
    enumTryVal 6 0 3 [7, 7] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem aux_77 :
    enumDegDPAux 6 outR inBClq embReqs 0 4 [7, 7] 0 = true :=
  enumDegDPAux_of_vals p_775 p_776 p_777 p_778 p_779

private theorem p_78 :
    enumTryVal 6 0 4 [7] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true := by
  decide +kernel

private theorem p_79 :
    enumTryVal 6 0 4 [7] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true := by
  decide +kernel

private theorem aux_7 :
    enumDegDPAux 6 outR inBClq embReqs 0 5 [7] 0 = true :=
  enumDegDPAux_of_vals p_75 p_76 (enumTryVal_of_cont aux_77) p_78 p_79

theorem ok_7 :
    enumTryVal 6 0 5 [] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 5) = true :=
  (enumTryVal_of_cont aux_7)

theorem ok_8 :
    enumTryVal 6 0 5 [] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 5) = true := by
  decide +kernel

end H9D06
