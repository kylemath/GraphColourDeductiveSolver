import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_555555 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555556 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555557 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555558 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555559 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55555 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_555555 p_555556 p_555557 p_555558 p_555559

private theorem p_555565 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555566 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555567 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555568 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555569 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55556 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_555565 p_555566 p_555567 p_555568 p_555569

private theorem p_555575 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555576 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555577 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555578 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555579 :
    enumTryVal 7 10 1 [5, 5, 5, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55557 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_555575 p_555576 p_555577 p_555578 p_555579

private theorem p_55558 :
    enumTryVal 7 10 2 [5, 5, 5, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55559 :
    enumTryVal 7 10 2 [5, 5, 5, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5555 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 5, 5] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55555) (enumTryVal_of_cont aux_55556) (enumTryVal_of_cont aux_55557) p_55558 p_55559

theorem ok_5555 :
    enumTryVal 7 10 3 [5, 5, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5555)

private theorem p_556685 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556686 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556687 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556688 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556689 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55668 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_556685 p_556686 p_556687 p_556688 p_556689

theorem ok_55668 :
    enumTryVal 7 10 2 [5, 5, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55668)

theorem ok_55779 :
    enumTryVal 7 10 2 [5, 5, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55865 :
    enumTryVal 7 10 2 [5, 5, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_558665 :
    enumTryVal 7 10 1 [5, 5, 8, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558666 :
    enumTryVal 7 10 1 [5, 5, 8, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558667 :
    enumTryVal 7 10 1 [5, 5, 8, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558668 :
    enumTryVal 7 10 1 [5, 5, 8, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558669 :
    enumTryVal 7 10 1 [5, 5, 8, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55866 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_558665 p_558666 p_558667 p_558668 p_558669

private theorem p_55867 :
    enumTryVal 7 10 2 [5, 5, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55868 :
    enumTryVal 7 10 2 [5, 5, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55869 :
    enumTryVal 7 10 2 [5, 5, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5586 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_55865 (enumTryVal_of_cont aux_55866) p_55867 p_55868 p_55869

theorem ok_5586 :
    enumTryVal 7 10 3 [5, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5586)

private theorem p_56655 :
    enumTryVal 7 10 2 [5, 6, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_566565 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566566 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566567 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566568 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566569 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56656 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_566565 p_566566 p_566567 p_566568 p_566569

private theorem p_566575 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5665765 :
    enumTryVal 7 10 0 [5, 6, 6, 5, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5665766 :
    enumTryVal 7 10 0 [5, 6, 6, 5, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5665767 :
    enumTryVal 7 10 0 [5, 6, 6, 5, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5665768 :
    enumTryVal 7 10 0 [5, 6, 6, 5, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5665769 :
    enumTryVal 7 10 0 [5, 6, 6, 5, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566576 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5665765 p_5665766 p_5665767 p_5665768 p_5665769

private theorem p_566577 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566578 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566579 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56657 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_566575 (enumTryVal_of_cont aux_566576) p_566577 p_566578 p_566579

private theorem p_566585 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566586 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566587 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566588 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566589 :
    enumTryVal 7 10 1 [5, 6, 6, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56658 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_566585 p_566586 p_566587 p_566588 p_566589

private theorem p_56659 :
    enumTryVal 7 10 2 [5, 6, 6, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5665 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_56655 (enumTryVal_of_cont aux_56656) (enumTryVal_of_cont aux_56657) (enumTryVal_of_cont aux_56658) p_56659

theorem ok_5665 :
    enumTryVal 7 10 3 [5, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5665)

private theorem p_575785 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575786 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575787 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575788 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575789 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57578 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_575785 p_575786 p_575787 p_575788 p_575789

theorem ok_57578 :
    enumTryVal 7 10 2 [5, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57578)

private theorem p_576955 :
    enumTryVal 7 10 1 [5, 7, 6, 9, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576956 :
    enumTryVal 7 10 1 [5, 7, 6, 9, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576957 :
    enumTryVal 7 10 1 [5, 7, 6, 9, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576958 :
    enumTryVal 7 10 1 [5, 7, 6, 9, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576959 :
    enumTryVal 7 10 1 [5, 7, 6, 9, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57695 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_576955 p_576956 p_576957 p_576958 p_576959

private theorem p_57696 :
    enumTryVal 7 10 2 [5, 7, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57697 :
    enumTryVal 7 10 2 [5, 7, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57698 :
    enumTryVal 7 10 2 [5, 7, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57699 :
    enumTryVal 7 10 2 [5, 7, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5769 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 6, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_57695) p_57696 p_57697 p_57698 p_57699

theorem ok_5769 :
    enumTryVal 7 10 3 [5, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5769)

private theorem p_58885 :
    enumTryVal 7 10 2 [5, 8, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58886 :
    enumTryVal 7 10 2 [5, 8, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58887 :
    enumTryVal 7 10 2 [5, 8, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58888 :
    enumTryVal 7 10 2 [5, 8, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58889 :
    enumTryVal 7 10 2 [5, 8, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5888 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_58885 p_58886 p_58887 p_58888 p_58889

theorem ok_5888 :
    enumTryVal 7 10 3 [5, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5888)

private theorem p_666685 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666686 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666687 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666688 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666689 :
    enumTryVal 7 10 1 [6, 6, 6, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66668 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_666685 p_666686 p_666687 p_666688 p_666689

theorem ok_66668 :
    enumTryVal 7 10 2 [6, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66668)

private theorem p_66775 :
    enumTryVal 7 10 2 [6, 6, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_667765 :
    enumTryVal 7 10 1 [6, 6, 7, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667766 :
    enumTryVal 7 10 1 [6, 6, 7, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667767 :
    enumTryVal 7 10 1 [6, 6, 7, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667768 :
    enumTryVal 7 10 1 [6, 6, 7, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667769 :
    enumTryVal 7 10 1 [6, 6, 7, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66776 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_667765 p_667766 p_667767 p_667768 p_667769

private theorem p_66777 :
    enumTryVal 7 10 2 [6, 6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66778 :
    enumTryVal 7 10 2 [6, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66779 :
    enumTryVal 7 10 2 [6, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6677 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_66775 (enumTryVal_of_cont aux_66776) p_66777 p_66778 p_66779

theorem ok_6677 :
    enumTryVal 7 10 3 [6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6677)

end H9D07
