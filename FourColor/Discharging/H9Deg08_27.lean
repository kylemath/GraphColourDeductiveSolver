import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556695 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556696 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556697 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556698 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556699 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555669 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_5556695 p_5556696 p_5556697 p_5556698 p_5556699

theorem ok_555669 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555669)

private theorem p_5565755 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565756 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565757 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565758 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565759 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556575 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5565755 p_5565756 p_5565757 p_5565758 p_5565759

theorem ok_556575 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556575)

private theorem p_56657655 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657656 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657657 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657658 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657659 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5665765 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 5, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_56657655 p_56657656 p_56657657 p_56657658 p_56657659

private theorem p_56657665 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657666 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657667 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657668 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657669 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5665766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 5, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56657665 p_56657666 p_56657667 p_56657668 p_56657669

private theorem p_5665767 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665768 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665769 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566576 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5665765) (enumTryVal_of_cont aux_5665766) p_5665767 p_5665768 p_5665769

theorem ok_566576 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566576)

private theorem p_566975 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566976 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566977 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566978 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566979 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56697 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_566975 p_566976 p_566977 p_566978 p_566979

theorem ok_56697 :
    enumTryVal 8 20 3 [5, 6, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56697)

private theorem p_567765 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567766 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567767 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567768 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567769 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56776 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_567765 p_567766 p_567767 p_567768 p_567769

theorem ok_56776 :
    enumTryVal 8 20 3 [5, 6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56776)

private theorem p_568895 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568896 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568897 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568898 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568899 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56889 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_568895 p_568896 p_568897 p_568898 p_568899

theorem ok_56889 :
    enumTryVal 8 20 3 [5, 6, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56889)

private theorem p_568965 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568966 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568967 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568968 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568969 :
    enumTryVal 8 20 2 [5, 6, 8, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56896 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_568965 p_568966 p_568967 p_568968 p_568969

theorem ok_56896 :
    enumTryVal 8 20 3 [5, 6, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56896)

private theorem p_575775 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575776 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575777 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575778 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575779 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57577 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_575775 p_575776 p_575777 p_575778 p_575779

theorem ok_57577 :
    enumTryVal 8 20 3 [5, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_57577)

private theorem p_5766665 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_57666665 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57666666 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57666667 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57666668 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57666669 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5766666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 7, 6, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_57666665 p_57666666 p_57666667 p_57666668 p_57666669

private theorem p_5766667 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766668 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766669 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_576666 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5766665 (enumTryVal_of_cont aux_5766666) p_5766667 p_5766668 p_5766669

theorem ok_576666 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_576666)

private theorem p_5766755 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766756 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766757 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766758 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766759 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_576675 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 6, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5766755 p_5766756 p_5766757 p_5766758 p_5766759

private theorem p_5766765 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_57667665 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57667666 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57667667 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57667668 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57667669 :
    enumTryVal 8 20 0 [5, 7, 6, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5766766 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 7, 6, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_57667665 p_57667666 p_57667667 p_57667668 p_57667669

private theorem p_5766767 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766768 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5766769 :
    enumTryVal 8 20 1 [5, 7, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_576676 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5766765 (enumTryVal_of_cont aux_5766766) p_5766767 p_5766768 p_5766769

private theorem p_576677 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576678 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576679 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57667 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_576675) (enumTryVal_of_cont aux_576676) p_576677 p_576678 p_576679

theorem ok_57667 :
    enumTryVal 8 20 3 [5, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_57667)

private theorem p_57755 :
    enumTryVal 8 20 3 [5, 7, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57756 :
    enumTryVal 8 20 3 [5, 7, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57757 :
    enumTryVal 8 20 3 [5, 7, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57758 :
    enumTryVal 8 20 3 [5, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57759 :
    enumTryVal 8 20 3 [5, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5775 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_57755 p_57756 p_57757 p_57758 p_57759

theorem ok_5775 :
    enumTryVal 8 20 4 [5, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5775)

private theorem p_58665 :
    enumTryVal 8 20 3 [5, 8, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58666 :
    enumTryVal 8 20 3 [5, 8, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58667 :
    enumTryVal 8 20 3 [5, 8, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58668 :
    enumTryVal 8 20 3 [5, 8, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58669 :
    enumTryVal 8 20 3 [5, 8, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5866 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_58665 p_58666 p_58667 p_58668 p_58669

theorem ok_5866 :
    enumTryVal 8 20 4 [5, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5866)

theorem ok_66666668 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_67765 :
    enumTryVal 8 20 3 [6, 7, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67766 :
    enumTryVal 8 20 3 [6, 7, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67767 :
    enumTryVal 8 20 3 [6, 7, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67768 :
    enumTryVal 8 20 3 [6, 7, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67769 :
    enumTryVal 8 20 3 [6, 7, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6776 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_67765 p_67766 p_67767 p_67768 p_67769

theorem ok_6776 :
    enumTryVal 8 20 4 [6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6776)

end H9D08
