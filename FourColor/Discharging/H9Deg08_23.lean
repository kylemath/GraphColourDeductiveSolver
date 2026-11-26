import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556555 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556556 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556557 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556558 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556559 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555655 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_5556555 p_5556556 p_5556557 p_5556558 p_5556559

private theorem p_5556565 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556566 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556567 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556568 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556569 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555656 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5556565 p_5556566 p_5556567 p_5556568 p_5556569

private theorem p_5556575 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556576 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556577 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556578 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556579 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555657 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5556575 p_5556576 p_5556577 p_5556578 p_5556579

private theorem p_5556585 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556586 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556587 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556588 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556589 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555658 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_5556585 p_5556586 p_5556587 p_5556588 p_5556589

private theorem p_5556595 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556596 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556597 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556598 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556599 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555659 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_5556595 p_5556596 p_5556597 p_5556598 p_5556599

private theorem aux_55565 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 5] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555655) (enumTryVal_of_cont aux_555656) (enumTryVal_of_cont aux_555657) (enumTryVal_of_cont aux_555658) (enumTryVal_of_cont aux_555659)

theorem ok_55565 :
    enumTryVal 8 20 3 [5, 5, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55565)

theorem ok_555769 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_55667755 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667756 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667757 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667758 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667759 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566775 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_55667755 p_55667756 p_55667757 p_55667758 p_55667759

private theorem p_5566776 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566777 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566778 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566779 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556677 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5566775) p_5566776 p_5566777 p_5566778 p_5566779

theorem ok_556677 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556677)

private theorem p_55676655 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676656 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676657 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676658 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676659 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567665 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_55676655 p_55676656 p_55676657 p_55676658 p_55676659

private theorem p_55676665 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676666 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676667 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676668 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676669 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55676665 p_55676666 p_55676667 p_55676668 p_55676669

private theorem p_55676675 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676676 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676677 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676678 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55676679 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567667 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_55676675 p_55676676 p_55676677 p_55676678 p_55676679

private theorem p_5567668 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567669 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556766 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5567665) (enumTryVal_of_cont aux_5567666) (enumTryVal_of_cont aux_5567667) p_5567668 p_5567669

theorem ok_556766 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556766)

private theorem p_556785 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556786 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556787 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556788 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556789 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55678 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_556785 p_556786 p_556787 p_556788 p_556789

theorem ok_55678 :
    enumTryVal 8 20 3 [5, 5, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55678)

private theorem p_5656755 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656756 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56567575 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56567576 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56567577 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56567578 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56567579 :
    enumTryVal 8 20 0 [5, 6, 5, 6, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5656757 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 5, 6, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_56567575 p_56567576 p_56567577 p_56567578 p_56567579

private theorem p_5656758 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656759 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565675 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5656755 p_5656756 (enumTryVal_of_cont aux_5656757) p_5656758 p_5656759

theorem ok_565675 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565675)

private theorem p_56666675 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666676 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666677 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666678 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666679 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666667 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_56666675 p_56666676 p_56666677 p_56666678 p_56666679

theorem ok_5666667 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5666667)

theorem ok_566769 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566995 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566996 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566997 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566998 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_566999 :
    enumTryVal 8 20 2 [5, 6, 6, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56699 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_566995 p_566996 p_566997 p_566998 p_566999

theorem ok_56699 :
    enumTryVal 8 20 3 [5, 6, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56699)

theorem ok_5675768 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_567795 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567796 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567797 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567798 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567799 :
    enumTryVal 8 20 2 [5, 6, 7, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56779 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_567795 p_567796 p_567797 p_567798 p_567799

theorem ok_56779 :
    enumTryVal 8 20 3 [5, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56779)

private theorem p_57895 :
    enumTryVal 8 20 3 [5, 7, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_578965 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578966 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578967 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578968 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578969 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57896 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_578965 p_578966 p_578967 p_578968 p_578969

private theorem p_578975 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578976 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578977 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578978 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578979 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57897 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_578975 p_578976 p_578977 p_578978 p_578979

private theorem p_578985 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578986 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578987 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578988 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578989 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57898 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_578985 p_578986 p_578987 p_578988 p_578989

private theorem p_578995 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578996 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578997 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578998 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578999 :
    enumTryVal 8 20 2 [5, 7, 8, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57899 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_578995 p_578996 p_578997 p_578998 p_578999

private theorem aux_5789 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_57895 (enumTryVal_of_cont aux_57896) (enumTryVal_of_cont aux_57897) (enumTryVal_of_cont aux_57898) (enumTryVal_of_cont aux_57899)

theorem ok_5789 :
    enumTryVal 8 20 4 [5, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5789)

private theorem p_5995 :
    enumTryVal 8 20 4 [5, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5996 :
    enumTryVal 8 20 4 [5, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5997 :
    enumTryVal 8 20 4 [5, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5998 :
    enumTryVal 8 20 4 [5, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5999 :
    enumTryVal 8 20 4 [5, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_599 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_5995 p_5996 p_5997 p_5998 p_5999

theorem ok_599 :
    enumTryVal 8 20 5 [5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_599)

theorem ok_6666668 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

end H9D08
