import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem p_556555 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_55655655 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655656 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655657 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655658 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55655659 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 5, 6, 5] 27 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5565565 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 6, 5, 5, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55655655 p_55655656 p_55655657 p_55655658 p_55655659

private theorem p_5565566 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 5, 6] 21 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565567 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 5, 6] 21 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565568 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 5, 6] 21 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565569 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 5, 6] 21 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556556 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 6, 5, 5, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5565565) p_5565566 p_5565567 p_5565568 p_5565569

private theorem p_556557 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556558 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556559 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55655 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 6, 5, 5] 16 = true :=
  enumDegDPAux_of_vals p_556555 (enumTryVal_of_cont aux_556556) p_556557 p_556558 p_556559

private theorem p_5565655 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 5] 21 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_55656565 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 6] 25 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656566 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 6] 25 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656567 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 6] 25 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656568 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 6] 25 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55656569 :
    enumTryVal 10 40 2 [5, 5, 6, 5, 6, 5, 6] 25 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5565656 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 6, 5, 6, 5, 6] 25 = true :=
  enumDegDPAux_of_vals p_55656565 p_55656566 p_55656567 p_55656568 p_55656569

private theorem p_5565657 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 5] 21 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565658 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 5] 21 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565659 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 5] 21 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556565 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 6, 5, 6, 5] 21 = true :=
  enumDegDPAux_of_vals p_5565655 (enumTryVal_of_cont aux_5565656) p_5565657 p_5565658 p_5565659

private theorem p_5565665 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 6] 20 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565666 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 6] 20 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565667 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 6] 20 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565668 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 6] 20 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565669 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 6, 6] 20 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556566 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 6, 5, 6, 6] 20 = true :=
  enumDegDPAux_of_vals p_5565665 p_5565666 p_5565667 p_5565668 p_5565669

private theorem p_556567 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556568 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556569 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55656 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 6, 5, 6] 15 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556565) (enumTryVal_of_cont aux_556566) p_556567 p_556568 p_556569

private theorem p_5565755 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 7, 5] 20 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565756 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 7, 5] 20 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565757 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 7, 5] 20 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565758 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 7, 5] 20 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565759 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 7, 5] 20 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556575 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 6, 5, 7, 5] 20 = true :=
  enumDegDPAux_of_vals p_5565755 p_5565756 p_5565757 p_5565758 p_5565759

private theorem p_556576 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 6 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556577 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556578 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556579 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55657 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 6, 5, 7] 14 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556575) p_556576 p_556577 p_556578 p_556579

private theorem p_5565855 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565856 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565857 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565858 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5565859 :
    enumTryVal 10 40 3 [5, 5, 6, 5, 8, 5] 18 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_556585 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 6, 5, 8, 5] 18 = true :=
  enumDegDPAux_of_vals p_5565855 p_5565856 p_5565857 p_5565858 p_5565859

private theorem p_556586 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 8] 14 6 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556587 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 8] 14 7 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556588 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 8] 14 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_556589 :
    enumTryVal 10 40 4 [5, 5, 6, 5, 8] 14 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55658 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 6, 5, 8] 14 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556585) p_556586 p_556587 p_556588 p_556589

private theorem p_55659 :
    enumTryVal 10 40 5 [5, 5, 6, 5] 11 9 (enumDegDPAux 10 outR inB embReqs 40 5) = true := by
  decide +kernel

private theorem aux_5565 :
    enumDegDPAux 10 outR inB embReqs 40 6 [5, 5, 6, 5] 11 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55655) (enumTryVal_of_cont aux_55656) (enumTryVal_of_cont aux_55657) (enumTryVal_of_cont aux_55658) p_55659

theorem ok_556_5 :
    enumTryVal 10 40 6 [5, 5, 6] 5 5 (enumDegDPAux 10 outR inB embReqs 40 6) = true :=
  (enumTryVal_of_cont aux_5565)

end H9D10
