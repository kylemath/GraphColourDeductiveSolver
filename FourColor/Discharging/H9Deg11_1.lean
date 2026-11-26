import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 11 50 6 [5, 5, 6, 5] 11 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true ∧
    enumTryVal 11 50 8 [5, 5] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true ∧
    enumTryVal 11 50 9 [5] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true ∧
    enumTryVal 11 50 10 [] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true := by
  decide +kernel

theorem ok_55659 :
    enumTryVal 11 50 6 [5, 5, 6, 5] 11 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true :=
  pruned_ok.1

theorem ok_558 :
    enumTryVal 11 50 8 [5, 5] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true :=
  pruned_ok.2.1

theorem ok_59 :
    enumTryVal 11 50 9 [5] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true :=
  pruned_ok.2.2.1

theorem ok_9 :
    enumTryVal 11 50 10 [] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true :=
  pruned_ok.2.2.2

theorem ok_5555557 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 5] 24 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_555556555 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 6, 5, 5] 34 5 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555556556 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 6, 5, 5] 34 6 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555556557 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 6, 5, 5] 34 7 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555556558 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 6, 5, 5] 34 8 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem p_555556559 :
    enumTryVal 11 50 2 [5, 5, 5, 5, 5, 6, 5, 5] 34 9 (enumDegDPAux 11 outR inBClq embReqs 50 2) = true := by
  decide +kernel

private theorem aux_55555655 :
    enumDegDPAux 11 outR inBClq embReqs 50 3 [5, 5, 5, 5, 5, 6, 5, 5] 34 = true :=
  enumDegDPAux_of_vals p_555556555 p_555556556 p_555556557 p_555556558 p_555556559

theorem ok_55555655 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 5 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true :=
  (enumTryVal_of_cont aux_55555655)

theorem ok_55555658 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

theorem ok_555557 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

private theorem p_55556555 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 5 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556556 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 6 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556557 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556558 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556559 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 5] 28 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555655 :
    enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 5, 5, 6, 5, 5] 28 = true :=
  enumDegDPAux_of_vals p_55556555 p_55556556 p_55556557 p_55556558 p_55556559

theorem ok_5555655 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 5] 23 5 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  (enumTryVal_of_cont aux_5555655)

theorem ok_555567 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

theorem ok_5556555 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 5 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_55565565 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 5 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565566 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 6 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565567 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565568 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565569 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5556556 :
    enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 5, 6, 5, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_55565565 p_55565566 p_55565567 p_55565568 p_55565569

theorem ok_5556556 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  (enumTryVal_of_cont aux_5556556)

theorem ok_55567 :
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 7 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by
  decide +kernel

end H9D11
