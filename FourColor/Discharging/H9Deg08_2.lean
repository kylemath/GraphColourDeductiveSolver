import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556795 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556796 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556797 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556798 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556799 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555679 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_5556795 p_5556796 p_5556797 p_5556798 p_5556799

theorem ok_555679 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555679)

private theorem p_5557565 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557566 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557567 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557568 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557569 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555756 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5557565 p_5557566 p_5557567 p_5557568 p_5557569

theorem ok_555756 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555756)

private theorem p_555795 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555796 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555797 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555798 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555799 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55579 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_555795 p_555796 p_555797 p_555798 p_555799

theorem ok_55579 :
    enumTryVal 8 20 3 [5, 5, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55579)

private theorem p_556555 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5565565 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565566 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565567 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565568 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565569 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556556 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5565565 p_5565566 p_5565567 p_5565568 p_5565569

private theorem p_556557 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556558 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556559 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55655 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_556555 (enumTryVal_of_cont aux_556556) p_556557 p_556558 p_556559

theorem ok_55655 :
    enumTryVal 8 20 3 [5, 5, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55655)

private theorem p_5565855 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565856 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565857 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565858 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565859 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556585 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5565855 p_5565856 p_5565857 p_5565858 p_5565859

private theorem p_5565865 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565866 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565867 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565868 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565869 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556586 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_5565865 p_5565866 p_5565867 p_5565868 p_5565869

private theorem p_5565875 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565876 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565877 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565878 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565879 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556587 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_5565875 p_5565876 p_5565877 p_5565878 p_5565879

private theorem p_5565885 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565886 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565887 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565888 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565889 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556588 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_5565885 p_5565886 p_5565887 p_5565888 p_5565889

private theorem p_5565895 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565896 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565897 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565898 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565899 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556589 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_5565895 p_5565896 p_5565897 p_5565898 p_5565899

private theorem aux_55658 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556585) (enumTryVal_of_cont aux_556586) (enumTryVal_of_cont aux_556587) (enumTryVal_of_cont aux_556588) (enumTryVal_of_cont aux_556589)

theorem ok_55658 :
    enumTryVal 8 20 3 [5, 5, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55658)

private theorem p_5576565 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55765665 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55765666 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55765667 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55765668 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55765669 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5576566 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 6, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55765665 p_55765666 p_55765667 p_55765668 p_55765669

private theorem p_5576567 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576568 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576569 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557656 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5576565 (enumTryVal_of_cont aux_5576566) p_5576567 p_5576568 p_5576569

theorem ok_557656 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557656)

private theorem p_56757655 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757656 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757657 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757658 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56757659 :
    enumTryVal 8 20 0 [5, 6, 7, 5, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5675765 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 5, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_56757655 p_56757656 p_56757657 p_56757658 p_56757659

theorem ok_5675765 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5675765)

theorem ok_567668 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567855 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567856 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567857 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567858 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567859 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56785 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_567855 p_567856 p_567857 p_567858 p_567859

theorem ok_56785 :
    enumTryVal 8 20 3 [5, 6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56785)

private theorem p_568795 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568796 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568797 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568798 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568799 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56879 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_568795 p_568796 p_568797 p_568798 p_568799

theorem ok_56879 :
    enumTryVal 8 20 3 [5, 6, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56879)

private theorem p_569675 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569676 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569677 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569678 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569679 :
    enumTryVal 8 20 2 [5, 6, 9, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56967 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_569675 p_569676 p_569677 p_569678 p_569679

theorem ok_56967 :
    enumTryVal 8 20 3 [5, 6, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56967)

private theorem p_569785 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569786 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569787 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569788 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569789 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56978 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_569785 p_569786 p_569787 p_569788 p_569789

theorem ok_56978 :
    enumTryVal 8 20 3 [5, 6, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56978)

private theorem p_58675 :
    enumTryVal 8 20 3 [5, 8, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58676 :
    enumTryVal 8 20 3 [5, 8, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58677 :
    enumTryVal 8 20 3 [5, 8, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58678 :
    enumTryVal 8 20 3 [5, 8, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58679 :
    enumTryVal 8 20 3 [5, 8, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5867 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_58675 p_58676 p_58677 p_58678 p_58679

theorem ok_5867 :
    enumTryVal 8 20 4 [5, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5867)

theorem ok_66666669 :
    enumTryVal 8 20 0 [6, 6, 6, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

end H9D08
