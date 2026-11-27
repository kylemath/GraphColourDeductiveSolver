import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 7 10 2 [5, 5, 8, 6] 4 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 2 [5, 5, 8, 6] 4 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 3 [5, 5, 9] 4 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 3 [5, 5, 9] 4 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 3 [5, 6, 5] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 2 [5, 6, 6, 5] 10 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 2 [5, 6, 7, 5] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 2 [5, 6, 8, 5] 3 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 2 [5, 6, 9, 5] 3 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 3 [5, 7, 5] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 3 [5, 7, 5] 6 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 3 [5, 7, 6] 5 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 2 [5, 7, 6, 6] 7 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 2 [5, 7, 7, 6] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 4 [5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true ∧
    enumTryVal 7 10 5 [6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true ∧
    enumTryVal 7 10 4 [6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true ∧
    enumTryVal 7 10 3 [6, 6, 6] 4 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 2 [6, 6, 6, 6] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 2 [6, 6, 6, 7] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 3 [6, 6, 7] 2 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 2 [6, 6, 7, 6] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 4 [6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true ∧
    enumTryVal 7 10 5 [6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true ∧
    enumTryVal 7 10 5 [6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true ∧
    enumTryVal 7 10 6 [] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 6) = true ∧
    enumTryVal 7 10 6 [] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 6) = true ∧
    enumTryVal 7 10 6 [] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 6) = true := by decide +kernel

theorem ok_55868 : enumTryVal 7 10 2 [5, 5, 8, 6] 4 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.1
theorem ok_55869 : enumTryVal 7 10 2 [5, 5, 8, 6] 4 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.1
theorem ok_5598 : enumTryVal 7 10 3 [5, 5, 9] 4 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := pruned_ok.2.2.1
theorem ok_5599 : enumTryVal 7 10 3 [5, 5, 9] 4 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := pruned_ok.2.2.2.1
theorem ok_5655 : enumTryVal 7 10 3 [5, 6, 5] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := pruned_ok.2.2.2.2.1
theorem ok_56655 : enumTryVal 7 10 2 [5, 6, 6, 5] 10 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.2.2.2.2.1
theorem ok_56755 : enumTryVal 7 10 2 [5, 6, 7, 5] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_56855 : enumTryVal 7 10 2 [5, 6, 8, 5] 3 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_56955 : enumTryVal 7 10 2 [5, 6, 9, 5] 3 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.2.2.2.2.2.2.2.1
theorem ok_5755 : enumTryVal 7 10 3 [5, 7, 5] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.1
theorem ok_5756 : enumTryVal 7 10 3 [5, 7, 5] 6 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5765 : enumTryVal 7 10 3 [5, 7, 6] 5 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57665 : enumTryVal 7 10 2 [5, 7, 6, 6] 7 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57765 : enumTryVal 7 10 2 [5, 7, 7, 6] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_589 : enumTryVal 7 10 4 [5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_65 : enumTryVal 7 10 5 [6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_665 : enumTryVal 7 10 4 [6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6665 : enumTryVal 7 10 3 [6, 6, 6] 4 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_66665 : enumTryVal 7 10 2 [6, 6, 6, 6] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_66675 : enumTryVal 7 10 2 [6, 6, 6, 7] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6675 : enumTryVal 7 10 3 [6, 6, 7] 2 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_66765 : enumTryVal 7 10 2 [6, 6, 7, 6] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_669 : enumTryVal 7 10 4 [6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_68 : enumTryVal 7 10 5 [6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_69 : enumTryVal 7 10 5 [6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_7 : enumTryVal 7 10 6 [] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_8 : enumTryVal 7 10 6 [] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_9 : enumTryVal 7 10 6 [] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_579 : enumTryVal 7 10 4 [5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by decide +kernel
theorem ok_56566 : enumTryVal 7 10 2 [5, 6, 5, 6] 10 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56688 : enumTryVal 7 10 2 [5, 6, 6, 8] 7 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56567 : enumTryVal 7 10 2 [5, 6, 5, 6] 10 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56769 : enumTryVal 7 10 2 [5, 6, 7, 6] 9 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56568 : enumTryVal 7 10 2 [5, 6, 5, 6] 10 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55697 : enumTryVal 7 10 2 [5, 5, 6, 9] 8 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55555 : enumTryVal 7 10 2 [5, 5, 5, 5] 12 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56657 : enumTryVal 7 10 2 [5, 6, 6, 5] 10 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55767 : enumTryVal 7 10 2 [5, 5, 7, 6] 9 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5769 : enumTryVal 7 10 3 [5, 7, 6] 5 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_5595 : enumTryVal 7 10 3 [5, 5, 9] 4 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_55765 : enumTryVal 7 10 2 [5, 5, 7, 6] 9 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56578 : enumTryVal 7 10 2 [5, 6, 5, 7] 9 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57578 : enumTryVal 7 10 2 [5, 7, 5, 7] 8 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55796 : enumTryVal 7 10 2 [5, 5, 7, 9] 7 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56787 : enumTryVal 7 10 2 [5, 6, 7, 8] 6 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57766 : enumTryVal 7 10 2 [5, 7, 7, 6] 6 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55856 : enumTryVal 7 10 2 [5, 5, 8, 5] 8 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56778 : enumTryVal 7 10 2 [5, 6, 7, 7] 6 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66678 : enumTryVal 7 10 2 [6, 6, 6, 7] 6 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56896 : enumTryVal 7 10 2 [5, 6, 8, 9] 4 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56587 : enumTryVal 7 10 2 [5, 6, 5, 8] 9 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5787 : enumTryVal 7 10 3 [5, 7, 8] 3 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_66769 : enumTryVal 7 10 2 [6, 6, 7, 6] 8 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57675 : enumTryVal 7 10 2 [5, 7, 6, 7] 5 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56878 : enumTryVal 7 10 2 [5, 6, 8, 7] 4 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56889 : enumTryVal 7 10 2 [5, 6, 8, 8] 4 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56869 : enumTryVal 7 10 2 [5, 6, 8, 6] 3 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57686 : enumTryVal 7 10 2 [5, 7, 6, 8] 5 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5788 : enumTryVal 7 10 3 [5, 7, 8] 3 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel

end H9D07
