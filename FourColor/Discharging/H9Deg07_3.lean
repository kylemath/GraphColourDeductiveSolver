import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

theorem ok_55656 : enumTryVal 7 10 2 [5, 5, 6, 5] 11 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55665 : enumTryVal 7 10 2 [5, 5, 6, 6] 10 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56667 : enumTryVal 7 10 2 [5, 6, 6, 6] 9 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55567 : enumTryVal 7 10 2 [5, 5, 5, 6] 11 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56676 : enumTryVal 7 10 2 [5, 6, 6, 7] 7 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55568 : enumTryVal 7 10 2 [5, 5, 5, 6] 11 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56776 : enumTryVal 7 10 2 [5, 6, 7, 7] 6 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56656 : enumTryVal 7 10 2 [5, 6, 6, 5] 10 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55756 : enumTryVal 7 10 2 [5, 5, 7, 5] 10 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56766 : enumTryVal 7 10 2 [5, 6, 7, 6] 9 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57668 : enumTryVal 7 10 2 [5, 7, 6, 6] 7 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55778 : enumTryVal 7 10 2 [5, 5, 7, 7] 7 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56796 : enumTryVal 7 10 2 [5, 6, 7, 9] 6 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5596 : enumTryVal 7 10 3 [5, 5, 9] 4 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_56886 : enumTryVal 7 10 2 [5, 6, 8, 8] 4 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55579 : enumTryVal 7 10 2 [5, 5, 5, 7] 10 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55797 : enumTryVal 7 10 2 [5, 5, 7, 9] 7 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56875 : enumTryVal 7 10 2 [5, 6, 8, 7] 4 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_586 : enumTryVal 7 10 4 [5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by decide +kernel
theorem ok_56789 : enumTryVal 7 10 2 [5, 6, 7, 8] 6 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55586 : enumTryVal 7 10 2 [5, 5, 5, 8] 10 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55867 : enumTryVal 7 10 2 [5, 5, 8, 6] 4 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55587 : enumTryVal 7 10 2 [5, 5, 5, 8] 10 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56859 : enumTryVal 7 10 2 [5, 6, 8, 5] 3 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56865 : enumTryVal 7 10 2 [5, 6, 8, 6] 3 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56589 : enumTryVal 7 10 2 [5, 6, 5, 8] 9 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66766 : enumTryVal 7 10 2 [6, 6, 7, 6] 8 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57685 : enumTryVal 7 10 2 [5, 7, 6, 8] 5 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56968 : enumTryVal 7 10 2 [5, 6, 9, 6] 3 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_587 : enumTryVal 7 10 4 [5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by decide +kernel
theorem ok_6669 : enumTryVal 7 10 3 [6, 6, 6] 4 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_588 : enumTryVal 7 10 4 [5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by decide +kernel

end H9D07
