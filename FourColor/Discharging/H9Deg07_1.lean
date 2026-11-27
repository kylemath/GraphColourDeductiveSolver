import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

theorem ok_55556 : enumTryVal 7 10 2 [5, 5, 5, 5] 12 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5699 : enumTryVal 7 10 3 [5, 6, 9] 3 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_56679 : enumTryVal 7 10 2 [5, 6, 6, 7] 7 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55679 : enumTryVal 7 10 2 [5, 5, 6, 7] 8 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56767 : enumTryVal 7 10 2 [5, 6, 7, 6] 9 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55689 : enumTryVal 7 10 2 [5, 5, 6, 8] 8 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55695 : enumTryVal 7 10 2 [5, 5, 6, 9] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55699 : enumTryVal 7 10 2 [5, 5, 6, 9] 8 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55575 : enumTryVal 7 10 2 [5, 5, 5, 7] 10 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56685 : enumTryVal 7 10 2 [5, 6, 6, 8] 7 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5659 : enumTryVal 7 10 3 [5, 6, 5] 6 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_55776 : enumTryVal 7 10 2 [5, 5, 7, 7] 7 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56785 : enumTryVal 7 10 2 [5, 6, 7, 8] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55788 : enumTryVal 7 10 2 [5, 5, 7, 8] 7 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56777 : enumTryVal 7 10 2 [5, 6, 7, 7] 6 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66676 : enumTryVal 7 10 2 [6, 6, 6, 7] 6 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56797 : enumTryVal 7 10 2 [5, 6, 7, 9] 6 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57767 : enumTryVal 7 10 2 [5, 7, 7, 6] 6 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55857 : enumTryVal 7 10 2 [5, 5, 8, 5] 8 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56779 : enumTryVal 7 10 2 [5, 6, 7, 7] 6 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66768 : enumTryVal 7 10 2 [6, 6, 7, 6] 8 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56975 : enumTryVal 7 10 2 [5, 6, 9, 7] 3 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56765 : enumTryVal 7 10 2 [5, 6, 7, 6] 9 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66668 : enumTryVal 7 10 2 [6, 6, 6, 6] 8 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55589 : enumTryVal 7 10 2 [5, 5, 5, 8] 10 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55755 : enumTryVal 7 10 2 [5, 5, 7, 5] 10 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57679 : enumTryVal 7 10 2 [5, 7, 6, 7] 5 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56897 : enumTryVal 7 10 2 [5, 6, 8, 9] 4 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56898 : enumTryVal 7 10 2 [5, 6, 8, 9] 4 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57768 : enumTryVal 7 10 2 [5, 7, 7, 6] 6 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5789 : enumTryVal 7 10 3 [5, 7, 8] 3 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel

end H9D07
