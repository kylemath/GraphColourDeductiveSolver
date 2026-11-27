import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

theorem ok_55659 : enumTryVal 7 10 2 [5, 5, 6, 5] 11 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55668 : enumTryVal 7 10 2 [5, 5, 6, 6] 10 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56677 : enumTryVal 7 10 2 [5, 6, 6, 7] 7 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55677 : enumTryVal 7 10 2 [5, 5, 6, 7] 8 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56758 : enumTryVal 7 10 2 [5, 6, 7, 5] 8 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55687 : enumTryVal 7 10 2 [5, 5, 6, 8] 8 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_67 : enumTryVal 7 10 5 [6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true := by decide +kernel
theorem ok_56957 : enumTryVal 7 10 2 [5, 6, 9, 5] 3 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55759 : enumTryVal 7 10 2 [5, 5, 7, 5] 10 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55766 : enumTryVal 7 10 2 [5, 5, 7, 6] 9 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55769 : enumTryVal 7 10 2 [5, 5, 7, 6] 9 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55577 : enumTryVal 7 10 2 [5, 5, 5, 7] 10 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56577 : enumTryVal 7 10 2 [5, 6, 5, 7] 9 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55786 : enumTryVal 7 10 2 [5, 5, 7, 8] 7 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56698 : enumTryVal 7 10 2 [5, 6, 6, 9] 7 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5775 : enumTryVal 7 10 3 [5, 7, 7] 3 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_56579 : enumTryVal 7 10 2 [5, 6, 5, 7] 9 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57579 : enumTryVal 7 10 2 [5, 7, 5, 7] 8 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55585 : enumTryVal 7 10 2 [5, 5, 5, 8] 10 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56565 : enumTryVal 7 10 2 [5, 6, 5, 6] 10 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_585 : enumTryVal 7 10 4 [5, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by decide +kernel
theorem ok_56798 : enumTryVal 7 10 2 [5, 6, 7, 9] 6 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5589 : enumTryVal 7 10 3 [5, 5, 8] 4 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_57677 : enumTryVal 7 10 2 [5, 7, 6, 7] 5 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56959 : enumTryVal 7 10 2 [5, 6, 9, 5] 3 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57575 : enumTryVal 7 10 2 [5, 7, 5, 7] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56659 : enumTryVal 7 10 2 [5, 6, 6, 5] 10 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56887 : enumTryVal 7 10 2 [5, 6, 8, 8] 4 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5785 : enumTryVal 7 10 3 [5, 7, 8] 3 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_56969 : enumTryVal 7 10 2 [5, 6, 9, 6] 3 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5778 : enumTryVal 7 10 3 [5, 7, 7] 3 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel

end H9D07
