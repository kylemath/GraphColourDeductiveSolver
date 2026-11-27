import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_555556 : enumTryVal 9 30 3 [5, 5, 5, 5, 5] 18 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555567 : enumTryVal 9 30 3 [5, 5, 5, 5, 6] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556576 : enumTryVal 9 30 3 [5, 5, 6, 5, 7] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556756 : enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_56665 : enumTryVal 9 30 4 [5, 6, 6, 6] 9 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_556577 : enumTryVal 9 30 3 [5, 5, 6, 5, 7] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555855 : enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_566666 : enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556596 : enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555677 : enumTryVal 9 30 3 [5, 5, 5, 6, 7] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556597 : enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555857 : enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55579 : enumTryVal 9 30 4 [5, 5, 5, 7] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_565669 : enumTryVal 9 30 3 [5, 6, 5, 6, 6] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_566568 : enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556679 : enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel

end H9D09
