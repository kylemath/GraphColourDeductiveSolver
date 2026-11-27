import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

theorem ok_555556 : enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556556 : enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555666 : enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556665 : enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_55658 : enumTryVal 10 40 5 [5, 5, 6, 5] 11 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_556657 : enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_565665 : enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_565666 : enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555757 : enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555558 : enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_565657 : enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555677 : enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556558 : enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556568 : enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel

end H9D10
