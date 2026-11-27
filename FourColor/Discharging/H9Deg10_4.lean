import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

theorem ok_555656 : enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555665 : enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555657 : enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556656 : enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555567 : enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556567 : enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556666 : enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556655 : enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555676 : enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_55755 : enumTryVal 10 40 5 [5, 5, 7, 5] 10 5 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_5576 : enumTryVal 10 40 6 [5, 5, 7] 4 6 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by decide +kernel
theorem ok_555568 : enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_56567 : enumTryVal 10 40 5 [5, 6, 5, 6] 10 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_55577 : enumTryVal 10 40 5 [5, 5, 5, 7] 10 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_555668 : enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_558 : enumTryVal 10 40 7 [5, 5] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true := by decide +kernel

end H9D10
