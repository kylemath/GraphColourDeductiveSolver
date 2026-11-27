import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

theorem ok_555655 : enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555566 : enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555575 : enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555755 : enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_55756 : enumTryVal 10 40 5 [5, 5, 7, 5] 10 6 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_556557 : enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555667 : enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_55667 : enumTryVal 10 40 5 [5, 5, 6, 6] 10 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_55558 : enumTryVal 10 40 5 [5, 5, 5, 5] 12 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_555659 : enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556667 : enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_55659 : enumTryVal 10 40 5 [5, 5, 6, 5] 11 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_565667 : enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_55758 : enumTryVal 10 40 5 [5, 5, 7, 5] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel

end H9D10
