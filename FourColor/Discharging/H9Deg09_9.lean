import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_556566 : enumTryVal 9 30 3 [5, 5, 6, 5, 6] 15 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556575 : enumTryVal 9 30 3 [5, 5, 6, 5, 7] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555557 : enumTryVal 9 30 3 [5, 5, 5, 5, 5] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556557 : enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_5569 : enumTryVal 9 30 5 [5, 5, 6] 5 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by decide +kernel
theorem ok_567 : enumTryVal 9 30 6 [5, 6] 0 7 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true := by decide +kernel
theorem ok_556568 : enumTryVal 9 30 3 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565657 : enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556586 : enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55758 : enumTryVal 9 30 4 [5, 5, 7, 5] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_556668 : enumTryVal 9 30 3 [5, 5, 6, 6, 6] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_56568 : enumTryVal 9 30 4 [5, 6, 5, 6] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_557569 : enumTryVal 9 30 3 [5, 5, 7, 5, 6] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556588 : enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565677 : enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556559 : enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel

end H9D09
