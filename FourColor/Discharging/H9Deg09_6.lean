import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_555555 : enumTryVal 9 30 3 [5, 5, 5, 5, 5] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555666 : enumTryVal 9 30 3 [5, 5, 5, 6, 6] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556567 : enumTryVal 9 30 3 [5, 5, 6, 5, 6] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555576 : enumTryVal 9 30 3 [5, 5, 5, 5, 7] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555757 : enumTryVal 9 30 3 [5, 5, 5, 7, 5] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_56657 : enumTryVal 9 30 4 [5, 6, 6, 5] 10 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_556569 : enumTryVal 9 30 3 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555568 : enumTryVal 9 30 3 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55668 : enumTryVal 9 30 4 [5, 5, 6, 6] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_555668 : enumTryVal 9 30 3 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556766 : enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_555759 : enumTryVal 9 30 3 [5, 5, 5, 7, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_57 : enumTryVal 9 30 7 [5] 0 7 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true := by decide +kernel
theorem ok_555579 : enumTryVal 9 30 3 [5, 5, 5, 5, 7] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55678 : enumTryVal 9 30 4 [5, 5, 6, 7] 8 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_555769 : enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel

end H9D09
