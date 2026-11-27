import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

theorem ok_555556 : enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_555655 : enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 5 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_556556 : enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_556566 : enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_5557 : enumTryVal 11 50 7 [5, 5, 5] 6 7 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true := by decide +kernel
theorem ok_555666 : enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_555658 : enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_555558 : enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_555667 : enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel

end H9D11
