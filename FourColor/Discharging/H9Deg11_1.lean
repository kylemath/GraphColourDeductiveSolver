import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

theorem ok_555565 : enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 5 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_555656 : enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_556565 : enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 5 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_555657 : enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_5566 : enumTryVal 11 50 7 [5, 5, 6] 5 6 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true := by decide +kernel
theorem ok_555567 : enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_55567 : enumTryVal 11 50 6 [5, 5, 5, 6] 11 7 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by decide +kernel
theorem ok_556557 : enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_55558 : enumTryVal 11 50 6 [5, 5, 5, 5] 12 8 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by decide +kernel
theorem ok_55658 : enumTryVal 11 50 6 [5, 5, 6, 5] 11 8 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by decide +kernel

end H9D11
