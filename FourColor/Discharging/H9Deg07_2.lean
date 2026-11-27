import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

theorem ok_55565 : enumTryVal 7 10 2 [5, 5, 5, 6] 11 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55566 : enumTryVal 7 10 2 [5, 5, 5, 6] 11 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56666 : enumTryVal 7 10 2 [5, 6, 6, 6] 9 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56689 : enumTryVal 7 10 2 [5, 6, 6, 8] 7 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56768 : enumTryVal 7 10 2 [5, 6, 7, 6] 9 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5587 : enumTryVal 7 10 3 [5, 5, 8] 4 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_55696 : enumTryVal 7 10 2 [5, 5, 6, 9] 8 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56569 : enumTryVal 7 10 2 [5, 6, 5, 6] 10 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5559 : enumTryVal 7 10 3 [5, 5, 5] 6 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_56695 : enumTryVal 7 10 2 [5, 6, 6, 9] 7 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57667 : enumTryVal 7 10 2 [5, 7, 6, 6] 7 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55777 : enumTryVal 7 10 2 [5, 5, 7, 7] 7 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56795 : enumTryVal 7 10 2 [5, 6, 7, 9] 6 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55789 : enumTryVal 7 10 2 [5, 5, 7, 8] 7 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56866 : enumTryVal 7 10 2 [5, 6, 8, 6] 3 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66767 : enumTryVal 7 10 2 [6, 6, 7, 6] 8 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56867 : enumTryVal 7 10 2 [5, 6, 8, 6] 3 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5777 : enumTryVal 7 10 3 [5, 7, 7] 3 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_55858 : enumTryVal 7 10 2 [5, 5, 8, 5] 8 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56788 : enumTryVal 7 10 2 [5, 6, 7, 8] 6 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_6677 : enumTryVal 7 10 3 [6, 6, 7] 2 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_66679 : enumTryVal 7 10 2 [6, 6, 6, 7] 6 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56856 : enumTryVal 7 10 2 [5, 6, 8, 5] 3 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55588 : enumTryVal 7 10 2 [5, 5, 5, 8] 10 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56588 : enumTryVal 7 10 2 [5, 6, 5, 8] 9 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_5597 : enumTryVal 7 10 3 [5, 5, 9] 4 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_59 : enumTryVal 7 10 5 [5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true := by decide +kernel
theorem ok_56899 : enumTryVal 7 10 2 [5, 6, 8, 9] 4 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56956 : enumTryVal 7 10 2 [5, 6, 9, 5] 3 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57769 : enumTryVal 7 10 2 [5, 7, 7, 6] 6 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_6679 : enumTryVal 7 10 3 [6, 6, 7] 2 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel

end H9D07
