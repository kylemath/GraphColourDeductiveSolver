import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

theorem ok_55657 : enumTryVal 7 10 2 [5, 5, 6, 5] 11 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55666 : enumTryVal 7 10 2 [5, 5, 6, 6] 10 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56668 : enumTryVal 7 10 2 [5, 6, 6, 6] 9 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55675 : enumTryVal 7 10 2 [5, 5, 6, 7] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56687 : enumTryVal 7 10 2 [5, 6, 6, 8] 7 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55685 : enumTryVal 7 10 2 [5, 5, 6, 8] 8 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56857 : enumTryVal 7 10 2 [5, 6, 8, 5] 3 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56686 : enumTryVal 7 10 2 [5, 6, 6, 8] 7 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55757 : enumTryVal 7 10 2 [5, 5, 7, 5] 10 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56786 : enumTryVal 7 10 2 [5, 6, 7, 8] 6 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57669 : enumTryVal 7 10 2 [5, 7, 6, 6] 7 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55779 : enumTryVal 7 10 2 [5, 5, 7, 7] 7 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57577 : enumTryVal 7 10 2 [5, 7, 5, 7] 8 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56575 : enumTryVal 7 10 2 [5, 6, 5, 7] 9 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_57576 : enumTryVal 7 10 2 [5, 7, 5, 7] 8 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55795 : enumTryVal 7 10 2 [5, 5, 7, 9] 7 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55798 : enumTryVal 7 10 2 [5, 5, 7, 9] 7 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56876 : enumTryVal 7 10 2 [5, 6, 8, 7] 4 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66677 : enumTryVal 7 10 2 [6, 6, 6, 7] 6 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56799 : enumTryVal 7 10 2 [5, 6, 7, 9] 6 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55866 : enumTryVal 7 10 2 [5, 5, 8, 6] 4 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56586 : enumTryVal 7 10 2 [5, 6, 5, 8] 9 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_55865 : enumTryVal 7 10 2 [5, 5, 8, 6] 4 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56958 : enumTryVal 7 10 2 [5, 6, 9, 5] 3 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56885 : enumTryVal 7 10 2 [5, 6, 8, 8] 4 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56877 : enumTryVal 7 10 2 [5, 6, 8, 7] 4 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_6678 : enumTryVal 7 10 3 [6, 6, 7] 2 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by decide +kernel
theorem ok_57688 : enumTryVal 7 10 2 [5, 7, 6, 8] 5 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_56977 : enumTryVal 7 10 2 [5, 6, 9, 7] 3 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_66669 : enumTryVal 7 10 2 [6, 6, 6, 6] 8 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by decide +kernel
theorem ok_668 : enumTryVal 7 10 4 [6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by decide +kernel

end H9D07
