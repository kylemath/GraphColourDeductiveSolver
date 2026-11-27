import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_56756 : enumTryVal 8 20 3 [5, 6, 7, 5] 8 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556556 : enumTryVal 8 20 2 [5, 5, 6, 5, 5] 16 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555566 : enumTryVal 8 20 2 [5, 5, 5, 5, 6] 17 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555668 : enumTryVal 8 20 2 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556658 : enumTryVal 8 20 2 [5, 5, 6, 6, 5] 15 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566666 : enumTryVal 8 20 2 [5, 6, 6, 6, 6] 13 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56758 : enumTryVal 8 20 3 [5, 6, 7, 5] 8 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_55686 : enumTryVal 8 20 3 [5, 5, 6, 8] 8 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_56668 : enumTryVal 8 20 3 [5, 6, 6, 6] 9 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556557 : enumTryVal 8 20 2 [5, 5, 6, 5, 5] 16 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565675 : enumTryVal 8 20 2 [5, 6, 5, 6, 7] 13 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555765 : enumTryVal 8 20 2 [5, 5, 5, 7, 6] 15 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556766 : enumTryVal 8 20 2 [5, 5, 6, 7, 6] 12 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565766 : enumTryVal 8 20 2 [5, 6, 5, 7, 6] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55679 : enumTryVal 8 20 3 [5, 5, 6, 7] 8 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556578 : enumTryVal 8 20 2 [5, 5, 6, 5, 7] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556596 : enumTryVal 8 20 2 [5, 5, 6, 5, 9] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566765 : enumTryVal 8 20 2 [5, 6, 6, 7, 6] 11 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556758 : enumTryVal 8 20 2 [5, 5, 6, 7, 5] 13 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566766 : enumTryVal 8 20 2 [5, 6, 6, 7, 6] 11 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55586 : enumTryVal 8 20 3 [5, 5, 5, 8] 10 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556677 : enumTryVal 8 20 2 [5, 5, 6, 6, 7] 12 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556598 : enumTryVal 8 20 2 [5, 5, 6, 5, 9] 14 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565677 : enumTryVal 8 20 2 [5, 6, 5, 6, 7] 13 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55559 : enumTryVal 8 20 3 [5, 5, 5, 5] 12 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_557569 : enumTryVal 8 20 2 [5, 5, 7, 5, 6] 13 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56678 : enumTryVal 8 20 3 [5, 6, 6, 7] 7 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_566677 : enumTryVal 8 20 2 [5, 6, 6, 6, 7] 11 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555699 : enumTryVal 8 20 2 [5, 5, 5, 6, 9] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557559 : enumTryVal 8 20 2 [5, 5, 7, 5, 5] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556687 : enumTryVal 8 20 2 [5, 5, 6, 6, 8] 12 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557579 : enumTryVal 8 20 2 [5, 5, 7, 5, 7] 12 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_567579 : enumTryVal 8 20 2 [5, 6, 7, 5, 7] 10 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565769 : enumTryVal 8 20 2 [5, 6, 5, 7, 6] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555779 : enumTryVal 8 20 2 [5, 5, 5, 7, 7] 13 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55589 : enumTryVal 8 20 3 [5, 5, 5, 8] 10 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_56769 : enumTryVal 8 20 3 [5, 6, 7, 6] 7 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel

end H9D08
