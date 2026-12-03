import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555759 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 5] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5565769 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 7, 6] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5565857 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 8, 5] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557565 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 6] 28 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557589 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 8] 26 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557667 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 6] 26 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5578 : enumTryValSigned 8 40 4 [5, 5, 7] 8 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_565665 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 6] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5665666 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 6, 6] 44 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_57577 : enumTryValSigned 8 40 3 [5, 7, 5, 7] 18 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08
