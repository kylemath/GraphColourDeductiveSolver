import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555769 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55589 : enumTryValSigned 8 40 3 [5, 5, 5, 8] 20 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5567576 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 7] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567668 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55766667 : enumTryValSigned 8 40 0 [5, 5, 7, 6, 6, 6, 6] 46 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_565767 : enumTryValSigned 8 40 2 [5, 6, 5, 7, 6] 32 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5665665 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 6, 6] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566765 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 6] 28 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_566769 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 6] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_666667 : enumTryValSigned 8 40 2 [6, 6, 6, 6, 6] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
