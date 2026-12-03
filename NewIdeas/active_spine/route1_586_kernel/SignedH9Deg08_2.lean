import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55558 : enumTryValSigned 8 40 3 [5, 5, 5, 5] 24 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_555679 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 7] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5565765 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 7, 6] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556768 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 6] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_565676 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 7] 30 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56678 : enumTryValSigned 8 40 3 [5, 6, 6, 7] 18 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56769 : enumTryValSigned 8 40 3 [5, 6, 7, 6] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_57576667 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel

end SignedH9D08
