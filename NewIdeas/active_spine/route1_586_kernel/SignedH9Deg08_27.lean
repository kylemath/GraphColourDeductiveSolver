import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555857 : enumTryValSigned 8 40 2 [5, 5, 5, 8, 5] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566677 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 7] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55667577 : enumTryValSigned 8 40 0 [5, 5, 6, 6, 7, 5, 7] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_55755 : enumTryValSigned 8 40 3 [5, 5, 7, 5] 22 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_557578 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 7] 26 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55778 : enumTryValSigned 8 40 3 [5, 5, 7, 7] 16 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5665768 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 6] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666758 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 5] 40 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5667578 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 7] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56757658 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 5] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel

end SignedH9D08
