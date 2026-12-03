import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5556668 : enumTryValSigned 8 40 1 [5, 5, 5, 6, 6, 6] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_555675 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 7] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566765 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 6] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567578 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 7] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_558 : enumTryValSigned 8 40 5 [5, 5] 0 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel
theorem ok_566665 : enumTryValSigned 8 40 2 [5, 6, 6, 6, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56757668 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 6] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5676668 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_567677 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 7] 20 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56779 : enumTryValSigned 8 40 3 [5, 6, 7, 7] 16 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08
