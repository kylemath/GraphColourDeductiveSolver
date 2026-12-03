import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555558 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 5] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5555668 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 6] 44 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555578 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 7] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5556667 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 6, 6] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5557566 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556556667 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 5, 6, 6, 6] 60 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556579 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 7] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5566568 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5568 : enumTryValSigned 9 60 5 [5, 5, 6] 10 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_55756665 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 6, 6, 6] 44 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56656668 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 6] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
