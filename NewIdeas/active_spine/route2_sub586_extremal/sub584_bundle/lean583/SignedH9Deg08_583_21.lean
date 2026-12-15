import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555678 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 7] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55569 : enumTryValSigned 8 40 3 [5, 5, 5, 6] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5565767 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 7, 6] 42 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566666 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 6] 42 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567578 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 7] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557568 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 6] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666767 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 6] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566759 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 5] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5667667 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 6, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56765 : enumTryValSigned 8 40 3 [5, 6, 7, 6] 18 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_567668 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 6] 24 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5757578 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 5, 7] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08_583
