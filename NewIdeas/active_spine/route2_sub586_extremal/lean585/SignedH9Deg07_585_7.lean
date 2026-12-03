import SignedH9Deg07_585Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_585
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub585

theorem ok_556768 : enumTryValSigned 7 20 1 [5, 5, 6, 7, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_56656 : enumTryValSigned 7 20 2 [5, 6, 6, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_567577 : enumTryValSigned 7 20 1 [5, 6, 7, 5, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5676677 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_567679 : enumTryValSigned 7 20 1 [5, 6, 7, 6, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5677659 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 6, 5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_576675 : enumTryValSigned 7 20 1 [5, 7, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 7 20 5 [5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5) = true := by decide +kernel
theorem ok_667679 : enumTryValSigned 7 20 1 [6, 6, 7, 6, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel

end SignedH9D07_585
