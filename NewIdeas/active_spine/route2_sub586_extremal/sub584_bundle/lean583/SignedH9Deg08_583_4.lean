import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555665 : enumTryValSigned 8 40 1 [5, 5, 5, 5, 6, 6] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_555577 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 7] 32 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555766 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556659 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 5] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556668 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556679 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 7] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5575668 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 6, 6] 40 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557586 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 8] 26 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_566577 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 7] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666768 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 6] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_57575757 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 8 40 6 [5] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6) = true := by decide +kernel

end SignedH9D08_583
