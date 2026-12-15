import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555675 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 7] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555765 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556577 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 7] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5575858 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557659 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 5] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56658 : enumTryValSigned 8 40 3 [5, 6, 6, 5] 24 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5667577 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 7] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56679 : enumTryValSigned 8 40 3 [5, 6, 6, 7] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_567578 : enumTryValSigned 8 40 2 [5, 6, 7, 5, 7] 24 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56758 : enumTryValSigned 8 40 3 [5, 6, 7, 5] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5676675 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 7] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_579 : enumTryValSigned 8 40 5 [5, 7] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel

end SignedH9D08_583
