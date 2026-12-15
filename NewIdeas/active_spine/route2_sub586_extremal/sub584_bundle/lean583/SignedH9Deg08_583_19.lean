import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55558 : enumTryValSigned 8 40 3 [5, 5, 5, 5] 24 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5558 : enumTryValSigned 8 40 4 [5, 5, 5] 12 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_556578 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 7] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556678 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 7] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557656 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 5] 28 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5576669 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 6, 6] 36 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566665 : enumTryValSigned 8 40 2 [5, 6, 6, 6, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56669 : enumTryValSigned 8 40 3 [5, 6, 6, 6] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5676668 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_57667 : enumTryValSigned 8 40 3 [5, 7, 6, 6] 18 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_57668 : enumTryValSigned 8 40 3 [5, 7, 6, 6] 18 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_66669 : enumTryValSigned 8 40 3 [6, 6, 6, 6] 20 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08_583
