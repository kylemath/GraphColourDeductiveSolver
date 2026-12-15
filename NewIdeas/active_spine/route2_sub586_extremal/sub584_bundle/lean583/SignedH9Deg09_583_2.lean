import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555578 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 7] 44 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555568 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 6] 34 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555656 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 5] 34 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556558 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 5] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565665 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 6] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556566669 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55656667 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 6, 6, 6] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5566557 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55665665 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 6, 6] 48 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55665669 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 6, 6] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5566569 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566576 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 7] 36 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556658 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 5] 30 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556659 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 5] 30 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5566669 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 6] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel

end SignedH9D09_583
