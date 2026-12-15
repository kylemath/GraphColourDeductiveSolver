import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555765 : enumTryValSigned 9 60 1 [5, 5, 5, 5, 5, 7, 6] 54 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555575 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 7] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555666669 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5556668 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 6, 6] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556566667 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5566655 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566656 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5569 : enumTryValSigned 9 60 5 [5, 5, 6] 10 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_557569 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 6] 26 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_558 : enumTryValSigned 9 60 6 [5, 5] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel
theorem ok_565657 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_565667 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 6] 30 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_565669 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 6] 30 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5665665 : enumTryValSigned 9 60 2 [5, 6, 6, 5, 6, 6] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5666668 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 6, 6] 34 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel

end SignedH9D09_583
