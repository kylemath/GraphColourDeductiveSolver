import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555769 : enumTryValSigned 9 60 1 [5, 5, 5, 5, 5, 7, 6] 54 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555558 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 5] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555559 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 5] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555665 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 6] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5556665 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 6, 6] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55567 : enumTryValSigned 9 60 4 [5, 5, 5, 6] 22 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_556568 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 6] 30 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5566567 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566575 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 7] 36 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55666665 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 6] 44 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55666669 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 6] 44 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556668 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 6] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556759 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55676 : enumTryValSigned 9 60 4 [5, 5, 6, 7] 16 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_557557559 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_565665 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 6] 30 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09_583
