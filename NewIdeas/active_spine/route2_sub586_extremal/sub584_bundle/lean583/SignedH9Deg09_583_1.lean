import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555567 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 6] 34 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5556667 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 6, 6] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55568 : enumTryValSigned 9 60 4 [5, 5, 5, 6] 22 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_555758 : enumTryValSigned 9 60 3 [5, 5, 5, 7, 5] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565566 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 6] 42 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556567 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 6] 30 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565767 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566568 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_557567 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 6] 26 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_557568 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 6] 26 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55759 : enumTryValSigned 9 60 4 [5, 5, 7, 5] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5656668 : enumTryValSigned 9 60 2 [5, 6, 5, 6, 6, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56578 : enumTryValSigned 9 60 4 [5, 6, 5, 7] 18 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_56656669 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 6] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56657 : enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_57 : enumTryValSigned 9 60 7 [5] 0 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 7) = true := by decide +kernel

end SignedH9D09_583
