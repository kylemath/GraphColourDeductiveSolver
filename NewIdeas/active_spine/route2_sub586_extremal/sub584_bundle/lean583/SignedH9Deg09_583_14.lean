import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555575 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 7] 44 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55555767 : enumTryValSigned 9 60 1 [5, 5, 5, 5, 5, 7, 6] 54 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555576 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 7] 32 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5557567 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55578 : enumTryValSigned 9 60 4 [5, 5, 5, 7] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5559 : enumTryValSigned 9 60 5 [5, 5, 5] 12 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_556578 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 7] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55665666 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 6, 6] 48 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556758 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5575577 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 5, 7] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_565658 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56577 : enumTryValSigned 9 60 4 [5, 6, 5, 7] 18 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5665667 : enumTryValSigned 9 60 2 [5, 6, 6, 5, 6, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5666666 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 6, 6] 34 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56667 : enumTryValSigned 9 60 4 [5, 6, 6, 6] 18 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_568 : enumTryValSigned 9 60 6 [5, 6] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel

end SignedH9D09_583
