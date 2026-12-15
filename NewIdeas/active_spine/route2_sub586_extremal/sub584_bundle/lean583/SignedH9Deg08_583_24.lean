import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555667 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556575 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 7] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556586 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 8] 30 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5575768 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 6] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55767 : enumTryValSigned 8 40 3 [5, 5, 7, 6] 20 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5665668 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 6, 6] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5665765 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 6] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666675 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 7] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5676677 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 7] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_575758 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 5] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_57669 : enumTryValSigned 8 40 3 [5, 7, 6, 6] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08_583
