import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_556565 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556656 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 5] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5575758 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 5] 40 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55757667 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 6, 6] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5576665 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 6, 6] 36 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55768 : enumTryValSigned 8 40 3 [5, 5, 7, 6] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_565679 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 7] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56575 : enumTryValSigned 8 40 3 [5, 6, 5, 7] 20 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_565767 : enumTryValSigned 8 40 2 [5, 6, 5, 7, 6] 32 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56579 : enumTryValSigned 8 40 3 [5, 6, 5, 7] 20 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56675758 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 5] 48 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel

end SignedH9D08_583
