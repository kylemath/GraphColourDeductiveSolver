import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555666 : enumTryValSigned 8 40 1 [5, 5, 5, 5, 6, 6] 46 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567558 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 5] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575669 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 6, 6] 40 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557567 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 6] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55757759 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 7, 5] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_565676 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 7] 30 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5658 : enumTryValSigned 8 40 4 [5, 6, 5] 14 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_566575 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 7] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666769 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 6] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5676667 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_57576668 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5768 : enumTryValSigned 8 40 4 [5, 7, 6] 12 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08_583
