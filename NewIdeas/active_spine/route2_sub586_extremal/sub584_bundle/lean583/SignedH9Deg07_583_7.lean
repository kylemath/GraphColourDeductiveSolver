import SignedH9Deg07_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_56675 : enumTryValSigned 7 20 2 [5, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5676677 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_575768 : enumTryValSigned 7 20 1 [5, 7, 5, 7, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_576675 : enumTryValSigned 7 20 1 [5, 7, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5779 : enumTryValSigned 7 20 3 [5, 7, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := by decide +kernel
theorem ok_6667668 : enumTryValSigned 7 20 0 [6, 6, 6, 7, 6, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_66677 : enumTryValSigned 7 20 2 [6, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_668 : enumTryValSigned 7 20 4 [6, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4) = true := by decide +kernel
theorem ok_67 : enumTryValSigned 7 20 5 [6] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5) = true := by decide +kernel

end SignedH9D07_583
