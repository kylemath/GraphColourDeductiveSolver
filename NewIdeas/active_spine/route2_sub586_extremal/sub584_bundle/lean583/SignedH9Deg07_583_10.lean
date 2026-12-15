import SignedH9Deg07_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55579 : enumTryValSigned 7 20 2 [5, 5, 5, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_56696 : enumTryValSigned 7 20 2 [5, 6, 6, 9] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_567757 : enumTryValSigned 7 20 1 [5, 6, 7, 7, 5] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5757759 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 7, 5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_575779 : enumTryValSigned 7 20 1 [5, 7, 5, 7, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_576678 : enumTryValSigned 7 20 1 [5, 7, 6, 6, 7] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5776677 : enumTryValSigned 7 20 0 [5, 7, 7, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_6666666 : enumTryValSigned 7 20 0 [6, 6, 6, 6, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_666768 : enumTryValSigned 7 20 1 [6, 6, 6, 7, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel

end SignedH9D07_583
