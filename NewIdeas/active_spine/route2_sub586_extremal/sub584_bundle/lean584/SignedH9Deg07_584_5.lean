import SignedH9Deg07_584Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_584
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub584

theorem ok_55777 : enumTryValSigned 7 20 2 [5, 5, 7, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5579 : enumTryValSigned 7 20 3 [5, 5, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := by decide +kernel
theorem ok_56575 : enumTryValSigned 7 20 2 [5, 6, 5, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_56679 : enumTryValSigned 7 20 2 [5, 6, 6, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5676758 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 7, 5] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5677757 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 7, 5] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5688 : enumTryValSigned 7 20 3 [5, 6, 8] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := by decide +kernel
theorem ok_5766769 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 7, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_667677 : enumTryValSigned 7 20 1 [6, 6, 7, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel

end SignedH9D07_584
