import SignedH9Deg07_584Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_584
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub584

theorem ok_55668 : enumTryValSigned 7 20 2 [5, 5, 6, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_559 : enumTryValSigned 7 20 4 [5, 5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4) = true := by decide +kernel
theorem ok_56659 : enumTryValSigned 7 20 2 [5, 6, 6, 5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_566677 : enumTryValSigned 7 20 1 [5, 6, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_566777 : enumTryValSigned 7 20 1 [5, 6, 6, 7, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_567676 : enumTryValSigned 7 20 1 [5, 6, 7, 6, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_57579 : enumTryValSigned 7 20 2 [5, 7, 5, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_577669 : enumTryValSigned 7 20 1 [5, 7, 7, 6, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 7 20 5 [5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5) = true := by decide +kernel

end SignedH9D07_584
