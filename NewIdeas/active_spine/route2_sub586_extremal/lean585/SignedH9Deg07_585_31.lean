import SignedH9Deg07_585Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_585
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub585

theorem ok_55577 : enumTryValSigned 7 20 2 [5, 5, 5, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_55755 : enumTryValSigned 7 20 2 [5, 5, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_56665 : enumTryValSigned 7 20 2 [5, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5677758 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 7, 5] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_576667 : enumTryValSigned 7 20 1 [5, 7, 6, 6, 6] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_576677 : enumTryValSigned 7 20 1 [5, 7, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_576778 : enumTryValSigned 7 20 1 [5, 7, 6, 7, 7] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_577669 : enumTryValSigned 7 20 1 [5, 7, 7, 6, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_578 : enumTryValSigned 7 20 4 [5, 7] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4) = true := by decide +kernel
theorem ok_66677 : enumTryValSigned 7 20 2 [6, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel

end SignedH9D07_585
