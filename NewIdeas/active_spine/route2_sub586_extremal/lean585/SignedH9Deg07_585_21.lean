import SignedH9Deg07_585Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_585
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub585

theorem ok_55679 : enumTryValSigned 7 20 2 [5, 5, 6, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5586 : enumTryValSigned 7 20 3 [5, 5, 8] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := by decide +kernel
theorem ok_56565 : enumTryValSigned 7 20 2 [5, 6, 5, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_566769 : enumTryValSigned 7 20 1 [5, 6, 6, 7, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_56687 : enumTryValSigned 7 20 2 [5, 6, 6, 8] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5676676 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5676678 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 7] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_569 : enumTryValSigned 7 20 4 [5, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4) = true := by decide +kernel
theorem ok_57678 : enumTryValSigned 7 20 2 [5, 7, 6, 7] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel

end SignedH9D07_585
