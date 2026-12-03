import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55657666 : enumTryValSigned 8 40 0 [5, 5, 6, 5, 7, 6, 6] 48 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_556665 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557656 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 5] 28 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_559 : enumTryValSigned 8 40 5 [5, 5] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel
theorem ok_566767 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 6] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56759 : enumTryValSigned 8 40 3 [5, 6, 7, 5] 20 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5676678 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 7] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_575768 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 6] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_57667 : enumTryValSigned 8 40 3 [5, 7, 6, 6] 18 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_58 : enumTryValSigned 8 40 6 [5] 0 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6) = true := by decide +kernel

end SignedH9D08
