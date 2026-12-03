import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55655 : enumTryValSigned 8 40 3 [5, 5, 6, 5] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5565666 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 6, 6] 44 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55657667 : enumTryValSigned 8 40 0 [5, 5, 6, 5, 7, 6, 6] 48 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_556678 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 7] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5567559 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 5] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575756 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 5] 40 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566578 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 7] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5667667 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 6, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5757579 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 5, 7] 36 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_66666669 : enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel

end SignedH9D08
