import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555577 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 7] 32 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555757 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 5] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55667578 : enumTryValSigned 8 40 0 [5, 5, 6, 6, 7, 5, 7] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_565677 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 7] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56666669 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56667666 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 6] 44 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_566678 : enumTryValSigned 8 40 2 [5, 6, 6, 6, 7] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56669 : enumTryValSigned 8 40 3 [5, 6, 6, 6] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5667668 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_66668 : enumTryValSigned 8 40 3 [6, 6, 6, 6] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08
