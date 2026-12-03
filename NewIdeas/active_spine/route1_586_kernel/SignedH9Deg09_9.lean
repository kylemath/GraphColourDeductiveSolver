import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555568 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 6] 34 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5555766 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 6] 42 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565578 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 7] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565759 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 5] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55666659 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 5] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556675 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 7] 24 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5575657 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 5] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575759 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 7, 5] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_565676 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 7] 26 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_566658 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_57 : enumTryValSigned 9 60 7 [5] 0 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 7) = true := by decide +kernel
theorem ok_6 : enumTryValSigned 9 60 8 [] 0 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := by decide +kernel

end SignedH9D09
