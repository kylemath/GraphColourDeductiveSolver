import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555767 : enumTryValSigned 9 60 1 [5, 5, 5, 5, 5, 7, 6] 54 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5555679 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 7] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556569 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 6] 30 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55657566 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 7, 5, 6] 46 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556578 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 7] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5566565 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 6] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566569 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55665756 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 5] 48 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5566578 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 7] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556666557 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 5, 5] 56 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55766 : enumTryValSigned 9 60 4 [5, 5, 7, 6] 18 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel

end SignedH9D09
