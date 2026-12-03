import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555668 : enumTryValSigned 8 40 1 [5, 5, 5, 5, 6, 6] 46 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_555767 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556578 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 7] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566766 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 6] 38 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55757759 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 7, 5] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5576576 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 5, 7] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56675768 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 6] 46 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_566768 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 6] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5758 : enumTryValSigned 8 40 4 [5, 7, 5] 14 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_666668 : enumTryValSigned 8 40 2 [6, 6, 6, 6, 6] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
