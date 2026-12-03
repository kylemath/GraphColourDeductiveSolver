import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55578 : enumTryValSigned 8 40 3 [5, 5, 5, 7] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_556568 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556669 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55757667 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 6, 6] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5575767 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 6] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557587 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 8] 26 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557669 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 6] 26 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
