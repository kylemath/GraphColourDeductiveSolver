import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555567 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5556669 : enumTryValSigned 8 40 1 [5, 5, 5, 6, 6, 6] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556565 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5565668 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 6, 6] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556567 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 6] 32 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5567567 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 6] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557586 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 8] 26 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557588 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 8] 26 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666676 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 7] 38 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5676669 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 6] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08
