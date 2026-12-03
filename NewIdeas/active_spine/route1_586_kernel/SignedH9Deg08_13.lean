import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555665 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 6] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5565667 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 6, 6] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556587 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 8] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566678 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 7] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575855 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_565766 : enumTryValSigned 8 40 2 [5, 6, 5, 7, 6] 32 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_566579 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 7] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666677 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 7] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5757669 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 6, 6] 36 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_67 : enumTryValSigned 8 40 6 [6] 0 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6) = true := by decide +kernel

end SignedH9D08
