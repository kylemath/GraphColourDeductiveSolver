import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555765 : enumTryValSigned 9 60 1 [5, 5, 5, 5, 5, 7, 6] 54 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5555665 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 6] 44 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5555767 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 6] 42 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555666669 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55655667 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 5, 6, 6] 52 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5565569 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 6] 42 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565657 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 5] 42 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566657 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575667 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 6] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_566566666 : enumTryValSigned 9 60 0 [5, 6, 6, 5, 6, 6, 6, 6] 54 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5666668 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 6, 6] 34 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel

end SignedH9D09
