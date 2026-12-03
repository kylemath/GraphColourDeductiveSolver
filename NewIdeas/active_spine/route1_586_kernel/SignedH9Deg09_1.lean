import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555555 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 5] 36 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5555569 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555557667 : enumTryValSigned 9 60 0 [5, 5, 5, 5, 5, 7, 6, 6] 58 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5555578 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 7] 44 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565576 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 7] 40 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556577 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 7] 28 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55665759 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 5] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_558 : enumTryValSigned 9 60 6 [5, 5] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel
theorem ok_566569 : enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5667 : enumTryValSigned 9 60 5 [5, 6, 6] 10 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel

end SignedH9D09
