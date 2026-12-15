import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5556659 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 5] 42 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555756 : enumTryValSigned 10 80 4 [5, 5, 5, 7, 5] 32 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55655666 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 5, 6, 6] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565657 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 5] 42 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565757 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 7, 5] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55659 : enumTryValSigned 10 80 5 [5, 5, 6, 5] 22 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55665666 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 6] 48 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_565656657 : enumTryValSigned 10 80 1 [5, 6, 5, 6, 5, 6, 6, 5] 60 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_565667 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 6] 30 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel

end SignedH9D10_583
