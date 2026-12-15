import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555555758 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555558 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 5] 48 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555557567 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 7, 5, 6] 62 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556555667 : enumTryValSigned 10 80 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 76 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_55565578 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 7] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555656568 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 6, 5, 6] 62 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556569 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 6] 42 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55566558 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 5] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555665657 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 6, 5] 62 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel

end SignedH9D10_583
