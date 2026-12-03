import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555555665 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 6, 6] 68 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555555755 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555555759 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55555667 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 6, 6] 56 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555577 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 7] 44 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555655 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 5] 46 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555758 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 7, 5] 44 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555659 : enumTryValSigned 10 80 4 [5, 5, 5, 6, 5] 34 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55566555 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 5] 52 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566559 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 5] 52 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566566 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 6] 50 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555756 : enumTryValSigned 10 80 4 [5, 5, 5, 7, 5] 32 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_565657 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 5] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_56567 : enumTryValSigned 10 80 5 [5, 6, 5, 6] 20 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel

end SignedH9D10
