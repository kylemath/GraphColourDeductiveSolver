import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555576 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 7] 44 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555667 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 6] 44 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555568 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 6] 34 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5555756 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 7, 5] 44 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55565568 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 6] 54 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566556 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 5] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566565 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 6] 50 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55569 : enumTryValSigned 10 80 5 [5, 5, 5, 6] 22 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_555758 : enumTryValSigned 10 80 4 [5, 5, 5, 7, 5] 32 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55655668 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 5, 6, 6] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565655 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 5] 42 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565658 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 5] 42 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_56565666 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 5, 6, 6] 50 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel

end SignedH9D10
