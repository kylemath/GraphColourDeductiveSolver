import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555555667 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 6, 6] 68 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55555567 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 6] 58 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55555756 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 7, 5] 56 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55555758 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 7, 5] 56 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55556666 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 6, 6] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555669 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 6] 44 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556576 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 7] 40 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565565 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 5, 6] 42 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55655666 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 5, 6, 6] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556565658 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 6, 5, 6, 5] 62 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55656569 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 5, 6] 50 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556577 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 7] 28 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556578 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 7] 28 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel

end SignedH9D10
