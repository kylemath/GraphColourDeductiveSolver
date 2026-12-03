import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555555757 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55555668 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 6, 6] 56 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565557 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555655667 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565659 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 6, 5] 54 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565756 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 7, 5] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565757 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 7, 5] 52 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566568 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 6] 50 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556565657 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 6, 5, 6, 5] 62 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55656568 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 5, 6] 50 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5567 : enumTryValSigned 10 80 6 [5, 5, 6] 10 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_56565665 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 5, 6, 6] 50 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5665 : enumTryValSigned 10 80 6 [5, 6, 6] 10 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel

end SignedH9D10
