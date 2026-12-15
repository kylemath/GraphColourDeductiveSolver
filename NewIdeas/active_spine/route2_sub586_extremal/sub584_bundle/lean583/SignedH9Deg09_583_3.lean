import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555565 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5555567 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555666665 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5557568 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556557 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 5] 32 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556566665 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556566668 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55656668 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 6, 6, 6] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556569 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 6] 30 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565765 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565769 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566559 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566565 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 6] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566577 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 7] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566657 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55668 : enumTryValSigned 9 60 4 [5, 5, 6, 6] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_557557557 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5575579 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 5, 7] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_557559 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5579 : enumTryValSigned 9 60 5 [5, 5, 7] 8 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_559 : enumTryValSigned 9 60 6 [5, 5] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel
theorem ok_565659 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56579 : enumTryValSigned 9 60 4 [5, 6, 5, 7] 18 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5659 : enumTryValSigned 9 60 5 [5, 6, 5] 12 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_56659 : enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_566657 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_566659 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5666669 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 6, 6] 34 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_566668 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 6] 26 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_566669 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 6] 26 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56669 : enumTryValSigned 9 60 4 [5, 6, 6, 6] 18 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5668 : enumTryValSigned 9 60 5 [5, 6, 6] 10 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_5669 : enumTryValSigned 9 60 5 [5, 6, 6] 10 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_569 : enumTryValSigned 9 60 6 [5, 6] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel
theorem ok_58 : enumTryValSigned 9 60 7 [5] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 7) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 9 60 7 [5] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 7) = true := by decide +kernel

end SignedH9D09_583
