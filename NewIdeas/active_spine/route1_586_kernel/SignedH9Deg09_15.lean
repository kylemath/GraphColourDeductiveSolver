import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555557665 : enumTryValSigned 9 60 0 [5, 5, 5, 5, 5, 7, 6, 6] 58 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_555557666 : enumTryValSigned 9 60 0 [5, 5, 5, 5, 5, 7, 6, 6] 58 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5556567 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 6] 42 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555666665 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5557565 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555759 : enumTryValSigned 9 60 3 [5, 5, 5, 7, 5] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556556665 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 5, 6, 6, 6] 60 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556558 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 5] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556566665 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55656667 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 6, 6, 6] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556568 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 6] 30 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5566559 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556656665 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 5, 6, 6, 6] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556666556 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 5, 5] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55666665 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 6] 44 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556666665 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 6, 6] 52 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556679 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 7] 24 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5575578 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 5, 7] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575579 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 5, 7] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_557559 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5575655 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 5] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55756668 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 6, 6, 6] 44 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55756669 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 6, 6, 6] 44 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_557568 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 6] 26 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_557579 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 7] 24 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55765 : enumTryValSigned 9 60 4 [5, 5, 7, 6] 18 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55768 : enumTryValSigned 9 60 4 [5, 5, 7, 6] 18 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55769 : enumTryValSigned 9 60 4 [5, 5, 7, 6] 18 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5579 : enumTryValSigned 9 60 5 [5, 5, 7] 8 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_559 : enumTryValSigned 9 60 6 [5, 5] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel
theorem ok_565659 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_565666656 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 5] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5656668 : enumTryValSigned 9 60 2 [5, 6, 5, 6, 6, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_565678 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 7] 26 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_565679 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 7] 26 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56579 : enumTryValSigned 9 60 4 [5, 6, 5, 7] 18 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5659 : enumTryValSigned 9 60 5 [5, 6, 5] 12 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_56656658 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 5] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56656659 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 5] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56659 : enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_566659 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56666668 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 6, 6, 6] 42 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56666669 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 6, 6, 6] 42 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5666669 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 6, 6] 34 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_566668 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 6] 26 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_566669 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 6] 26 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56669 : enumTryValSigned 9 60 4 [5, 6, 6, 6] 18 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5668 : enumTryValSigned 9 60 5 [5, 6, 6] 10 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_5669 : enumTryValSigned 9 60 5 [5, 6, 6] 10 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_569 : enumTryValSigned 9 60 6 [5, 6] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel
theorem ok_58 : enumTryValSigned 9 60 7 [5] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 7) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 9 60 7 [5] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 7) = true := by decide +kernel

end SignedH9D09
