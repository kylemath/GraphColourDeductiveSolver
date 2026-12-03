import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555555756 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555558 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 5] 48 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555556665 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 6, 6, 6] 64 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555566668 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 72 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555567 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 6] 46 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555578 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 7] 44 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555659 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 5] 46 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555655666 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556577 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 7] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556665 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 6] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55576 : enumTryValSigned 10 80 5 [5, 5, 5, 7] 20 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5565568 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 5, 6] 42 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556565659 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 6, 5, 6, 5] 62 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel

end SignedH9D10
