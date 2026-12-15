import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555556669 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555555756 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 7, 5] 68 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555566659 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 5] 74 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555556669 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 6, 6, 6] 64 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55555758 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 7, 5] 56 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555576 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 7] 44 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555578 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 7] 32 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_555655667 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556559 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 5] 44 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555657558 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 7, 5, 5] 60 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556655569 : enumTryValSigned 10 80 0 [5, 5, 5, 6, 6, 5, 5, 5, 6] 74 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555665569 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 5, 6] 62 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55566656 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 6, 5] 50 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566657 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 6, 5] 50 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55567 : enumTryValSigned 10 80 5 [5, 5, 5, 6] 22 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_556556656 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 5, 6, 6, 5] 62 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55656567 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 5, 6] 50 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5567 : enumTryValSigned 10 80 6 [5, 5, 6] 10 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5666 : enumTryValSigned 10 80 6 [5, 6, 6] 10 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel

end SignedH9D10_583
