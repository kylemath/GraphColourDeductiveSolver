import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555566658 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 5] 74 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_55555667 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 6, 6] 56 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55555759 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 7, 5] 56 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555577 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 7] 44 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55556666 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 6, 6] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565577 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 7] 52 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565579 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 7] 52 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555657557 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 7, 5, 5] 60 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556577 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 7] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555665565 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 5, 6] 62 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555665658 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 6, 5] 62 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555665659 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 6, 5] 62 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55569 : enumTryValSigned 10 80 5 [5, 5, 5, 6] 22 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55656566 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 5, 6] 50 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556567 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 6] 30 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556568 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 6] 30 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_56565667 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 5, 6, 6] 50 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_56566566 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 6, 5, 6] 48 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5665666 : enumTryValSigned 10 80 3 [5, 6, 6, 5, 6, 6] 38 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel

end SignedH9D10_583
