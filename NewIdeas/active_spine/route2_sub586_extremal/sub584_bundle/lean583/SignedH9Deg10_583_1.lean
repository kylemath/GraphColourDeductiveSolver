import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555555668 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 6, 6] 68 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555565 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 6] 46 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555566666 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 72 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555668 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 6] 44 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55557556 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 7, 5, 5] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555655565 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 5, 6] 66 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565558 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555655755 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 7, 5] 64 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555655757 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 7, 5] 64 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565576 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 7] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555757 : enumTryValSigned 10 80 4 [5, 5, 5, 7, 5] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55576 : enumTryValSigned 10 80 5 [5, 5, 5, 7] 20 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_556556658 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 5, 6, 6, 5] 62 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55655667 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 5, 6, 6] 52 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55655668 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 5, 6, 6] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556557 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 5] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5565755 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 7, 5] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel

end SignedH9D10_583
