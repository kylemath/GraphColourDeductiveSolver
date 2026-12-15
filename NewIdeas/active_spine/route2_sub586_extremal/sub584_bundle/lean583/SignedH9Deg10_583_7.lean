import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555568 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 6] 58 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55555577 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 7] 56 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555556668 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 6, 6, 6] 64 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555569 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 6] 46 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555578 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 7] 44 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55556575 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 5, 7] 52 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55556577 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 5, 7] 52 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55557557 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 7, 5, 5] 52 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555757 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 7, 5] 44 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555655666 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555655758 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 7, 5] 64 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556576 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 7] 40 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556655568 : enumTryValSigned 10 80 0 [5, 5, 5, 6, 6, 5, 5, 5, 6] 74 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555665568 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 5, 6] 62 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_556656656 : enumTryValSigned 10 80 1 [5, 5, 6, 6, 5, 6, 6, 5] 58 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_556667 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 6] 28 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5656565 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 5, 6] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_56566565 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 6, 5, 6] 48 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_56657 : enumTryValSigned 10 80 5 [5, 6, 6, 5] 20 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel

end SignedH9D10_583
