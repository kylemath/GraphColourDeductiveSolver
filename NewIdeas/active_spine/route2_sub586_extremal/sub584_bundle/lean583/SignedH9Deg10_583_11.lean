import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555556667 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_55555755 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 7, 5] 56 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555557566 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 7, 5, 6] 62 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555658 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 6, 5] 46 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555567 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 6] 34 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55557555 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 7, 5, 5] 52 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555756 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 7, 5] 44 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556555668 : enumTryValSigned 10 80 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 76 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555655669 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556567 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 6] 42 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556568 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 6] 42 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555665557 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 5, 5] 64 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55665667 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 6] 48 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5566568 : enumTryValSigned 10 80 3 [5, 5, 6, 6, 5, 6] 38 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_558 : enumTryValSigned 10 80 7 [5, 5] 0 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_56566567 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 6, 5, 6] 48 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_56567 : enumTryValSigned 10 80 5 [5, 6, 5, 6] 20 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_566567 : enumTryValSigned 10 80 4 [5, 6, 6, 5, 6] 28 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel

end SignedH9D10_583
