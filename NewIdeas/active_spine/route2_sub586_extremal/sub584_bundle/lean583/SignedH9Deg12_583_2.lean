import SignedH9Deg12_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D12_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555555555558 : enumTryValSigned 12 120 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 8 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 0) = true := by decide +kernel
theorem ok_555555555559 : enumTryValSigned 12 120 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 9 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 0) = true := by decide +kernel
theorem ok_55555555556 : enumTryValSigned 12 120 1 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 96 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 1) = true := by decide +kernel
theorem ok_55555555557 : enumTryValSigned 12 120 1 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 96 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 1) = true := by decide +kernel
theorem ok_5555555557 : enumTryValSigned 12 120 2 [5, 5, 5, 5, 5, 5, 5, 5, 5] 84 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 2) = true := by decide +kernel
theorem ok_55555557 : enumTryValSigned 12 120 4 [5, 5, 5, 5, 5, 5, 5] 60 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 4) = true := by decide +kernel
theorem ok_555556 : enumTryValSigned 12 120 6 [5, 5, 5, 5, 5] 36 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 6) = true := by decide +kernel
theorem ok_55556 : enumTryValSigned 12 120 7 [5, 5, 5, 5] 24 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 7) = true := by decide +kernel
theorem ok_55557 : enumTryValSigned 12 120 7 [5, 5, 5, 5] 24 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 7) = true := by decide +kernel

end SignedH9D12_583
