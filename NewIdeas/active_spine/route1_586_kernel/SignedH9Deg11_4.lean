import SignedH9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555556558 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555556559 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_5555556555 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 5] 80 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555556565 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 6] 78 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555567 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 6] 46 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_55557 : enumTryValSigned 11 100 6 [5, 5, 5, 5] 24 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_555658 : enumTryValSigned 11 100 5 [5, 5, 5, 6, 5] 34 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55655 : enumTryValSigned 11 100 6 [5, 5, 6, 5] 22 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel

end SignedH9D11
