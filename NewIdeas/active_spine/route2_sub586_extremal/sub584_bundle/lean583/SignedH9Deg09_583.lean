import SignedH9Deg09_583_0
import SignedH9Deg09_583_1
import SignedH9Deg09_583_2
import SignedH9Deg09_583_3
import SignedH9Deg09_583_4
import SignedH9Deg09_583_5
import SignedH9Deg09_583_6
import SignedH9Deg09_583_7
import SignedH9Deg09_583_8
import SignedH9Deg09_583_9
import SignedH9Deg09_583_10
import SignedH9Deg09_583_11
import SignedH9Deg09_583_12
import SignedH9Deg09_583_13
import SignedH9Deg09_583_14
import SignedH9Deg09_583_15

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_dp : checkDegSignedDP 9 outPos outNegClq posTbl negTbl embs = true := by
  change enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 9 [] 0 = true
  have h_555556 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 5, 5, 5, 6] 46 = true :=
    enumDegSignedDPAux_of_vals ok_5555565 ok_5555566 ok_5555567 ok_5555568 ok_5555569
  have h_5555576 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2 [5, 5, 5, 5, 5, 7, 6] 54 = true :=
    enumDegSignedDPAux_of_vals ok_55555765 ok_55555766 ok_55555767 ok_55555768 ok_55555769
  have h_555557 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 5, 5, 5, 7] 44 = true :=
    enumDegSignedDPAux_of_vals ok_5555575 (enumTryValSigned_of_cont h_5555576) ok_5555577 ok_5555578 ok_5555579
  have h_55555 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 5, 5, 5] 36 = true :=
    enumDegSignedDPAux_of_vals ok_555555 (enumTryValSigned_of_cont h_555556) (enumTryValSigned_of_cont h_555557) ok_555558 ok_555559
  have h_55556 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 5, 5, 6] 34 = true :=
    enumDegSignedDPAux_of_vals ok_555565 ok_555566 ok_555567 ok_555568 ok_555569
  have h_55557 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 5, 5, 7] 32 = true :=
    enumDegSignedDPAux_of_vals ok_555575 ok_555576 ok_555577 ok_555578 ok_555579
  have h_5555 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 5, 5, 5] 24 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55555) (enumTryValSigned_of_cont h_55556) (enumTryValSigned_of_cont h_55557) ok_55558 ok_55559
  have h_555657 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 5, 6, 5, 7] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5556575 ok_5556576 ok_5556577 ok_5556578 ok_5556579
  have h_55565 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 5, 6, 5] 34 = true :=
    enumDegSignedDPAux_of_vals ok_555655 ok_555656 (enumTryValSigned_of_cont h_555657) ok_555658 ok_555659
  have h_55566666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1 [5, 5, 5, 6, 6, 6, 6, 6] 56 = true :=
    enumDegSignedDPAux_of_vals ok_555666665 ok_555666666 ok_555666667 ok_555666668 ok_555666669
  have h_5556666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2 [5, 5, 5, 6, 6, 6, 6] 48 = true :=
    enumDegSignedDPAux_of_vals ok_55566665 (enumTryValSigned_of_cont h_55566666) ok_55566667 ok_55566668 ok_55566669
  have h_555666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 5, 6, 6, 6] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5556665 (enumTryValSigned_of_cont h_5556666) ok_5556667 ok_5556668 ok_5556669
  have h_55566 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 5, 6, 6] 32 = true :=
    enumDegSignedDPAux_of_vals ok_555665 (enumTryValSigned_of_cont h_555666) ok_555667 ok_555668 ok_555669
  have h_5556 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 5, 5, 6] 22 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55565) (enumTryValSigned_of_cont h_55566) ok_55567 ok_55568 ok_55569
  have h_555756 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 5, 7, 5, 6] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5557565 ok_5557566 ok_5557567 ok_5557568 ok_5557569
  have h_55575 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 5, 7, 5] 32 = true :=
    enumDegSignedDPAux_of_vals ok_555755 (enumTryValSigned_of_cont h_555756) ok_555757 ok_555758 ok_555759
  have h_5557 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 5, 5, 7] 20 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55575) ok_55576 ok_55577 ok_55578 ok_55579
  have h_555 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6 [5, 5, 5] 12 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555) (enumTryValSigned_of_cont h_5556) (enumTryValSigned_of_cont h_5557) ok_5558 ok_5559
  have h_556556 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 6, 5, 5, 6] 42 = true :=
    enumDegSignedDPAux_of_vals ok_5565565 ok_5565566 ok_5565567 ok_5565568 ok_5565569
  have h_55655 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 6, 5, 5] 32 = true :=
    enumDegSignedDPAux_of_vals ok_556555 (enumTryValSigned_of_cont h_556556) ok_556557 ok_556558 ok_556559
  have h_55656666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1 [5, 5, 6, 5, 6, 6, 6, 6] 56 = true :=
    enumDegSignedDPAux_of_vals ok_556566665 ok_556566666 ok_556566667 ok_556566668 ok_556566669
  have h_5565666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2 [5, 5, 6, 5, 6, 6, 6] 48 = true :=
    enumDegSignedDPAux_of_vals ok_55656665 (enumTryValSigned_of_cont h_55656666) ok_55656667 ok_55656668 ok_55656669
  have h_556566 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 6, 5, 6, 6] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5565665 (enumTryValSigned_of_cont h_5565666) ok_5565667 ok_5565668 ok_5565669
  have h_55656 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 6, 5, 6] 30 = true :=
    enumDegSignedDPAux_of_vals ok_556565 (enumTryValSigned_of_cont h_556566) ok_556567 ok_556568 ok_556569
  have h_556575 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 6, 5, 7, 5] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5565755 ok_5565756 ok_5565757 ok_5565758 ok_5565759
  have h_556576 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 6, 5, 7, 6] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5565765 ok_5565766 ok_5565767 ok_5565768 ok_5565769
  have h_55657 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 6, 5, 7] 28 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_556575) (enumTryValSigned_of_cont h_556576) ok_556577 ok_556578 ok_556579
  have h_5565 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 5, 6, 5] 22 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55655) (enumTryValSigned_of_cont h_55656) (enumTryValSigned_of_cont h_55657) ok_55658 ok_55659
  have h_556655 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 6, 6, 5, 5] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5566555 ok_5566556 ok_5566557 ok_5566558 ok_5566559
  have h_5566566 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2 [5, 5, 6, 6, 5, 6, 6] 48 = true :=
    enumDegSignedDPAux_of_vals ok_55665665 ok_55665666 ok_55665667 ok_55665668 ok_55665669
  have h_556656 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 6, 6, 5, 6] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5566565 (enumTryValSigned_of_cont h_5566566) ok_5566567 ok_5566568 ok_5566569
  have h_556657 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 6, 6, 5, 7] 36 = true :=
    enumDegSignedDPAux_of_vals ok_5566575 ok_5566576 ok_5566577 ok_5566578 ok_5566579
  have h_55665 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 6, 6, 5] 30 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_556655) (enumTryValSigned_of_cont h_556656) (enumTryValSigned_of_cont h_556657) ok_556658 ok_556659
  have h_556665 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 6, 6, 6, 5] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5566655 ok_5566656 ok_5566657 ok_5566658 ok_5566659
  have h_5566665 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2 [5, 5, 6, 6, 6, 6, 5] 46 = true :=
    enumDegSignedDPAux_of_vals ok_55666655 ok_55666656 ok_55666657 ok_55666658 ok_55666659
  have h_5566666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2 [5, 5, 6, 6, 6, 6, 6] 44 = true :=
    enumDegSignedDPAux_of_vals ok_55666665 ok_55666666 ok_55666667 ok_55666668 ok_55666669
  have h_556666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 6, 6, 6, 6] 36 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5566665) (enumTryValSigned_of_cont h_5566666) ok_5566667 ok_5566668 ok_5566669
  have h_55666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 6, 6, 6] 28 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_556665) (enumTryValSigned_of_cont h_556666) ok_556667 ok_556668 ok_556669
  have h_5566 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 5, 6, 6] 20 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55665) (enumTryValSigned_of_cont h_55666) ok_55667 ok_55668 ok_55669
  have h_55675 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 6, 7, 5] 26 = true :=
    enumDegSignedDPAux_of_vals ok_556755 ok_556756 ok_556757 ok_556758 ok_556759
  have h_5567 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 5, 6, 7] 16 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55675) ok_55676 ok_55677 ok_55678 ok_55679
  have h_556 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6 [5, 5, 6] 10 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5565) (enumTryValSigned_of_cont h_5566) (enumTryValSigned_of_cont h_5567) ok_5568 ok_5569
  have h_55755755 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1 [5, 5, 7, 5, 5, 7, 5, 5] 56 = true :=
    enumDegSignedDPAux_of_vals ok_557557555 ok_557557556 ok_557557557 ok_557557558 ok_557557559
  have h_5575575 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2 [5, 5, 7, 5, 5, 7, 5] 48 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55755755) ok_55755756 ok_55755757 ok_55755758 ok_55755759
  have h_557557 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 7, 5, 5, 7] 36 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5575575) ok_5575576 ok_5575577 ok_5575578 ok_5575579
  have h_55755 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 7, 5, 5] 28 = true :=
    enumDegSignedDPAux_of_vals ok_557555 ok_557556 (enumTryValSigned_of_cont h_557557) ok_557558 ok_557559
  have h_557566 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 5, 7, 5, 6, 6] 36 = true :=
    enumDegSignedDPAux_of_vals ok_5575665 ok_5575666 ok_5575667 ok_5575668 ok_5575669
  have h_55756 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 5, 7, 5, 6] 26 = true :=
    enumDegSignedDPAux_of_vals ok_557565 (enumTryValSigned_of_cont h_557566) ok_557567 ok_557568 ok_557569
  have h_5575 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 5, 7, 5] 20 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55755) (enumTryValSigned_of_cont h_55756) ok_55757 ok_55758 ok_55759
  have h_557 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6 [5, 5, 7] 8 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5575) ok_5576 ok_5577 ok_5578 ok_5579
  have h_55 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 7 [5, 5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555) (enumTryValSigned_of_cont h_556) (enumTryValSigned_of_cont h_557) ok_558 ok_559
  have h_56565 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 6, 5, 6, 5] 32 = true :=
    enumDegSignedDPAux_of_vals ok_565655 ok_565656 ok_565657 ok_565658 ok_565659
  have h_5656666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2 [5, 6, 5, 6, 6, 6, 6] 46 = true :=
    enumDegSignedDPAux_of_vals ok_56566665 ok_56566666 ok_56566667 ok_56566668 ok_56566669
  have h_565666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 6, 5, 6, 6, 6] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5656665 (enumTryValSigned_of_cont h_5656666) ok_5656667 ok_5656668 ok_5656669
  have h_56566 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 6, 5, 6, 6] 30 = true :=
    enumDegSignedDPAux_of_vals ok_565665 (enumTryValSigned_of_cont h_565666) ok_565667 ok_565668 ok_565669
  have h_5656 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 6, 5, 6] 20 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_56565) (enumTryValSigned_of_cont h_56566) ok_56567 ok_56568 ok_56569
  have h_5657 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 6, 5, 7] 18 = true :=
    enumDegSignedDPAux_of_vals ok_56575 ok_56576 ok_56577 ok_56578 ok_56579
  have h_565 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6 [5, 6, 5] 12 = true :=
    enumDegSignedDPAux_of_vals ok_5655 (enumTryValSigned_of_cont h_5656) (enumTryValSigned_of_cont h_5657) ok_5658 ok_5659
  have h_5665666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2 [5, 6, 6, 5, 6, 6, 6] 46 = true :=
    enumDegSignedDPAux_of_vals ok_56656665 ok_56656666 ok_56656667 ok_56656668 ok_56656669
  have h_566566 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 6, 6, 5, 6, 6] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5665665 (enumTryValSigned_of_cont h_5665666) ok_5665667 ok_5665668 ok_5665669
  have h_56656 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 6, 6, 5, 6] 28 = true :=
    enumDegSignedDPAux_of_vals ok_566565 (enumTryValSigned_of_cont h_566566) ok_566567 ok_566568 ok_566569
  have h_5665 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 6, 6, 5] 20 = true :=
    enumDegSignedDPAux_of_vals ok_56655 (enumTryValSigned_of_cont h_56656) ok_56657 ok_56658 ok_56659
  have h_56665 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 6, 6, 6, 5] 28 = true :=
    enumDegSignedDPAux_of_vals ok_566655 ok_566656 ok_566657 ok_566658 ok_566659
  have h_566666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3 [5, 6, 6, 6, 6, 6] 34 = true :=
    enumDegSignedDPAux_of_vals ok_5666665 ok_5666666 ok_5666667 ok_5666668 ok_5666669
  have h_56666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4 [5, 6, 6, 6, 6] 26 = true :=
    enumDegSignedDPAux_of_vals ok_566665 (enumTryValSigned_of_cont h_566666) ok_566667 ok_566668 ok_566669
  have h_5666 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5 [5, 6, 6, 6] 18 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_56665) (enumTryValSigned_of_cont h_56666) ok_56667 ok_56668 ok_56669
  have h_566 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6 [5, 6, 6] 10 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5665) (enumTryValSigned_of_cont h_5666) ok_5667 ok_5668 ok_5669
  have h_56 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 7 [5, 6] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_565) (enumTryValSigned_of_cont h_566) ok_567 ok_568 ok_569
  have h_5 : enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8 [5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55) (enumTryValSigned_of_cont h_56) ok_57 ok_58 ok_59
  exact enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5) ok_6 ok_7 ok_8 ok_9

end SignedH9D09_583
