import SignedH9Deg10_583_0
import SignedH9Deg10_583_1
import SignedH9Deg10_583_2
import SignedH9Deg10_583_3
import SignedH9Deg10_583_4
import SignedH9Deg10_583_5
import SignedH9Deg10_583_6
import SignedH9Deg10_583_7
import SignedH9Deg10_583_8
import SignedH9Deg10_583_9
import SignedH9Deg10_583_10
import SignedH9Deg10_583_11
import SignedH9Deg10_583_12
import SignedH9Deg10_583_13
import SignedH9Deg10_583_14
import SignedH9Deg10_583_15

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_dp : checkDegSignedDP 10 outPos outNegClq posTbl negTbl embs = true := by
  change enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 10 [] 0 = true
  have h_555555666 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 = true :=
    enumDegSignedDPAux_of_vals ok_5555556665 ok_5555556666 ok_5555556667 ok_5555556668 ok_5555556669
  have h_55555566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 5, 5, 5, 6, 6] 68 = true :=
    enumDegSignedDPAux_of_vals ok_555555665 (enumTryValSigned_of_cont h_555555666) ok_555555667 ok_555555668 ok_555555669
  have h_5555556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 5, 5, 5, 6] 58 = true :=
    enumDegSignedDPAux_of_vals ok_55555565 (enumTryValSigned_of_cont h_55555566) ok_55555567 ok_55555568 ok_55555569
  have h_55555575 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 5, 5, 5, 7, 5] 68 = true :=
    enumDegSignedDPAux_of_vals ok_555555755 ok_555555756 ok_555555757 ok_555555758 ok_555555759
  have h_5555557 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 5, 5, 5, 7] 56 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55555575) ok_55555576 ok_55555577 ok_55555578 ok_55555579
  have h_555555 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 5, 5, 5] 48 = true :=
    enumDegSignedDPAux_of_vals ok_5555555 (enumTryValSigned_of_cont h_5555556) (enumTryValSigned_of_cont h_5555557) ok_5555558 ok_5555559
  have h_555556665 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1 [5, 5, 5, 5, 5, 6, 6, 6, 5] 74 = true :=
    enumDegSignedDPAux_of_vals ok_5555566655 ok_5555566656 ok_5555566657 ok_5555566658 ok_5555566659
  have h_555556666 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1 [5, 5, 5, 5, 5, 6, 6, 6, 6] 72 = true :=
    enumDegSignedDPAux_of_vals ok_5555566665 ok_5555566666 ok_5555566667 ok_5555566668 ok_5555566669
  have h_55555666 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 5, 5, 6, 6, 6] 64 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555556665) (enumTryValSigned_of_cont h_555556666) ok_555556667 ok_555556668 ok_555556669
  have h_5555566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 5, 5, 6, 6] 56 = true :=
    enumDegSignedDPAux_of_vals ok_55555665 (enumTryValSigned_of_cont h_55555666) ok_55555667 ok_55555668 ok_55555669
  have h_555556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 5, 5, 6] 46 = true :=
    enumDegSignedDPAux_of_vals ok_5555565 (enumTryValSigned_of_cont h_5555566) ok_5555567 ok_5555568 ok_5555569
  have h_555557565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1 [5, 5, 5, 5, 5, 7, 5, 6, 5] 74 = true :=
    enumDegSignedDPAux_of_vals ok_5555575655 ok_5555575656 ok_5555575657 ok_5555575658 ok_5555575659
  have h_55555756 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 5, 5, 7, 5, 6] 62 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555557565) ok_555557566 ok_555557567 ok_555557568 ok_555557569
  have h_5555575 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 5, 5, 7, 5] 56 = true :=
    enumDegSignedDPAux_of_vals ok_55555755 (enumTryValSigned_of_cont h_55555756) ok_55555757 ok_55555758 ok_55555759
  have h_555557 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 5, 5, 7] 44 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555575) ok_5555576 ok_5555577 ok_5555578 ok_5555579
  have h_55555 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 5, 5, 5] 36 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555555) (enumTryValSigned_of_cont h_555556) (enumTryValSigned_of_cont h_555557) ok_555558 ok_555559
  have h_5555657 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 5, 6, 5, 7] 52 = true :=
    enumDegSignedDPAux_of_vals ok_55556575 ok_55556576 ok_55556577 ok_55556578 ok_55556579
  have h_555565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 5, 6, 5] 46 = true :=
    enumDegSignedDPAux_of_vals ok_5555655 ok_5555656 (enumTryValSigned_of_cont h_5555657) ok_5555658 ok_5555659
  have h_5555666 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 5, 6, 6, 6] 52 = true :=
    enumDegSignedDPAux_of_vals ok_55556665 ok_55556666 ok_55556667 ok_55556668 ok_55556669
  have h_555566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 5, 6, 6] 44 = true :=
    enumDegSignedDPAux_of_vals ok_5555665 (enumTryValSigned_of_cont h_5555666) ok_5555667 ok_5555668 ok_5555669
  have h_55556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 5, 5, 6] 34 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555565) (enumTryValSigned_of_cont h_555566) ok_555567 ok_555568 ok_555569
  have h_5555755 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 5, 7, 5, 5] 52 = true :=
    enumDegSignedDPAux_of_vals ok_55557555 ok_55557556 ok_55557557 ok_55557558 ok_55557559
  have h_555575 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 5, 7, 5] 44 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555755) ok_5555756 ok_5555757 ok_5555758 ok_5555759
  have h_55557 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 5, 5, 7] 32 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555575) ok_555576 ok_555577 ok_555578 ok_555579
  have h_5555 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 5, 5] 24 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55555) (enumTryValSigned_of_cont h_55556) (enumTryValSigned_of_cont h_55557) ok_55558 ok_55559
  have h_555655566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1 [5, 5, 5, 6, 5, 5, 5, 6, 6] 76 = true :=
    enumDegSignedDPAux_of_vals ok_5556555665 ok_5556555666 ok_5556555667 ok_5556555668 ok_5556555669
  have h_55565556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 6, 5, 5, 5, 6] 66 = true :=
    enumDegSignedDPAux_of_vals ok_555655565 (enumTryValSigned_of_cont h_555655566) ok_555655567 ok_555655568 ok_555655569
  have h_5556555 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 6, 5, 5, 5] 56 = true :=
    enumDegSignedDPAux_of_vals ok_55565555 (enumTryValSigned_of_cont h_55565556) ok_55565557 ok_55565558 ok_55565559
  have h_55565566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 6, 5, 5, 6, 6] 64 = true :=
    enumDegSignedDPAux_of_vals ok_555655665 ok_555655666 ok_555655667 ok_555655668 ok_555655669
  have h_5556556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 6, 5, 5, 6] 54 = true :=
    enumDegSignedDPAux_of_vals ok_55565565 (enumTryValSigned_of_cont h_55565566) ok_55565567 ok_55565568 ok_55565569
  have h_55565575 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 6, 5, 5, 7, 5] 64 = true :=
    enumDegSignedDPAux_of_vals ok_555655755 ok_555655756 ok_555655757 ok_555655758 ok_555655759
  have h_5556557 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 6, 5, 5, 7] 52 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55565575) ok_55565576 ok_55565577 ok_55565578 ok_55565579
  have h_555655 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 6, 5, 5] 44 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5556555) (enumTryValSigned_of_cont h_5556556) (enumTryValSigned_of_cont h_5556557) ok_5556558 ok_5556559
  have h_55565656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 6, 5, 6, 5, 6] 62 = true :=
    enumDegSignedDPAux_of_vals ok_555656565 ok_555656566 ok_555656567 ok_555656568 ok_555656569
  have h_5556565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 6, 5, 6, 5] 54 = true :=
    enumDegSignedDPAux_of_vals ok_55565655 (enumTryValSigned_of_cont h_55565656) ok_55565657 ok_55565658 ok_55565659
  have h_555656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 6, 5, 6] 42 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5556565) ok_5556566 ok_5556567 ok_5556568 ok_5556569
  have h_55565755 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 6, 5, 7, 5, 5] 60 = true :=
    enumDegSignedDPAux_of_vals ok_555657555 ok_555657556 ok_555657557 ok_555657558 ok_555657559
  have h_5556575 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 6, 5, 7, 5] 52 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55565755) ok_55565756 ok_55565757 ok_55565758 ok_55565759
  have h_555657 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 6, 5, 7] 40 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5556575) ok_5556576 ok_5556577 ok_5556578 ok_5556579
  have h_55565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 5, 6, 5] 34 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555655) (enumTryValSigned_of_cont h_555656) (enumTryValSigned_of_cont h_555657) ok_555658 ok_555659
  have h_555665556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1 [5, 5, 5, 6, 6, 5, 5, 5, 6] 74 = true :=
    enumDegSignedDPAux_of_vals ok_5556655565 ok_5556655566 ok_5556655567 ok_5556655568 ok_5556655569
  have h_55566555 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 6, 6, 5, 5, 5] 64 = true :=
    enumDegSignedDPAux_of_vals ok_555665555 (enumTryValSigned_of_cont h_555665556) ok_555665557 ok_555665558 ok_555665559
  have h_55566556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 6, 6, 5, 5, 6] 62 = true :=
    enumDegSignedDPAux_of_vals ok_555665565 ok_555665566 ok_555665567 ok_555665568 ok_555665569
  have h_5556655 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 6, 6, 5, 5] 52 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55566555) (enumTryValSigned_of_cont h_55566556) ok_55566557 ok_55566558 ok_55566559
  have h_55566565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 6, 6, 5, 6, 5] 62 = true :=
    enumDegSignedDPAux_of_vals ok_555665655 ok_555665656 ok_555665657 ok_555665658 ok_555665659
  have h_55566566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 5, 6, 6, 5, 6, 6] 60 = true :=
    enumDegSignedDPAux_of_vals ok_555665665 ok_555665666 ok_555665667 ok_555665668 ok_555665669
  have h_5556656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 6, 6, 5, 6] 50 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55566565) (enumTryValSigned_of_cont h_55566566) ok_55566567 ok_55566568 ok_55566569
  have h_555665 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 6, 6, 5] 42 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5556655) (enumTryValSigned_of_cont h_5556656) ok_5556657 ok_5556658 ok_5556659
  have h_5556665 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 5, 6, 6, 6, 5] 50 = true :=
    enumDegSignedDPAux_of_vals ok_55566655 ok_55566656 ok_55566657 ok_55566658 ok_55566659
  have h_555666 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 6, 6, 6] 40 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5556665) ok_5556666 ok_5556667 ok_5556668 ok_5556669
  have h_55566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 5, 6, 6] 32 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555665) (enumTryValSigned_of_cont h_555666) ok_555667 ok_555668 ok_555669
  have h_5556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 5, 6] 22 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55565) (enumTryValSigned_of_cont h_55566) ok_55567 ok_55568 ok_55569
  have h_555755 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 5, 7, 5, 5] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5557555 ok_5557556 ok_5557557 ok_5557558 ok_5557559
  have h_55575 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 5, 7, 5] 32 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555755) ok_555756 ok_555757 ok_555758 ok_555759
  have h_5557 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 5, 7] 20 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55575) ok_55576 ok_55577 ok_55578 ok_55579
  have h_555 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7 [5, 5, 5] 12 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555) (enumTryValSigned_of_cont h_5556) (enumTryValSigned_of_cont h_5557) ok_5558 ok_5559
  have h_55655665 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 6, 5, 5, 6, 6, 5] 62 = true :=
    enumDegSignedDPAux_of_vals ok_556556655 ok_556556656 ok_556556657 ok_556556658 ok_556556659
  have h_5565566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 6, 5, 5, 6, 6] 52 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55655665) ok_55655666 ok_55655667 ok_55655668 ok_55655669
  have h_556556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 6, 5, 5, 6] 42 = true :=
    enumDegSignedDPAux_of_vals ok_5565565 (enumTryValSigned_of_cont h_5565566) ok_5565567 ok_5565568 ok_5565569
  have h_55655 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 6, 5, 5] 32 = true :=
    enumDegSignedDPAux_of_vals ok_556555 (enumTryValSigned_of_cont h_556556) ok_556557 ok_556558 ok_556559
  have h_556565656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1 [5, 5, 6, 5, 6, 5, 6, 5, 6] 70 = true :=
    enumDegSignedDPAux_of_vals ok_5565656565 ok_5565656566 ok_5565656567 ok_5565656568 ok_5565656569
  have h_55656565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 6, 5, 6, 5, 6, 5] 62 = true :=
    enumDegSignedDPAux_of_vals ok_556565655 (enumTryValSigned_of_cont h_556565656) ok_556565657 ok_556565658 ok_556565659
  have h_5565656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 6, 5, 6, 5, 6] 50 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55656565) ok_55656566 ok_55656567 ok_55656568 ok_55656569
  have h_556565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 6, 5, 6, 5] 42 = true :=
    enumDegSignedDPAux_of_vals ok_5565655 (enumTryValSigned_of_cont h_5565656) ok_5565657 ok_5565658 ok_5565659
  have h_5565666 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 6, 5, 6, 6, 6] 48 = true :=
    enumDegSignedDPAux_of_vals ok_55656665 ok_55656666 ok_55656667 ok_55656668 ok_55656669
  have h_556566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 6, 5, 6, 6] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5565665 (enumTryValSigned_of_cont h_5565666) ok_5565667 ok_5565668 ok_5565669
  have h_55656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 6, 5, 6] 30 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_556565) (enumTryValSigned_of_cont h_556566) ok_556567 ok_556568 ok_556569
  have h_5565756 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 6, 5, 7, 5, 6] 46 = true :=
    enumDegSignedDPAux_of_vals ok_55657565 ok_55657566 ok_55657567 ok_55657568 ok_55657569
  have h_556575 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 6, 5, 7, 5] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5565755 (enumTryValSigned_of_cont h_5565756) ok_5565757 ok_5565758 ok_5565759
  have h_55657 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 6, 5, 7] 28 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_556575) ok_556576 ok_556577 ok_556578 ok_556579
  have h_5565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 6, 5] 22 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55655) (enumTryValSigned_of_cont h_55656) (enumTryValSigned_of_cont h_55657) ok_55658 ok_55659
  have h_5566565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 6, 6, 5, 6, 5] 50 = true :=
    enumDegSignedDPAux_of_vals ok_55665655 ok_55665656 ok_55665657 ok_55665658 ok_55665659
  have h_55665665 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 5, 6, 6, 5, 6, 6, 5] 58 = true :=
    enumDegSignedDPAux_of_vals ok_556656655 ok_556656656 ok_556656657 ok_556656658 ok_556656659
  have h_5566566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 5, 6, 6, 5, 6, 6] 48 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55665665) ok_55665666 ok_55665667 ok_55665668 ok_55665669
  have h_556656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 5, 6, 6, 5, 6] 38 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5566565) (enumTryValSigned_of_cont h_5566566) ok_5566567 ok_5566568 ok_5566569
  have h_55665 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 6, 6, 5] 30 = true :=
    enumDegSignedDPAux_of_vals ok_556655 (enumTryValSigned_of_cont h_556656) ok_556657 ok_556658 ok_556659
  have h_55666 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 5, 6, 6, 6] 28 = true :=
    enumDegSignedDPAux_of_vals ok_556665 ok_556666 ok_556667 ok_556668 ok_556669
  have h_5566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 6, 6] 20 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55665) (enumTryValSigned_of_cont h_55666) ok_55667 ok_55668 ok_55669
  have h_556 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7 [5, 5, 6] 10 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5565) (enumTryValSigned_of_cont h_5566) ok_5567 ok_5568 ok_5569
  have h_55 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 8 [5, 5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555) (enumTryValSigned_of_cont h_556) ok_557 ok_558 ok_559
  have h_56565665 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2 [5, 6, 5, 6, 5, 6, 6, 5] 60 = true :=
    enumDegSignedDPAux_of_vals ok_565656655 ok_565656656 ok_565656657 ok_565656658 ok_565656659
  have h_5656566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 6, 5, 6, 5, 6, 6] 50 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_56565665) ok_56565666 ok_56565667 ok_56565668 ok_56565669
  have h_565656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 6, 5, 6, 5, 6] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5656565 (enumTryValSigned_of_cont h_5656566) ok_5656567 ok_5656568 ok_5656569
  have h_56565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 6, 5, 6, 5] 32 = true :=
    enumDegSignedDPAux_of_vals ok_565655 (enumTryValSigned_of_cont h_565656) ok_565657 ok_565658 ok_565659
  have h_5656656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3 [5, 6, 5, 6, 6, 5, 6] 48 = true :=
    enumDegSignedDPAux_of_vals ok_56566565 ok_56566566 ok_56566567 ok_56566568 ok_56566569
  have h_565665 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 6, 5, 6, 6, 5] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5656655 (enumTryValSigned_of_cont h_5656656) ok_5656657 ok_5656658 ok_5656659
  have h_56566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 6, 5, 6, 6] 30 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_565665) ok_565666 ok_565667 ok_565668 ok_565669
  have h_5656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 6, 5, 6] 20 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_56565) (enumTryValSigned_of_cont h_56566) ok_56567 ok_56568 ok_56569
  have h_565 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7 [5, 6, 5] 12 = true :=
    enumDegSignedDPAux_of_vals ok_5655 (enumTryValSigned_of_cont h_5656) ok_5657 ok_5658 ok_5659
  have h_566566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4 [5, 6, 6, 5, 6, 6] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5665665 ok_5665666 ok_5665667 ok_5665668 ok_5665669
  have h_56656 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5 [5, 6, 6, 5, 6] 28 = true :=
    enumDegSignedDPAux_of_vals ok_566565 (enumTryValSigned_of_cont h_566566) ok_566567 ok_566568 ok_566569
  have h_5665 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 6, 6, 5] 20 = true :=
    enumDegSignedDPAux_of_vals ok_56655 (enumTryValSigned_of_cont h_56656) ok_56657 ok_56658 ok_56659
  have h_566 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7 [5, 6, 6] 10 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5665) ok_5666 ok_5667 ok_5668 ok_5669
  have h_56 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 8 [5, 6] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_565) (enumTryValSigned_of_cont h_566) ok_567 ok_568 ok_569
  have h_5 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9 [5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55) (enumTryValSigned_of_cont h_56) ok_57 ok_58 ok_59
  exact enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5) ok_6 ok_7 ok_8 ok_9

end SignedH9D10_583
