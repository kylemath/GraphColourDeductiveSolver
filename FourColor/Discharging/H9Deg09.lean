import H9Deg09_0
import H9Deg09_1
import H9Deg09_2
import H9Deg09_3
import H9Deg09_4
import H9Deg09_5
import H9Deg09_6
import H9Deg09_7
import H9Deg09_8
import H9Deg09_9
import H9Deg09_10
import H9Deg09_11
import H9Deg09_12
import H9Deg09_13
import H9Deg09_14
import H9Deg09_15
import H9Deg09_16
import H9Deg09_17
import H9Deg09_18
import H9Deg09_19
import H9Deg09_20
import H9Deg09_21
import H9Deg09_22
import H9Deg09_23

/-!
# H9Deg09: Witness-Free Circular FST DP Discharging Shard for Degree `9`

Combines `24` cost-balanced prefix-parallel Circular FST DP shards (`H9Deg09_0..23`)
covering all `2905` canonical link words (`240307` B&B nodes) using `93` topological
embedding patterns (`expandTopoEmbs` -> `183` concrete). Zero `B2Node` trees, zero gauges,
zero `native_decide`, zero `sorry`.
-/

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 9 outR inB embs = true := by
  change enumDegDPAux 9 outR inBClq embReqs 30 9 [] 0 = true
  have h_555555 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 5, 5, 5] 24 = true :=
    enumDegDPAux_of_vals ok_5555555 ok_5555556 ok_5555557 ok_5555558 ok_5555559
  have h_555556 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 5, 5, 6] 23 = true :=
    enumDegDPAux_of_vals ok_5555565 ok_5555566 ok_5555567 ok_5555568 ok_5555569
  have h_55555 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 5, 5] 18 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555555) (enumTryVal_of_cont h_555556) ok_555557 ok_555558 ok_555559
  have h_555565 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 5, 6, 5] 23 = true :=
    enumDegDPAux_of_vals ok_5555655 ok_5555656 ok_5555657 ok_5555658 ok_5555659
  have h_555566 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 5, 6, 6] 22 = true :=
    enumDegDPAux_of_vals ok_5555665 ok_5555666 ok_5555667 ok_5555668 ok_5555669
  have h_555567 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 5, 6, 7] 20 = true :=
    enumDegDPAux_of_vals ok_5555675 ok_5555676 ok_5555677 ok_5555678 ok_5555679
  have h_55556 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 5, 6] 17 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555565) (enumTryVal_of_cont h_555566) (enumTryVal_of_cont h_555567) ok_555568 ok_555569
  have h_555575 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 5, 7, 5] 22 = true :=
    enumDegDPAux_of_vals ok_5555755 ok_5555756 ok_5555757 ok_5555758 ok_5555759
  have h_55557 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 5, 7] 16 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555575) ok_555576 ok_555577 ok_555578 ok_555579
  have h_5555 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 5, 5] 12 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55555) (enumTryVal_of_cont h_55556) (enumTryVal_of_cont h_55557) ok_55558 ok_55559
  have h_555655 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 5, 5] 22 = true :=
    enumDegDPAux_of_vals ok_5556555 ok_5556556 ok_5556557 ok_5556558 ok_5556559
  have h_555656 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 5, 6] 21 = true :=
    enumDegDPAux_of_vals ok_5556565 ok_5556566 ok_5556567 ok_5556568 ok_5556569
  have h_555657 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 5, 7] 20 = true :=
    enumDegDPAux_of_vals ok_5556575 ok_5556576 ok_5556577 ok_5556578 ok_5556579
  have h_55565 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 6, 5] 17 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555655) (enumTryVal_of_cont h_555656) (enumTryVal_of_cont h_555657) ok_555658 ok_555659
  have h_555665 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 6, 5] 21 = true :=
    enumDegDPAux_of_vals ok_5556655 ok_5556656 ok_5556657 ok_5556658 ok_5556659
  have h_55566666 : enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 5, 6, 6, 6, 6, 6] 28 = true :=
    enumDegDPAux_of_vals ok_555666665 ok_555666666 ok_555666667 ok_555666668 ok_555666669
  have h_5556666 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 6, 6, 6] 24 = true :=
    enumDegDPAux_of_vals ok_55566665 (enumTryVal_of_cont h_55566666) ok_55566667 ok_55566668 ok_55566669
  have h_555666 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 6, 6] 20 = true :=
    enumDegDPAux_of_vals ok_5556665 (enumTryVal_of_cont h_5556666) ok_5556667 ok_5556668 ok_5556669
  have h_55566 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 6, 6] 16 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555665) (enumTryVal_of_cont h_555666) ok_555667 ok_555668 ok_555669
  have h_555675 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 7, 5] 19 = true :=
    enumDegDPAux_of_vals ok_5556755 ok_5556756 ok_5556757 ok_5556758 ok_5556759
  have h_55567 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 6, 7] 14 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555675) ok_555676 ok_555677 ok_555678 ok_555679
  have h_5556 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 5, 6] 11 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55565) (enumTryVal_of_cont h_55566) (enumTryVal_of_cont h_55567) ok_55568 ok_55569
  have h_555755 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 7, 5, 5] 20 = true :=
    enumDegDPAux_of_vals ok_5557555 ok_5557556 ok_5557557 ok_5557558 ok_5557559
  have h_555756 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 7, 5, 6] 19 = true :=
    enumDegDPAux_of_vals ok_5557565 ok_5557566 ok_5557567 ok_5557568 ok_5557569
  have h_55575 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 7, 5] 16 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555755) (enumTryVal_of_cont h_555756) ok_555757 ok_555758 ok_555759
  have h_55576 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 7, 6] 15 = true :=
    enumDegDPAux_of_vals ok_555765 ok_555766 ok_555767 ok_555768 ok_555769
  have h_5557 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 5, 7] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55575) (enumTryVal_of_cont h_55576) ok_55577 ok_55578 ok_55579
  have h_555 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 5, 5] 6 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5555) (enumTryVal_of_cont h_5556) (enumTryVal_of_cont h_5557) ok_5558 ok_5559
  have h_556556 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 5, 5, 6] 21 = true :=
    enumDegDPAux_of_vals ok_5565565 ok_5565566 ok_5565567 ok_5565568 ok_5565569
  have h_55655 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 5] 16 = true :=
    enumDegDPAux_of_vals ok_556555 (enumTryVal_of_cont h_556556) ok_556557 ok_556558 ok_556559
  have h_556565 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 5, 6, 5] 21 = true :=
    enumDegDPAux_of_vals ok_5565655 ok_5565656 ok_5565657 ok_5565658 ok_5565659
  have h_5565666 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 6, 6, 6] 24 = true :=
    enumDegDPAux_of_vals ok_55656665 ok_55656666 ok_55656667 ok_55656668 ok_55656669
  have h_556566 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 5, 6, 6] 20 = true :=
    enumDegDPAux_of_vals ok_5565665 (enumTryVal_of_cont h_5565666) ok_5565667 ok_5565668 ok_5565669
  have h_55656 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 6] 15 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_556565) (enumTryVal_of_cont h_556566) ok_556567 ok_556568 ok_556569
  have h_556575 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 5, 7, 5] 20 = true :=
    enumDegDPAux_of_vals ok_5565755 ok_5565756 ok_5565757 ok_5565758 ok_5565759
  have h_556576 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 5, 7, 6] 19 = true :=
    enumDegDPAux_of_vals ok_5565765 ok_5565766 ok_5565767 ok_5565768 ok_5565769
  have h_55657 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 7] 14 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_556575) (enumTryVal_of_cont h_556576) ok_556577 ok_556578 ok_556579
  have h_55658 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 8] 14 = true :=
    enumDegDPAux_of_vals ok_556585 ok_556586 ok_556587 ok_556588 ok_556589
  have h_5565 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 6, 5] 11 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55655) (enumTryVal_of_cont h_55656) (enumTryVal_of_cont h_55657) (enumTryVal_of_cont h_55658) ok_55659
  have h_556655 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 6, 5, 5] 20 = true :=
    enumDegDPAux_of_vals ok_5566555 ok_5566556 ok_5566557 ok_5566558 ok_5566559
  have h_5566566 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 5, 6, 6] 24 = true :=
    enumDegDPAux_of_vals ok_55665665 ok_55665666 ok_55665667 ok_55665668 ok_55665669
  have h_556656 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 6, 5, 6] 19 = true :=
    enumDegDPAux_of_vals ok_5566565 (enumTryVal_of_cont h_5566566) ok_5566567 ok_5566568 ok_5566569
  have h_556657 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 6, 5, 7] 18 = true :=
    enumDegDPAux_of_vals ok_5566575 ok_5566576 ok_5566577 ok_5566578 ok_5566579
  have h_55665 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 6, 5] 15 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_556655) (enumTryVal_of_cont h_556656) (enumTryVal_of_cont h_556657) ok_556658 ok_556659
  have h_5566656 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 6, 5, 6] 23 = true :=
    enumDegDPAux_of_vals ok_55666565 ok_55666566 ok_55666567 ok_55666568 ok_55666569
  have h_556665 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 6, 6, 5] 19 = true :=
    enumDegDPAux_of_vals ok_5566655 (enumTryVal_of_cont h_5566656) ok_5566657 ok_5566658 ok_5566659
  have h_5566665 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 6, 6, 5] 23 = true :=
    enumDegDPAux_of_vals ok_55666655 ok_55666656 ok_55666657 ok_55666658 ok_55666659
  have h_5566666 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 6, 6, 6] 22 = true :=
    enumDegDPAux_of_vals ok_55666665 ok_55666666 ok_55666667 ok_55666668 ok_55666669
  have h_556666 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 6, 6, 6] 18 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5566665) (enumTryVal_of_cont h_5566666) ok_5566667 ok_5566668 ok_5566669
  have h_55666 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 6, 6] 14 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_556665) (enumTryVal_of_cont h_556666) ok_556667 ok_556668 ok_556669
  have h_55667 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 6, 7] 12 = true :=
    enumDegDPAux_of_vals ok_556675 ok_556676 ok_556677 ok_556678 ok_556679
  have h_5566 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 6, 6] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55665) (enumTryVal_of_cont h_55666) (enumTryVal_of_cont h_55667) ok_55668 ok_55669
  have h_55675 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 7, 5] 13 = true :=
    enumDegDPAux_of_vals ok_556755 ok_556756 ok_556757 ok_556758 ok_556759
  have h_5567 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 6, 7] 8 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55675) ok_55676 ok_55677 ok_55678 ok_55679
  have h_556 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 5, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5565) (enumTryVal_of_cont h_5566) (enumTryVal_of_cont h_5567) ok_5568 ok_5569
  have h_557566 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 7, 5, 6, 6] 18 = true :=
    enumDegDPAux_of_vals ok_5575665 ok_5575666 ok_5575667 ok_5575668 ok_5575669
  have h_55756 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 7, 5, 6] 13 = true :=
    enumDegDPAux_of_vals ok_557565 (enumTryVal_of_cont h_557566) ok_557567 ok_557568 ok_557569
  have h_5575 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 7, 5] 10 = true :=
    enumDegDPAux_of_vals ok_55755 (enumTryVal_of_cont h_55756) ok_55757 ok_55758 ok_55759
  have h_5576 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 7, 6] 9 = true :=
    enumDegDPAux_of_vals ok_55765 ok_55766 ok_55767 ok_55768 ok_55769
  have h_557 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 5, 7] 4 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5575) (enumTryVal_of_cont h_5576) ok_5577 ok_5578 ok_5579
  have h_55 : enumDegDPAux 9 outR inBClq embReqs 30 7 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555) (enumTryVal_of_cont h_556) (enumTryVal_of_cont h_557) ok_558 ok_559
  have h_56565 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 5, 6, 5] 16 = true :=
    enumDegDPAux_of_vals ok_565655 ok_565656 ok_565657 ok_565658 ok_565659
  have h_5656665 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 6, 6, 5] 24 = true :=
    enumDegDPAux_of_vals ok_56566655 ok_56566656 ok_56566657 ok_56566658 ok_56566659
  have h_5656666 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 6, 6, 6] 23 = true :=
    enumDegDPAux_of_vals ok_56566665 ok_56566666 ok_56566667 ok_56566668 ok_56566669
  have h_565666 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 5, 6, 6, 6] 19 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5656665) (enumTryVal_of_cont h_5656666) ok_5656667 ok_5656668 ok_5656669
  have h_56566 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 5, 6, 6] 15 = true :=
    enumDegDPAux_of_vals ok_565665 (enumTryVal_of_cont h_565666) ok_565667 ok_565668 ok_565669
  have h_56567 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 5, 6, 7] 13 = true :=
    enumDegDPAux_of_vals ok_565675 ok_565676 ok_565677 ok_565678 ok_565679
  have h_5656 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 5, 6] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56565) (enumTryVal_of_cont h_56566) (enumTryVal_of_cont h_56567) ok_56568 ok_56569
  have h_56575 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 5, 7, 5] 15 = true :=
    enumDegDPAux_of_vals ok_565755 ok_565756 ok_565757 ok_565758 ok_565759
  have h_5657 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 5, 7] 9 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56575) ok_56576 ok_56577 ok_56578 ok_56579
  have h_565 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 6, 5] 6 = true :=
    enumDegDPAux_of_vals ok_5655 (enumTryVal_of_cont h_5656) (enumTryVal_of_cont h_5657) ok_5658 ok_5659
  have h_56656656 : enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 5, 6, 6, 5, 6] 28 = true :=
    enumDegDPAux_of_vals ok_566566565 ok_566566566 ok_566566567 ok_566566568 ok_566566569
  have h_5665665 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 5, 6, 6, 5] 24 = true :=
    enumDegDPAux_of_vals ok_56656655 (enumTryVal_of_cont h_56656656) ok_56656657 ok_56656658 ok_56656659
  have h_5665666 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 5, 6, 6, 6] 23 = true :=
    enumDegDPAux_of_vals ok_56656665 ok_56656666 ok_56656667 ok_56656668 ok_56656669
  have h_566566 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 5, 6, 6] 19 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5665665) (enumTryVal_of_cont h_5665666) ok_5665667 ok_5665668 ok_5665669
  have h_56656 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 6, 5, 6] 14 = true :=
    enumDegDPAux_of_vals ok_566565 (enumTryVal_of_cont h_566566) ok_566567 ok_566568 ok_566569
  have h_5665 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 6, 5] 10 = true :=
    enumDegDPAux_of_vals ok_56655 (enumTryVal_of_cont h_56656) ok_56657 ok_56658 ok_56659
  have h_56665666 : enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 5, 6, 6, 6] 27 = true :=
    enumDegDPAux_of_vals ok_566656665 ok_566656666 ok_566656667 ok_566656668 ok_566656669
  have h_5666566 : enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 6, 5, 6, 6] 23 = true :=
    enumDegDPAux_of_vals ok_56665665 (enumTryVal_of_cont h_56665666) ok_56665667 ok_56665668 ok_56665669
  have h_566656 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 6, 5, 6] 18 = true :=
    enumDegDPAux_of_vals ok_5666565 (enumTryVal_of_cont h_5666566) ok_5666567 ok_5666568 ok_5666569
  have h_56665 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 6, 6, 5] 14 = true :=
    enumDegDPAux_of_vals ok_566655 (enumTryVal_of_cont h_566656) ok_566657 ok_566658 ok_566659
  have h_566665 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 6, 6, 5] 18 = true :=
    enumDegDPAux_of_vals ok_5666655 ok_5666656 ok_5666657 ok_5666658 ok_5666659
  have h_566666 : enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 6, 6, 6] 17 = true :=
    enumDegDPAux_of_vals ok_5666665 ok_5666666 ok_5666667 ok_5666668 ok_5666669
  have h_56666 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 6, 6, 6] 13 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_566665) (enumTryVal_of_cont h_566666) ok_566667 ok_566668 ok_566669
  have h_5666 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 6, 6] 9 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56665) (enumTryVal_of_cont h_56666) ok_56667 ok_56668 ok_56669
  have h_566 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 6, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5665) (enumTryVal_of_cont h_5666) ok_5667 ok_5668 ok_5669
  have h_56 : enumDegDPAux 9 outR inBClq embReqs 30 7 [5, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_565) (enumTryVal_of_cont h_566) ok_567 ok_568 ok_569
  have h_5 : enumDegDPAux 9 outR inBClq embReqs 30 8 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55) (enumTryVal_of_cont h_56) ok_57 ok_58 ok_59
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h_5) ok_6 ok_7 ok_8 ok_9

end H9D09
