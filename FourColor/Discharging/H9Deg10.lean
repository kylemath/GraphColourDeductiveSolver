import H9Deg10_0
import H9Deg10_1
import H9Deg10_2
import H9Deg10_3
import H9Deg10_4
import H9Deg10_5
import H9Deg10_6
import H9Deg10_7

/-!
# H9Deg10: Witness-Free Circular FST DP Discharging Shard for Degree `10`

Combines `8` cost-balanced prefix-parallel Circular FST DP shards (`H9Deg10_0..7`)
covering all `1911` canonical link words (`59845` B&B nodes) using `28` topological
embedding patterns (`expandTopoEmbs` -> `64` concrete). Zero `B2Node` trees, zero gauges,
zero `native_decide`, zero `sorry`.
-/

namespace H9D10
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 10 outR inB embs = true := by
  change enumDegDPAux 10 outR inBClq embReqs 40 10 [] 0 = true
  have h_555555 : enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 5, 5, 5] 24 = true :=
    enumDegDPAux_of_vals ok_5555555 ok_5555556 ok_5555557 ok_5555558 ok_5555559
  have h_555556 : enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 5, 5, 6] 23 = true :=
    enumDegDPAux_of_vals ok_5555565 ok_5555566 ok_5555567 ok_5555568 ok_5555569
  have h_55555 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 5, 5, 5] 18 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555555) (enumTryVal_of_cont h_555556) ok_555557 ok_555558 ok_555559
  have h_555565 : enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 5, 6, 5] 23 = true :=
    enumDegDPAux_of_vals ok_5555655 ok_5555656 ok_5555657 ok_5555658 ok_5555659
  have h_55556 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 5, 5, 6] 17 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555565) ok_555566 ok_555567 ok_555568 ok_555569
  have h_5555 : enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 5, 5, 5] 12 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55555) (enumTryVal_of_cont h_55556) ok_55557 ok_55558 ok_55559
  have h_555655 : enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 6, 5, 5] 22 = true :=
    enumDegDPAux_of_vals ok_5556555 ok_5556556 ok_5556557 ok_5556558 ok_5556559
  have h_555656 : enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 6, 5, 6] 21 = true :=
    enumDegDPAux_of_vals ok_5556565 ok_5556566 ok_5556567 ok_5556568 ok_5556569
  have h_55565 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 5, 6, 5] 17 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555655) (enumTryVal_of_cont h_555656) ok_555657 ok_555658 ok_555659
  have h_555665 : enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 5, 6, 6, 5] 21 = true :=
    enumDegDPAux_of_vals ok_5556655 ok_5556656 ok_5556657 ok_5556658 ok_5556659
  have h_55566 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 5, 6, 6] 16 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555665) ok_555666 ok_555667 ok_555668 ok_555669
  have h_5556 : enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 5, 5, 6] 11 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55565) (enumTryVal_of_cont h_55566) ok_55567 ok_55568 ok_55569
  have h_5557 : enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 5, 5, 7] 10 = true :=
    enumDegDPAux_of_vals ok_55575 ok_55576 ok_55577 ok_55578 ok_55579
  have h_555 : enumDegDPAux 10 outR inBClq embReqs 40 7 [5, 5, 5] 6 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5555) (enumTryVal_of_cont h_5556) (enumTryVal_of_cont h_5557) ok_5558 ok_5559
  have h_55655 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 6, 5, 5] 16 = true :=
    enumDegDPAux_of_vals ok_556555 ok_556556 ok_556557 ok_556558 ok_556559
  have h_556565 : enumDegDPAux 10 outR inBClq embReqs 40 4 [5, 5, 6, 5, 6, 5] 21 = true :=
    enumDegDPAux_of_vals ok_5565655 ok_5565656 ok_5565657 ok_5565658 ok_5565659
  have h_55656 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 6, 5, 6] 15 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_556565) ok_556566 ok_556567 ok_556568 ok_556569
  have h_55657 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 6, 5, 7] 14 = true :=
    enumDegDPAux_of_vals ok_556575 ok_556576 ok_556577 ok_556578 ok_556579
  have h_5565 : enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 5, 6, 5] 11 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55655) (enumTryVal_of_cont h_55656) (enumTryVal_of_cont h_55657) ok_55658 ok_55659
  have h_55665 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 5, 6, 6, 5] 15 = true :=
    enumDegDPAux_of_vals ok_556655 ok_556656 ok_556657 ok_556658 ok_556659
  have h_5566 : enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 5, 6, 6] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55665) ok_55666 ok_55667 ok_55668 ok_55669
  have h_556 : enumDegDPAux 10 outR inBClq embReqs 40 7 [5, 5, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5565) (enumTryVal_of_cont h_5566) ok_5567 ok_5568 ok_5569
  have h_55 : enumDegDPAux 10 outR inBClq embReqs 40 8 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555) (enumTryVal_of_cont h_556) ok_557 ok_558 ok_559
  have h_56565 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 6, 5, 6, 5] 16 = true :=
    enumDegDPAux_of_vals ok_565655 ok_565656 ok_565657 ok_565658 ok_565659
  have h_56566 : enumDegDPAux 10 outR inBClq embReqs 40 5 [5, 6, 5, 6, 6] 15 = true :=
    enumDegDPAux_of_vals ok_565665 ok_565666 ok_565667 ok_565668 ok_565669
  have h_5656 : enumDegDPAux 10 outR inBClq embReqs 40 6 [5, 6, 5, 6] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56565) (enumTryVal_of_cont h_56566) ok_56567 ok_56568 ok_56569
  have h_565 : enumDegDPAux 10 outR inBClq embReqs 40 7 [5, 6, 5] 6 = true :=
    enumDegDPAux_of_vals ok_5655 (enumTryVal_of_cont h_5656) ok_5657 ok_5658 ok_5659
  have h_566 : enumDegDPAux 10 outR inBClq embReqs 40 7 [5, 6, 6] 5 = true :=
    enumDegDPAux_of_vals ok_5665 ok_5666 ok_5667 ok_5668 ok_5669
  have h_56 : enumDegDPAux 10 outR inBClq embReqs 40 8 [5, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_565) (enumTryVal_of_cont h_566) ok_567 ok_568 ok_569
  have h_5 : enumDegDPAux 10 outR inBClq embReqs 40 9 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55) (enumTryVal_of_cont h_56) ok_57 ok_58 ok_59
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h_5) ok_6 ok_7 ok_8 ok_9

end H9D10
