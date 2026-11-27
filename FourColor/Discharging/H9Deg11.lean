import H9Deg11_0
import H9Deg11_1
import H9Deg11_2
import H9Deg11_3

/-!
# H9Deg11: Witness-Free Circular FST DP Discharging Shard for Degree `11`

Combines `4` cost-balanced prefix-parallel Circular FST DP shards (`H9Deg11_0..3`)
covering all `949` canonical link words (`10554` B&B nodes) using `8` topological
embedding patterns (`expandTopoEmbs` -> `33` concrete). Zero `B2Node` trees, zero gauges,
zero `native_decide`, zero `sorry`.
-/

namespace H9D11
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 11 outR inB embs = true := by
  change enumDegDPAux 11 outR inBClq embReqs 50 11 [] 0 = true
  have h_555555 : enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 5, 5, 5, 5] 24 = true :=
    enumDegDPAux_of_vals ok_5555555 ok_5555556 ok_5555557 ok_5555558 ok_5555559
  have h_5555565 : enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 5, 5, 5, 6, 5] 29 = true :=
    enumDegDPAux_of_vals ok_55555655 ok_55555656 ok_55555657 ok_55555658 ok_55555659
  have h_555556 : enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 5, 5, 5, 6] 23 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5555565) ok_5555566 ok_5555567 ok_5555568 ok_5555569
  have h_55555 : enumDegDPAux 11 outR inBClq embReqs 50 6 [5, 5, 5, 5, 5] 18 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555555) (enumTryVal_of_cont h_555556) ok_555557 ok_555558 ok_555559
  have h_555565 : enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 5, 5, 6, 5] 23 = true :=
    enumDegDPAux_of_vals ok_5555655 ok_5555656 ok_5555657 ok_5555658 ok_5555659
  have h_55556 : enumDegDPAux 11 outR inBClq embReqs 50 6 [5, 5, 5, 5, 6] 17 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555565) ok_555566 ok_555567 ok_555568 ok_555569
  have h_5555 : enumDegDPAux 11 outR inBClq embReqs 50 7 [5, 5, 5, 5] 12 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55555) (enumTryVal_of_cont h_55556) ok_55557 ok_55558 ok_55559
  have h_555655 : enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 5, 6, 5, 5] 22 = true :=
    enumDegDPAux_of_vals ok_5556555 ok_5556556 ok_5556557 ok_5556558 ok_5556559
  have h_55565 : enumDegDPAux 11 outR inBClq embReqs 50 6 [5, 5, 5, 6, 5] 17 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555655) ok_555656 ok_555657 ok_555658 ok_555659
  have h_5556 : enumDegDPAux 11 outR inBClq embReqs 50 7 [5, 5, 5, 6] 11 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55565) ok_55566 ok_55567 ok_55568 ok_55569
  have h_555 : enumDegDPAux 11 outR inBClq embReqs 50 8 [5, 5, 5] 6 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5555) (enumTryVal_of_cont h_5556) ok_5557 ok_5558 ok_5559
  have h_55656 : enumDegDPAux 11 outR inBClq embReqs 50 6 [5, 5, 6, 5, 6] 15 = true :=
    enumDegDPAux_of_vals ok_556565 ok_556566 ok_556567 ok_556568 ok_556569
  have h_5565 : enumDegDPAux 11 outR inBClq embReqs 50 7 [5, 5, 6, 5] 11 = true :=
    enumDegDPAux_of_vals ok_55655 (enumTryVal_of_cont h_55656) ok_55657 ok_55658 ok_55659
  have h_556 : enumDegDPAux 11 outR inBClq embReqs 50 8 [5, 5, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5565) ok_5566 ok_5567 ok_5568 ok_5569
  have h_55 : enumDegDPAux 11 outR inBClq embReqs 50 9 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555) (enumTryVal_of_cont h_556) ok_557 ok_558 ok_559
  have h_5 : enumDegDPAux 11 outR inBClq embReqs 50 10 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55) ok_56 ok_57 ok_58 ok_59
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h_5) ok_6 ok_7 ok_8 ok_9

end H9D11
