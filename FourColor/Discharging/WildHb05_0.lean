import WildRules05

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD05
open WildcardCore

def p0_0 : List (List Iv × B2Tree) := [
  ([(5, 5), (5, 5), (5, 5), (5, 9), (5, 9)], (.E 0)),
  ([(5, 9), (5, 5), (6, 6), (5, 5), (5, 9)], (.E 1)),
  ([(5, 9), (5, 9), (6, 9), (6, 9), (6, 6)], (.S 0 5 (.S 1 5 (.S 2 6 .Z .Z) (.S 1 6 .Z .Z)) (.S 1 5 (.S 0 6 (.S 2 6 .Z .Z) (.S 2 6 .Z .Z)) .Z))),
  ([(5, 9), (5, 9), (7, 9), (5, 5), (7, 9)], (.S 0 5 (.S 1 5 .Z (.S 1 6 .Z .Z)) (.S 1 5 (.S 0 6 .Z .Z) .Z))),
  ([(5, 9), (5, 9), (6, 9), (6, 9), (7, 9)], (.S 0 5 (.S 1 5 (.S 2 6 .Z .Z) (.S 1 6 .Z .Z)) (.S 1 5 (.S 0 6 (.S 2 6 .Z .Z) (.S 2 6 .Z .Z)) .Z))),
  ([(5, 9), (6, 9), (6, 9), (5, 9), (7, 9)], (.S 0 5 (.S 3 5 (.S 1 6 (.S 2 6 .Z .Z) (.S 2 6 .Z .Z)) (.S 1 6 .Z .Z)) (.S 3 5 (.S 2 6 .Z .Z) .Z))),
]
theorem p0_0_ok : p0_0.all hbCheck = true := by decide +kernel

def filePairs0 : List (List Iv × B2Tree) := p0_0
theorem filePairs0_ok : filePairs0.all hbCheck = true := by
  simp [filePairs0, List.all_append, p0_0_ok]

end WildD05
