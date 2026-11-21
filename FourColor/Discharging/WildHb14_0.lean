import WildRules14

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD14
open WildcardCore

def p0_0 : List (List Iv × B2Tree) := [
  ([(5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 9), (5, 6), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5)], (.S 6 5 (.S 5 5 (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) .Z)) (.S 16 5 (.S 17 5 (.E 2) .Z) .Z)) (.S 5 6 (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) .Z)) (.S 17 5 (.S 16 5 (.E 2) .Z) .Z)) (.S 5 7 (.S 18 5 (.S 19 5 .Z .Z) (.S 15 5 (.S 16 5 (.E 1) .Z) .Z)) (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) .Z)) (.S 17 5 .Z .Z))))) (.S 5 5 (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) .Z)) (.S 16 5 (.S 17 5 (.E 2) .Z) .Z)) (.S 5 6 (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) (.S 19 5 .Z .Z))) (.S 17 5 (.S 16 5 (.E 2) (.S 18 5 (.S 19 5 .Z .Z) .Z)) (.S 19 5 .Z .Z))) (.S 15 5 (.S 16 5 (.E 1) .Z) .Z))))),
]
theorem p0_0_ok : p0_0.all hbCheck = true := by decide +kernel

def filePairs0 : List (List Iv × B2Tree) := p0_0
theorem filePairs0_ok : filePairs0.all hbCheck = true := by
  simp [filePairs0, List.all_append, p0_0_ok]

end WildD14
