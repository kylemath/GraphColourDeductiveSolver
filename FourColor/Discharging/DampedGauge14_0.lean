import DampedRules14

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace DampedD14
open DampedB2Core

def g_0_0 : List (List Iv × B2Node) := [
  ([(5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 9), (5, 6), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5)], (.S 6 5 (.S 5 5 (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) .Z)) (.S 16 5 (.S 17 5 (.E 2) .Z) .Z)) (.S 5 6 (.S 15 5 (.S 16 5 (.E 1) .Z) .Z) .Z)) (.S 5 5 (.S 15 5 (.S 16 5 (.E 1) .Z) .Z) .Z))),
]
theorem g_0_0_ok : g_0_0.all gaugeCheck = true := by decide +kernel

def gaugeFile0 : List (List Iv × B2Node) := g_0_0
theorem gaugeFile0_ok : gaugeFile0.all gaugeCheck = true := g_0_0_ok

end DampedD14
