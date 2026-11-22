import DampedRules05

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace DampedD05
open DampedB2Core

def g_0_0 : List (List Iv × B2Node) := [
  ([(5, 5), (5, 5), (5, 5), (5, 9), (5, 9)], (.E 0)),
  ([(5, 9), (5, 5), (6, 6), (5, 5), (5, 9)], (.E 1)),
  ([(5, 9), (5, 9), (6, 9), (6, 9), (6, 6)], (.S 0 5 (.S 1 5 (.S 2 6 .Z .Z) (.S 1 6 .Z .Z)) (.S 1 5 (.S 0 6 (.S 2 6 .Z .Z) (.S 2 6 .Z .Z)) .Z))),
  ([(5, 9), (5, 9), (6, 9), (6, 9), (7, 9)], (.S 0 5 (.S 1 5 (.S 2 6 .Z .Z) (.S 1 6 .Z .Z)) (.S 1 5 (.S 0 6 (.S 2 6 .Z .Z) (.S 2 6 .Z .Z)) .Z))),
  ([(5, 9), (5, 9), (7, 9), (5, 5), (7, 9)], (.S 0 5 (.S 1 5 .Z (.S 1 6 .Z .Z)) (.S 1 5 (.S 0 6 .Z .Z) .Z))),
]
theorem g_0_0_ok : g_0_0.all gaugeCheck = true := by decide +kernel

def gaugeFile0 : List (List Iv × B2Node) := g_0_0
theorem gaugeFile0_ok : gaugeFile0.all gaugeCheck = true := g_0_0_ok

end DampedD05
