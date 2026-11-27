# Coordinator running log (27 Nov 2026)

- 15:15 engine built; 15:17 self-test vs brute-force reference passes (planar + non-planar, all cls branches).
- 15:19 census lanes started (plantri -m5 -c4; all; c4; m4; m5).
- 15:24 class V=26: 20 states / 7 graphs with NO n_odd-lowering move (cls 2). Conjecture 5.1 false in class.
  Engine-free certificate: collab_verify_c51_counterexample.py (4 states of graph #57650).
- 15:33 class V<=22: every tight state has >= 19 n_odd-lowering cycles (min by order: 27,28,19,29,28,29,29,24 for V=14,16..22).
  all planar 3-connected cubic, V=7..13: minimum is exactly 2, never 0/1. 4-connected: 6,5,4,4,4,3,3 for V=8,10,12..16.
- 15:36 workflow step5-assault launched (zoo, sat, trap, big, splice, lem + audits).
- 15:45 class V=27 (F*=50) complete: 320,133 graphs, 396,520,589 odd matchings, 224 cls-2 states on 47 graphs, 0 Phi minima.
- 15:46 engine hardening after external review of the OTHER session's c_exhaustive_step5.c: sanitizers silent,
  zero -Wpedantic warnings, malformed input rejected (collab_engine_hardening_test.py). Text reader patched.
- 15:47 LOCALITY probe (collab_s5local.c --locality): least number K of even cycles a Regime B repair must touch,
  class V=14..22:  V=19: K=2 for 5 states; V=20: 10; V=21: 22; V=22: 159 states need K=2 and 1 state needs K=3.
  So the legacy claim "C1 u C2 + at most one even cycle always suffices" (217/217 sampled) is FALSE exhaustively.
- 15:49 ONION adversaries (collab_onion_probe.py): nested monochromatic rings of alternating parity; every 2-factor
  cycle odd, tight, up to n_odd = 18 at F* = 254 (cyclically 5-connected). All 36 in-class states are cls 1; a single
  pole-to-pole tunnel can take n_odd from 10 to 0 in one move (the strip turns the onion into two trees = a
  Hamiltonian cycle).
