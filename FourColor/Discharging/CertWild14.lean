import WildcardCore

namespace CertWild14
open WildcardCore

def hbList : List (List Iv) := [[(5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 9), (5, 6), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5)]]

def embs : List EmbWildItem := [
  (0, [15, 1, 2, 16], false, [3, 2, 1, 2], [(0, 5, 5), (1, 5, 5), (2, 5, 5)], [(14, 5, 5), (15, 5, 5)]),
  (0, [16, 2, 3, 17], false, [3, 2, 1, 2], [(1, 5, 5), (2, 5, 5), (3, 5, 5)], [(15, 5, 5), (16, 5, 5)]),
  (0, [17, 3, 4, 18], false, [3, 2, 1, 2], [(2, 5, 5), (3, 5, 5), (4, 5, 5)], [(16, 5, 5), (17, 5, 5)]),
]

def b2Trees : List B2Tree := [
  (.S 6 5 (.S 5 5 (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) .Z)) (.S 16 5 (.S 17 5 (.E 2) .Z) .Z)) (.S 5 6 (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) .Z)) (.S 17 5 (.S 16 5 (.E 2) .Z) .Z)) (.S 5 7 (.S 18 5 (.S 19 5 .Z .Z) (.S 15 5 (.S 16 5 (.E 1) .Z) .Z)) (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) .Z)) (.S 17 5 .Z .Z))))) (.S 5 5 (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) .Z)) (.S 16 5 (.S 17 5 (.E 2) .Z) .Z)) (.S 5 6 (.S 15 5 (.S 16 5 (.E 1) (.S 14 5 (.E 0) (.S 19 5 .Z .Z))) (.S 17 5 (.S 16 5 (.E 2) (.S 18 5 (.S 19 5 .Z .Z) .Z)) (.S 19 5 .Z .Z))) (.S 15 5 (.S 16 5 (.E 1) .Z) .Z)))),
]

def coverTree : SpokeCoverTree := (.br 0 5 (.br 1 5 (.br 2 5 (.br 3 5 (.br 4 5 (.br 5 5 (.br 6 5 (.br 7 5 (.br 8 5 (.br 9 5 (.br 10 5 (.br 11 5 (.br 12 5 (.cov 0 4 true) (.br 12 6 (.cov 0 4 true) .cp5)) (.br 11 6 (.br 12 5 (.br 13 5 (.can 9 true) .cp5) .cp5) .cp5)) (.br 10 6 (.br 11 5 (.br 12 5 (.br 13 5 (.can 7 true) .cp5) .cp5) .cp5) .cp5)) (.br 9 6 (.br 10 5 (.br 11 5 (.br 12 5 (.br 13 5 (.can 5 true) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 8 6 (.br 9 5 (.br 10 5 (.br 11 5 (.br 12 5 (.br 13 5 (.can 3 true) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 7 6 (.br 8 5 (.br 9 5 (.br 10 5 (.br 11 5 (.br 12 5 (.br 13 5 (.can 1 true) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 6 6 (.br 7 5 (.br 8 5 (.br 9 5 (.br 10 5 (.br 11 5 (.br 12 5 (.br 13 5 (.can 0 true) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 5 6 (.br 6 5 (.br 7 5 (.br 8 5 (.br 9 5 (.br 10 5 (.br 11 5 (.can 6 false) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 4 6 (.br 5 5 (.br 6 5 (.br 7 5 (.br 8 5 (.br 9 5 (.can 5 false) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 3 6 (.br 4 5 (.br 5 5 (.br 6 5 (.br 7 5 (.can 4 false) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 2 6 (.br 3 5 (.br 4 5 (.br 5 5 (.can 3 false) .cp5) .cp5) .cp5) .cp5)) (.br 1 6 (.br 2 5 (.br 3 5 (.can 2 false) .cp5) .cp5) .cp5)) (.br 0 6 (.br 1 5 (.can 1 false) (.br 2 5 (.can 2 false) (.br 3 5 (.can 3 false) (.br 4 5 (.can 4 false) (.br 5 5 (.can 5 false) (.br 6 5 (.can 6 false) (.br 7 5 (.can 7 false) (.br 8 5 (.can 8 false) (.br 9 5 (.can 9 false) (.br 10 5 (.can 10 false) (.br 11 5 (.can 11 false) (.br 12 5 (.can 12 false) (.br 13 5 (.can 13 false) .cp5))))))))))))) (.br 0 7 (.br 1 6 (.can 1 false) (.br 2 6 (.can 2 false) (.br 3 6 (.can 3 false) (.br 4 6 (.can 4 false) (.br 5 6 (.can 5 false) (.br 6 6 (.can 6 false) (.br 7 6 (.can 7 false) (.br 8 6 (.can 8 false) (.br 9 6 (.can 9 false) (.br 10 6 (.can 10 false) (.br 11 6 (.can 11 false) (.br 12 6 (.can 12 false) (.br 13 6 (.can 13 false) .cp5))))))))))))) (.br 0 8 (.br 1 7 (.can 1 false) (.br 2 7 (.can 2 false) (.br 3 7 (.can 3 false) (.br 4 7 (.can 4 false) (.br 5 7 (.can 5 false) (.br 6 7 (.can 6 false) (.br 7 7 (.can 7 false) (.br 8 7 (.can 8 false) (.br 9 7 (.can 9 false) (.br 10 7 (.can 10 false) (.br 11 7 (.can 11 false) (.br 12 7 (.can 12 false) (.br 13 7 (.can 13 false) .cp5))))))))))))) (.br 1 8 (.can 1 false) (.br 2 8 (.can 2 false) (.br 3 8 (.can 3 false) (.br 4 8 (.can 4 false) (.br 5 8 (.can 5 false) (.br 6 8 (.can 6 false) (.br 7 8 (.can 7 false) (.br 8 8 (.can 8 false) (.br 9 8 (.can 9 false) (.br 10 8 (.can 10 false) (.br 11 8 (.can 11 false) (.br 12 8 (.can 12 false) (.br 13 8 (.can 13 false) .cp5)))))))))))))))))

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem ok_embs : checkEmbListTrie 14 cfgTrie10 embs = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem ok_cover : verifyCoverTree 14 hbList.length (halvesOf 1) (buildTrieAux [] 1 hbList).1 (List.replicate 14 (5, 9)) coverTree = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem ok_hbs : (List.zip hbList b2Trees).all (fun (sp, tr) => checkHyperbracelet 14 embs.length (halvesOf 2) (List.replicate (4 * 14) (5, 9)) (compileOutRules 14 DischargingExec.rules66.toList) (compileInBuckets 14 DischargingExec.rules66.toList) (buildTrieAux [] 2 (embs.map reqsOfEmbItem)).1 sp tr) = true := by decide +kernel

end CertWild14
