import WildcardCore

namespace CertWild05
open WildcardCore

def hbList : List (List Iv) := [[(5, 5), (5, 5), (5, 5), (5, 9), (5, 9)], [(5, 9), (5, 5), (6, 6), (5, 5), (5, 9)], [(5, 9), (5, 9), (6, 9), (6, 9), (6, 6)], [(5, 9), (5, 9), (7, 9), (5, 5), (7, 9)], [(5, 9), (5, 9), (6, 9), (6, 9), (7, 9)], [(5, 9), (6, 9), (6, 9), (5, 9), (7, 9)]]

def embs : List EmbWildItem := [
  (0, [0, 1, 2, 3], true, [4, 1, 1, 1], [(0, 5, 5), (1, 5, 5), (2, 5, 5)], []),
  (1, [3, 2, 0, 4], false, [3, 3, 1, 0], [(1, 5, 5), (2, 6, 6), (3, 5, 5)], []),
]

def b2Trees : List B2Tree := [
  (.E 0),
  (.E 1),
  (.S 0 5 (.S 1 5 (.S 2 6 .Z .Z) (.S 1 6 .Z .Z)) (.S 1 5 (.S 0 6 (.S 2 6 .Z .Z) (.S 2 6 .Z .Z)) .Z)),
  (.S 0 5 (.S 1 5 .Z (.S 1 6 .Z .Z)) (.S 1 5 (.S 0 6 .Z .Z) .Z)),
  (.S 0 5 (.S 1 5 (.S 2 6 .Z .Z) (.S 1 6 .Z .Z)) (.S 1 5 (.S 0 6 (.S 2 6 .Z .Z) (.S 2 6 .Z .Z)) .Z)),
  (.S 0 5 (.S 3 5 (.S 1 6 (.S 2 6 .Z .Z) (.S 2 6 .Z .Z)) (.S 1 6 .Z .Z)) (.S 3 5 (.S 2 6 .Z .Z) .Z)),
]

def coverTree : SpokeCoverTree := (.br 0 5 (.br 1 5 (.br 2 5 (.cov 0 0 false) (.br 2 6 (.br 3 5 (.cov 1 0 false) (.br 4 5 (.can 1 true) (.cov 2 1 true))) (.br 2 7 (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 1 true) (.cov 3 0 false))) (.br 3 6 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 4 5 (.can 1 true) (.cov 4 1 true)))) (.br 2 8 (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 1 true) (.cov 3 0 false))) (.br 3 6 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 3 7 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 4 5 (.can 1 true) (.cov 4 1 true))))) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 1 true) (.cov 3 0 false))) (.br 3 6 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 3 7 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 3 8 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 4 5 (.can 1 true) (.cov 4 1 true)))))))))) (.br 1 6 (.br 2 5 (.cov 1 3 true) (.br 2 6 (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 5 0 false))) (.cov 2 0 true)) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 3 0 false))) (.cov 2 0 true)))) (.br 1 7 (.br 2 5 (.br 3 5 (.can 2 false) (.br 3 6 (.can 2 false) (.cov 3 0 true))) (.br 2 6 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 3 0 false))) (.cov 4 0 true)))) (.br 1 8 (.br 2 5 (.br 3 5 (.can 2 false) (.br 3 6 (.can 2 false) (.cov 3 0 true))) (.br 2 6 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 2 7 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 3 0 false))) (.cov 4 0 true))))) (.br 2 5 (.br 3 5 (.can 2 false) (.br 3 6 (.can 2 false) (.cov 3 0 true))) (.br 2 6 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 2 7 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 2 8 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 3 0 false))) (.cov 4 0 true)))))))))) (.br 0 6 (.br 1 5 (.can 1 false) (.br 2 5 (.can 2 false) (.br 3 5 (.can 3 false) (.br 4 5 (.can 4 false) (.cov 2 1 false))))) (.br 0 7 (.br 1 6 (.can 1 false) (.br 2 6 (.can 2 false) (.br 3 6 (.can 3 false) (.br 4 6 (.can 4 false) (.cov 4 0 false))))) (.br 0 8 (.br 1 7 (.can 1 false) (.br 2 7 (.can 2 false) (.br 3 7 (.can 3 false) (.br 4 7 (.can 4 false) (.cov 4 0 false))))) (.br 1 8 (.can 1 false) (.br 2 8 (.can 2 false) (.br 3 8 (.can 3 false) (.br 4 8 (.can 4 false) (.cov 4 0 false)))))))))

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem ok_embs : checkEmbListTrie 5 cfgTrie10 embs = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem ok_cover : verifyCoverTree 5 hbList.length (halvesOf 3) (buildTrieAux [] 3 hbList).1 (List.replicate 5 (5, 9)) coverTree = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem ok_hbs : (List.zip hbList b2Trees).all (fun (sp, tr) => checkHyperbracelet 5 embs.length (halvesOf 1) (List.replicate (4 * 5) (5, 9)) (compileOutRules 5 DischargingExec.rules66.toList) (compileInBuckets 5 DischargingExec.rules66.toList) (buildTrieAux [] 1 (embs.map reqsOfEmbItem)).1 sp tr) = true := by decide +kernel

end CertWild05
