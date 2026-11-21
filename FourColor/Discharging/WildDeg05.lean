import WildRules05
import WildEmb05_0
import WildHb05_0

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD05
open WildcardCore

def allPairs : List (List Iv × B2Tree) := filePairs0

theorem allPairs_ok : allPairs.all hbCheck = true := by
  simp [allPairs, List.all_append, filePairs0_ok]

def hbT : BinTrie (List Iv) := (.node (.node (.node (.leaf [(5, 5), (5, 5), (5, 5), (5, 9), (5, 9)]) (.leaf [(5, 9), (5, 5), (6, 6), (5, 5), (5, 9)])) (.node (.leaf [(5, 9), (5, 9), (6, 9), (6, 9), (6, 6)]) (.leaf [(5, 9), (5, 9), (7, 9), (5, 5), (7, 9)]))) (.node (.node (.leaf [(5, 9), (5, 9), (6, 9), (6, 9), (7, 9)]) (.leaf [(5, 9), (6, 9), (6, 9), (5, 9), (7, 9)])) (.node (.leaf []) (.leaf []))))

def coverTree : SpokeCoverTree := (.br 0 5 (.br 1 5 (.br 2 5 (.cov 0 0 false) (.br 2 6 (.br 3 5 (.cov 1 0 false) (.br 4 5 (.can 1 true) (.cov 2 1 true))) (.br 2 7 (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 1 true) (.cov 3 0 false))) (.br 3 6 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 4 5 (.can 1 true) (.cov 4 1 true)))) (.br 2 8 (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 1 true) (.cov 3 0 false))) (.br 3 6 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 3 7 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 4 5 (.can 1 true) (.cov 4 1 true))))) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 1 true) (.cov 3 0 false))) (.br 3 6 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 3 7 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 3 8 (.br 4 5 (.can 0 true) (.cov 4 1 true)) (.br 4 5 (.can 1 true) (.cov 4 1 true)))))))))) (.br 1 6 (.br 2 5 (.cov 1 3 true) (.br 2 6 (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 5 0 false))) (.cov 2 0 true)) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 3 0 false))) (.cov 2 0 true)))) (.br 1 7 (.br 2 5 (.br 3 5 (.can 2 false) (.br 3 6 (.can 2 false) (.cov 3 0 true))) (.br 2 6 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 3 0 false))) (.cov 4 0 true)))) (.br 1 8 (.br 2 5 (.br 3 5 (.can 2 false) (.br 3 6 (.can 2 false) (.cov 3 0 true))) (.br 2 6 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 2 7 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 3 0 false))) (.cov 4 0 true))))) (.br 2 5 (.br 3 5 (.can 2 false) (.br 3 6 (.can 2 false) (.cov 3 0 true))) (.br 2 6 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 2 7 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 2 8 (.br 3 5 (.can 3 true) (.cov 4 0 true)) (.br 3 5 (.br 4 5 (.can 0 true) (.br 4 6 (.can 0 true) (.cov 3 0 false))) (.cov 4 0 true)))))))))) (.br 0 6 (.br 1 5 (.can 1 false) (.br 2 5 (.can 2 false) (.br 3 5 (.can 3 false) (.br 4 5 (.can 4 false) (.cov 2 1 false))))) (.br 0 7 (.br 1 6 (.can 1 false) (.br 2 6 (.can 2 false) (.br 3 6 (.can 3 false) (.br 4 6 (.can 4 false) (.cov 4 0 false))))) (.br 0 8 (.br 1 7 (.can 1 false) (.br 2 7 (.can 2 false) (.br 3 7 (.can 3 false) (.br 4 7 (.can 4 false) (.cov 4 0 false))))) (.br 1 8 (.can 1 false) (.br 2 8 (.can 2 false) (.br 3 8 (.can 3 false) (.br 4 8 (.can 4 false) (.cov 4 0 false)))))))))

theorem hbT_ok : hbTrieMatches hbT (halvesOf 3) allPairs = true := by decide +kernel
theorem ok_cover : verifyCoverTree 5 allPairs.length (halvesOf 3) hbT (List.replicate 5 (5, 9)) coverTree = true := by decide +kernel

private theorem checkEmbListTrie_append {d : Nat} {ct : BinTrie FastCfg} :
    ∀ (xs ys : List EmbWildItem), checkEmbListTrie d ct xs = true → checkEmbListTrie d ct ys = true →
      checkEmbListTrie d ct (xs ++ ys) = true
  | [], _, _, hy => hy
  | x :: xs, ys, hx, hy => by
      simp only [List.cons_append, checkEmbListTrie, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, checkEmbListTrie_append xs ys hx.2 hy⟩

private theorem checkEmbListTrie_drop_step {d : Nat} {ct : BinTrie FastCfg} {xs : List EmbWildItem} {st k : Nat}
    (h1 : checkEmbListTrie d ct ((xs.drop st).take k) = true)
    (h2 : checkEmbListTrie d ct (xs.drop (st + k)) = true) :
    checkEmbListTrie d ct (xs.drop st) = true := by
  have hsplit : (xs.drop st).take k ++ xs.drop (st + k) = xs.drop st := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [← hsplit]
  exact checkEmbListTrie_append _ _ h1 h2

theorem ok_embs : checkEmbListTrie 5 cfgTrie10 embs = true := by
  exact embs_ok_0

end WildD05
