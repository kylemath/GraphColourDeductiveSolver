import WildRules14
import WildEmb14_0
import WildHb14_0

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace WildD14
open WildcardCore

def allPairs : List (List Iv × B2Tree) := filePairs0

theorem allPairs_ok : allPairs.all hbCheck = true := by
  simp [allPairs, List.all_append, filePairs0_ok]

def hbT : BinTrie (List Iv) := (.node (.leaf [(5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 9), (5, 6), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5), (5, 5)]) (.leaf []))

def coverTree : SpokeCoverTree := (.br 0 5 (.br 1 5 (.br 2 5 (.br 3 5 (.br 4 5 (.br 5 5 (.br 6 5 (.br 7 5 (.br 8 5 (.br 9 5 (.br 10 5 (.br 11 5 (.br 12 5 (.cov 0 4 true) (.br 12 6 (.cov 0 4 true) .cp5)) (.br 11 6 (.br 12 5 (.br 13 5 (.can 9 true) .cp5) .cp5) .cp5)) (.br 10 6 (.br 11 5 (.br 12 5 (.br 13 5 (.can 7 true) .cp5) .cp5) .cp5) .cp5)) (.br 9 6 (.br 10 5 (.br 11 5 (.br 12 5 (.br 13 5 (.can 5 true) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 8 6 (.br 9 5 (.br 10 5 (.br 11 5 (.br 12 5 (.br 13 5 (.can 3 true) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 7 6 (.br 8 5 (.br 9 5 (.br 10 5 (.br 11 5 (.br 12 5 (.br 13 5 (.can 1 true) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 6 6 (.br 7 5 (.br 8 5 (.br 9 5 (.br 10 5 (.br 11 5 (.br 12 5 (.br 13 5 (.can 0 true) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 5 6 (.br 6 5 (.br 7 5 (.br 8 5 (.br 9 5 (.br 10 5 (.br 11 5 (.can 6 false) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 4 6 (.br 5 5 (.br 6 5 (.br 7 5 (.br 8 5 (.br 9 5 (.can 5 false) .cp5) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 3 6 (.br 4 5 (.br 5 5 (.br 6 5 (.br 7 5 (.can 4 false) .cp5) .cp5) .cp5) .cp5) .cp5)) (.br 2 6 (.br 3 5 (.br 4 5 (.br 5 5 (.can 3 false) .cp5) .cp5) .cp5) .cp5)) (.br 1 6 (.br 2 5 (.br 3 5 (.can 2 false) .cp5) .cp5) .cp5)) (.br 0 6 (.br 1 5 (.can 1 false) (.br 2 5 (.can 2 false) (.br 3 5 (.can 3 false) (.br 4 5 (.can 4 false) (.br 5 5 (.can 5 false) (.br 6 5 (.can 6 false) (.br 7 5 (.can 7 false) (.br 8 5 (.can 8 false) (.br 9 5 (.can 9 false) (.br 10 5 (.can 10 false) (.br 11 5 (.can 11 false) (.br 12 5 (.can 12 false) (.br 13 5 (.can 13 false) .cp5))))))))))))) (.br 0 7 (.br 1 6 (.can 1 false) (.br 2 6 (.can 2 false) (.br 3 6 (.can 3 false) (.br 4 6 (.can 4 false) (.br 5 6 (.can 5 false) (.br 6 6 (.can 6 false) (.br 7 6 (.can 7 false) (.br 8 6 (.can 8 false) (.br 9 6 (.can 9 false) (.br 10 6 (.can 10 false) (.br 11 6 (.can 11 false) (.br 12 6 (.can 12 false) (.br 13 6 (.can 13 false) .cp5))))))))))))) (.br 0 8 (.br 1 7 (.can 1 false) (.br 2 7 (.can 2 false) (.br 3 7 (.can 3 false) (.br 4 7 (.can 4 false) (.br 5 7 (.can 5 false) (.br 6 7 (.can 6 false) (.br 7 7 (.can 7 false) (.br 8 7 (.can 8 false) (.br 9 7 (.can 9 false) (.br 10 7 (.can 10 false) (.br 11 7 (.can 11 false) (.br 12 7 (.can 12 false) (.br 13 7 (.can 13 false) .cp5))))))))))))) (.br 1 8 (.can 1 false) (.br 2 8 (.can 2 false) (.br 3 8 (.can 3 false) (.br 4 8 (.can 4 false) (.br 5 8 (.can 5 false) (.br 6 8 (.can 6 false) (.br 7 8 (.can 7 false) (.br 8 8 (.can 8 false) (.br 9 8 (.can 9 false) (.br 10 8 (.can 10 false) (.br 11 8 (.can 11 false) (.br 12 8 (.can 12 false) (.br 13 8 (.can 13 false) .cp5)))))))))))))))))

theorem hbT_ok : hbTrieMatches hbT (halvesOf 1) allPairs = true := by decide +kernel
theorem ok_cover : verifyCoverTree 14 allPairs.length (halvesOf 1) hbT (List.replicate 14 (5, 9)) coverTree = true := by decide +kernel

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

theorem ok_embs : checkEmbListTrie 14 cfgTrie10 embs = true := by
  exact embs_ok_0

end WildD14
