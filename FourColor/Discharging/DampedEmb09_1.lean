import DampedRules09
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
namespace DampedD09
open DampedB2Core
private theorem embs_b_1_0 : checkEmbListTrie 9 cfgTrie10 ((embs.drop 600).take 150) = true := by decide +kernel
private theorem embs_b_1_1 : checkEmbListTrie 9 cfgTrie10 ((embs.drop 750).take 150) = true := by decide +kernel
private theorem embs_b_1_2 : checkEmbListTrie 9 cfgTrie10 ((embs.drop 900).take 27) = true := by decide +kernel
private theorem checkEmb_app {ct : BinTrie FastCfg} :
    ∀ (xs ys : List EmbWildItem), checkEmbListTrie 9 ct xs = true → checkEmbListTrie 9 ct ys = true →
      checkEmbListTrie 9 ct (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: xs, ys, hx, hy => by
      simp only [List.cons_append, checkEmbListTrie, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, checkEmb_app xs ys hx.2 hy⟩
private theorem embs_acc_1_300 : checkEmbListTrie 9 cfgTrie10 ((embs.drop 600).take 300) = true := by
  have hsp : (embs.drop 600).take 300 = (embs.drop 600).take 150 ++ (embs.drop 750).take 150 := by
    rw [show (300 : Nat) = 150 + 150 from rfl, List.take_add, List.drop_drop]
  rw [hsp]; exact checkEmb_app _ _ embs_b_1_0 embs_b_1_1
private theorem embs_acc_1_327 : checkEmbListTrie 9 cfgTrie10 ((embs.drop 600).take 327) = true := by
  have hsp : (embs.drop 600).take 327 = (embs.drop 600).take 300 ++ (embs.drop 900).take 27 := by
    rw [show (327 : Nat) = 300 + 27 from rfl, List.take_add, List.drop_drop]
  rw [hsp]; exact checkEmb_app _ _ embs_acc_1_300 embs_b_1_2
theorem embs_file_1_ok : checkEmbListTrie 9 cfgTrie10 ((embs.drop 600).take 327) = true := embs_acc_1_327
end DampedD09
