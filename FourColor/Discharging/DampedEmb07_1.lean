import DampedRules07
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
namespace DampedD07
open DampedB2Core
private theorem embs_b_1_0 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 600).take 150) = true := by decide +kernel
private theorem embs_b_1_1 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 750).take 150) = true := by decide +kernel
private theorem embs_b_1_2 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 900).take 150) = true := by decide +kernel
private theorem embs_b_1_3 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 1050).take 150) = true := by decide +kernel
private theorem checkEmb_app {ct : BinTrie FastCfg} :
    ∀ (xs ys : List EmbWildItem), checkEmbListTrie 7 ct xs = true → checkEmbListTrie 7 ct ys = true →
      checkEmbListTrie 7 ct (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: xs, ys, hx, hy => by
      simp only [List.cons_append, checkEmbListTrie, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, checkEmb_app xs ys hx.2 hy⟩
private theorem embs_acc_1_300 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 600).take 300) = true := by
  have hsp : (embs.drop 600).take 300 = (embs.drop 600).take 150 ++ (embs.drop 750).take 150 := by
    rw [show (300 : Nat) = 150 + 150 from rfl, List.take_add, List.drop_drop]
  rw [hsp]; exact checkEmb_app _ _ embs_b_1_0 embs_b_1_1
private theorem embs_acc_1_450 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 600).take 450) = true := by
  have hsp : (embs.drop 600).take 450 = (embs.drop 600).take 300 ++ (embs.drop 900).take 150 := by
    rw [show (450 : Nat) = 300 + 150 from rfl, List.take_add, List.drop_drop]
  rw [hsp]; exact checkEmb_app _ _ embs_acc_1_300 embs_b_1_2
private theorem embs_acc_1_600 : checkEmbListTrie 7 cfgTrie10 ((embs.drop 600).take 600) = true := by
  have hsp : (embs.drop 600).take 600 = (embs.drop 600).take 450 ++ (embs.drop 1050).take 150 := by
    rw [show (600 : Nat) = 450 + 150 from rfl, List.take_add, List.drop_drop]
  rw [hsp]; exact checkEmb_app _ _ embs_acc_1_450 embs_b_1_3
theorem embs_file_1_ok : checkEmbListTrie 7 cfgTrie10 ((embs.drop 600).take 600) = true := embs_acc_1_600
end DampedD07
