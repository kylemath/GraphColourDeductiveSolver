import DampedRules08
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
namespace DampedD08
open DampedB2Core
private theorem embs_b_2_0 : checkEmbListTrie 8 cfgTrie10 ((embs.drop 1200).take 150) = true := by decide +kernel
private theorem embs_b_2_1 : checkEmbListTrie 8 cfgTrie10 ((embs.drop 1350).take 75) = true := by decide +kernel
private theorem checkEmb_app {ct : BinTrie FastCfg} :
    ∀ (xs ys : List EmbWildItem), checkEmbListTrie 8 ct xs = true → checkEmbListTrie 8 ct ys = true →
      checkEmbListTrie 8 ct (xs ++ ys) = true
  | [], _, _, hy => hy
  | _ :: xs, ys, hx, hy => by
      simp only [List.cons_append, checkEmbListTrie, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, checkEmb_app xs ys hx.2 hy⟩
private theorem embs_acc_2_225 : checkEmbListTrie 8 cfgTrie10 ((embs.drop 1200).take 225) = true := by
  have hsp : (embs.drop 1200).take 225 = (embs.drop 1200).take 150 ++ (embs.drop 1350).take 75 := by
    rw [show (225 : Nat) = 150 + 75 from rfl, List.take_add, List.drop_drop]
  rw [hsp]; exact checkEmb_app _ _ embs_b_2_0 embs_b_2_1
theorem embs_file_2_ok : checkEmbListTrie 8 cfgTrie10 ((embs.drop 1200).take 225) = true := embs_acc_2_225
end DampedD08
