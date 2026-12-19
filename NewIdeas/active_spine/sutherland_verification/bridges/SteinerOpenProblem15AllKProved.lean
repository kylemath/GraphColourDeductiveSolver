import SteinerOpenProblem15AllK
import SteinerProblem15AllK

open SteinerOpenProblem15AllK

private def ofSrc {n : Nat} (G : CochromaticMycielski.FinGraph n) : FinGraph n :=
  ⟨G.adj, G.symm, G.loopless⟩

private def toSrc {n : Nat} (G : FinGraph n) : CochromaticMycielski.FinGraph n :=
  ⟨G.adj, G.symm, G.loopless⟩

theorem SteinerOpenProblem15AllKProved.theoremProved :
    SteinerOpenProblem15AllK.Statement := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rcases CochromaticMycielski.steiner_problem_1_5_all_k k hk with ⟨n, G, h1, h2, h3, h4, h5⟩
    exact ⟨n, ofSrc G, h1, h2, h3, h4, h5⟩
  · intro k M hk
    rcases CochromaticMycielski.steiner_problem_1_5_infinitely_many k M hk with ⟨n, G, hM, h1, h2, h3, h4, h5⟩
    exact ⟨n, ofSrc G, hM, h1, h2, h3, h4, h5⟩
  · intro n k G hInd
    exact CochromaticMycielski.mycielski_cochromatic_succ_of_indep (toSrc G) hInd
