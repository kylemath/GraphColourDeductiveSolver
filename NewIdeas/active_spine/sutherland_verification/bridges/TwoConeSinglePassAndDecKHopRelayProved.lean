import TwoConeSinglePassAndDecKHopRelay
import K6KalmanStinespringObservability

private theorem twoConeIter_eq {α : Type} :
    @TwoConeSinglePassAndDecKHopRelay.twoConeIter α = @K6KalmanStinespringObservability.twoConeIter α := by
  funext F1 τ U0 t
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (K6KalmanStinespringObservability.twoConeStep F1 τ) ih

private theorem listSum_eq :
    TwoConeSinglePassAndDecKHopRelay.listSum = K6KalmanStinespringObservability.listSum := by
  funext xs
  induction xs with
  | nil => rfl
  | cons x tl ih => exact congrArg (x + ·) ih

private theorem applyZeroSplashRelays_eq :
    TwoConeSinglePassAndDecKHopRelay.applyZeroSplashRelays = K6KalmanStinespringObservability.applyZeroSplashRelays := by
  funext w rs
  induction rs with
  | nil => rfl
  | cons r tl ih => exact congrArg (((r + w) - w) :: ·) ih

theorem TwoConeSinglePassAndDecKHopRelayProved.theoremProved :
    TwoConeSinglePassAndDecKHopRelay.Statement := by
  dsimp [TwoConeSinglePassAndDecKHopRelay.Statement]
  simp only [twoConeIter_eq, listSum_eq, applyZeroSplashRelays_eq]
  exact ⟨fun F1 τ hτ hext U0 h0 =>
           K6KalmanStinespringObservability.two_cone_swap12_inductive_invariance F1 τ hτ hext U0 h0,
         K6KalmanStinespringObservability.dec_khop_relay_chain_zero_splash_and_conservation⟩
