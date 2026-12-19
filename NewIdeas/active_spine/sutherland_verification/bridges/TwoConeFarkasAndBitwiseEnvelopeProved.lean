import TwoConeFarkasAndBitwiseEnvelope
import TwoConeParametricCompression

private theorem sumList_eq {α : Type} :
    @TwoConeFarkasAndBitwiseEnvelope.sumList α = @TwoConeParametricCompression.sumList α := by
  funext f l
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x + ·) ih

private theorem cubePairing_eq {n : Nat} :
    @TwoConeFarkasAndBitwiseEnvelope.cubePairing n = @TwoConeParametricCompression.cubePairing n := by
  funext Q α w
  dsimp [TwoConeFarkasAndBitwiseEnvelope.cubePairing, TwoConeParametricCompression.cubePairing]
  simp only [sumList_eq]

theorem TwoConeFarkasAndBitwiseEnvelopeProved.theoremProved :
    TwoConeFarkasAndBitwiseEnvelope.Statement := by
  dsimp [TwoConeFarkasAndBitwiseEnvelope.Statement]
  simp only [sumList_eq, cubePairing_eq]
  exact ⟨fun U T Q1 Q2 w1 w2 h1 h2 ho hn X hX a1 a2 ha1 ha2 hc1 hc2 =>
           TwoConeParametricCompression.two_cone_c_farkas_reducible U T Q1 Q2 w1 w2 h1 h2 ho hn X hX a1 a2 ha1 ha2 hc1 hc2,
         fun U T τ hτ Q1 w1 h1 ho hn X hX a1 a2 ha1 ha2 hc1 hc2 =>
           TwoConeParametricCompression.tau12_symmetric_two_cone_c_farkas U T τ hτ Q1 w1 h1 ho hn X hX a1 a2 ha1 ha2 hc1 hc2,
         fun eM uM hAN Q1E Q2E Q1C Q2C hS1 hS2 w1 w2 h1 h2 hE X hX a1 a2 ha1 ha2 hc1 hc2 =>
           TwoConeParametricCompression.envelope_bitwise_and_not_certifies_d_farkas eM uM hAN Q1E Q2E Q1C Q2C hS1 hS2 w1 w2 h1 h2 hE X hX a1 a2 ha1 ha2 hc1 hc2⟩
