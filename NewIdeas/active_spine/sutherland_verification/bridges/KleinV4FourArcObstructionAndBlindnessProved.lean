import KleinV4FourArcObstructionAndBlindness
import Course2HumanProofClosure

theorem KleinV4FourArcObstructionAndBlindnessProved.theoremProved :
    KleinV4FourArcObstructionAndBlindness.Statement :=
  ⟨Course2HumanProofClosure.alternating_4arc_derived_kempe_obstruction,
   Course2HumanProofClosure.klein_v4_unique_alternating_pairing,
   Course2HumanProofClosure.klein_v4_s4_eight_eight_eight_and_round1_blind,
   fun compat hAnti cover hVal =>
     Course2HumanProofClosure.antichain_envelope_cover_lower_bound compat hAnti cover hVal⟩
