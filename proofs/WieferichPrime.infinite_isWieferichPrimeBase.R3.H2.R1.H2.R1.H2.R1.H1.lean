import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R3_H2_R1_H2_R1_H2_R1

-- Step WieferichPrime.infinite_isWieferichPrimeBase.R3.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
