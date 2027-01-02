import OMAReductions.R_oeis_a087669_R3_H2_R1

-- Proof of oeis-a087669.R3.H2.R1.H1: for n = 1, the starting value (2*1+1)/1 = 3 is already an integer.

theorem OMA.solution : OMA.R_oeis_a087669_R3_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  norm_num
