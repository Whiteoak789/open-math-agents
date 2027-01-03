import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R3_H1_R1

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3_H1_R1.H2 := by
  intro n k
  have hbase : (1 : ℚ) < (n : ℚ) + 2 := by
    have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    linarith
  have hp1 : (0 : ℚ) < ((n : ℚ) + 2) ^ k := pow_pos (by linarith) k
  have hlt : ((n : ℚ) + 2) ^ k < ((n : ℚ) + 2) ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  exact one_div_lt_one_div_of_lt hp1 hlt
