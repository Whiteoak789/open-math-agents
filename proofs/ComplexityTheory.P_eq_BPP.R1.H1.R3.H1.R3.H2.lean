import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R3_H1_R3

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3_H1_R3.H2 := by
  intro n k
  have hnn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have hpos : (0 : ℚ) < ((n : ℚ) + 2) ^ k := pow_pos (by linarith) k
  have hle : ((n : ℚ) + 2) ^ k ≤ ((n : ℚ) + 3) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  exact one_div_le_one_div_of_le hpos hle
