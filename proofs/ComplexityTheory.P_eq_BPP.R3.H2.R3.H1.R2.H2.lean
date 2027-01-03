import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R2

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R2.H2 := by
  intro a b c d m hb hd hm hlt
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hbdQ : (0 : ℚ) < (b : ℚ) * (d : ℚ) := mul_pos hbQ hdQ
  have heq : (a : ℚ) / (b : ℚ) - (c : ℚ) / (d : ℚ) =
      ((d : ℚ) * (a : ℚ) - (b : ℚ) * (c : ℚ)) / ((b : ℚ) * (d : ℚ)) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hbdQ, div_lt_div_iff₀ hbdQ hmQ] at hlt
  have hltQ : (m : ℚ) * |(d : ℚ) * (a : ℚ) - (b : ℚ) * (c : ℚ)| < (b : ℚ) * (d : ℚ) := by
    linarith
  exact_mod_cast hltQ
