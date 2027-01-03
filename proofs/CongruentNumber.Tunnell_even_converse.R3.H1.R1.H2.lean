import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R3_H1_R1

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R3_H1_R1.H2 := by
  intro n a b c d ha hb hc hd hpyth harea
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hdNe : (d : ℚ) ≠ 0 := ne_of_gt hdQ
  have hpythQ : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by exact_mod_cast hpyth
  have hareaQ : (a : ℚ) * (b : ℚ) = 2 * (n : ℚ) * (d : ℚ) ^ 2 := by exact_mod_cast harea
  refine ⟨(a : ℚ) / d, (b : ℚ) / d, (c : ℚ) / d, div_pos haQ hdQ, div_pos hbQ hdQ, div_pos hcQ hdQ, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
