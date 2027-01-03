import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R2_H1_R3

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R2_H1_R3.H2 := by
  intro m a b c d _ _ _ hd hpyth harea
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hpythQ : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by exact_mod_cast hpyth
  have hareaQ : (a : ℚ) * (b : ℚ) = 4 * (m : ℚ) * (d : ℚ) ^ 2 := by exact_mod_cast harea
  refine ⟨(a : ℚ) / d, (b : ℚ) / d, (c : ℚ) / d, ?_, ?_⟩
  · field_simp
    linarith
  · push_cast
    field_simp
    linarith
