import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R3

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R3.H2 := by
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨j + 1, le_trans ?_ (le_of_lt hj)⟩
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hle : (j : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
    have hnat : j + 1 ≤ 2 ^ (j + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat
  exact one_div_le_one_div_of_le hpos hle
