import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R3_H1_R2

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3_H1_R2.H2 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k + 1, lt_of_le_of_lt ?_ hk⟩
  have hle : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) := by
    have hnat : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat
  exact one_div_le_one_div_of_le (by positivity) hle
