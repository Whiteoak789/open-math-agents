import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3_H1_R2

theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3_H1_R2.H2 := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m + 1, lt_of_le_of_lt ?_ hm⟩
  have hle : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (m + 1) := by
    have hnat : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat
  exact one_div_le_one_div_of_le (by positivity) hle
