import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R3_H1_R2

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_R3_H1_R2.H2 := by
  intro c seq hrate
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K + 1, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have h1 : (K : ℝ) + 1 ≤ (2 : ℝ) ^ (K + 1) := by
    have hnat : K + 1 ≤ 2 ^ (K + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat
  have h2 : (2 : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hk
  have hle : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (h1.trans h2)
  exact lt_of_le_of_lt ((hrate k).trans hle) hK
