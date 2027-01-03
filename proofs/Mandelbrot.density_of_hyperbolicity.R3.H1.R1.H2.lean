import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R3_H1_R1

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_R3_H1_R1.H2 := by
  intro c seq hrate
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ k + 1))
  exact lt_of_le_of_lt ((hrate k).trans hle) hK
