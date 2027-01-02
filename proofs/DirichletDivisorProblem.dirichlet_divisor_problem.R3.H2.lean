import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3

/-! Select a unit-fraction exponent below the requested positive error. -/

-- Target: DirichletDivisorProblem.dirichlet_divisor_problem.R3.H2
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/441026
-- Credit: @Zauberio, Formal Conjectures Authors, Gemini Neon (student proof).

open Filter Asymptotics

theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3.H2 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k, ?_⟩
  have h_inv : 1 / ((k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hk' : 1 / ε < (k : ℝ) + 1 := by linarith
    have hk'' : 1 < ε * ((k : ℝ) + 1) := by
      calc
        (1 : ℝ) = ε * (1 / ε) := by field_simp
        _ < ε * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hk' hε
    linarith
  have h_exp : (1 : ℝ) / 4 + 1 / ((k : ℝ) + 1) ≤ (1 : ℝ) / 4 + ε := by linarith
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact Real.rpow_le_rpow_of_exponent_le hx h_exp
