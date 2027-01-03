import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3_H1_R1

theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3_H1_R1.H2 := by
  intro x y hx
  exact Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) y)
