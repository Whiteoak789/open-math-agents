import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3_H1_R3

theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3_H1_R3.H2 := by
  intro x y hx
  exact Real.rpow_nonneg (by linarith) y
