import OMAReductions.R_ClassNumberProblem_class_number_problem_R3

theorem OMA.solution : OMA.R_ClassNumberProblem_class_number_problem_R3.H2 := by
  intro f hf
  exact Set.infinite_range_of_injective (Nat.cast_injective.comp hf.injective)
