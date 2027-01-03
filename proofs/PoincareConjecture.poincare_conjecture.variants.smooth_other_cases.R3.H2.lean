import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3.H2 := by
  intro n hn hexcl
  unfold PoincareConjecture.SmoothTrueValues at hexcl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hexcl
  omega
