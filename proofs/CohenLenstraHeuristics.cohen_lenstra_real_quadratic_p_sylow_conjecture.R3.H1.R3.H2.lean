import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3_H1_R3

theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3_H1_R3.H2 := by
  intro ε hε
  exact ⟨ε / 2, by linarith, by linarith⟩
