import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R3

/-! The zero and identity weighing matrices in every order. -/

-- Target: WeighingMatrix.weighing_matrix_conjecture.R3.H2
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/441693
-- Credit: @Zauberio, Formal Conjectures Authors, Gemini Neon (student proof).

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R3.H2 := by
  intro m
  exact ⟨⟨0, WeighingMatrix.isWeighingMatrix_zero (4 * m)⟩,
    ⟨1, WeighingMatrix.isWeighingMatrix_one (4 * m)⟩⟩
