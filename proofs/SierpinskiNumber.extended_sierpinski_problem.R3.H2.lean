import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R3

/-! Selfridge's covering-set theorem supplies the smaller Sierpiński number. -/

-- Target: SierpinskiNumber.extended_sierpinski_problem.R3.H2
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/441689
-- Credit: @Zauberio, Formal Conjectures Authors, Gemini Neon (student proof).

theorem OMA.solution : OMA.R_SierpinskiNumber_extended_sierpinski_problem_R3.H2 := by
  exact ⟨SierpinskiNumber.selfridge_78557, by decide⟩
