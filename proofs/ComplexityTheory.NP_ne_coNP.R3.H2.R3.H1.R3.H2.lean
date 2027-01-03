import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3_H1_R3

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3_H1_R3.H2 := by
  intro R0 x
  constructor
  · rintro hall ⟨w, hwlen, hwt⟩
    have hwf := hall w hwlen
    rw [hwt] at hwf
    exact Bool.noConfusion hwf
  · intro hne w hwlen
    cases h : R0 (x, w)
    · rfl
    · exact absurd ⟨w, hwlen, h⟩ hne
