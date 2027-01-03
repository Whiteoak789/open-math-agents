import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R2

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R2.H2 := by
  intro b Q h hiff
  rcases h with ⟨rfl, hnq⟩ | ⟨rfl, hq⟩
  · exact hnq (hiff.mp rfl)
  · exact Bool.false_ne_true (hiff.mpr hq)
