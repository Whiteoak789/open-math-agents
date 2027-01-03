import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R1

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R1.H2 := by
  intro P hall ⟨F, hPF, hopt⟩
  obtain ⟨G, hPG, hlb⟩ := hall F hPF
  obtain ⟨s, hs⟩ := hopt G hPG
  obtain ⟨w, hw⟩ := hlb s
  obtain ⟨v, hFv, hvlen⟩ := hs w
  exact absurd hvlen (not_le_of_gt (hw v hFv))
