import OMAReductions.R_Green50_green_50_R3

theorem OMA.solution : OMA.R_Green50_green_50_R3.H2 := by
  intro C hC
  exact_mod_cast (by omega : 0 < C)
