import OMAReductions.R_Mandelbrot_MLC_general_exponent_R3_H1_R3

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R3_H1_R3.H2 := by
  intro n x V hxV hpre
  exact ⟨⟨x, hxV⟩, hpre⟩
