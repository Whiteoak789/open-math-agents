import OMAReductions.R_Mandelbrot_MLC_general_exponent_R3_H1_R2

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R3_H1_R2.H2 := by
  intro n x U hU hxU
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hrpos
  exact ⟨k, (Metric.ball_subset_ball (le_of_lt hk)).trans hrsub⟩
