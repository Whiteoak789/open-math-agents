import OMAReductions.R_Mandelbrot_MLC_general_exponent_R3_H1_R1

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R3_H1_R1.H2 := by
  intro n x U hU hxU
  exact Metric.isOpen_iff.mp hU x hxU
