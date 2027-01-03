import OMAReductions.R_Erdos679_erdos_679_parts_i_R2

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R2.H2 := by
  intro P hP
  exact Filter.frequently_atTop.mpr hP
