import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R3_H1_R1

theorem OMA.solution : OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3_H1_R1.H2 := by
  intro P h
  exact Filter.eventually_atTop.mpr h
