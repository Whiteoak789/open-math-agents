import OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
  intro a h1 h2
  rcases h2 with h | h | h | h | h | h | h
  all_goals subst h; omega
