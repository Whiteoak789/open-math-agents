import OMAReductions.R_OeisA78680_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA78680_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA78680_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1.H2
  intro k h1 h2 h3
  rcases h3 with h4 | h4
  · subst h4
    omega
  · subst h4
    omega
