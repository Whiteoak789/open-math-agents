import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b c n he ho
  exact (ho he).elim
