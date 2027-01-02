import OMAReductions.R_TuzaConjecture_tuza_conjecture_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R2_H2_R1_H2_R1.H2 := by
  unfold OMA.R_TuzaConjecture_tuza_conjecture_R2_H2_R1_H2_R1.H2
  intro V _ J a _ hne
  exact False.elim (hne ⟨a⟩)
