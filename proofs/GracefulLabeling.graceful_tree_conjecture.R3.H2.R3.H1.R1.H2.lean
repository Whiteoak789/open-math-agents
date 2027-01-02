import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3_H1_R1.H2 := by
  unfold OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3_H1_R1.H2
  intro W _ _ S _ p u h
  exact (h ⟨p⟩).elim
