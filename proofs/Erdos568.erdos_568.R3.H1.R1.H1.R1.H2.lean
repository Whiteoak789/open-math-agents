import OMAReductions.R_Erdos568_erdos_568_R3_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R3_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos568_erdos_568_R3_H1_R1_H1_R1.H2
  intro V _ G hne _ _ a
  refine ⟨0, fun p U W _ _ H R _ _ _ _ hnot => ?_⟩
  exfalso
  apply hnot
  haveI : IsEmpty V := not_nonempty_iff.mp hne
  exact ⟨⟨{ toFun := isEmptyElim, map_rel' := fun {v} => isEmptyElim v }, Function.injective_of_subsingleton _⟩⟩
