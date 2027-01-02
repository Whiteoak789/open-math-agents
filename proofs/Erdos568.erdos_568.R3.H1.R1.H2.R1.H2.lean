import OMAReductions.R_Erdos568_erdos_568_R3_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R3_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos568_erdos_568_R3_H1_R1_H2_R1.H2
  intro V _ G hne hcard
  haveI : IsEmpty V := not_nonempty_iff.mp hne
  have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
  omega
