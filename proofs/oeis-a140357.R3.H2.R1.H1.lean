import OMAReductions.R_oeis_a140357_R3_H2_R1

open OMA.S_oeis_a140357

theorem OMA.solution : OMA.R_oeis_a140357_R3_H2_R1.H1 := by
  intro x hxlo hxhi
  have hx : x = 1 := by omega
  subst hx
  exact ⟨0, rfl⟩
