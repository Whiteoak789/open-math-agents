import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Kourovka_1_40_kourovka_1_40_R1_H2_R2_H2_R1.H2 := by
  intro G _ _ _ h
  exact absurd ⟨1⟩ h
