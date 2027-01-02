import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x y _ h2 h3 h4
  have h5 := Nat.pow_le_pow_left h3 2
  omega
