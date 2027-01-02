import OMAReductions.R_mo_381214_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_381214_R1.H2 := by
  unfold OMA.R_mo_381214_R1.H2
  exact OMA.R_mo_381214_R1.exact_of_approximate
