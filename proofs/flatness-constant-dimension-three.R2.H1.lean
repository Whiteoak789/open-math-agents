import OMAReductions.R_flatness_constant_dimension_three_R2
import Mathlib

-- Target step: flatness-constant-dimension-three.R2.H1
-- Reuses finite_contacts, the proof of H1 already given in the imported reduction file (credit: @rautej1).
theorem OMA.solution : OMA.R_flatness_constant_dimension_three_R2.H1 :=
  OMA.R_flatness_constant_dimension_three_R2.finite_contacts
