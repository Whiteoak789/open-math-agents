import OMAReductions.R_SerreUniformity_serre_uniformity_R2
import Mathlib

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_R2.H1 := by
  unfold OMA.R_SerreUniformity_serre_uniformity_R2.H1
  rintro ⟨C, hC⟩
  refine ⟨max C 2, fun E _ hj p hp hgt => ?_⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  exact hC E hj p hp hodd (by omega)
