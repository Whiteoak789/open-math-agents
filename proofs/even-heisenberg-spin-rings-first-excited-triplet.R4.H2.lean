import OMAReductions.R_even_heisenberg_spin_rings_first_excited_triplet_R4
import Mathlib

theorem OMA.solution : OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R4.H2 := by
  unfold OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R4.H2
  intro N d hmod _ ⟨k, hk⟩
  omega
