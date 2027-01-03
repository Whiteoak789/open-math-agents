import OMAReductions.R_Dickson_infinite_cousin_primes_R3_H1_R2

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R3_H1_R2.H2 := by
  intro f hf
  exact Set.infinite_range_of_injective hf.injective
