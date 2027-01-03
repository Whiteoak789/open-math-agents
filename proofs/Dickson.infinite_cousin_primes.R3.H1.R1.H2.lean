import OMAReductions.R_Dickson_infinite_cousin_primes_R3_H1_R1

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R3_H1_R1.H2 := by
  intro S hS
  exact Set.infinite_of_forall_exists_gt hS
