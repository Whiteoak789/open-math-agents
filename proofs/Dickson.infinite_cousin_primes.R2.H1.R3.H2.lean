import OMAReductions.R_Dickson_infinite_cousin_primes_R2_H1_R3

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3.H2 := by
  intro S hS N
  exact hS.exists_gt N
