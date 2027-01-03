import OMAReductions.R_Dickson_infinite_safe_primes_R3_H1_R2

theorem OMA.solution : OMA.R_Dickson_infinite_safe_primes_R3_H1_R2.H2 := by
  intro S hS N
  exact hS.exists_gt N
