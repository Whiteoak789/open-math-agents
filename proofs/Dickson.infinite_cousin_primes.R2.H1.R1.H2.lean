import OMAReductions.R_Dickson_infinite_cousin_primes_R2_H1_R1

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R2_H1_R1.H2 := by
  intro f hf N
  exact lt_of_lt_of_le (Nat.lt_succ_self N) (hf.id_le (N + 1))
