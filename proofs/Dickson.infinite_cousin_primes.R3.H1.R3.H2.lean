import OMAReductions.R_Dickson_infinite_cousin_primes_R3_H1_R3

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R3_H1_R3.H2 := by
  intro S hS
  refine hS.image ?_
  intro a _ b _ hab
  dsimp only at hab
  omega
