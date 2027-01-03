import OMAReductions.R_Green45_green_45_R2

theorem OMA.solution : OMA.R_Green45_green_45_R2.H2 := by
  intro p r m hr hm
  change r % p = m % p
  rw [Nat.mod_eq_of_lt hr, hm]
