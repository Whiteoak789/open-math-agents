import OMAReductions.R_oeis_a338998_c2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a338998_c2_R1_H2_R1.H1 := by
  intro n y hp _ h2 hy
  rw [Nat.totient_prime hp]
  have hpos : 0 < n - 1 := by omega
  intro h
  have : y = 1 := by
    have : y * (n - 1) = 1 * (n - 1) := by simpa using h
    exact Nat.mul_right_cancel hpos this
  omega
