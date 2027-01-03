import OMAReductions.R_oeis_a383243_R1

theorem OMA.solution : OMA.R_oeis_a383243_R1.H2 := by
  intro y hy
  have hp : Nat.Prime 17 := by norm_num
  have hsq : IsSquare (17 : ℚ) := ⟨y, by rw [← pow_two]; exact hy.symm⟩
  exact hp.prime.not_isSquare (Rat.isSquare_natCast_iff.mp hsq)
