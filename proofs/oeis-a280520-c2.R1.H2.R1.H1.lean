import OMAReductions.R_oeis_a280520_c2_R1_H2_R1

-- Credit: @vavo


theorem OMA.solution : OMA.R_oeis_a280520_c2_R1_H2_R1.H1 := by
  intro n _ lo hi jump
  have steady : ∀ i : Fin 7, ⌊harmonic (4 + i.val)⌋ = (2 : ℤ) := by
    decide +kernel
  have left := steady ⟨n-4, by omega⟩
  have right := steady ⟨n+1-4, by omega⟩
  change ⌊harmonic (4 + (n-4))⌋ = (2 : ℤ) at left
  change ⌊harmonic (4 + (n+1-4))⌋ = (2 : ℤ) at right
  rw [show 4 + (n-4) = n by omega] at left
  rw [show 4 + (n+1-4) = n+1 by omega] at right
  omega
