import OMAReductions.R_oeis_a032446_R1_H2_R1_H2_R1

-- Step oeis-a032446.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a032446.R1.H2.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x →     (∀ p ∈ ([5, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →     8 ∣ x → ¬ 5 ∣ x → ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

theorem OMA.solution : OMA.R_oeis_a032446_R1_H2_R1_H2_R1.H1  :=
  OMA.R_oeis_a032446_R1_H2_R1_H2_R1.H1_proof

