import OMAReductions.R_oeis_a230194_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a230194.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a230194.R1.H2.R1.H2.R1.H2.R1
-- Credit: @kkvirani
-- H1 := ∀ n : ℕ, 5 < n → n ≤ 305 → 1005 < n → 3150 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧ (6 * (x + y) + 5).Prime ∧ (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧ (6 * z + 5).Prime

theorem OMA.solution : OMA.R_oeis_a230194_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a230194_R1_H2_R1_H2_R1_H2_R1.H1
  intros
  omega

