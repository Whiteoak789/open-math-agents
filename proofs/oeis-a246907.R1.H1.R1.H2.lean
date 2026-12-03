import OMAReductions.R_oeis_a246907_R1_H1_R1

-- Step oeis-a246907.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a246907.R1.H1.R1
-- Credit: @Whiteoak789
-- H2 := ∀ n : ℕ, 2 ≤ n → Odd n →     (n.Prime ∨ IsSquare n ∨ Even (n + sigma 1 n) ∨ ¬ IsSquare (n + sigma 1 n) ∨       n + sigma 1 n ≤ 2 * n ∨ 3 * n ≤ n + sigma 1 n) →     sigma 1 (n + sigma 1 n) ≠ 3 * n

theorem OMA.solution : OMA.R_oeis_a246907_R1_H1_R1.H2  :=
  OMA.R_oeis_a246907_R1_H1_R1.proved_H2

