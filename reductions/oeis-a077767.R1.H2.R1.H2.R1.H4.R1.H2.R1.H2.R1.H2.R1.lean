import OMAReductions.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-! Split the prime-between-squares tail n > 10000 by parity of n. -/

namespace OMA.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-- Even n > 10000. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- Odd n > 10000. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Odd n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hgt hev
  · exact h2 n hgt hodd

end OMA.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
