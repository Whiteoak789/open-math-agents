import OMAReductions.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-! Split the prime-between-squares tail m > 10000 by parity of m. -/

namespace OMA.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-- Even m > 10000. -/
def H1 : Prop :=
  ∀ m : ℕ, 10000 < m → Even m → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- Odd m > 10000. -/
def H2 : Prop :=
  ∀ m : ℕ, 10000 < m → Odd m → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hgt
  rcases Nat.even_or_odd m with hev | hodd
  · exact h1 m hgt hev
  · exact h2 m hgt hodd

end OMA.R_oeis_a191858_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
