import OMAReductions.R_oeis_a047949_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Split the equidistant-prime tail n > 50000 by parity of n. -/

namespace OMA.R_oeis_a047949_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Even n > 50000. -/
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

/-- Odd n > 50000. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Odd n → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem main : H1 → H2 → OMA.R_oeis_a047949_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hgt hev
  · exact h2 n hgt hodd

end OMA.R_oeis_a047949_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
