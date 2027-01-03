import OMAReductions.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Split the progression-prime tail n > 50000 by parity of n. -/

namespace OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Even n > 50000 (where n * k + 1 is always odd). -/
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

/-- Odd n > 50000 (where k must be even for n * k + 1 to be odd). -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Odd n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hgt hev
  · exact h2 n hgt hodd

end OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
