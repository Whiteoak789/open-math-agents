import OMAReductions.R_oeis_a396603_R2

/-! Separate the base prefix index i = 1 from higher prefix indices i >= 2. -/

namespace OMA.R_oeis_a396603_R2_H2_R1

open OMA.S_oeis_a396603

/-- Base case i = 1. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 → (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ (T : Finset ℕ), 2 < T.card →
    1 ∉ T → 2 ∈ T → (∃ n, ∀ r ∈ T, OneAt 0 (a n) r) →
    ∃ m, ∀ r ∈ insert 1 (T.erase 2), OneAt 0 (a m) r

/-- Higher cases i >= 2. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 → (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ (T : Finset ℕ) (i j : ℕ), 2 ≤ i → 2*i < T.card →
    (∀ b, 0 < b → b < i → b ∈ T) → (∀ b, i ≤ b → b < j → b ∉ T) →
    j ∈ T → i+1 = j → (∃ n, ∀ r ∈ T, OneAt 0 (a n) r) →
    ∃ m, ∀ r ∈ insert (j-1) (T.erase j), OneAt 0 (a m) r

theorem main : H1 → H2 → OMA.R_oeis_a396603_R2.H2 := by
  intro h1 h2 a ha0 hmin T i j hi hcard hpre hgap hj hij hwit
  by_cases hi1 : i = 1
  · subst hi1
    have hj2 : j = 2 := by omega
    subst hj2
    exact h1 a ha0 hmin T hcard (hgap 1 le_rfl (by omega)) hj hwit
  · exact h2 a ha0 hmin T i j (by omega) hcard hpre hgap hj hij hwit

end OMA.R_oeis_a396603_R2_H2_R1
