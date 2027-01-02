import OMAReductions.R_oeis_a390352_c2_R1

/-! Separate the smallest odd multiplier q = 5 from odd multipliers q >= 7. -/

namespace OMA.R_oeis_a390352_c2_R1_H2_R1

/-- Base case q = 5. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ w Y : ℕ, N ≤ w → w^2 ≤ Y → 2^(w^4) ≤ Y^2 →
    ∀ A B T : Finset ℕ, A.card + B.card = 7 →
      (∀ i ∈ A, i < 30*w^2) → (∀ j ∈ B, j < 30*w^2) →
      (∀ x ∈ T, Y^2 ≤ x ∧ x < 2*Y^2 ∧
        (∀ i ∈ A, (x+i).Prime) ∧ (∀ j ∈ B, (5*x+j).Prime)) →
      T.card*w^27 ≤ Y^2

/-- Higher odd multipliers q >= 7. -/
def H2 : Prop :=
  ∀ q : ℕ, 7 ≤ q → Odd q → ∃ N : ℕ, ∀ w Y : ℕ, N ≤ w → w^2 ≤ Y → 2^(w^4) ≤ Y^2 →
    ∀ A B T : Finset ℕ, A.card + B.card = 7 →
      (∀ i ∈ A, i < 6*q*w^2) → (∀ j ∈ B, j < 6*q*w^2) →
      (∀ x ∈ T, Y^2 ≤ x ∧ x < 2*Y^2 ∧
        (∀ i ∈ A, (x+i).Prime) ∧ (∀ j ∈ B, (q*x+j).Prime)) →
      T.card*w^27 ≤ Y^2

theorem main : H1 → H2 → OMA.R_oeis_a390352_c2_R1.H2 := by
  intro h1 h2 q h5 hodd
  by_cases hq5 : q = 5
  · subst hq5; exact h1
  · have h7 : 7 ≤ q := by
      have := Nat.odd_iff.mp hodd
      omega
    exact h2 q h7 hodd

end OMA.R_oeis_a390352_c2_R1_H2_R1
