import OMAReductions.R_Erdos51_erdos_51_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos51.erdos_51.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos51.erdos_51.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos51_erdos_51_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped Nat
open OMA.R_Erdos51_erdos_51_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (B : ℕ), B % 2 = 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → ∃ n : ℕ, 0 < n ∧
    ∀ (S : Finset ℕ) (b : ℕ), (∀ p ∈ S, Nat.Prime p) →
      b.primeFactors ⊆ S → φ n = b * ∏ p ∈ S, (p - 1) →
      (B : ℚ) ≤ ∑ p ∈ S, (1 : ℚ) / (p - 1 : ℕ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (B : ℕ), B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → B % 2 ≠ 0 → ∃ n : ℕ, 0 < n ∧
    ∀ (S : Finset ℕ) (b : ℕ), (∀ p ∈ S, Nat.Prime p) →
      b.primeFactors ⊆ S → φ n = b * ∏ p ∈ S, (p - 1) →
      (B : ℚ) ≤ ∑ p ∈ S, (1 : ℚ) / (p - 1 : ℕ)

theorem main : H1 → H2 →
    OMA.R_Erdos51_erdos_51_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B
  by_cases hc : B % 2 = 0
  · exact @h1 B hc
  · exact @h2 B hc

end OMA.R_Erdos51_erdos_51_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
