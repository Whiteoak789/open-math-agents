import OMAReductions.R_oeis_a244264_R1_H1_R1

/-! Separate the single-prime block case b = 1 from longer blocks b >= 2. -/

namespace OMA.R_oeis_a244264_R1_H1_R1_H2_R1

open Finset

/-- Base case b = 1. -/
def H1 : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ C : ℕ, Odd C →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i < N, ¬ p ∣ C*(2*t+1)+2^(i+1)) →
    ∃ t : ℕ, ((range N).filter fun i => ¬ (C*(2*t+1)+2^(i+1)).Prime).card < N

/-- Longer block lengths b >= 2. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ N : ℕ, 0 < N ∧ ∀ C : ℕ, Odd C →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i < b*N, ¬ p ∣ C*(2*t+1)+2^(i+1)) →
    ∃ t : ℕ, ((range (b*N)).filter fun i => ¬ (C*(2*t+1)+2^(i+1)).Prime).card < N

theorem main : H1 → H2 → OMA.R_oeis_a244264_R1_H1_R1.H2 := by
  intro h1 h2 b hb
  by_cases hb1 : b = 1
  · subst hb1; simpa [H1] using h1
  · exact h2 b (by omega)

end OMA.R_oeis_a244264_R1_H1_R1_H2_R1
