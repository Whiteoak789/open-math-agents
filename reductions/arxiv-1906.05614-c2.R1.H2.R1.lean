import OMAReductions.R_arxiv_1906_05614_c2_R1

/-! Separate the three-color case (r = 1) from higher odd numbers of colors (r >= 3). -/

namespace OMA.R_arxiv_1906_05614_c2_R1_H2_R1

open OMA.S_arxiv_1906_05614_c2
open scoped BigOperators
open Filter

/-- Three-color asymmetric Rado case r = 1. -/
def H1 : Prop :=
  ∀ (rows cols : Fin 3 → ℕ) (A : ∀ i : Fin 3, Matrix (Fin (rows i)) (Fin (cols i)) ℤ),
    (∀ i, IsRadoMatrix (A i)) →
    (∀ i j, i ≤ j → density (A j) ≤ density (A i)) →
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ p : ℕ → Set.Icc (0 : ℝ) 1,
        let exponent := -(asymmetricDensity (A 0) (A 1))⁻¹
        let prob := fun n : ℕ => radoProbability A n (p n).val
        ((∀ᶠ (n : ℕ) in atTop, C * (n : ℝ) ^ exponent ≤ (p n).val) →
          Tendsto prob atTop (nhds 1)) ∧
        ((∀ᶠ (n : ℕ) in atTop, (p n).val ≤ c * (n : ℝ) ^ exponent) →
          Tendsto prob atTop (nhds 0))

/-- Higher odd color counts r >= 3. -/
def H2 : Prop :=
  ∀ (r : ℕ) (rows cols : Fin (r + 2) → ℕ) (A : ∀ i : Fin (r + 2), Matrix (Fin (rows i)) (Fin (cols i)) ℤ),
    r % 2 ≠ 0 → 3 ≤ r → (∀ i, IsRadoMatrix (A i)) →
    (∀ i j, i ≤ j → density (A j) ≤ density (A i)) →
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ p : ℕ → Set.Icc (0 : ℝ) 1,
        let exponent := -(asymmetricDensity (A 0) (A 1))⁻¹
        let prob := fun n : ℕ => radoProbability A n (p n).val
        ((∀ᶠ (n : ℕ) in atTop, C * (n : ℝ) ^ exponent ≤ (p n).val) →
          Tendsto prob atTop (nhds 1)) ∧
        ((∀ᶠ (n : ℕ) in atTop, (p n).val ≤ c * (n : ℝ) ^ exponent) →
          Tendsto prob atTop (nhds 0))

theorem main : H1 → H2 → OMA.R_arxiv_1906_05614_c2_R1.H2 := by
  intro h1 h2 r rows cols A hodd hrado hdens
  by_cases hr1 : r = 1
  · subst hr1; exact h1 rows cols A hrado hdens
  · exact h2 r rows cols A hodd (by omega) hrado hdens

end OMA.R_arxiv_1906_05614_c2_R1_H2_R1
