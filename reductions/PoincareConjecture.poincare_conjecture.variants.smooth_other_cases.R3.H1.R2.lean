import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3_H1_R2

open PoincareConjecture

def H1 : Prop :=
  (∀ n : ℕ, 7 ≤ n → n ≤ 60 → n ≠ 12 → n ≠ 56 → ¬ SmoothConjectureFor.{0} n) ∧
  (∀ n : ℕ, 62 ≤ n → ¬ SmoothConjectureFor.{0} n)

def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≠ 12 → n ≠ 56 → n ≠ 61 →
    (7 ≤ n ∧ n ≤ 60 ∧ n ≠ 12 ∧ n ≠ 56) ∨ 62 ≤ n

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3.H1 := by
  rintro ⟨hfin, hasym⟩ h2 n h7 h12 h56 h61
  rcases h2 n h7 h12 h56 h61 with ⟨a, b, c, d⟩ | h62
  · exact hfin n a b c d
  · exact hasym n h62

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3_H1_R2
