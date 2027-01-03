import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3_H1_R3

open PoincareConjecture

def H1 : Prop :=
  (∀ k : ℕ, k ≠ 27 → ¬ SmoothConjectureFor.{0} (2 * k + 7)) ∧
  (∀ k : ℕ, k ≠ 2 → k ≠ 24 → ¬ SmoothConjectureFor.{0} (2 * k + 8))

def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≠ 12 → n ≠ 56 → n ≠ 61 →
    (∃ k : ℕ, k ≠ 27 ∧ 2 * k + 7 = n) ∨
    (∃ k : ℕ, k ≠ 2 ∧ k ≠ 24 ∧ 2 * k + 8 = n)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3.H1 := by
  rintro ⟨hodd, heven⟩ h2 n h7 h12 h56 h61
  rcases h2 n h7 h12 h56 h61 with ⟨k, hk, rfl⟩ | ⟨k, h2k, h24k, rfl⟩
  · exact hodd k hk
  · exact heven k h2k h24k

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3_H1_R3
