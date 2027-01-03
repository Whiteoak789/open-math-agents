import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3_H1_R1

open PoincareConjecture

def H1 : Prop :=
  ∀ m : ℕ, m ≠ 5 → m ≠ 49 → m ≠ 54 → ¬ SmoothConjectureFor.{0} (m + 7)

def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≠ 12 → n ≠ 56 → n ≠ 61 →
    ∃ m : ℕ, m ≠ 5 ∧ m ≠ 49 ∧ m ≠ 54 ∧ m + 7 = n

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3.H1 := by
  intro h1 h2 n h7 h12 h56 h61
  obtain ⟨m, h5, h49, h54, rfl⟩ := h2 n h7 h12 h56 h61
  exact h1 m h5 h49 h54

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3_H1_R1
