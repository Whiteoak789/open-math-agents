import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R2

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧ (∀ N : ℕ, ∃ x, N ≤ x.length ∧ L x = true) ∧
    ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R →
      ∃ x : List Bool,
        ¬ (((!L x) = true) ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)

def H2 : Prop :=
  ∀ M : DecisionProblem,
    (∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R →
      ∃ x : List Bool,
        ¬ ((M x = true) ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)) →
    M ∉ NP

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3.H1 := by
  rintro ⟨L, hNP, hinf, href⟩ h2
  exact ⟨L, hNP, hinf, h2 (fun x => !L x) href⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R2
