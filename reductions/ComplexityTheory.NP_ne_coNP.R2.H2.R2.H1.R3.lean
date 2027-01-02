import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R3

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R → ∀ N : ℕ,
      ∃ x : List Bool, N ≤ x.length ∧
        ¬ ((L x = false) ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)

def H2 : Prop :=
  ∀ L : DecisionProblem, L ∈ NP →
    (fun x => !L x) ∈ coNP ∧ ∀ x, ((!L x) = true ↔ L x = false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2.H1 := by
  rintro ⟨L, hNP, hhard⟩ h2
  obtain ⟨hco, hiff⟩ := h2 L hNP
  refine ⟨fun x => !L x, hco, fun p R hR N => ?_⟩
  obtain ⟨x, hxlen, hx⟩ := hhard p R hR N
  exact ⟨x, hxlen, fun h => hx ((hiff x).symm.trans h)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R3
