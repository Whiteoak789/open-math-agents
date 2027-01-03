import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R2

open ComplexityTheory

def H1 : Prop :=
  ∃ M : DecisionProblem, M ∈ coNP ∧
    ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R → ∀ N : ℕ,
      ∃ x : List Bool, N ≤ x.length ∧
        ((M x = true ∧ ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) ≠ true) ∨
         (M x = false ∧ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true))

def H2 : Prop :=
  ∀ (b : Bool) (Q : Prop), ((b = true ∧ ¬ Q) ∨ (b = false ∧ Q)) → ¬ ((b = true) ↔ Q)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2.H1 := by
  rintro ⟨M, hco, hhard⟩ h2
  refine ⟨M, hco, fun p R hR N => ?_⟩
  obtain ⟨x, hxlen, hdic⟩ := hhard p R hR N
  refine ⟨x, hxlen, h2 (M x) _ ?_⟩
  rcases hdic with ⟨ht, hno⟩ | ⟨hf, hw⟩
  · exact Or.inl ⟨ht, fun ⟨w, hlen, hRw⟩ => hno w hlen hRw⟩
  · exact Or.inr ⟨hf, hw⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R2
