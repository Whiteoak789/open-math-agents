import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R1

open ComplexityTheory

def H1 : Prop :=
  ∃ M : DecisionProblem, M ∈ coNP ∧
    ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R →
      ∃ f : ℕ → List Bool, StrictMono (fun i => (f i).length) ∧
        ∀ i : ℕ, ¬ ((M (f i) = true) ↔ ∃ w : List Bool, w.length ≤ p.eval (f i).length ∧ R (f i, w) = true)

def H2 : Prop :=
  ∀ f : ℕ → List Bool, StrictMono (fun i => (f i).length) → ∀ N : ℕ, N ≤ (f N).length

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2.H1 := by
  rintro ⟨M, hco, hseq⟩ h2
  refine ⟨M, hco, fun p R hR N => ?_⟩
  obtain ⟨f, hmono, hfail⟩ := hseq p R hR
  exact ⟨f N, h2 f hmono N, hfail N⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R1
