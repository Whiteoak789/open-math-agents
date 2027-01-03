import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R3

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ NP ∧
    (∃ f : ℕ → List Bool, StrictMono (fun i => (f i).length) ∧ ∀ i : ℕ, L (f i) = true) ∧
    L ∉ coNP

def H2 : Prop :=
  ∀ f : ℕ → List Bool, StrictMono (fun i => (f i).length) → ∀ N : ℕ, N ≤ (f N).length

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3.H1 := by
  rintro ⟨L, hNP, ⟨f, hmono, hL⟩, hnotco⟩ h2
  exact ⟨L, hNP, fun N => ⟨f N, h2 f hmono N, hL N⟩, hnotco⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R3
