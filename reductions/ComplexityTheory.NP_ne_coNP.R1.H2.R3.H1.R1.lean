import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R1

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ L [] = true ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ∀ F, system F → ∃ G, system G ∧
      ∀ s : Polynomial ℕ, ∃ w, ∀ v, F v = G w → s.eval (w.length + 1) < v.length

def H2 : Prop :=
  ∀ (P : (List Bool → List Bool) → Prop),
    (∀ F, P F → ∃ G, P G ∧
      ∀ s : Polynomial ℕ, ∃ w, ∀ v, F v = G w → s.eval (w.length + 1) < v.length) →
    ¬ ∃ F, P F ∧ ∀ G, P G →
      ∃ s : Polynomial ℕ, ∀ w, ∃ v, F v = G w ∧ v.length ≤ s.eval (w.length + 1)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3.H1 := by
  rintro ⟨L, hcoNP, hnil, hsys⟩ h2
  exact ⟨L, hcoNP, hnil, h2 _ hsys⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R1
