import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R2

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R2_H1_R3

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∀ N : ℕ, ∃ a, N ≤ a.length ∧ L a = true) ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ∀ F, system F → ∃ G, system G ∧
      ∀ d : ℕ, ∃ w, ∀ v, F v = G w → (w.length + 2) ^ (2 * d) < v.length

def H2 : Prop :=
  ∀ d n : ℕ, (n + 2) ^ d ≤ (n + 2) ^ (2 * d)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R2.H1 := by
  rintro ⟨L, hcoNP, hinf, hsys⟩ h2
  refine ⟨L, hcoNP, hinf, fun F hF => ?_⟩
  obtain ⟨G, hG, hlb⟩ := hsys F hF
  refine ⟨G, hG, fun d => ?_⟩
  obtain ⟨w, hw⟩ := hlb d
  exact ⟨w, fun v hv => lt_of_le_of_lt (h2 d w.length) (hw v hv)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R2_H1_R3
