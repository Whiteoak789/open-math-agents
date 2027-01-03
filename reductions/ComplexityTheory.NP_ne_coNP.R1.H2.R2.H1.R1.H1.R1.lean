import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R1

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R1_H1_R1

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∀ N : ℕ, ∃ a, N ≤ a.length ∧ L a = true) ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ∀ F, system F → ∃ G, system G ∧
      ∀ d : ℕ, ∃ w, ∀ v, F v = G w → (d + 1) * (w.length + 1) ^ (d + 1) < v.length

def H2 : Prop :=
  ∀ d n : ℕ, d * (n + 1) ^ d ≤ (d + 1) * (n + 1) ^ (d + 1)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨L, hcoNP, hinf, hsys⟩ h2
  refine ⟨L, hcoNP, hinf, fun F hF => ?_⟩
  obtain ⟨G, hG, hlb⟩ := hsys F hF
  refine ⟨G, hG, fun d => ?_⟩
  obtain ⟨w, hw⟩ := hlb d
  exact ⟨w, fun v hv => lt_of_le_of_lt (h2 d w.length) (hw v hv)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R1_H1_R1
