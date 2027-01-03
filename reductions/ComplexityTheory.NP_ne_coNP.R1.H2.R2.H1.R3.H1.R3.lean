import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R3

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R3_H1_R3

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∀ N : ℕ, ∃ a, N ≤ a.length ∧ L a = true) ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ∀ F, system F → ∃ G, system G ∧
      ∀ c k : ℕ, ∃ w, ∀ v, F v = G w → (2 * c) * (w.length + 1) ^ (k + 1) < v.length

def H2 : Prop :=
  ∀ c k n : ℕ, (2 * c) * (n + 1) ^ k ≤ (2 * c) * (n + 1) ^ (k + 1)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R3.H1 := by
  rintro ⟨L, hcoNP, hinf, hsys⟩ h2
  refine ⟨L, hcoNP, hinf, fun F hF => ?_⟩
  obtain ⟨G, hG, hlb⟩ := hsys F hF
  refine ⟨G, hG, fun c k => ?_⟩
  obtain ⟨w, hw⟩ := hlb c k
  exact ⟨w, fun v hv => lt_of_le_of_lt (h2 c k w.length) (hw v hv)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R3_H1_R3
