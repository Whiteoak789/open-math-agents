import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R1

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∀ N : ℕ, ∃ a, N ≤ a.length ∧ L a = true) ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ∀ F, system F → ∃ G, system G ∧
      ∀ d : ℕ, ∃ w, ∀ v, F v = G w → d * (w.length + 1) ^ d < v.length

def H2 : Prop :=
  ∀ c k : ℕ, ∃ d : ℕ, ∀ n : ℕ, c * n ^ k + c ≤ d * (n + 1) ^ d

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2.H1 := by
  rintro ⟨L, hcoNP, hinf, hsys⟩ h2
  refine ⟨L, hcoNP, hinf, fun F hF => ?_⟩
  obtain ⟨G, hG, hlb⟩ := hsys F hF
  refine ⟨G, hG, fun c k => ?_⟩
  obtain ⟨d, hd⟩ := h2 c k
  obtain ⟨w, hw⟩ := hlb d
  exact ⟨w, fun v hv => lt_of_le_of_lt (hd w.length) (hw v hv)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R1
