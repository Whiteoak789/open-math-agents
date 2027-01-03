import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R1

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R1_H1_R1

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ L [] = true ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ∀ F, system F → ∃ G, system G ∧
      ∀ d : ℕ, ∃ w, ∀ v, F v = G w → d * (w.length + 1) ^ d < v.length

def H2 : Prop :=
  ∀ s : Polynomial ℕ, ∃ d : ℕ, ∀ n : ℕ, s.eval (n + 1) ≤ d * (n + 1) ^ d

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R1.H1 := by
  rintro ⟨L, hcoNP, hnil, hsys⟩ h2
  refine ⟨L, hcoNP, hnil, fun F hF => ?_⟩
  obtain ⟨G, hG, hlb⟩ := hsys F hF
  refine ⟨G, hG, fun s => ?_⟩
  obtain ⟨d, hd⟩ := h2 s
  obtain ⟨w, hw⟩ := hlb d
  exact ⟨w, fun v hv => lt_of_le_of_lt (hd w.length) (hw v hv)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R1_H1_R1
