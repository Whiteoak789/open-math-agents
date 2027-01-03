import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R2

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ L [] = true ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ∀ F, system F → ∃ G, system G ∧
      ∀ d : ℕ, ∃ w, ∀ v, F v = G w → (w.length + 2) ^ d < v.length

def H2 : Prop :=
  ∀ s : Polynomial ℕ, ∃ d : ℕ, ∀ n : ℕ, s.eval (n + 1) ≤ (n + 2) ^ d

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3.H1 := by
  rintro ⟨L, hcoNP, hnil, hsys⟩ h2
  refine ⟨L, hcoNP, hnil, ?_⟩
  dsimp only
  rintro ⟨F, hF, hopt⟩
  obtain ⟨G, hG, hlb⟩ := hsys F hF
  obtain ⟨s, hs⟩ := hopt G hG
  obtain ⟨d, hd⟩ := h2 s
  obtain ⟨w, hw⟩ := hlb d
  obtain ⟨v, hFv, hvlen⟩ := hs w
  have hlt := hw v hFv
  have hle := hd w.length
  omega

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R2
