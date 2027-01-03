import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R3

open ComplexityTheory

def H1 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ L [] = true ∧
    let system := fun F : List Bool → List Bool =>
      IsPolyTime F ∧ ∀ x, L x = true ↔ ∃ v, F v = x
    ∀ F, system F → ∃ G, system G ∧
      ∀ c k : ℕ, ∃ w, ∀ v, F v = G w → c * (w.length + 1) ^ k < v.length

def H2 : Prop :=
  ∀ s : Polynomial ℕ, ∃ c k : ℕ, ∀ n : ℕ, s.eval (n + 1) ≤ c * (n + 1) ^ k

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3.H1 := by
  rintro ⟨L, hcoNP, hnil, hsys⟩ h2
  refine ⟨L, hcoNP, hnil, ?_⟩
  dsimp only
  rintro ⟨F, hF, hopt⟩
  obtain ⟨G, hG, hlb⟩ := hsys F hF
  obtain ⟨s, hs⟩ := hopt G hG
  obtain ⟨c, k, hck⟩ := h2 s
  obtain ⟨w, hw⟩ := hlb c k
  obtain ⟨v, hFv, hvlen⟩ := hs w
  have hlt := hw v hFv
  have hle := hck w.length
  omega

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R3
