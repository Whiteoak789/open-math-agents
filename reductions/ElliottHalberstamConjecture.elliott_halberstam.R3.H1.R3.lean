import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R3

namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R3

open ElliottHalberstamConjecture

def H1 : Prop :=
  ∀ (θ : ℝ), 1 / 2 ≤ θ → θ < 1 → ∀ k : ℕ, 1 ≤ k →
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q) * Real.log (x : ℝ) ^ k ≤ C * (x : ℝ)

def H2 : Prop :=
  ∀ (x k : ℕ), 2 < x →
    Real.log (x : ℝ) ^ (k : ℝ) = Real.log (x : ℝ) ^ k ∧ 0 < Real.log (x : ℝ) ^ k

theorem main : H1 → H2 → OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3.H1 := by
  intro h1 h2 θ hlo hhi k hk
  obtain ⟨C, hCpos, hbound⟩ := h1 θ hlo hhi k hk
  refine ⟨C, hCpos, fun x hx => ?_⟩
  obtain ⟨heq, hpos⟩ := h2 x k hx
  rw [heq, le_div_iff₀ hpos]
  exact hbound x hx

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R3
