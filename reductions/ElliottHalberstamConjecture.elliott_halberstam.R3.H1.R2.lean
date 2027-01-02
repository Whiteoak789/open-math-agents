import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R3

namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R2

open ElliottHalberstamConjecture

def H1 : Prop :=
  ∀ (θ : ℝ), 1 / 2 ≤ θ → θ < 1 → ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ (C : ℝ) * (x : ℝ) / Real.log (x : ℝ) ^ k

def H2 : Prop :=
  (∀ C : ℕ, 1 ≤ C → (0 : ℝ) < (C : ℝ)) ∧
  (∀ (x k : ℕ), Real.log (x : ℝ) ^ (k : ℝ) = Real.log (x : ℝ) ^ k)

theorem main : H1 → H2 → OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3.H1 := by
  rintro h1 ⟨hCpos, hrpow⟩ θ hlo hhi k hk
  obtain ⟨C, hC1, hbound⟩ := h1 θ hlo hhi k hk
  refine ⟨(C : ℝ), hCpos C hC1, fun x hx => ?_⟩
  rw [hrpow x k]
  exact hbound x hx

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R2
