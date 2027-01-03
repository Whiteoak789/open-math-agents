import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R3

namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R1

open ElliottHalberstamConjecture

def H1 : Prop :=
  ∀ m : ℕ, ∀ k : ℕ, 1 ≤ k →
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 - 1 / ((m : ℝ) + 2))⌋₊, E x q ≤
        C * (x : ℝ) / Real.log (x : ℝ) ^ (k : ℝ)

def H2 : Prop :=
  (∀ x q : ℕ, 1 ≤ q → 0 ≤ E x q) ∧
  (∀ θ : ℝ, θ < 1 → ∃ m : ℕ, θ ≤ 1 - 1 / ((m : ℝ) + 2))

theorem main : H1 → H2 → OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3.H1 := by
  rintro h1 ⟨hEpos, hrat⟩ θ _ hθlt k hk
  obtain ⟨m, hm⟩ := hrat θ hθlt
  obtain ⟨C, hCpos, hbound⟩ := h1 m k hk
  refine ⟨C, hCpos, fun x hx => le_trans ?_ (hbound x hx)⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.Icc_subset_Icc_right
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) hm
  · intro q hq _
    exact hEpos x q (Finset.mem_Icc.mp hq).1

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R1
