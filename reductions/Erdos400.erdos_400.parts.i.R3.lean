import FormalConjectures.ErdosProblems.«400»

namespace OMA.R_Erdos400_erdos_400_parts_i_R3

def H1 : Prop :=
  ∀ k ≥ 2, ∃ c : ℝ, ∀ m : ℕ, ∃ X : ℕ, 2 ≤ X ∧ ∀ x ≥ X,
    |(∑ n ∈ Finset.Icc 1 x, (Erdos400.g k n : ℝ)) - c * (x : ℝ) * Real.log x| ≤
      (1 / ((m : ℝ) + 1)) * (|c| * ((x : ℝ) * Real.log x))

def H2 : Prop :=
  ∀ x : ℕ, 2 ≤ x → 0 ≤ (x : ℝ) * Real.log (x : ℝ)

theorem main : H1 → H2 → type_of% @Erdos400.erdos_400.parts.i := by
  intro h1 h2 k hk
  obtain ⟨c, hc⟩ := h1 k hk
  refine ⟨c, ?_⟩
  change (fun x : ℕ ↦ (∑ n ∈ Finset.Icc 1 x, (Erdos400.g k n : ℝ)) - c * (x : ℝ) * Real.log x)
    =o[Filter.atTop] (fun x : ℕ ↦ c * (x : ℝ) * Real.log x)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨X, hX2, hX⟩ := hc m
  refine Filter.eventually_atTop.mpr ⟨X, fun x hx => ?_⟩
  have hnn := h2 x (le_trans hX2 hx)
  have hnorm : ‖c * (x : ℝ) * Real.log x‖ = |c| * ((x : ℝ) * Real.log x) := by
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hnn]
  rw [Real.norm_eq_abs, hnorm]
  exact le_trans (hX x hx) (mul_le_mul_of_nonneg_right (le_of_lt hm) (mul_nonneg (abs_nonneg c) hnn))

end OMA.R_Erdos400_erdos_400_parts_i_R3
