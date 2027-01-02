import FormalConjectures.ErdosProblems.«400»

namespace OMA.R_Erdos400_erdos_400_parts_i_R2

def H1 : Prop :=
  ∀ k ≥ 2, ∃ c : ℝ, ∀ ε > 0, ∃ X : ℕ, 2 ≤ X ∧ ∀ x ≥ X,
    |(∑ n ∈ Finset.Icc 1 x, (Erdos400.g k n : ℝ)) - c * (x : ℝ) * Real.log x| ≤
      ε * (|c| * ((x : ℝ) * Real.log x))

def H2 : Prop :=
  ∀ (c : ℝ) (x : ℕ), 2 ≤ x → ‖c * (x : ℝ) * Real.log x‖ = |c| * ((x : ℝ) * Real.log x)

theorem main : H1 → H2 → type_of% @Erdos400.erdos_400.parts.i := by
  intro h1 h2 k hk
  obtain ⟨c, hc⟩ := h1 k hk
  refine ⟨c, ?_⟩
  change (fun x : ℕ ↦ (∑ n ∈ Finset.Icc 1 x, (Erdos400.g k n : ℝ)) - c * (x : ℝ) * Real.log x)
    =o[Filter.atTop] (fun x : ℕ ↦ c * (x : ℝ) * Real.log x)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨X, hX2, hX⟩ := hc ε hε
  refine Filter.eventually_atTop.mpr ⟨X, fun x hx => ?_⟩
  rw [Real.norm_eq_abs, h2 c x (le_trans hX2 hx)]
  exact hX x hx

end OMA.R_Erdos400_erdos_400_parts_i_R2
