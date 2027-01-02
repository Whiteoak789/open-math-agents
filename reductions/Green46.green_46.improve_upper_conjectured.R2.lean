import FormalConjectures.GreensOpenProblems.«46»

namespace OMA.R_Green46_green_46_improve_upper_conjectured_R2

def H1 : Prop :=
  ∃ o : ℕ → ℝ,
    (∀ ε > 0, ∃ N : ℕ, ∀ x ≥ N, |o x| ≤ ε) ∧
    ∃ C : ℝ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ x ≥ N₀,
      Green46.maxY x ≤ C * (x : ℝ) ^ (1 + o x)

def H2 : Prop :=
  ∀ (x : ℕ) (y : ℝ), 1 ≤ x → 0 ≤ Green46.maxY x ∧ 0 ≤ (x : ℝ) ^ y

theorem main : H1 → H2 → type_of% @Green46.green_46.improve_upper_conjectured := by
  intro ⟨o, ho, C, N₀, hN₀, hY⟩ h2
  refine ⟨o, Asymptotics.isLittleO_iff.mpr fun ε hε => ?_, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
  · obtain ⟨N, hN⟩ := ho ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun x hx => ?_⟩
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using hN x hx
  · refine Filter.eventually_atTop.mpr ⟨N₀, fun x hx => ?_⟩
    obtain ⟨h1, h2'⟩ := h2 x (1 + o x) (le_trans hN₀ hx)
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2']
    exact hY x hx

end OMA.R_Green46_green_46_improve_upper_conjectured_R2
