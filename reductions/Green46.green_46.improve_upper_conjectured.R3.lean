import FormalConjectures.GreensOpenProblems.«46»

namespace OMA.R_Green46_green_46_improve_upper_conjectured_R3

def H1 : Prop :=
  ∃ o : ℕ → ℝ,
    (∀ m : ℕ, ∃ N : ℕ, ∀ x ≥ N, |o x| ≤ 1 / ((m : ℝ) + 1)) ∧
    ∃ C : ℝ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ x ≥ N₀,
      Green46.maxY x ≤ C * (x : ℝ) ^ (1 + o x)

def H2 : Prop :=
  ∀ (x : ℕ) (y : ℝ), 1 ≤ x → ‖Green46.maxY x‖ = Green46.maxY x ∧ ‖(x : ℝ) ^ y‖ = (x : ℝ) ^ y

theorem main : H1 → H2 → type_of% @Green46.green_46.improve_upper_conjectured := by
  intro ⟨o, ho, C, N₀, hN₀, hY⟩ h2
  refine ⟨o, Asymptotics.isLittleO_iff.mpr fun ε hε => ?_, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := ho m
    refine Filter.eventually_atTop.mpr ⟨N, fun x hx => ?_⟩
    rw [Real.norm_eq_abs, norm_one, mul_one]
    exact le_trans (hN x hx) (le_of_lt hm)
  · refine Filter.eventually_atTop.mpr ⟨N₀, fun x hx => ?_⟩
    obtain ⟨h1, h2'⟩ := h2 x (1 + o x) (le_trans hN₀ hx)
    rw [h1, h2']
    exact hY x hx

end OMA.R_Green46_green_46_improve_upper_conjectured_R3
