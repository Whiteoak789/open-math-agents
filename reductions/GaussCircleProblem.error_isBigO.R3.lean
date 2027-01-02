import FormalConjectures.Wikipedia.GaussCircleProblem

namespace OMA.R_GaussCircleProblem_error_isBigO_R3

def H1 : Prop :=
  ∃ (o : ℝ → ℝ),
    (∀ m : ℕ, ∃ R : ℝ, ∀ r ≥ R, |o r| ≤ 1 / ((m : ℝ) + 1)) ∧
    ∃ C : ℝ, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r ≥ R₀,
      |GaussCircleProblem.E r| ≤ C * r ^ ((1 : ℝ) / 2 + o r)

def H2 : Prop :=
  ∀ (r x : ℝ), 1 ≤ r → 0 ≤ r ^ x

theorem main : H1 → H2 → type_of% @GaussCircleProblem.error_isBigO := by
  intro ⟨o, ho, C, R₀, hR₀, hE⟩ h2
  refine ⟨o, Metric.tendsto_atTop.mpr fun ε hε => ?_, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨R, hR⟩ := ho m
    exact ⟨R, fun r hr => by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hR r hr) hm⟩
  · refine Filter.eventually_atTop.mpr ⟨R₀, fun r hr => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (h2 r ((1 : ℝ) / 2 + o r) (le_trans hR₀ hr))]
    exact hE r hr

end OMA.R_GaussCircleProblem_error_isBigO_R3
