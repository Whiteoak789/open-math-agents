import FormalConjectures.Wikipedia.GaussCircleProblem

namespace OMA.R_GaussCircleProblem_error_isBigO_R2

def H1 : Prop :=
  ∃ (o : ℝ → ℝ),
    (∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, |o r| < ε) ∧
    ∃ C : ℝ, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r ≥ R₀,
      |GaussCircleProblem.E r| ≤ C * r ^ ((1 : ℝ) / 2 + o r)

def H2 : Prop :=
  ∀ (r x : ℝ), 1 ≤ r → ‖r ^ x‖ = r ^ x

theorem main : H1 → H2 → type_of% @GaussCircleProblem.error_isBigO := by
  intro ⟨o, ho, C, R₀, hR₀, hE⟩ h2
  refine ⟨o, Metric.tendsto_atTop.mpr fun ε hε => ?_, Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩⟩
  · obtain ⟨R, hR⟩ := ho ε hε
    exact ⟨R, fun r hr => by simpa only [Real.dist_eq, sub_zero] using hR r hr⟩
  · refine Filter.eventually_atTop.mpr ⟨R₀, fun r hr => ?_⟩
    rw [Real.norm_eq_abs, h2 r ((1 : ℝ) / 2 + o r) (le_trans hR₀ hr)]
    exact hE r hr

end OMA.R_GaussCircleProblem_error_isBigO_R2
