import OMAStatements.S_mo_55151_c2
-- Problem: mo-55151-c2
-- Upstream: open-math-agents statements/mo-55151-c2.lean (declaration OMA.S_mo_55151_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Lindeberg exchange characteristic-function error bound C*|t|^beta*n^(1-beta/alpha) and weak convergence to symmetric alpha-stable laws via charFun_conv, charFun_map_mul, and ProbabilityMeasure.tendsto_of_tendsto_charFun. -/
namespace OMA.P1
open OMA.S_mo_55151_c2 MeasureTheory Filter Topology
open scoped MeasureTheory

private lemma sums_isProbabilityMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ n : ℕ, IsProbabilityMeasure (sums μ n)
  | 0 => by simp [sums]; infer_instance
  | n + 1 => by
    haveI : IsProbabilityMeasure (sums μ n) := sums_isProbabilityMeasure μ n
    simp only [sums]
    infer_instance

private lemma charFun_sums (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ∀ n : ℕ, charFun (sums μ n) t = (charFun μ t) ^ n
  | 0 => by simp [sums, charFun_dirac]
  | n + 1 => by
    haveI : IsProbabilityMeasure (sums μ n) := sums_isProbabilityMeasure μ n
    simp only [sums]
    rw [charFun_conv, charFun_sums μ t n, pow_succ]

private lemma norm_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∀ n : ℕ, ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * ‖z - w‖
  | 0 => by simp
  | n + 1 => by
    have hsplit : z ^ (n + 1) - w ^ (n + 1) = (z - w) * z ^ n + w * (z ^ n - w ^ n) := by ring
    rw [hsplit]
    have hzn : ‖z ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz
    calc ‖(z - w) * z ^ n + w * (z ^ n - w ^ n)‖
        ≤ ‖(z - w) * z ^ n‖ + ‖w * (z ^ n - w ^ n)‖ := norm_add_le _ _
      _ = ‖z - w‖ * ‖z ^ n‖ + ‖w‖ * ‖z ^ n - w ^ n‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖z - w‖ * 1 + 1 * ((n : ℝ) * ‖z - w‖) := by
          gcongr
          exact norm_pow_sub_pow_le hz hw n
      _ = ((n + 1 : ℕ) : ℝ) * ‖z - w‖ := by push_cast; ring

theorem sol_aux :
    ∀ (α σ β : ℝ), 0 < α → α ≤ 2 → 0 < σ → α < β →
    ∀ (S D : ProbabilityMeasure ℝ),
      (∀ t : ℝ, charFun (S : Measure ℝ) t = (Real.exp (-σ * |t| ^ α) : ℂ)) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
        ‖charFun (D : Measure ℝ) t - charFun (S : Measure ℝ) t‖ ≤ C * |t| ^ β) →
      ∀ A : ℕ → ProbabilityMeasure ℝ,
        (∀ n, (A n : Measure ℝ) = normalizedSums α D n) →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ t : ℝ,
          ‖charFun (A n) t - charFun (S : Measure ℝ) t‖ ≤
            C * |t| ^ β * (n : ℝ) ^ (1 - β / α)) ∧
        Tendsto A atTop (𝓝 S) := by
  intro α σ β hα _ hσ hαβ S D hS ⟨C, hC, hD⟩ A hA
  have hbound : ∀ n : ℕ, 0 < n → ∀ t : ℝ,
      ‖charFun (A n : Measure ℝ) t - charFun (S : Measure ℝ) t‖ ≤
        C * |t| ^ β * (n : ℝ) ^ (1 - β / α) := by
    intro n hn t
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let r : ℝ := (n : ℝ) ^ (-(1 / α))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
    have hAn : charFun (A n : Measure ℝ) t = (charFun (D : Measure ℝ) (r * t)) ^ n := by
      rw [hA n, normalizedSums, charFun_map_mul, charFun_sums]
    have hSn : charFun (S : Measure ℝ) t = (charFun (S : Measure ℝ) (r * t)) ^ n := by
      rw [hS t, hS (r * t), ← Complex.ofReal_pow, ← Real.exp_nat_mul]
      congr 2
      have hrt : |r * t| ^ α = (n : ℝ)⁻¹ * |t| ^ α := by
        rw [abs_mul, abs_of_pos hr_pos, Real.mul_rpow (le_of_lt hr_pos) (abs_nonneg t)]
        have hrα : r ^ α = (n : ℝ)⁻¹ := by
          simp only [r, ← Real.rpow_mul (le_of_lt hn_pos)]
          have hαne : α ≠ 0 := ne_of_gt hα
          rw [show -(1 / α) * α = -1 by field_simp [hαne], Real.rpow_neg_one]
        rw [hrα]
      rw [hrt]
      have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hnne]
    rw [hAn, hSn]
    have h1 := norm_pow_sub_pow_le
      (norm_charFun_le_one (μ := (D : Measure ℝ)) (r * t))
      (norm_charFun_le_one (μ := (S : Measure ℝ)) (r * t)) n
    have h2 : (n : ℝ) * ‖charFun (D : Measure ℝ) (r * t) - charFun (S : Measure ℝ) (r * t)‖ ≤
        (n : ℝ) * (C * |r * t| ^ β) :=
      mul_le_mul_of_nonneg_left (hD (r * t)) (le_of_lt hn_pos)
    have h3 : (n : ℝ) * (C * |r * t| ^ β) = C * |t| ^ β * (n : ℝ) ^ (1 - β / α) := by
      rw [abs_mul, abs_of_pos hr_pos, Real.mul_rpow (le_of_lt hr_pos) (abs_nonneg t)]
      have hrβ : r ^ β = (n : ℝ) ^ (-(β / α)) := by
        simp only [r, ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1; ring
      rw [hrβ]
      have hnpow : (n : ℝ) * (n : ℝ) ^ (-(β / α)) = (n : ℝ) ^ (1 - β / α) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
      calc (n : ℝ) * (C * ((n : ℝ) ^ (-(β / α)) * |t| ^ β))
          = C * |t| ^ β * ((n : ℝ) * (n : ℝ) ^ (-(β / α))) := by ring
        _ = C * |t| ^ β * (n : ℝ) ^ (1 - β / α) := by rw [hnpow]
    linarith
  refine ⟨⟨C, hC, hbound⟩, ?_⟩
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp_neg : 1 - β / α < 0 := by
    have : 1 < β / α := (one_lt_div hα).mpr hαβ
    linarith
  have hpow_zero : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β / α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp tendsto_natCast_atTop_atTop
    |>.congr fun n => by simp
  have hupper : Tendsto (fun n : ℕ => C * |t| ^ β * (n : ℝ) ^ (1 - β / α)) atTop (𝓝 0) := by
    simpa using hpow_zero.const_mul (C * |t| ^ β)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn t


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_55151_c2.main := OMA.P1.sol_aux
