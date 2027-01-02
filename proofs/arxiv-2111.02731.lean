import OMAStatements.S_arxiv_2111_02731

open OMA.S_arxiv_2111_02731 MeasureTheory Set Real Filter ProbabilityTheory
open scoped BigOperators Topology

private lemma pkWeight_eq (α : ℝ) (f : ℝ → ℝ) (ell : ℝ) (n k : ℕ) :
    pkWeight α f ell n k = (
    if α = 1 / 2 then (2 : ℝ) ^ (n - k) * ell ^ (k - 1) * hermite (2 * n - k - 1) ell
    else let t := (sqrt 2 * ell) ^ (-(1 / α))
      α ^ k / (t ^ n * Gamma ((n : ℝ) - k * α) * f t) * ∫ x in Ioo 0 t, f x * (t - x) ^ ((n : ℝ) - k * α - 1)) := rfl

private lemma hermite_zero_gamma (m : ℕ) (hm : m ≠ 0) :
    hermite m 0 = (2 : ℝ) ^ ((m : ℝ) / 2 - 1) / (m - 1).factorial * Gamma ((m : ℝ) / 2) := by
  rw [hermite, if_neg hm, Gamma_eq_integral (by positivity : 0 < (m : ℝ) / 2)]; simp

private lemma hermite_cont (m : ℕ) (hm : m ≠ 0) : Continuous (fun e : Ici (0 : ℝ) => hermite m e) := by
  simp only [hermite, if_neg hm]
  refine Continuous.const_mul (continuous_of_dominated (bound := fun x : ℝ => exp (-x) * x ^ ((m : ℝ) / 2 - 1))
    (fun _ => by fun_prop) (fun e => ?_) (GammaIntegral_convergent (by positivity)) (.of_forall fun _ => by fun_prop)) _
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg e.2 (sqrt_nonneg _))))

private lemma hermite_gap_zero : 4 * hermite 4 0 - 4 * hermite 3 0 + hermite 2 0 < 0 := by
  have h2 : hermite 2 0 = 1 := by rw [hermite_zero_gamma 2 (by decide)]; norm_num [Real.Gamma_one]
  have h4 : hermite 4 0 = 1 / 3 := by rw [hermite_zero_gamma 4 (by decide)]; norm_num [Nat.factorial, Real.Gamma_nat_eq_factorial]
  have h3 : hermite 3 0 = sqrt 2 / 2 * (1 / 2 * sqrt π) := by
    rw [hermite_zero_gamma 3 (by decide)]; norm_num [Nat.factorial]
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq, Real.sqrt_eq_rpow 2]
  rw [h4, h3, h2]
  have hh : (sqrt 2 * sqrt π) ^ 2 = 2 * π := by rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt pi_pos.le]
  nlinarith [pi_gt_three, mul_nonneg (sqrt_nonneg 2) (sqrt_nonneg π)]

private lemma cp_sq_nonneg (z e : ℝ) (hz : 0 < z) :
    0 ≤ e ^ 2 * cpWeight (1 / 2) 3 z 1 - 2 * e * cpWeight (1 / 2) 3 z 2 + cpWeight (1 / 2) 3 z 3 := by
  unfold cpWeight
  let d := ∑ j ∈ Finset.range 4, factorialCoefficient (1 / 2) 3 j * z ^ j
  change 0 ≤ e ^ 2 * ((1 / 2 * z) ^ 1 / d) - 2 * e * ((1 / 2 * z) ^ 2 / d) + (1 / 2 * z) ^ 3 / d
  have hd : 0 < d := by dsimp [d]; norm_num [Finset.sum_range_succ, factorialCoefficient]; positivity
  calc 0 ≤ (z / 2 * (e - z / 2) ^ 2) / d := by positivity
    _ = _ := by ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2111_02731.main) := by
  intro hmain
  let g := fun t : Ici (0 : ℝ) => 4 * hermite 4 t - 4 * hermite 3 t + hermite 2 t
  have hc : Continuous g := ((continuous_const.mul (hermite_cont 4 (by decide))).sub
    (continuous_const.mul (hermite_cont 3 (by decide)))).add (hermite_cont 2 (by decide))
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.1 <| hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show g ⟨0, by simp⟩ < 0 from hermite_gap_zero))
  let e : ℝ := d / 2
  have he : 0 < e := by positivity
  have hgap : 4 * hermite 4 e - 4 * hermite 3 e + hermite 2 e < 0 := hb (by
    show dist (⟨e, he.le⟩ : Ici (0 : ℝ)) ⟨0, by simp⟩ < d
    change dist e 0 < d; rw [Real.dist_eq, sub_zero, abs_of_pos he]; dsimp [e]; linarith)
  let γ : Measure ℝ := Measure.dirac e
  haveI : IsProbabilityMeasure γ := ⟨by simp [γ]⟩
  have hγpos : ∀ᵐ ell ∂γ, 0 < ell := by rw [show γ = Measure.dirac e by rfl, ae_dirac_iff measurableSet_Ioi]; exact he
  rcases hmain (1 / 2 : ℝ) levyDensity (by norm_num) (by norm_num) (by simp [StableDensity]) γ inferInstance hγpos 3 (by omega)
    with ⟨μ, _, hμpos, _, hmom⟩
  obtain ⟨i1, eq1⟩ := hmom 1 (by omega) (by omega)
  obtain ⟨i2, eq2⟩ := hmom 2 (by omega) (by omega)
  obtain ⟨i3, eq3⟩ := hmom 3 (by omega) (by omega)
  have hnon : 0 ≤ e ^ 2 * (∫ z, cpWeight (1 / 2) 3 z 1 ∂μ) - 2 * e * (∫ z, cpWeight (1 / 2) 3 z 2 ∂μ) +
      ∫ z, cpWeight (1 / 2) 3 z 3 ∂μ := by
    have hn : 0 ≤ ∫ z, (e ^ 2 * cpWeight (1 / 2) 3 z 1 - 2 * e * cpWeight (1 / 2) 3 z 2 + cpWeight (1 / 2) 3 z 3) ∂μ :=
      integral_nonneg_of_ae (hμpos.mono fun z hz => cp_sq_nonneg z e hz)
    have h1 : Integrable (fun z => e ^ 2 * cpWeight (1 / 2) 3 z 1) μ := i1.const_mul _
    have h2 : Integrable (fun z => (2 * e) * cpWeight (1 / 2) 3 z 2) μ := i2.const_mul _
    have h12 : Integrable (fun z => e ^ 2 * cpWeight (1 / 2) 3 z 1 - (2 * e) * cpWeight (1 / 2) 3 z 2) μ := h1.sub h2
    rw [show (fun z => e ^ 2 * cpWeight (1 / 2) 3 z 1 - 2 * e * cpWeight (1 / 2) 3 z 2 + cpWeight (1 / 2) 3 z 3) =
        (fun z => (e ^ 2 * cpWeight (1 / 2) 3 z 1 - (2 * e) * cpWeight (1 / 2) 3 z 2) + cpWeight (1 / 2) 3 z 3) by funext z; ring,
      integral_add h12 i3, integral_sub h1 h2, integral_const_mul, integral_const_mul] at hn
    exact hn
  rw [← eq1, ← eq2, ← eq3] at hnon
  simp only [γ, integral_dirac, pkWeight_eq] at hnon
  norm_num at hnon
  nlinarith only [hnon, mul_neg_of_pos_of_neg (sq_pos_of_pos he) hgap]
