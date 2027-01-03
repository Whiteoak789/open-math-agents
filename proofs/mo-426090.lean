import OMAStatements.S_mo_426090
open OMA.S_mo_426090 MeasureTheory Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_426090.main := by
  classical
  intro Ω E _ _ _ P _ X x hX hP c hc ⟨C, hC⟩
  have hXs s : Measurable (X s) := hX.of_uncurry_left
  let f (s : ℝ) : ℝ := ∫ ω, c (X s ω) ∂P
  have hfb s : ‖f s - c x‖ ≤ 2 * C * P.real {ω | X s ω ≠ x} := by
    have hS : MeasurableSet {ω | X s ω ≠ x} := (hXs s (measurableSet_singleton x)).compl
    have hint : Integrable (fun ω => c (X s ω)) P := .of_bound (hc.comp (hXs s)).aestronglyMeasurable C (.of_forall fun _ => hC _)
    rw [show f s - c x = ∫ ω, (c (X s ω) - c x) ∂P by rw [integral_sub hint (integrable_const _)]; simp [f]]
    calc ‖∫ ω, (c (X s ω) - c x) ∂P‖ ≤ ∫ ω, indicator {ω | X s ω ≠ x} (fun _ => 2 * C) ω ∂P :=
          norm_integral_le_of_norm_le ((integrable_const (2 * C)).indicator hS) (.of_forall fun ω => by
            rw [indicator_apply]; by_cases h : X s ω = x
            · rw [if_neg (fun hh => hh h), h]; simp
            · simp only [mem_setOf_eq, if_pos h]; exact (norm_sub_le _ _).trans (by linarith [hC (X s ω), hC x]))
      _ = 2 * C * P.real {ω | X s ω ≠ x} := by rw [integral_indicator_const _ hS, smul_eq_mul]; ring
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (c x)) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ => norm_nonneg _) hfb (by simpa using hP.const_mul (2 * C))
  have hfm : StronglyMeasurable f := (show StronglyMeasurable (Function.uncurry fun s ω => c (X s ω)) from (hc.comp hX).stronglyMeasurable).integral_prod_right
  have hswap t : ∫ ω, (∫ s in Ioc 0 t, c (X s ω)) ∂P = ∫ s in Ioc 0 t, f s :=
    integral_integral_swap <| .of_bound (show Measurable (Function.uncurry fun ω s => c (X s ω)) from hc.comp (hX.comp measurable_swap)).aestronglyMeasurable C (.of_forall fun _ => hC _)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have ht0 : 0 < t := ht; rw [hswap t]
  have hvol : volume.real (Ioc (0 : ℝ) t) = t := by rw [Real.volume_real_Ioc_of_le ht0.le]; ring
  have hfint : IntegrableOn f (Ioc 0 t) := IntegrableOn.of_bound measure_Ioc_lt_top hfm.aestronglyMeasurable C (Eventually.of_forall fun _ =>
    (norm_integral_le_of_norm_le (integrable_const C) (.of_forall fun _ => hC _)).trans_eq (by simp))
  have key : (∫ s in Ioc 0 t, f s) / t - c x = (∫ s in Ioc 0 t, (f s - c x)) / t := by
    rw [integral_sub hfint (integrable_const _), setIntegral_const, hvol, smul_eq_mul]; field_simp
  have hbd : ‖∫ s in Ioc 0 t, (f s - c x)‖ ≤ ε / 2 * volume.real (Ioc (0 : ℝ) t) :=
    norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun s hs => by
      have hsd : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htd; linarith [hs.2]
      have := h hs.1 hsd; rw [Real.dist_eq] at this; exact le_of_lt (by rwa [Real.norm_eq_abs])
  rw [hvol, Real.norm_eq_abs] at hbd
  rw [Real.dist_eq, key, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]; nlinarith
