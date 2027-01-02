import OMAStatements.S_arxiv_2207_03926

open MeasureTheory Filter Topology Set OMA.S_arxiv_2207_03926

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03926.main := by
  let G (t : ℝ) := -Real.exp (-Real.exp t)
  have hD (t : ℝ) : HasDerivAt G (lgumbelPDF t) t := by
    have h : HasDerivAt G (-(Real.exp (-Real.exp t) * -Real.exp t)) t := (Real.hasDerivAt_exp t).neg.exp.neg
    rwa [show -(Real.exp (-Real.exp t) * -Real.exp t) = lgumbelPDF t by
      show _ = Real.exp (t - Real.exp t); rw [sub_eq_add_neg, Real.exp_add]; ring] at h
  have hnn (t : ℝ) : 0 ≤ lgumbelPDF t := (Real.exp_pos _).le
  have htop : Tendsto G atTop (𝓝 0) := by
    simpa [G] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop)).neg
  have hbot : Tendsto G atBot (𝓝 (-1)) := by
    simpa [G] using ((Real.continuous_exp.tendsto 0).comp (by simpa using Real.tendsto_exp_atBot.neg)).neg
  have hioi (x : ℝ) : IntegrableOn lgumbelPDF (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hD t) (fun t _ => hnn t) htop
  have hiic (x : ℝ) : IntegrableOn lgumbelPDF (Iic x) :=
    (integrableOn_exp_Iic x).mono' (by unfold lgumbelPDF; fun_prop : Measurable lgumbelPDF).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hnn t), lgumbelPDF]; exact Real.exp_le_exp.2 (by linarith [Real.exp_pos t]))
  have hmeas (s : Set ℝ) (hs : MeasurableSet s) (hi : IntegrableOn lgumbelPDF s) :
      lgumbel s = ENNReal.ofReal (∫ t in s, lgumbelPDF t) := by
    rw [lgumbel, withDensity_apply _ hs]
    exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)).symm
  have mioi (x : ℝ) : lgumbel (Ioi x) = ENNReal.ofReal (Real.exp (-Real.exp x)) := by
    rw [hmeas _ measurableSet_Ioi (hioi x), integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hD t) (hioi x) htop]; simp [G]
  have miic (x : ℝ) : lgumbel (Iic x) = ENNReal.ofReal (lgumbelCDF x) := by
    rw [hmeas _ measurableSet_Iic (hiic x), integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hD t) (hiic x) hbot]
    congr 1; simp [G, lgumbelCDF]; ring
  have mici (x : ℝ) : lgumbel (Ici x) = ENNReal.ofReal (Real.exp (-Real.exp x)) := by
    rw [← mioi x]; exact measure_congr ((withDensity_absolutelyContinuous _ _).ae_eq Ioi_ae_eq_Ici).symm
  have hprob : IsProbabilityMeasure lgumbel := ⟨by
    rw [show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 by ext; simp,
      measure_union (Set.disjoint_left.2 fun t (h1 : t ∈ Iic 0) (h2 : t ∈ Ioi 0) => not_lt.2 h1 h2) measurableSet_Ioi,
      miic, mioi, lgumbelCDF, ← ENNReal.ofReal_add (by simp) (Real.exp_pos _).le]; simp⟩
  refine ⟨hprob, miic, mici, ?_, fun x hx0 hx1 => ?_⟩
  · have : IsProbabilityMeasure (lgumbel.map Real.exp) := Measure.isProbabilityMeasure_map Real.measurable_exp.aemeasurable
    have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) one_pos
    apply Measure.ext_of_Iic; intro a
    rw [Measure.map_apply Real.measurable_exp measurableSet_Iic, ← ProbabilityTheory.ofReal_cdf _ a,
      ProbabilityTheory.cdf_expMeasure_eq one_pos]
    by_cases ha : 0 < a
    · rw [show Real.exp ⁻¹' Iic a = Iic (Real.log a) by ext t; simp [← Real.exp_le_exp (x := t), Real.exp_log ha],
        miic, if_pos ha.le, lgumbelCDF, Real.exp_log ha, one_mul]
    · rw [show Real.exp ⁻¹' Iic a = ∅ by ext t; simp; linarith [Real.exp_pos t], measure_empty]
      split_ifs with h0
      · simp [le_antisymm (not_lt.1 ha) h0]
      · simp
  · have h1 : 0 < Real.log (1 / x) := Real.log_pos (by rw [lt_div_iff₀ hx0]; linarith)
    rw [lgumbelCDF, Real.exp_log h1, ← Real.log_inv, Real.exp_log (by positivity)]; simp
