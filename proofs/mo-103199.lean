import OMAStatements.S_mo_103199
open MeasureTheory Set OMA.S_mo_103199

theorem OMA.solution : type_of% @OMA.S_mo_103199.main := by
  intro τ hτ
  let box (a : ℝ) : ℝ → ℝ := (Ioc 0 a).indicator fun _ => a⁻¹
  let boxD (a : ℝ) (ha : 0 < a) : Density :=
    ⟨box a, ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn,
     .of_forall fun _ => indicator_nonneg (fun _ _ => (inv_pos.2 ha).le) _, by
       rw [integral_indicator_const _ measurableSet_Ioc, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
         inter_eq_left.2 Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul, mul_inv_cancel₀ ha.ne']⟩
  refine ⟨⟨fun f => (f.2.1.mono_set (Ioi_subset_Ioi hτ.le)).toL1 f.1, fun _ => Integrable.coeFn_toL1 _, fun f g => ?_⟩,
    boxD τ hτ, boxD (τ / 2) (by linarith), fun h => ?_, ?_⟩
  · rw [L1.dist_eq_integral_dist, partialVariation]
    exact integral_congr_ae <| ((Integrable.coeFn_toL1 (f.2.1.mono_set (Ioi_subset_Ioi hτ.le))).and
      (Integrable.coeFn_toL1 (g.2.1.mono_set (Ioi_subset_Ioi hτ.le)))).mono fun x ⟨h1, h2⟩ => by dsimp only; rw [h1, h2, Real.dist_eq]
  · have h' : ∀ᵐ x ∂(volume.restrict (Ioo (τ / 2) τ)), box τ x = box (τ / 2) x :=
      ae_restrict_of_ae_restrict_of_subset (fun x hx => show (0 : ℝ) < x by linarith [hx.1]) h
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h'
    have := measure_mono_null (fun x (hx : x ∈ Ioo (τ / 2) τ) => by
      simp only [mem_setOf_eq, _root_.not_imp]
      exact ⟨hx, by
        simp only [box, indicator_of_mem (show x ∈ Ioc 0 τ from ⟨by linarith [hx.1], hx.2.le⟩),
          indicator_of_notMem (show x ∉ Ioc 0 (τ / 2) from fun h => by linarith [h.2, hx.1])]
        exact (inv_pos.2 hτ).ne'⟩) h'
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this; linarith
  · refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    simp [boxD, box, indicator_of_notMem (show x ∉ Ioc 0 τ from fun h => by linarith [h.2, mem_Ioi.1 hx]),
      indicator_of_notMem (show x ∉ Ioc 0 (τ / 2) from fun h => by linarith [h.2, mem_Ioi.1 hx])]
