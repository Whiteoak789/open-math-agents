import OMAReductions.R_regular_octahedra_densest_packing_18_19_R2_H1_R1
import Mathlib

-- Proof of regular-octahedra-densest-packing-18-19.R2.H1.R1.H1:
-- A single congruent copy of the regular octahedron |x|+|y|+|z| <= 1 has volume 4/3
-- and axis-aligned width at least 2/sqrt(3) in every direction, so any enclosing cube
-- of side L satisfies (18/19)*L^3 >= (18/19)*(2/sqrt(3))^3 = 48/(19*sqrt(3)) > 4/3 = vol(O).

namespace OMA.P_regular_octahedra_densest_packing_18_19_R2_H1_R1_H1

open OMA.S_regular_octahedra_densest_packing_18_19 MeasureTheory Set
open scoped ENNReal

lemma width_ge {L : ℝ} {u : E3} {f : E3 ≃ᵢ E3}
    (hbox : ∀ x ∈ f '' octahedron, ∀ i : Fin 3, u i ≤ x i ∧ x i ≤ u i + L) :
    2 / Real.sqrt 3 ≤ L := by
  let g : E3 ≃ᵃⁱ[ℝ] E3 := f.toRealAffineIsometryEquiv
  let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let v : E3 := g.linearIsometryEquiv.symm e0
  have hv_norm : ‖v‖ = 1 := by
    rw [g.linearIsometryEquiv.symm.norm_map]
    simp [e0]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv_norm] at h
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h.symm
  -- Some coordinate j has |v j| >= 1/sqrt(3)
  have hex : ∃ j : Fin 3, 1 / 3 ≤ v j ^ 2 := by
    by_contra! h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    linarith
  obtain ⟨j, hj⟩ := hex
  let ej : E3 := EuclideanSpace.single j (1 : ℝ)
  have hej_mem : ej ∈ octahedron := by
    change |ej 0| + |ej 1| + |ej 2| ≤ 1
    fin_cases j <;> simp [ej]
  have hneg_mem : (-ej) ∈ octahedron := by
    change |(-ej) 0| + |(-ej) 1| + |(-ej) 2| ≤ 1
    fin_cases j <;> simp [ej]
  have hdiff : (f ej) 0 - (f (-ej)) 0 = 2 * v j := by
    have hf_lin : ∀ x : E3, f x = f 0 + g.linearIsometryEquiv x := by
      intro x
      have hx := g.map_vadd (0 : E3) x
      simpa [g, vadd_eq_add, add_comm] using hx
    have hsub : f ej - f (-ej) = (2 : ℝ) • g.linearIsometryEquiv ej := by
      rw [hf_lin ej, hf_lin (-ej), map_neg, add_sub_add_left_eq_sub, sub_neg_eq_add]
      have h2 : ∀ w : E3, w + w = (2 : ℝ) • w := fun w => by
        ext i; change w i + w i = 2 * w i; ring
      exact h2 _
    have h0 : (f ej) 0 - (f (-ej)) 0 = 2 * (g.linearIsometryEquiv ej) 0 := by
      have := congrArg (fun p : E3 => p 0) hsub
      simpa using this
    have hinner : (g.linearIsometryEquiv ej) 0 = v j := by
      have h1 : inner ℝ e0 (g.linearIsometryEquiv ej) = (g.linearIsometryEquiv ej) 0 := by
        simp [e0, EuclideanSpace.inner_single_left]
      have h2 : inner ℝ v ej = v j := by
        simp [ej, EuclideanSpace.inner_single_right]
      have h3 : inner ℝ e0 (g.linearIsometryEquiv ej) = inner ℝ v ej := by
        have := g.linearIsometryEquiv.symm.inner_map_map e0 (g.linearIsometryEquiv ej)
        simpa [v] using this.symm
      linarith
    rw [h0, hinner]
  have hb1 := hbox (f ej) ⟨ej, hej_mem, rfl⟩ 0
  have hb2 := hbox (f (-ej)) ⟨-ej, hneg_mem, rfl⟩ 0
  have habs : 2 * |v j| ≤ L := by
    have h : |2 * v j| ≤ L := abs_le.mpr ⟨by linarith [hb1.1, hb2.2], by linarith [hb1.2, hb2.1]⟩
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have hsq_L : 4 / 3 ≤ L ^ 2 := by
    have h1 : (2 * |v j|) ^ 2 ≤ L ^ 2 := by nlinarith [abs_nonneg (v j), hb1.1, hb1.2]
    have h2 : 4 * v j ^ 2 ≤ L ^ 2 := by
      have : (2 * |v j|) ^ 2 = 4 * v j ^ 2 := by rw [mul_pow, sq_abs]; ring
      linarith
    linarith
  have hsq_rt : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hL_nn : 0 ≤ L := by linarith [hb1.1, hb1.2]
  nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg 3)]

lemma volume_octahedron_le :
    volume (octahedron : Set E3) ≤ ENNReal.ofReal (4 / 3) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  let S : Set (Fin 3 → ℝ) := {y | |y 0| + |y 1| + |y 2| ≤ 1}
  have heq : (octahedron : Set E3) = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) '' S := by
    ext x; simp only [octahedron, S, mem_ofPred_eq, mem_image]
    exact ⟨fun h => ⟨fun i => x i, h, by ext i; rfl⟩,
      fun ⟨y, hy, hx⟩ => by rw [← hx]; exact hy⟩
  rw [heq,
    ← hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding _,
    Set.preimage_image_eq _ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).injective]
  -- Split S into 8 symmetric octants indexed by signs s : Fin 3 → Bool
  let oct (s : Fin 3 → Bool) : Set (Fin 3 → ℝ) :=
    {y | (∀ i, if s i then 0 ≤ y i else y i ≤ 0) ∧ |y 0| + |y 1| + |y 2| ≤ 1}
  have hcover : S ⊆ ⋃ s : Fin 3 → Bool, oct s := by
    intro y hy
    refine mem_iUnion.mpr ⟨fun i => decide (0 ≤ y i), fun i => ?_, hy⟩
    by_cases h : 0 ≤ y i <;> simp [h] <;> linarith
  have hT_meas : MeasurableSet
      ({p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}) := by
    refine IsClosed.measurableSet ?_
    refine (isClosed_le continuous_const continuous_fst).inter ?_
    refine (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter ?_
    refine (isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter ?_
    exact isClosed_le
      ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)) continuous_const
  let φ : (Fin 3 → ℝ) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0 |>.trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
            (MeasurableEquiv.funUnique (Fin 1) ℝ))))
  have hmpφ : MeasurePreserving φ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod
        ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurePreserving.id volume).prod
            (volume_preserving_funUnique (Fin 1) ℝ))))
  have hpos_vol : volume (oct (fun _ => true)) ≤ ENNReal.ofReal (1 / 6) := by
    let T : Set (ℝ × (ℝ × ℝ)) :=
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}
    have hpre : oct (fun _ => true) = φ ⁻¹' T := by
      ext y
      simp only [oct, T, φ, mem_ofPred_eq, mem_preimage, MeasurableEquiv.trans_apply, ite_true]
      change (∀ i : Fin 3, 0 ≤ y i) ∧ |y 0| + |y 1| + |y 2| ≤ 1 ↔
        0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 ≤ 1
      constructor
      · intro ⟨hs, hsum⟩
        have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
        rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2] at hsum
        exact ⟨h0, h1, h2, hsum⟩
      · intro ⟨h0, h1, h2, hsum⟩
        refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
        rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2]
        exact hsum
    rw [hpre, hmpφ.measure_preimage hT_meas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply hT_meas]
    have hinner : ∀ x : ℝ, (volume.prod volume) (Prod.mk x ⁻¹' T) =
        if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0 := by
      intro x
      by_cases hx : 0 ≤ x ∧ x ≤ 1
      · rw [if_pos hx, Measure.prod_apply
          (show MeasurableSet (Prod.mk x ⁻¹' T) from hT_meas.preimage measurable_prodMk_left)]
        have hline : ∀ y : ℝ, volume (Prod.mk y ⁻¹' (Prod.mk x ⁻¹' T)) =
            if 0 ≤ y ∧ y ≤ 1 - x then ENNReal.ofReal (1 - x - y) else 0 := by
          intro y
          by_cases hy : 0 ≤ y ∧ y ≤ 1 - x
          · rw [if_pos hy]
            have hset : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' T) = Set.Icc 0 (1 - x - y) := by
              ext z; simp only [T, mem_preimage, mem_ofPred_eq, mem_Icc]
              constructor
              · intro h; exact ⟨h.2.2.1, by linarith [h.2.2.2]⟩
              · intro h; exact ⟨hx.1, hy.1, h.1, by linarith [h.2]⟩
            rw [hset, Real.volume_Icc, sub_zero]
          · rw [if_neg hy]
            have hset : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' T) = ∅ := by
              ext z; simp only [T, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
              intro h; apply hy; exact ⟨h.2.1, by linarith [h.2.2.1, h.2.2.2]⟩
            rw [hset, measure_empty]
        simp_rw [hline]
        have hind : (fun y : ℝ => if 0 ≤ y ∧ y ≤ 1 - x then ENNReal.ofReal (1 - x - y) else 0) =
            (Set.Icc 0 (1 - x)).indicator (fun y => ENNReal.ofReal (1 - x - y)) := by
          funext y
          by_cases hy : 0 ≤ y ∧ y ≤ 1 - x
          · rw [if_pos hy, Set.indicator_of_mem (show y ∈ Set.Icc 0 (1 - x) from hy)]
          · rw [if_neg hy, Set.indicator_of_notMem (show y ∉ Set.Icc 0 (1 - x) from hy)]
        rw [hind, lintegral_indicator measurableSet_Icc,
          ← ofReal_integral_eq_lintegral_ofReal (f := fun y : ℝ => 1 - x - y)
            ((continuous_const.sub continuous_id).continuousOn.integrableOn_Icc)
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
                change 0 ≤ 1 - x - y; linarith [hy.2])]
        have hval : ∫ y in Set.Icc 0 (1 - x), (1 - x - y) = (1 - x) ^ 2 / 2 := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
          rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1 - x) (g := fun y : ℝ => y)
            intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
            intervalIntegral.integral_const, smul_eq_mul, integral_id]
          ring
        rw [hval]
      · rw [if_neg hx]
        have hset : Prod.mk x ⁻¹' T = ∅ := by
          ext p; simp only [T, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h; apply hx; exact ⟨h.1, by linarith [h.2.1, h.2.2.1, h.2.2.2]⟩
        rw [hset, measure_empty]
    have hlhs_eq : (fun x : ℝ => (volume : Measure (ℝ × ℝ)) (Prod.mk x ⁻¹' T)) =
        (fun x : ℝ => if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0) :=
      funext hinner
    rw [show (∫⁻ x : ℝ, (volume : Measure (ℝ × ℝ)) (Prod.mk x ⁻¹' T) ∂volume) =
      (∫⁻ x : ℝ, (if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0) ∂volume)
      from by rw [hlhs_eq]]
    have hind2 : (fun x : ℝ => if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0) =
        (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal ((1 - x) ^ 2 / 2)) := by
      funext x
      by_cases hx : 0 ≤ x ∧ x ≤ 1
      · rw [if_pos hx, Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 1 from hx)]
      · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ Set.Icc (0 : ℝ) 1 from hx)]
    rw [hind2, lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => (1 - x) ^ 2 / 2)
        ((by fun_prop : Continuous (fun x : ℝ => (1 - x) ^ 2 / 2)).continuousOn.integrableOn_Icc)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
            change 0 ≤ (1 - x) ^ 2 / 2; positivity)]
    have hval2 : ∫ x in Set.Icc (0 : ℝ) 1, (1 - x) ^ 2 / 2 = 1 / 6 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => -((1 - t) ^ 3) / 6) ((1 - x) ^ 2 / 2) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => -((1 - t) ^ 3) / 6)
            (-(3 * (1 - x) ^ 2 * (-1)) / 6) x := (h1.pow 3).neg.div_const 6
        have heq_d : -(3 * (1 - x) ^ 2 * (-1)) / 6 = (1 - x) ^ 2 / 2 := by ring
        rwa [heq_d] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_const.sub continuous_id).pow 2 |>.div_const 2).intervalIntegrable 0 1)]
      norm_num
    rw [hval2]
  -- Each octant has the same volume via coordinate sign flips on ℝ × (ℝ × ℝ)
  have hoct_le : ∀ s : Fin 3 → Bool, volume (oct s) ≤ ENNReal.ofReal (1 / 6) := by
    intro s
    let sgn (b : Bool) : ℝ ≃ᵐ ℝ := if b then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ
    have hmp_sgn : ∀ b : Bool, MeasurePreserving (sgn b) volume volume := by
      intro b; cases b
      · exact Measure.measurePreserving_neg (volume : Measure ℝ)
      · exact MeasurePreserving.id (volume : Measure ℝ)
    let flipR : (ℝ × (ℝ × ℝ)) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
      MeasurableEquiv.prodCongr (sgn (s 0))
        (MeasurableEquiv.prodCongr (sgn (s 1)) (sgn (s 2)))
    have hmp_flipR : MeasurePreserving flipR volume volume := by
      rw [Measure.volume_eq_prod]
      exact (hmp_sgn (s 0)).prod (by rw [Measure.volume_eq_prod]; exact (hmp_sgn (s 1)).prod (hmp_sgn (s 2)))
    let ψ : (Fin 3 → ℝ) ≃ᵐ (ℝ × (ℝ × ℝ)) := φ.trans flipR
    have hmpψ : MeasurePreserving ψ volume volume := hmp_flipR.comp hmpφ
    have hpre : oct s = ψ ⁻¹' {p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1} := by
      ext y
      have hfs : ∀ (b : Bool) (r : ℝ), (0 ≤ sgn b r ↔ (if b then 0 ≤ r else r ≤ 0)) ∧ |sgn b r| = |r| := by
        intro b r; cases b <;> simp [sgn]
      have h0 := hfs (s 0) (y 0)
      have h1 := hfs (s 1) (y 1)
      have h2 := hfs (s 2) (y 2)
      change ((∀ i : Fin 3, if s i then 0 ≤ y i else y i ≤ 0) ∧ |y 0| + |y 1| + |y 2| ≤ 1) ↔
        (0 ≤ sgn (s 0) (y 0) ∧ 0 ≤ sgn (s 1) (y 1) ∧ 0 ≤ sgn (s 2) (y 2) ∧
          sgn (s 0) (y 0) + sgn (s 1) (y 1) + sgn (s 2) (y 2) ≤ 1)
      constructor
      · intro ⟨hs, hsum⟩
        have h0' := h0.1.mpr (hs 0); have h1' := h1.1.mpr (hs 1); have h2' := h2.1.mpr (hs 2)
        refine ⟨h0', h1', h2', ?_⟩
        rw [← h0.2, ← h1.2, ← h2.2, abs_of_nonneg h0', abs_of_nonneg h1', abs_of_nonneg h2'] at hsum
        exact hsum
      · intro ⟨h0', h1', h2', hsum⟩
        refine ⟨fun i => by
          fin_cases i
          · exact h0.1.mp h0'
          · exact h1.1.mp h1'
          · exact h2.1.mp h2', ?_⟩
        rw [← h0.2, ← h1.2, ← h2.2, abs_of_nonneg h0', abs_of_nonneg h1', abs_of_nonneg h2']
        exact hsum
    rw [hpre, hmpψ.measure_preimage hT_meas.nullMeasurableSet]
    have hT_eq : {p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1} =
        φ '' oct (fun _ => true) := by
      ext p; constructor
      · intro hp
        refine ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
        have : ∀ y : Fin 3 → ℝ, y ∈ oct (fun _ => true) ↔
            (0 ≤ (φ y).1 ∧ 0 ≤ (φ y).2.1 ∧ 0 ≤ (φ y).2.2 ∧ (φ y).1 + (φ y).2.1 + (φ y).2.2 ≤ 1) := by
          intro y
          change (∀ i : Fin 3, 0 ≤ y i) ∧ |y 0| + |y 1| + |y 2| ≤ 1 ↔
            0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 ≤ 1
          constructor
          · intro ⟨hs, hsum⟩
            have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
            rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2] at hsum
            exact ⟨h0, h1, h2, hsum⟩
          · intro ⟨h0, h1, h2, hsum⟩
            refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
            rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2]
            exact hsum
        rw [this, φ.apply_symm_apply]; exact hp
      · rintro ⟨y, hy, rfl⟩
        change (∀ i : Fin 3, 0 ≤ y i) ∧ |y 0| + |y 1| + |y 2| ≤ 1 at hy
        have h0 := hy.1 0; have h1 := hy.1 1; have h2 := hy.1 2
        have hsum := hy.2
        rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2] at hsum
        exact ⟨h0, h1, h2, hsum⟩
    have hvol_T : volume {p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1} =
        volume (oct (fun _ => true)) := by
      have hpre' : oct (fun _ => true) = φ ⁻¹' {p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1} := by
        ext y
        change (∀ i : Fin 3, 0 ≤ y i) ∧ |y 0| + |y 1| + |y 2| ≤ 1 ↔
          0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 ≤ 1
        constructor
        · intro ⟨hs, hsum⟩
          have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
          rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2] at hsum
          exact ⟨h0, h1, h2, hsum⟩
        · intro ⟨h0, h1, h2, hsum⟩
          refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
          rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2]
          exact hsum
      rw [hpre', hmpφ.measure_preimage hT_meas.nullMeasurableSet]
    rw [hvol_T]
    exact hpos_vol
  calc volume S
      ≤ volume (⋃ s : Fin 3 → Bool, oct s) := measure_mono hcover
    _ ≤ ∑ s : Fin 3 → Bool, volume (oct s) := measure_iUnion_fintype_le volume oct
    _ ≤ ∑ _s : Fin 3 → Bool, ENNReal.ofReal (1 / 6) := Finset.sum_le_sum fun s _ => hoct_le s
    _ = 8 * ENNReal.ofReal (1 / 6) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (4 / 3) := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        norm_num

lemma volume_image_octahedron (f : E3 ≃ᵢ E3) :
    volume (f '' octahedron) = volume (octahedron : Set E3) := by
  let g : E3 ≃ᵃⁱ[ℝ] E3 := f.toRealAffineIsometryEquiv
  have hfeq : (f : E3 → E3) = (fun y => f 0 + y) ∘ g.linearIsometryEquiv := by
    funext x
    change f x = f 0 + g.linearIsometryEquiv x
    have hx := g.map_vadd (0 : E3) x
    simpa [g, vadd_eq_add, add_comm] using hx
  rw [hfeq, Set.image_comp]
  have hmp1 : MeasurePreserving (fun y : E3 => f 0 + y) volume volume :=
    measurePreserving_add_left volume (f 0)
  have hmp2 : MeasurePreserving g.linearIsometryEquiv volume volume :=
    g.linearIsometryEquiv.measurePreserving
  rw [← hmp1.measure_preimage_emb (measurableEmbedding_addLeft (f 0)) _,
    Set.preimage_image_eq _ (add_right_injective (f 0))]
  rw [← hmp2.measure_preimage_emb g.linearIsometryEquiv.toHomeomorph.measurableEmbedding _,
    Set.preimage_image_eq _ g.linearIsometryEquiv.injective]

end OMA.P_regular_octahedra_densest_packing_18_19_R2_H1_R1_H1

theorem OMA.solution : OMA.R_regular_octahedra_densest_packing_18_19_R2_H1_R1.H1 := by
  open OMA.S_regular_octahedra_densest_packing_18_19 MeasureTheory in
  intro L hL u G hsub _hfin _hpack hbox
  by_cases hemp : G = ∅
  · subst hemp; simp
  · obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hGeq : G = {f} := by
      ext g
      exact ⟨fun hg => hsub hg hf, fun hg => hg ▸ hf⟩
    rw [hGeq, Set.biUnion_singleton,
      OMA.P_regular_octahedra_densest_packing_18_19_R2_H1_R1_H1.volume_image_octahedron f]
    have hW : 2 / Real.sqrt 3 ≤ L :=
      OMA.P_regular_octahedra_densest_packing_18_19_R2_H1_R1_H1.width_ge (hbox f hf)
    have hineq : (4 / 3 : ℝ) ≤ (18 / 19 : ℝ) * L ^ 3 := by
      have hpow : (2 / Real.sqrt 3) ^ 3 ≤ L ^ 3 :=
        pow_le_pow_left₀ (by positivity) hW 3
      have hval : (4 / 3 : ℝ) ≤ (18 / 19 : ℝ) * (2 / Real.sqrt 3) ^ 3 := by
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hrt_le : Real.sqrt 3 ≤ 36 / 19 := by nlinarith
        have hcube : (2 / Real.sqrt 3) ^ 3 = 8 / (3 * Real.sqrt 3) := by
          rw [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, pow_succ, hsq]
        rw [hcube]
        rw [show (18 / 19 : ℝ) * (8 / (3 * Real.sqrt 3)) = 48 / (19 * Real.sqrt 3) by ring]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    exact OMA.P_regular_octahedra_densest_packing_18_19_R2_H1_R1_H1.volume_octahedron_le.trans
      (ENNReal.ofReal_le_ofReal hineq)
