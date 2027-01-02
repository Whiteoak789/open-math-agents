import OMAStatements.S_mo_221599

open OMA.S_mo_221599 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_221599.main := by
  rintro ⟨C, hC⟩
  let k := 4*|C|+4
  have hk : 4 ≤ k := by simp [k]
  let s : Finset Plane := {(-3,-k), (-3,k), (1,0)}
  let p : Plane → ℝ := fun q => (q.1+3)*k/4
  have hc : ∀ x y : Plane, y ∈ cell s x ↔ sqDist y x ≤ sqDist y (-3,-k) ∧
      sqDist y x ≤ sqDist y (-3,k) ∧ sqDist y x ≤ sqDist y (1,0) := by simp [cell, s]
  have hv : 0 < volume (cell s (-1,0)) ∧ volume (cell s (-1,0)) < ⊤ := by
    constructor
    · refine ((isOpen_Ioo.prod isOpen_Ioo).measure_pos volume ⟨((-1/2 : ℝ), (0 : ℝ)), by norm_num⟩).trans_le
        (measure_mono (show Ioo (-1 : ℝ) 0 ×ˢ Ioo (-1 : ℝ) 1 ⊆ cell s (-1,0) from ?_))
      rintro y ⟨⟨h1, h2⟩, h3, h4⟩
      simp only [hc, sqDist]
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · refine (measure_mono (show cell s (-1,0) ⊆ Icc (-(k^2,k)) (0,k) from fun y hy => ?_)).trans_lt
        isCompact_Icc.measure_lt_top
      simp only [hc, sqDist] at hy
      obtain ⟨h1, h2, h3⟩ := hy
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp <;> nlinarith
  let f : Plane →ₗ[ℝ] Plane := (LinearMap.mulLeft ℝ 2).prodMap LinearMap.id
  have half : cell s (-1,0) ∩ cell s (1,0) = f ⁻¹' cell s (-1,0) := by
    ext y
    simp [hc, sqDist, f]
    grind
  have hmid : interpolant s p (-1,0) = k/2 := by
    have : (volume (cell s (-1,0))).toReal ≠ 0 := (ENNReal.toReal_pos hv.1.ne' hv.2.ne).ne'
    rw [interpolant, if_neg (by norm_num [s]), Finset.sum_eq_single (1,0), half,
      Measure.addHaar_preimage_linearMap volume (by simp [f, LinearMap.det_prodMap])]
    · norm_num [p, f, LinearMap.det_prodMap]
      field_simp
    · norm_num [s, p]
    · simp [s]
  have h1 : dataLip s p ≤ 1 := by
    refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine div_le_one_of_le₀ (Real.abs_le_sqrt ?_) (Real.sqrt_nonneg _)
    simp [s] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num [p, sqDist] <;> nlinarith
  have h0 : 0 ≤ dataLip s p :=
    Real.sSup_nonneg fun _ ⟨_, _, _, _, h⟩ => h ▸ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have ha : (1,0) ∈ s := by simp [s]
  have := hC s ⟨_, ha⟩ p (-1,0) (1,0) (Or.inr hv) (Or.inl ha) (by norm_num)
  rw [hmid] at this
  norm_num [interpolant, ha, euclidDist, sqDist, p, div_le_iff₀, abs_le] at this
  linarith [this.1, show k = 4*|C|+4 from rfl, mul_le_mul (le_abs_self C) h1 h0 (abs_nonneg C)]
