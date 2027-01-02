import OMAReductions.R_Arxiv_id2303_01089_conjecture_1_3_R2

-- Step Arxiv.id2303_01089.conjecture_1_3.R2.H1: hypothesis H1 of reduction Arxiv.id2303_01089.conjecture_1_3.R2
-- Credit: @megasnappyjay
-- H1 := ∀ {p : ℕ}, 2 ≤ p →     ∀ (ν : Measure UnitAddCircle) [IsFiniteMeasure ν],       Measure.AbsolutelyContinuous ν volume →       MeasurePreserving (Arxiv.id2303_01089.Tn p) ν ν →       ν = ν Set.univ • volume

open MeasureTheory UnitAddCircle
open scoped ENNReal

namespace OMA.Proof_Arxiv_2303_01089_R2_H1

private lemma volume_eq_haar :
    (volume : Measure UnitAddCircle) = @AddCircle.haarAddCircle 1 ⟨by norm_num⟩ := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private lemma fourier_Tn (p : ℕ) (k : ℤ) (x : UnitAddCircle) :
    fourier (T := (1 : ℝ)) k (Arxiv.id2303_01089.Tn p x) =
      fourier (T := (1 : ℝ)) ((p : ℤ) * k) x := by
  change fourier (T := (1 : ℝ)) k (p • x) = fourier (T := (1 : ℝ)) ((p : ℤ) * k) x
  rw [fourier_apply, fourier_apply]
  congr 1
  rw [mul_comm, mul_zsmul, natCast_zsmul]

private lemma integral_fourier_pow {p : ℕ} {ν : Measure UnitAddCircle}
    (hmp : MeasurePreserving (Arxiv.id2303_01089.Tn p) ν ν) (k : ℤ) :
    ∀ m : ℕ,
      ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂ν =
        ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) ((p : ℤ) ^ m * k) x ∂ν
  | 0 => by simp
  | m + 1 => by
    rw [integral_fourier_pow hmp k m]
    have hstep :
        ∫ y : UnitAddCircle, fourier (T := (1 : ℝ)) ((p : ℤ) ^ m * k) y ∂ν =
          ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) ((p : ℤ) ^ m * k)
            (Arxiv.id2303_01089.Tn p x) ∂ν := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable
        (fourier (T := (1 : ℝ)) ((p : ℤ) ^ m * k)).continuous.aestronglyMeasurable
    rw [hstep]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [fourier_Tn]
    rw [show (p : ℤ) * ((p : ℤ) ^ m * k) = (p : ℤ) ^ (m + 1) * k by ring]

private lemma integral_continuous_continuous (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ] :
    Continuous (fun h : C(UnitAddCircle, ℂ) => ∫ x : UnitAddCircle, h x ∂ρ) := by
  rw [Metric.continuous_iff]
  intro h₁ ε hε
  set C : ℝ := (ρ Set.univ).toReal + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun h₂ hdist => ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hi₁ : Integrable (fun x => h₁ x) ρ :=
    h₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun x => h₂ x) ρ :=
    h₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hi₂ hi₁]
  have hle :
      ‖∫ x : UnitAddCircle, (h₂ x - h₁ x) ∂ρ‖ ≤ ‖h₂ - h₁‖ * ρ.real Set.univ := by
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => ?_)
    exact ContinuousMap.norm_coe_le_norm (h₂ - h₁) x
  have hreal : ρ.real Set.univ = (ρ Set.univ).toReal := rfl
  rw [hreal] at hle
  have hle2 : ‖h₂ - h₁‖ * (ρ Set.univ).toReal ≤ ‖h₂ - h₁‖ * C :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hlt : ‖h₂ - h₁‖ * C < ε := by
    calc ‖h₂ - h₁‖ * C < (ε / C) * C := mul_lt_mul_of_pos_right hdist hC
      _ = ε := div_mul_cancel₀ ε hC.ne'
  linarith

private lemma integral_fourier_eq_zero_of_ne_zero {p : ℕ} (hp : 2 ≤ p)
    {ν : Measure UnitAddCircle} [IsFiniteMeasure ν]
    (hac : Measure.AbsolutelyContinuous ν volume)
    (hmp : MeasurePreserving (Arxiv.id2303_01089.Tn p) ν ν)
    {k : ℤ} (hk : k ≠ 0) :
    ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂ν = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let haar : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hvh : (volume : Measure UnitAddCircle) = haar := volume_eq_haar
  let f : UnitAddCircle → ℂ := fun x => ((ν.rnDeriv volume x).toReal : ℂ)
  have hf_real_int : Integrable (fun x => (ν.rnDeriv volume x).toReal) volume := by
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
    exact ne_top_of_le_ne_top (measure_ne_top ν Set.univ) Measure.lintegral_rnDeriv_le
  have hf_int_vol : Integrable f volume := Complex.ofRealCLM.integrable_comp hf_real_int
  have hf_int : Integrable f haar := by
    rwa [← hvh]
  have hf_mem : MemLp f 1 haar := memLp_one_iff_integrable.mpr hf_int
  let fL1 : Lp ℂ 1 haar := hf_mem.toLp f
  have hrepr : ∀ n : ℤ,
      ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) n x ∂ν =
        fourierCoeff (T := (1 : ℝ)) f (-n) := by
    intro n
    have hwd : volume.withDensity (ν.rnDeriv volume) = ν :=
      Measure.withDensity_rnDeriv_eq ν volume hac
    rw [← hwd, integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top ν volume)]
    rw [fourierCoeff, ← volume_eq_haar]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [f, Complex.real_smul, smul_eq_mul, mul_comm]
  suffices hzero : ∀ ε : ℝ, 0 < ε → ‖∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂ν‖ < ε by
    by_contra hne
    have hpos : 0 < ‖∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂ν‖ := norm_pos_iff.mpr hne
    exact lt_irrefl _ (hzero _ hpos)
  intro ε hε
  have htop : (Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 1))).topologicalClosure = ⊤ :=
    span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := 1) (by norm_num)
  have hf_cl : fL1 ∈ closure (Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 1)) :
      Set (Lp ℂ 1 haar)) := by
    have : fL1 ∈ (Submodule.span ℂ (Set.range (fourierLp (T := (1 : ℝ)) 1))).topologicalClosure := by
      rw [htop]
      trivial
    exact this
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hf_cl ε hε
  rw [dist_eq_norm] at hg_dist
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg_mem
  let S : Finset ℤ := c.support
  let N : ℕ := S.sup Int.natAbs + 1
  let n : ℤ := (p : ℤ) ^ N * k
  have hnotmem : -n ∉ S := by
    intro hmem
    have hle_sup : (-n).natAbs ≤ S.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
    have hlt_N : (-n).natAbs < N := Nat.lt_succ_of_le hle_sup
    have hk_pos : 1 ≤ k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk)
    have hpow : 2 ^ N ≤ p ^ N := Nat.pow_le_pow_left hp N
    have hN_lt : N < 2 ^ N := Nat.lt_two_pow_self
    have habs : (-n).natAbs = p ^ N * k.natAbs := by
      simp [n, Int.natAbs_mul, Int.natAbs_pow]
    have hge : 2 ^ N ≤ (-n).natAbs := by
      rw [habs]
      calc 2 ^ N = 2 ^ N * 1 := (mul_one _).symm
        _ ≤ p ^ N * k.natAbs := Nat.mul_le_mul hpow hk_pos
    omega
  let g0 : UnitAddCircle → ℂ := fun x => ∑ j ∈ S, c j * fourier (T := (1 : ℝ)) j x
  have hg_eq_sum : g = ∑ j ∈ S, c j • fourierLp (T := (1 : ℝ)) 1 j := by
    rw [← hc]
    rfl
  have hg_ae : (g : UnitAddCircle → ℂ) =ᵐ[haar] g0 := by
    have hsum_ae : ∀ T : Finset ℤ,
        ((∑ j ∈ T, c j • fourierLp (T := (1 : ℝ)) 1 j : Lp ℂ 1 haar) : UnitAddCircle → ℂ)
          =ᵐ[haar] fun x => ∑ j ∈ T, c j * fourier (T := (1 : ℝ)) j x := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 1 haar] with x hx
        simpa using hx
      | @insert a T ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • fourierLp (T := (1 : ℝ)) 1 a)
            (∑ j ∈ T, c j • fourierLp (T := (1 : ℝ)) 1 j),
          Lp.coeFn_smul (c a) (fourierLp (T := (1 : ℝ)) 1 a),
          coeFn_fourierLp (T := (1 : ℝ)) 1 a, ih] with x hadd hsmul hf hih
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hf, smul_eq_mul, hih, Finset.sum_insert ha]
    rw [hg_eq_sum]
    exact hsum_ae S
  have hg0_fc : fourierCoeff (T := (1 : ℝ)) g0 (-n) = 0 := by
    have hint_j : ∀ j ∈ S, Integrable (fun x => c j * fourier (T := (1 : ℝ)) j x) haar := by
      intro j _
      exact ((continuous_const.mul (fourier (T := (1 : ℝ)) j).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hg0_eq : g0 = ∑ j ∈ S, fun x => c j * fourier (T := (1 : ℝ)) j x := by
      ext x
      simp [g0]
    have hsum : fourierCoeff (T := (1 : ℝ)) g0 =
        ∑ j ∈ S, fourierCoeff (T := (1 : ℝ)) (fun x => c j * fourier (T := (1 : ℝ)) j x) := by
      rw [hg0_eq]
      exact fourierCoeff.sum (T := (1 : ℝ)) S
        (fun j x => c j * fourier (T := (1 : ℝ)) j x) hint_j
    rw [hsum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    have hne : -n ≠ j := fun heq => hnotmem (heq ▸ hj)
    simp [Pi.single_eq_of_ne hne]
  have hsub_ae : ((fL1 - g : Lp ℂ 1 haar) : UnitAddCircle → ℂ) =ᵐ[haar] fun x => f x - g0 x := by
    filter_upwards [Lp.coeFn_sub fL1 g, hf_mem.coeFn_toLp, hg_ae] with x h1 h2 h3
    rw [h1]
    change (hf_mem.toLp f : UnitAddCircle → ℂ) x - (g : UnitAddCircle → ℂ) x = f x - g0 x
    rw [h2, h3]
  have hg0_int : Integrable g0 haar :=
    ((continuous_finsetSum S fun j _ =>
      continuous_const.mul (fourier (T := (1 : ℝ)) j).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [integral_fourier_pow hmp k N, hrepr n]
  calc
    ‖fourierCoeff (T := (1 : ℝ)) f (-n)‖
        = ‖fourierCoeff (T := (1 : ℝ)) f (-n) - fourierCoeff (T := (1 : ℝ)) g0 (-n)‖ := by
          rw [hg0_fc, sub_zero]
    _ = ‖∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) n x • (f x - g0 x) ∂haar‖ := by
          rw [fourierCoeff, fourierCoeff, neg_neg, ← integral_sub
            (hf_int.fourier_smul _) (hg0_int.fourier_smul _)]
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [smul_eq_mul]
          ring
    _ ≤ ∫ x : UnitAddCircle, ‖fourier (T := (1 : ℝ)) n x • (f x - g0 x)‖ ∂haar :=
          norm_integral_le_integral_norm _
    _ = ∫ x : UnitAddCircle, ‖f x - g0 x‖ ∂haar := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    _ = ∫ x : UnitAddCircle, ‖((fL1 - g : Lp ℂ 1 haar) : UnitAddCircle → ℂ) x‖ ∂haar := by
          refine integral_congr_ae ?_
          filter_upwards [hsub_ae] with x hx
          rw [hx]
    _ = ‖fL1 - g‖ := (L1.norm_eq_integral_norm (fL1 - g)).symm
    _ < ε := hg_dist

end OMA.Proof_Arxiv_2303_01089_R2_H1

theorem OMA.solution : OMA.R_Arxiv_id2303_01089_conjecture_1_3_R2.H1 := by
  intro p hp ν hfin hac hmp
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let μ : Measure UnitAddCircle := ν Set.univ • (volume : Measure UnitAddCircle)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (ν Set.univ • (volume : Measure UnitAddCircle)) Set.univ < ⊤
    rw [Measure.smul_apply, smul_eq_mul, UnitAddCircle.measure_univ, mul_one]
    exact measure_lt_top ν Set.univ
  let M : Submodule ℂ C(UnitAddCircle, ℂ) :=
    { carrier := {h | ∫ x : UnitAddCircle, h x ∂ν = ∫ x : UnitAddCircle, h x ∂μ}
      zero_mem' := by simp
      add_mem' := by
        intro h₁ h₂ hh₁ hh₂
        change ∫ x, (h₁ x + h₂ x) ∂ν = ∫ x, (h₁ x + h₂ x) ∂μ
        rw [integral_add
          (h₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (h₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          integral_add
          (h₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (h₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          hh₁, hh₂]
      smul_mem' := by
        intro c h hh
        change ∫ x, c • h x ∂ν = ∫ x, c • h x ∂μ
        rw [integral_smul, integral_smul, hh] }
  have hM_closed : IsClosed (M : Set C(UnitAddCircle, ℂ)) :=
    isClosed_eq (OMA.Proof_Arxiv_2303_01089_R2_H1.integral_continuous_continuous ν)
      (OMA.Proof_Arxiv_2303_01089_R2_H1.integral_continuous_continuous μ)
  have hfourier_mem : Set.range (fourier (T := (1 : ℝ))) ⊆ (M : Set C(UnitAddCircle, ℂ)) := by
    rintro _ ⟨k, rfl⟩
    change ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂ν =
      ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂μ
    by_cases hk : k = 0
    · subst hk
      simp only [fourier_zero, integral_const, Complex.real_smul, mul_one, μ,
        measureReal_def, Measure.smul_apply, smul_eq_mul, UnitAddCircle.measure_univ]
    · rw [OMA.Proof_Arxiv_2303_01089_R2_H1.integral_fourier_eq_zero_of_ne_zero hp hac hmp hk]
      have hvol : ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂volume = 0 := by
        rw [OMA.Proof_Arxiv_2303_01089_R2_H1.volume_eq_haar]
        have hfc := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
        simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, Pi.single_eq_of_ne (Ne.symm hk)] at hfc
        exact hfc
      change 0 = ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂(ν Set.univ • volume)
      rw [integral_smul_measure, hvol, smul_zero]
  have hM_top : M = ⊤ := by
    have hle : (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure ≤ M :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hfourier_mem) hM_closed
    rw [span_fourier_closure_eq_top (T := (1 : ℝ))] at hle
    exact top_unique hle
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  let Φ : C(UnitAddCircle, ℂ) :=
    ⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  have hΦ : Φ ∈ M := by
    rw [hM_top]
    trivial
  have hC : ∫ x : UnitAddCircle, Φ x ∂ν = ∫ x : UnitAddCircle, Φ x ∂μ := hΦ
  have hre : Complex.reCLM (∫ x : UnitAddCircle, Φ x ∂ν) =
      Complex.reCLM (∫ x : UnitAddCircle, Φ x ∂μ) := congrArg Complex.reCLM hC
  rw [← Complex.reCLM.integral_comp_comm
      (Φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← Complex.reCLM.integral_comp_comm
      (Φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hre
  change ∫ x : UnitAddCircle, φ x ∂ν = ∫ x : UnitAddCircle, φ x ∂μ
  simpa only [Φ, ContinuousMap.coe_mk, Complex.reCLM_apply, Complex.ofReal_re] using hre
