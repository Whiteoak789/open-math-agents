import OMAStatements.S_mo_441037_c3
import Mathlib

open OMA.S_mo_441037_c3 MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

/-! ## Helper: Independence of a product-indexed family from a finite-marginal criterion -/

private lemma indepFun_pi_of_finset {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ι → Ω → α) (Y : Ω → β)
    (hF : ∀ i, Measurable (F i)) (hY : Measurable Y)
    (hfin : ∀ I : Finset ι, IndepFun (fun ω (i : I) => F i.val ω) Y P) :
    IndepFun (fun ω i => F i ω) Y P := by
  classical
  have hm : Measurable (fun ω i => F i ω) := measurable_pi_lambda _ hF
  change Indep (MeasurableSpace.comap (fun ω i => F i ω) inferInstance)
    (MeasurableSpace.comap Y inferInstance) P
  have hsup : MeasurableSpace.comap (fun ω i => F i ω) inferInstance =
      ⨆ I : Finset ι, MeasurableSpace.comap (fun ω (i : I) => F i.val ω) inferInstance := by
    apply le_antisymm
    · rw [show (inferInstance : MeasurableSpace (ι → α)) =
          ⨆ i : ι, MeasurableSpace.comap (fun f : ι → α => f i) inferInstance from rfl,
          MeasurableSpace.comap_iSup]
      refine iSup_le fun i => ?_
      rw [MeasurableSpace.comap_comp]
      refine le_iSup_of_le {i} ?_
      have heq : ((fun f : ι → α => f i) ∘ fun ω j => F j ω) =
          (fun f : ({i} : Finset ι) → α => f ⟨i, Finset.mem_singleton_self i⟩) ∘
          (fun ω (j : ({i} : Finset ι)) => F j.val ω) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    · refine iSup_le fun I => ?_
      have heq : (fun ω (i : I) => F i.val ω) =
          I.restrict ∘ (fun ω i => F i ω) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Finset.measurable_restrict I).comap_le
  rw [hsup]
  refine indep_iSup_of_directed_le (fun I => hfin I) ?_ ?_ ?_
  · intro I
    exact (measurable_pi_lambda _ fun i : I => hF i.val).comap_le
  · exact hY.comap_le
  · intro I J
    refine ⟨I ∪ J, ?_, ?_⟩
    · have heq : (fun ω (i : I) => F i.val ω) =
          Finset.restrict₂ (π := fun _ => α) (Finset.subset_union_left : I ⊆ I ∪ J) ∘
          (fun ω (i : (I ∪ J : Finset ι)) => F i.val ω) := by
        funext ω i; rfl
      dsimp only
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Finset.measurable_restrict₂ _).comap_le
    · have heq : (fun ω (i : J) => F i.val ω) =
          Finset.restrict₂ (π := fun _ => α) (Finset.subset_union_right : J ⊆ I ∪ J) ∘
          (fun ω (i : (I ∪ J : Finset ι)) => F i.val ω) := by
        funext ω i; rfl
      dsimp only
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Finset.measurable_restrict₂ _).comap_le

private lemma indepFun_pi_of_charFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ι → Ω → ℝ) (Y : Ω → ℝ)
    (hF : ∀ i, Measurable (F i)) (hY : Measurable Y)
    (hcf : ∀ (I : Finset ι) (u : I → ℝ) (v : ℝ),
      (∫ ω, Complex.exp (Complex.I * ((∑ i : I, u i * F i.val ω + v * Y ω : ℝ) : ℂ)) ∂P) =
      (∫ ω, Complex.exp (Complex.I * ((∑ i : I, u i * F i.val ω : ℝ) : ℂ)) ∂P) *
      (∫ ω, Complex.exp (Complex.I * ((v * Y ω : ℝ) : ℂ)) ∂P)) :
    IndepFun (fun ω i => F i ω) Y P := by
  refine indepFun_pi_of_finset F Y hF hY fun I => ?_
  classical
  have hXI : Measurable (fun ω (i : I) => F i.val ω) :=
    measurable_pi_lambda _ fun i => hF i.val
  let e : (I → ℝ) ≃L[ℝ] EuclideanSpace ℝ I := (EuclideanSpace.equiv I ℝ).symm
  have he_meas : Measurable e := e.continuous.measurable
  have hIndepE : IndepFun (fun ω => e (fun i : I => F i.val ω)) Y P := by
    rw [indepFun_iff_charFunDual_prod (X := fun ω => e (fun i : I => F i.val ω))
      (he_meas.comp hXI).aemeasurable hY.aemeasurable]
    intro L
    let L1 : StrongDual ℝ (EuclideanSpace ℝ I) := L.comp (ContinuousLinearMap.inl ℝ _ _)
    let L2 : StrongDual ℝ ℝ := L.comp (ContinuousLinearMap.inr ℝ _ _)
    let u : I → ℝ := fun i => L1 (EuclideanSpace.single i 1)
    let v : ℝ := L2 1
    have hL1 : ∀ x : EuclideanSpace ℝ I, L1 x = ∑ i : I, u i * x i := by
      intro x
      have hx : x = ∑ i : I, x i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, smul_eq_mul, u, mul_comm]
    have hL2 : ∀ y : ℝ, L2 y = v * y := by
      intro y
      have hy : y = y • (1 : ℝ) := (mul_one y).symm
      calc L2 y = L2 (y • (1 : ℝ)) := by rw [← hy]
        _ = y • L2 1 := L2.map_smul y 1
        _ = v * y := by simp [smul_eq_mul, v, mul_comm]
    have hL : ∀ p : EuclideanSpace ℝ I × ℝ, L p = (∑ i : I, u i * p.1 i) + v * p.2 := by
      intro p
      have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
      conv_lhs => rw [hp]
      rw [map_add]
      change L1 p.1 + L2 p.2 = _
      rw [hL1, hL2]
    have hLHS : charFunDual (P.map (fun ω => (e (fun i : I => F i.val ω), Y ω))) L =
        ∫ ω, Complex.exp (Complex.I * ((∑ i : I, u i * F i.val ω + v * Y ω : ℝ) : ℂ)) ∂P := by
      rw [charFunDual_apply]
      rw [integral_map (φ := fun ω => (e (fun i : I => F i.val ω), Y ω))
        ((he_meas.comp hXI).prodMk hY).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      congr 1
      rw [hL]
      simp [e, mul_comm]
    have hR1 : charFunDual (P.map (fun ω => e (fun i : I => F i.val ω))) L1 =
        ∫ ω, Complex.exp (Complex.I * ((∑ i : I, u i * F i.val ω : ℝ) : ℂ)) ∂P := by
      rw [charFunDual_apply]
      rw [integral_map (φ := fun ω => e (fun i : I => F i.val ω))
        (he_meas.comp hXI).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      congr 1
      rw [hL1]
      simp [e, mul_comm]
    have hR2 : charFunDual (P.map Y) L2 =
        ∫ ω, Complex.exp (Complex.I * ((v * Y ω : ℝ) : ℂ)) ∂P := by
      rw [charFunDual_apply]
      rw [integral_map (φ := Y) hY.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      congr 1
      rw [hL2]
      simp [mul_comm]
    rw [hLHS, hR1, hR2, hcf I u v]
  have heq : (fun ω (i : I) => F i.val ω) = e.symm ∘ (fun ω => e (fun i : I => F i.val ω)) := by
    ext ω i; simp
  rw [heq]
  exact hIndepE.comp e.symm.continuous.measurable measurable_id

/-! ## Lévy–Ciesielski construction of continuous real Brownian motion on `[0, 1]` -/

private noncomputable def height (k : ℕ) : ℝ := Real.sqrt (1 / (2 : ℝ) ^ (k + 2))

private lemma height_sq (k : ℕ) : height k ^ 2 = 1 / (2 : ℝ) ^ (k + 2) :=
  Real.sq_sqrt (by positivity)

private lemma height_nonneg (k : ℕ) : 0 ≤ height k := Real.sqrt_nonneg _

private noncomputable def tent (k j : ℕ) (t : ℝ) : ℝ :=
  height k * max 0 (1 - (2 : ℝ) ^ (k + 1) * |t - (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)|)

private lemma tent_nonneg (k j : ℕ) (t : ℝ) : 0 ≤ tent k j t :=
  mul_nonneg (height_nonneg k) (le_max_left _ _)

private lemma tent_le_height (k j : ℕ) (t : ℝ) : tent k j t ≤ height k := by
  have h1 : max 0 (1 - (2 : ℝ) ^ (k + 1) * |t - (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)|) ≤ 1 := by
    refine max_le (by norm_num) ?_
    have : 0 ≤ (2 : ℝ) ^ (k + 1) * |t - (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)| := by positivity
    linarith
  exact mul_le_of_le_one_right (height_nonneg k) h1

private lemma continuous_tent (k j : ℕ) : Continuous (tent k j) := by
  unfold tent
  fun_prop

private lemma tent_eq_zero_of_outside (k j : ℕ) (t : ℝ)
    (h : t ≤ (j : ℝ) / (2 : ℝ) ^ k ∨ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ t) :
    tent k j t = 0 := by
  unfold tent
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have habs : 1 ≤ (2 : ℝ) ^ (k + 1) * |t - (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)| := by
    rw [show (2 : ℝ) ^ (k + 1) * |t - (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)| =
        |(2 : ℝ) ^ (k + 1) * (t - (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1))| by
      rw [abs_mul, abs_of_pos hpos]]
    have hmul : (2 : ℝ) ^ (k + 1) * (t - (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)) =
        (2 : ℝ) ^ (k + 1) * t - (2 * j + 1 : ℝ) := by field_simp
    rw [hmul]
    rcases h with hl | hr
    · have : (2 : ℝ) ^ (k + 1) * t ≤ 2 * j := by
        have h' : (2 : ℝ) ^ k * t ≤ j := by
          rwa [le_div_iff₀ (by positivity), mul_comm] at hl
        rw [pow_succ]; linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : 2 * (j + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * t := by
        have h' : (j + 1 : ℝ) ≤ (2 : ℝ) ^ k * t := by
          have : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
          rw [this, div_le_iff₀ (by positivity), mul_comm] at hr
          exact hr
        rw [pow_succ]; linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
  have : max 0 (1 - (2 : ℝ) ^ (k + 1) * |t - (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)|) = 0 :=
    max_eq_left (by linarith)
  rw [this, mul_zero]

private lemma tent_midpoint (k j : ℕ) :
    tent k j ((2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)) = height k := by
  simp [tent]

private lemma tent_dyadic_zero (N k j m : ℕ) (hk : N ≤ k) :
    tent k j ((m : ℝ) / (2 : ℝ) ^ N) = 0 := by
  have hdiv : (m : ℝ) / (2 : ℝ) ^ N = ((m * 2 ^ (k - N) : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ N * (2 : ℝ) ^ (k - N) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    push_cast
    rw [hpow]
    field_simp
  rw [hdiv]
  refine tent_eq_zero_of_outside k j _ ?_
  by_cases hle : m * 2 ^ (k - N) ≤ j
  · left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  · right
    have hge : j + 1 ≤ m * 2 ^ (k - N) := by omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast hge) (by positivity)

private noncomputable def levelSum (k : ℕ) (t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ k), ω (2 ^ k + j) * tent k j t

private noncomputable def partialBM (N : ℕ) (t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ω 0 * t + ∑ k ∈ Finset.range N, levelSum k t ω

private noncomputable def unitBM (t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ω 0 * t + ∑' k, levelSum k t ω

private lemma abs_levelSum_le (k : ℕ) (t : ℝ) (ω : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hω : ∀ j < 2 ^ k, |ω (2 ^ k + j)| ≤ M) :
    |levelSum k t ω| ≤ height k * M := by
  unfold levelSum
  by_cases hex : ∃ j ∈ Finset.range (2 ^ k), tent k j t ≠ 0
  · obtain ⟨j0, hj0, hne⟩ := hex
    have hsub : ∀ j ∈ Finset.range (2 ^ k), j ≠ j0 → tent k j t = 0 := by
      intro j _ hne_j
      have h0 : ¬(t ≤ (j0 : ℝ) / (2 : ℝ) ^ k ∨ ((j0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ t) :=
        fun h => hne (tent_eq_zero_of_outside k j0 t h)
      push Not at h0
      refine tent_eq_zero_of_outside k j t ?_
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · right
        have hle : ((j + 1 : ℕ) : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast hlt
        exact le_trans (div_le_div_of_nonneg_right hle (by positivity)) h0.1.le
      · left
        have hle : ((j0 + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
        exact le_trans h0.2.le (div_le_div_of_nonneg_right hle (by positivity))
    have hsum : ∑ j ∈ Finset.range (2 ^ k), ω (2 ^ k + j) * tent k j t =
        ω (2 ^ k + j0) * tent k j0 t :=
      Finset.sum_eq_single j0 (fun j hj hnej => by rw [hsub j hj hnej, mul_zero])
        (fun h => absurd hj0 h)
    rw [hsum, abs_mul, abs_of_nonneg (tent_nonneg k j0 t)]
    calc |ω (2 ^ k + j0)| * tent k j0 t
        ≤ M * height k := mul_le_mul (hω j0 (Finset.mem_range.mp hj0)) (tent_le_height k j0 t)
            (tent_nonneg k j0 t) hM
      _ = height k * M := mul_comm _ _
  · push Not at hex
    have hsum : ∑ j ∈ Finset.range (2 ^ k), ω (2 ^ k + j) * tent k j t = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hex j hj, mul_zero]
    rw [hsum, abs_zero]
    exact mul_nonneg (height_nonneg k) hM

private lemma levelSum_dyadic_zero (N k m : ℕ) (hk : N ≤ k) (ω : ℕ → ℝ) :
    levelSum k ((m : ℝ) / (2 : ℝ) ^ N) ω = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [tent_dyadic_zero N k j m hk, mul_zero]

private lemma unitBM_eq_partialBM_dyadic (N m : ℕ) (ω : ℕ → ℝ) :
    unitBM ((m : ℝ) / (2 : ℝ) ^ N) ω = partialBM N ((m : ℝ) / (2 : ℝ) ^ N) ω := by
  unfold unitBM partialBM
  congr 1
  exact tsum_eq_sum fun k hk => levelSum_dyadic_zero N k m (by simp at hk; omega) ω

private lemma partialBM_zero (N : ℕ) (ω : ℕ → ℝ) : partialBM N 0 ω = 0 := by
  have := (levelSum_dyadic_zero 0 · 0 (Nat.zero_le _) ω)
  unfold partialBM
  simp only [mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  simpa using this k

private lemma unitBM_zero (ω : ℕ → ℝ) : unitBM 0 ω = 0 := by
  have h := unitBM_eq_partialBM_dyadic 0 0 ω
  simpa [partialBM_zero] using h

private lemma continuous_levelSum (k : ℕ) (ω : ℕ → ℝ) : Continuous (fun t => levelSum k t ω) := by
  unfold levelSum
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_tent k j)

private lemma measurable_unitBM (t : ℝ) : Measurable (unitBM t) := by
  unfold unitBM levelSum
  refine (measurable_pi_apply 0 |>.mul measurable_const).add ?_
  refine Measurable.tsum fun k => ?_
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply _).mul measurable_const

/-! ### Gaussian tail bound and Borel–Cantelli a.s. continuity -/

private noncomputable def stdGaussPi : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

private lemma isProbabilityMeasure_stdGaussPi : IsProbabilityMeasure stdGaussPi := by
  unfold stdGaussPi
  infer_instance

private lemma gaussian_tail_le (a : ℝ) (ha : 0 < a) :
    gaussianReal 0 1 {x : ℝ | a ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) := by
  have hsub : {x : ℝ | a ≤ |x|} ⊆ {x : ℝ | a ≤ x} ∪ {x : ℝ | a ≤ -x} := by
    intro x hx
    exact le_abs.mp (show a ≤ |x| from hx)
  have hpos : gaussianReal 0 1 {x : ℝ | a ≤ x} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
      (f := fun x => Real.exp (a * x)) (ae_of_all _ fun x => (Real.exp_pos _).le)
      (integrable_exp_mul_gaussianReal a) (Real.exp (a ^ 2))
    have hset : {x : ℝ | a ≤ x} ⊆ {x : ℝ | Real.exp (a ^ 2) ≤ Real.exp (a * x)} := by
      intro x hx
      have hx' : a ≤ x := hx
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hmgf : ∫ x, Real.exp (a * x) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
      have := congr_fun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) a
      simpa [mgf] using this
    rw [hmgf] at hmark
    have hle : (gaussianReal 0 1 {x : ℝ | a ≤ x}).toReal * Real.exp (a ^ 2) ≤ Real.exp (a ^ 2 / 2) := by
      have hfin : gaussianReal 0 1 {x : ℝ | Real.exp (a ^ 2) ≤ Real.exp (a * x)} ≠ ⊤ :=
        measure_ne_top _ _
      have hm1 : gaussianReal 0 1 {x : ℝ | a ≤ x} ≤
          gaussianReal 0 1 {x : ℝ | Real.exp (a ^ 2) ≤ Real.exp (a * x)} := measure_mono hset
      have hm2 : (gaussianReal 0 1 {x : ℝ | a ≤ x}).toReal ≤
          (gaussianReal 0 1).real {x : ℝ | Real.exp (a ^ 2) ≤ Real.exp (a * x)} := by
        simpa [Measure.real_def] using ENNReal.toReal_mono hfin hm1
      have hmark' : (gaussianReal 0 1).real {x : ℝ | Real.exp (a ^ 2) ≤ Real.exp (a * x)} *
          Real.exp (a ^ 2) ≤ Real.exp (a ^ 2 / 2) := by
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hm2 (Real.exp_pos _).le) hmark'
    have hreal : (gaussianReal 0 1 {x : ℝ | a ≤ x}).toReal ≤ Real.exp (-(a ^ 2 / 2)) := by
      have hdiv : (gaussianReal 0 1 {x : ℝ | a ≤ x}).toReal ≤
          Real.exp (a ^ 2 / 2) / Real.exp (a ^ 2) := by
        rwa [le_div_iff₀ (Real.exp_pos _)]
      rwa [← Real.exp_sub, show a ^ 2 / 2 - a ^ 2 = -(a ^ 2 / 2) by ring] at hdiv
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) {x : ℝ | a ≤ x})]
    exact ENNReal.ofReal_le_ofReal hreal
  have hneg : gaussianReal 0 1 {x : ℝ | a ≤ -x} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    have hpre : {x : ℝ | a ≤ -x} = (fun x : ℝ => -x) ⁻¹' {x : ℝ | a ≤ x} := rfl
    have hneg_m : Measurable (fun x : ℝ => -x) := measurable_neg
    have hset_m : MeasurableSet {x : ℝ | a ≤ x} := measurableSet_le measurable_const measurable_id
    rw [hpre, ← Measure.map_apply hneg_m hset_m, hmap]
    exact hpos
  calc gaussianReal 0 1 {x : ℝ | a ≤ |x|}
      ≤ gaussianReal 0 1 ({x : ℝ | a ≤ x} ∪ {x : ℝ | a ≤ -x}) := measure_mono hsub
    _ ≤ gaussianReal 0 1 {x : ℝ | a ≤ x} + gaussianReal 0 1 {x : ℝ | a ≤ -x} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) + ENNReal.ofReal (Real.exp (-(a ^ 2 / 2))) :=
        add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

private lemma summable_height_mul_linear :
    Summable (fun k : ℕ => height k * (2 * ((k : ℝ) + 1))) := by
  have hgeom : Summable (fun k : ℕ => ((k : ℝ) + 1) * (3 / 4 : ℝ) ^ k) := by
    have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ 1) * (3 / 4 : ℝ) ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
    have h2 : Summable (fun k : ℕ => (3 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun k : ℕ => ((k : ℝ) + 1) * (3 / 4 : ℝ) ^ k) =
        fun k : ℕ => (k : ℝ) ^ 1 * (3 / 4 : ℝ) ^ k + (3 / 4 : ℝ) ^ k := by ext k; simp [add_mul]
    rw [heq]
    exact h1.add h2
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (height_nonneg k) (by positivity)) (fun k => ?_) (hgeom.mul_left 2)
  have hle : height k ≤ (3 / 4 : ℝ) ^ k := by
    have hsq : height k ^ 2 ≤ ((3 / 4 : ℝ) ^ k) ^ 2 := by
      rw [height_sq, ← pow_mul, mul_comm k 2, pow_mul]
      have h1 : (1 / (2 : ℝ) ^ (k + 2)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [pow_add, one_div, one_div, mul_inv, one_div_pow]
        ring
      rw [h1]
      have hpow : (1 / 2 : ℝ) ^ k ≤ ((3 / 4 : ℝ) ^ 2) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hquarter : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith
      exact le_trans hquarter hpow
    nlinarith [height_nonneg k, show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k by positivity]
  calc height k * (2 * ((k : ℝ) + 1))
      ≤ (3 / 4 : ℝ) ^ k * (2 * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 2 * (((k : ℝ) + 1) * (3 / 4 : ℝ) ^ k) := by ring

private lemma ae_continuousOn_unitBM :
    ∀ᵐ ω ∂stdGaussPi, ContinuousOn (fun t => unitBM t ω) (Set.Icc 0 1) := by
  let bad : ℕ → Set (ℕ → ℝ) :=
    fun k => ⋃ j ∈ Finset.range (2 ^ k), {ω | 2 * ((k : ℝ) + 1) ≤ |ω (2 ^ k + j)|}
  have hbad_le : ∀ k : ℕ, stdGaussPi (bad k) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2))) := by
    intro k
    have htail : ∀ j : ℕ,
        stdGaussPi {ω | 2 * ((k : ℝ) + 1) ≤ |ω (2 ^ k + j)|} ≤
          ENNReal.ofReal (2 * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2))) := by
      intro j
      have hm : MeasurableSet {x : ℝ | 2 * ((k : ℝ) + 1) ≤ |x|} :=
        measurableSet_le measurable_const continuous_abs.measurable
      have hmap : stdGaussPi.map (Function.eval (2 ^ k + j)) = gaussianReal 0 1 := by
        unfold stdGaussPi
        exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => gaussianReal 0 1) (2 ^ k + j)
      have heq : stdGaussPi {ω | 2 * ((k : ℝ) + 1) ≤ |ω (2 ^ k + j)|} =
          gaussianReal 0 1 {x : ℝ | 2 * ((k : ℝ) + 1) ≤ |x|} := by
        have hm' : Measurable (Function.eval (2 ^ k + j) : (ℕ → ℝ) → ℝ) :=
          measurable_pi_apply _
        rw [← hmap, Measure.map_apply hm' hm]
        rfl
      rw [heq]
      have h := gaussian_tail_le (2 * ((k : ℝ) + 1)) (by positivity)
      convert h using 2
      ring
    calc stdGaussPi (bad k)
        ≤ ∑ j ∈ Finset.range (2 ^ k), stdGaussPi {ω | 2 * ((k : ℝ) + 1) ≤ |ω (2 ^ k + j)|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range (2 ^ k),
            ENNReal.ofReal (2 * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2))) :=
          Finset.sum_le_sum fun j _ => htail j
      _ = (2 ^ k : ℕ) • ENNReal.ofReal (2 * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2))) := by
          simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2))) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          rw [pow_succ]
          ring
  have hsum_ne_top : ∑' k, stdGaussPi (bad k) ≠ ⊤ := by
    have hsum_real : Summable (fun k : ℕ =>
        (2 : ℝ) ^ (k + 1) * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2))) := by
      have hgeom : Summable (fun k : ℕ => (2 * Real.exp (-2)) ^ (k + 1)) := by
        have hlt : 2 * Real.exp (-2) < 1 := by
          have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
          have he2 : (4 : ℝ) < Real.exp 2 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith
          rw [Real.exp_neg]
          rw [mul_inv_lt_iff₀ (Real.exp_pos 2)]
          linarith
        exact (summable_geometric_of_lt_one (by positivity) hlt).comp_injective Nat.succ_injective
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
      rw [mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      push_cast
      nlinarith
    have hle : ∑' k : ℕ, stdGaussPi (bad k) ≤
        ENNReal.ofReal (∑' k : ℕ, (2 : ℝ) ^ (k + 1) * Real.exp (-(2 * ((k : ℝ) + 1) ^ 2))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real]
      exact ENNReal.tsum_le_tsum hbad_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hlimsup : stdGaussPi (limsup bad atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  have hae : ∀ᵐ ω ∂stdGaussPi, ω ∉ limsup bad atTop := by
    rw [ae_iff]
    simpa using hlimsup
  filter_upwards [hae] with ω hω
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hω
  have hbound : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖levelSum k t ω‖ ≤
        if k < K then height k * (∑ j ∈ Finset.range (2 ^ k), |ω (2 ^ k + j)|)
        else height k * (2 * ((k : ℝ) + 1)) := by
    intro k t _
    by_cases hk : k < K
    · simp only [hk, ite_true, Real.norm_eq_abs]
      refine abs_levelSum_le k t ω _ (Finset.sum_nonneg fun j _ => abs_nonneg _) fun j hj => ?_
      exact Finset.single_le_sum (fun i _ => abs_nonneg (ω (2 ^ k + i))) (Finset.mem_range.mpr hj)
    · simp only [hk, ite_false, Real.norm_eq_abs]
      have hgood := hK k (by omega)
      simp only [bad, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists, not_le] at hgood
      exact abs_levelSum_le k t ω (2 * ((k : ℝ) + 1)) (by positivity) fun j hj => (hgood j hj).le
  have hsumm : Summable (fun k : ℕ =>
      if k < K then height k * (∑ j ∈ Finset.range (2 ^ k), |ω (2 ^ k + j)|)
      else height k * (2 * ((k : ℝ) + 1))) := by
    refine (summable_nat_add_iff K).mp ?_
    have : (fun n : ℕ =>
        if n + K < K then height (n + K) * (∑ j ∈ Finset.range (2 ^ (n + K)), |ω (2 ^ (n + K) + j)|)
        else height (n + K) * (2 * (((n + K : ℕ) : ℝ) + 1))) =
        fun n => height (n + K) * (2 * (((n + K : ℕ) : ℝ) + 1)) := by
      ext n
      simp
    rw [this]
    exact (summable_nat_add_iff K).mpr summable_height_mul_linear
  unfold unitBM
  refine (continuousOn_const.mul continuousOn_id).add ?_
  exact continuousOn_tsum (fun k => (continuous_levelSum k ω).continuousOn) hsumm hbound

/-! ### Exact joint characteristic function on dyadic grids -/

private lemma charFun_level_increment (N : ℕ) (u : ℕ → ℝ) :
    ∫ ω, Complex.exp (Complex.I *
      ((∑ j ∈ Finset.range (2 ^ N),
        u j * (partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω -
               partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω) : ℝ) : ℂ)) ∂stdGaussPi =
    Complex.exp (-(∑ j ∈ Finset.range (2 ^ N), (u j : ℂ) ^ 2) / (2 * (2 : ℂ) ^ N)) := by
  have : IsProbabilityMeasure stdGaussPi := isProbabilityMeasure_stdGaussPi
  induction N generalizing u with
  | zero =>
    have hsimp : ∀ ω : ℕ → ℝ,
        ∑ j ∈ Finset.range (2 ^ 0),
          u j * (partialBM 0 (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 0) ω -
                 partialBM 0 ((j : ℝ) / (2 : ℝ) ^ 0) ω) = u 0 * ω 0 := by
      intro ω
      simp [partialBM]
    simp_rw [hsimp]
    have hmap : stdGaussPi.map (Function.eval 0) = gaussianReal 0 1 := by
      unfold stdGaussPi
      exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => gaussianReal 0 1) 0
    have hcf : ∫ ω, Complex.exp (Complex.I * ((u 0 * ω 0 : ℝ) : ℂ)) ∂stdGaussPi =
        charFun (gaussianReal 0 1) (u 0) := by
      rw [← hmap, charFun_apply_real, integral_map (measurable_pi_apply 0).aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        congr 1; push_cast; ring
      · exact (by fun_prop : Continuous fun x : ℝ =>
          Complex.exp ((u 0 : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
    rw [hcf, charFun_gaussianReal]
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Complex.ofReal_zero, mul_zero,
      zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one, one_mul, mul_one]
    congr 1
    push_cast
    ring
  | succ N ih =>
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω =>
      partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω - partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω
    let u1 : ℕ → ℝ := fun j => (u (2 * j) + u (2 * j + 1)) / 2
    let u2 : ℕ → ℝ := fun j => (u (2 * j) - u (2 * j + 1)) * height N
    have hstep : ∀ ω : ℕ → ℝ,
        ∑ i ∈ Finset.range (2 ^ (N + 1)),
          u i * (partialBM (N + 1) (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) ω -
                 partialBM (N + 1) ((i : ℝ) / (2 : ℝ) ^ (N + 1)) ω) =
        (∑ j ∈ Finset.range (2 ^ N), u1 j * Y j ω) +
        (∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j)) := by
      intro ω
      have hpair : ∀ (f : ℕ → ℝ),
          ∑ i ∈ Finset.range (2 ^ (N + 1)), f i =
          ∑ j ∈ Finset.range (2 ^ N), (f (2 * j) + f (2 * j + 1)) := by
        intro f
        rw [show 2 ^ (N + 1) = 2 * 2 ^ N by rw [pow_succ]; ring]
        induction 2 ^ N with
        | zero => simp
        | succ m ihm =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ihm]
          ring
      rw [hpair, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < 2 ^ N := Finset.mem_range.mp hj
      have hleft : partialBM (N + 1) (((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) ω =
          partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω := by
        unfold partialBM
        rw [show ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) = (j : ℝ) / (2 : ℝ) ^ N by
          push_cast; rw [pow_succ]; field_simp]
        rw [Finset.sum_range_succ, levelSum_dyadic_zero N N j le_rfl]
        simp
      have hright : partialBM (N + 1) (((2 * j + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) ω =
          partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω := by
        unfold partialBM
        rw [show ((2 * j + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) = ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N by
          push_cast; rw [pow_succ]; field_simp]
        rw [Finset.sum_range_succ, levelSum_dyadic_zero N N (j + 1) le_rfl]
        simp
      have hmid : partialBM (N + 1) (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) ω =
          (partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω +
           partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω) / 2 +
          height N * ω (2 ^ N + j) := by
        have hlin : ∀ (k : ℕ) (hk : k < N),
            levelSum k (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) ω =
            (levelSum k ((j : ℝ) / (2 : ℝ) ^ N) ω +
             levelSum k (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω) / 2 := by
          intro k hk
          unfold levelSum
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ => ?_
          suffices ht : tent k r (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) =
              (tent k r ((j : ℝ) / (2 : ℝ) ^ N) +
               tent k r (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)) / 2 by
            rw [ht]; ring
          -- tent k r is affine on each interval of length 1 / 2^(k+1), which contains [j/2^N, (j+1)/2^N]!
          have ha_eq : (j : ℝ) / (2 : ℝ) ^ N = ((j : ℝ) / (2 : ℝ) ^ N) := rfl
          set a : ℝ := (j : ℝ) / (2 : ℝ) ^ N
          set b : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N
          have hmid_eq : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) = (a + b) / 2 := by
            dsimp only [a, b]; push_cast; rw [pow_succ]; field_simp; ring
          rw [hmid_eq]
          set c : ℝ := (2 * r + 1 : ℝ) / (2 : ℝ) ^ (k + 1)
          set L : ℝ := (r : ℝ) / (2 : ℝ) ^ k
          set U : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
          have hstep_le : ∀ x y : ℝ, (k + 1 ≤ N) →
              (x = a ∧ y = b) →
              (b ≤ L ∨ U ≤ a ∨ (L ≤ a ∧ b ≤ c) ∨ (c ≤ a ∧ b ≤ U)) := by
            intro _ _ hkn _
            have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (N - (k + 1)) := by
              rw [← pow_add, Nat.add_sub_cancel' hkn]
            let s : ℕ := 2 ^ (N - (k + 1))
            have hs_pos : 0 < s := by positivity
            have ha_s : a = (j : ℝ) / ((2 : ℝ) ^ (k + 1) * (s : ℝ)) := by
              dsimp only [a, s]; rw [hpow]; push_cast; rfl
            have hb_s : b = ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (k + 1) * (s : ℝ)) := by
              dsimp only [b, s]; rw [hpow]; push_cast; rfl
            have hL_s : L = ((2 * r * s : ℕ) : ℝ) / ((2 : ℝ) ^ (k + 1) * (s : ℝ)) := by
              dsimp only [L]; rw [pow_succ]; push_cast; field_simp
            have hc_s : c = (((2 * r + 1) * s : ℕ) : ℝ) / ((2 : ℝ) ^ (k + 1) * (s : ℝ)) := by
              dsimp only [c]; push_cast; field_simp
            have hU_s : U = (((2 * r + 2) * s : ℕ) : ℝ) / ((2 : ℝ) ^ (k + 1) * (s : ℝ)) := by
              dsimp only [U]; rw [pow_succ]; push_cast; field_simp
            have hden : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * (s : ℝ) := by positivity
            rw [ha_s, hb_s, hL_s, hc_s, hU_s]
            by_cases h1 : j + 1 ≤ 2 * r * s
            · left; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hden.le
            · by_cases h2 : (2 * r + 2) * s ≤ j
              · right; left; exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hden.le
              · by_cases h3 : j + 1 ≤ (2 * r + 1) * s
                · right; right; left
                  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (show 2 * r * s ≤ j by omega)) hden.le,
                         div_le_div_of_nonneg_right (by exact_mod_cast h3) hden.le⟩
                · right; right; right
                  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (show (2 * r + 1) * s ≤ j by omega)) hden.le,
                         div_le_div_of_nonneg_right (by exact_mod_cast (show j + 1 ≤ (2 * r + 2) * s by omega)) hden.le⟩
          rcases hstep_le a b (by omega) ⟨rfl, rfl⟩ with h1 | h2 | ⟨hL, hc⟩ | ⟨hc, hU⟩
          · have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
            rw [tent_eq_zero_of_outside k r a (Or.inl (by linarith)),
                tent_eq_zero_of_outside k r b (Or.inl h1),
                tent_eq_zero_of_outside k r ((a + b) / 2) (Or.inl (by linarith))]
            ring
          · have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
            rw [tent_eq_zero_of_outside k r a (Or.inr h2),
                tent_eq_zero_of_outside k r b (Or.inr (by linarith)),
                tent_eq_zero_of_outside k r ((a + b) / 2) (Or.inr (by linarith))]
            ring
          · have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
            have ht_eq : ∀ x : ℝ, L ≤ x → x ≤ c →
                tent k r x = height k * (1 - (2 : ℝ) ^ (k + 1) * (c - x)) := by
              intro x hxL hxc
              unfold tent
              rw [abs_of_nonpos (by linarith)]
              have hge : 0 ≤ 1 - (2 : ℝ) ^ (k + 1) * (c - x) := by
                have hdiff : c - L = 1 / (2 : ℝ) ^ (k + 1) := by
                  dsimp only [c, L]; rw [pow_succ]; field_simp; ring
                have : (2 : ℝ) ^ (k + 1) * (c - x) ≤ (2 : ℝ) ^ (k + 1) * (c - L) := by
                  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                rw [hdiff, mul_one_div_cancel (by positivity)] at this
                linarith
              rw [show -(x - c) = c - x by ring, max_eq_right hge]
            rw [ht_eq a hL (by linarith), ht_eq b (by linarith) hc,
                ht_eq ((a + b) / 2) (by linarith) (by linarith)]
            ring
          · have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
            have ht_eq : ∀ x : ℝ, c ≤ x → x ≤ U →
                tent k r x = height k * (1 - (2 : ℝ) ^ (k + 1) * (x - c)) := by
              intro x hxc hxU
              unfold tent
              rw [abs_of_nonneg (by linarith)]
              have hge : 0 ≤ 1 - (2 : ℝ) ^ (k + 1) * (x - c) := by
                have hdiff : U - c = 1 / (2 : ℝ) ^ (k + 1) := by
                  dsimp only [U, c]; rw [pow_succ]; field_simp; push_cast; ring
                have : (2 : ℝ) ^ (k + 1) * (x - c) ≤ (2 : ℝ) ^ (k + 1) * (U - c) := by
                  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                rw [hdiff, mul_one_div_cancel (by positivity)] at this
                linarith
              rw [max_eq_right hge]
            rw [ht_eq a hc (by linarith), ht_eq b (by linarith) hU,
                ht_eq ((a + b) / 2) (by linarith) (by linarith)]
            ring
        have htop : levelSum N (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) ω =
            height N * ω (2 ^ N + j) := by
          unfold levelSum
          rw [Finset.sum_eq_single j]
          · rw [show ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 by push_cast; rfl,
              tent_midpoint, mul_comm]
          · intro r _ hne
            have hzero : tent N r (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) = 0 := by
              refine tent_eq_zero_of_outside N r _ ?_
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · right
                have : (2 * ((r : ℝ) + 1)) ≤ 2 * (j : ℝ) + 1 := by
                  have : r + 1 ≤ j := hlt
                  exact_mod_cast (by omega : 2 * (r + 1) ≤ 2 * j + 1)
                push_cast
                rw [pow_succ]
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
              · left
                have : 2 * (j : ℝ) + 1 ≤ 2 * (r : ℝ) := by
                  have : j + 1 ≤ r := hgt
                  exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * r)
                push_cast
                rw [pow_succ]
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
            rw [hzero, mul_zero]
          · intro h; exact absurd hj h
        unfold partialBM
        rw [Finset.sum_range_succ, htop]
        have hlin_sum : ∑ k ∈ Finset.range N,
            levelSum k (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) ω =
            ((∑ k ∈ Finset.range N, levelSum k ((j : ℝ) / (2 : ℝ) ^ N) ω) +
             (∑ k ∈ Finset.range N, levelSum k (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun k hk => hlin k (Finset.mem_range.mp hk)
        rw [hlin_sum]
        have hm : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) =
            ((j : ℝ) / (2 : ℝ) ^ N + ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) / 2 := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [hm]
        ring
      have hsucc : 2 * j + 1 + 1 = 2 * j + 2 := by omega
      rw [hleft, hsucc, hright, hmid]
      dsimp only [Y, u1, u2]
      ring
    simp_rw [hstep]
    have hsplit_exp : ∀ ω : ℕ → ℝ,
        Complex.exp (Complex.I * (((∑ j ∈ Finset.range (2 ^ N), u1 j * Y j ω) +
          (∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j)) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u1 j * Y j ω : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j) : ℝ) : ℂ)) := by
      intro ω
      push_cast
      rw [mul_add, Complex.exp_add]
    simp_rw [hsplit_exp]
    -- Independence of indices `< 2^N` and indices `∈ [2^N, 2^(N+1))` under `stdGaussPi`
    have hindep_coord : IndepFun
        (fun ω : ℕ → ℝ => (Finset.range (2 ^ N)).restrict ω)
        (fun ω : ℕ → ℝ => (Finset.Ico (2 ^ N) (2 ^ (N + 1))).restrict ω) stdGaussPi := by
      have hdisj : Disjoint (Finset.range (2 ^ N)) (Finset.Ico (2 ^ N) (2 ^ (N + 1))) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
        omega
      let S1 := Finset.range (2 ^ N)
      let S2 := Finset.Ico (2 ^ N) (2 ^ (N + 1))
      have hmap_prod : stdGaussPi.map (fun ω => (S1.restrict ω, S2.restrict ω)) =
          (stdGaussPi.map S1.restrict).prod (stdGaussPi.map S2.restrict) := by
        let e : (S1 ∪ S2 : Finset ℕ) ≃ S1 ⊕ S2 :=
          { toFun := fun ⟨i, hi⟩ => if h : i ∈ S1 then Sum.inl ⟨i, h⟩
              else Sum.inr ⟨i, (Finset.mem_union.mp hi).resolve_left h⟩
            invFun := fun s => match s with
              | Sum.inl ⟨i, hi⟩ => ⟨i, Finset.mem_union_left _ hi⟩
              | Sum.inr ⟨i, hi⟩ => ⟨i, Finset.mem_union_right _ hi⟩
            left_inv := fun ⟨i, hi⟩ => by by_cases h : i ∈ S1 <;> simp [h]
            right_inv := fun s => by
              cases s with
              | inl a => simp [a.2]
              | inr b =>
                have : b.1 ∉ S1 := Finset.disjoint_right.mp hdisj b.2
                simp [this] }
        let φ : ((S1 ∪ S2 : Finset ℕ) → ℝ) → (S1 → ℝ) × (S2 → ℝ) :=
          fun f => (fun a => f (e.symm (Sum.inl a)), fun b => f (e.symm (Sum.inr b)))
        have hcomp : (fun ω : ℕ → ℝ => (S1.restrict ω, S2.restrict ω)) =
            φ ∘ (S1 ∪ S2).restrict := by
          funext ω
          ext a
          · dsimp only [φ, Function.comp_apply, Finset.restrict]
            simp [e]
          · dsimp only [φ, Function.comp_apply, Finset.restrict]
            simp [e]
        have hφm : Measurable φ :=
          (measurable_pi_lambda _ fun a => measurable_pi_apply _).prodMk
            (measurable_pi_lambda _ fun b => measurable_pi_apply _)
        rw [hcomp, ← Measure.map_map hφm (Finset.measurable_restrict _)]
        have hU : stdGaussPi.map (S1 ∪ S2).restrict =
            Measure.pi (fun _ : (S1 ∪ S2 : Finset ℕ) => gaussianReal 0 1) := by
          unfold stdGaussPi
          exact Measure.infinitePi_map_restrict (fun _ : ℕ => gaussianReal 0 1)
        have h1 : stdGaussPi.map S1.restrict = Measure.pi (fun _ : S1 => gaussianReal 0 1) := by
          unfold stdGaussPi
          exact Measure.infinitePi_map_restrict (fun _ : ℕ => gaussianReal 0 1)
        have h2 : stdGaussPi.map S2.restrict = Measure.pi (fun _ : S2 => gaussianReal 0 1) := by
          unfold stdGaussPi
          exact Measure.infinitePi_map_restrict (fun _ : ℕ => gaussianReal 0 1)
        rw [hU, h1, h2]
        symm
        refine Measure.prod_eq fun A B hA hB => ?_
        rw [Measure.map_apply hφm (hA.prod hB)]
        let ψ : ((S1 ∪ S2 : Finset ℕ) → ℝ) ≃ᵐ ((S1 → ℝ) × (S2 → ℝ)) :=
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).trans
            (MeasurableEquiv.sumPiEquivProdPi (fun _ : S1 ⊕ S2 => ℝ))
        have hmp : MeasurePreserving ψ
            (Measure.pi fun _ : (S1 ∪ S2 : Finset ℕ) => gaussianReal 0 1)
            ((Measure.pi fun _ : S1 => gaussianReal 0 1).prod
              (Measure.pi fun _ : S2 => gaussianReal 0 1)) := by
          have hmp1 := measurePreserving_piCongrLeft
            (fun _ : S1 ⊕ S2 => gaussianReal 0 1) e
          have hmp2 := measurePreserving_sumPiEquivProdPi
            (fun _ : S1 ⊕ S2 => gaussianReal 0 1)
          exact hmp2.comp hmp1
        have := congr_arg (fun μ : Measure ((S1 → ℝ) × (S2 → ℝ)) => μ (A ×ˢ B)) hmp.map_eq
        rw [Measure.map_apply ψ.measurable (hA.prod hB)] at this
        have hpre : ψ ⁻¹' (A ×ˢ B) = φ ⁻¹' (A ×ˢ B) := by
          ext f
          have hψφ : ψ f = φ f := by
            apply Prod.ext <;> funext a
            · change (Equiv.piCongrLeft (fun _ => ℝ) e f) (Sum.inl a) = f (e.symm (Sum.inl a))
              rw [show Sum.inl a = e (e.symm (Sum.inl a)) from (e.apply_symm_apply _).symm]
              rw [Equiv.piCongrLeft_apply_apply, e.symm_apply_apply]
            · change (Equiv.piCongrLeft (fun _ => ℝ) e f) (Sum.inr a) = f (e.symm (Sum.inr a))
              rw [show Sum.inr a = e (e.symm (Sum.inr a)) from (e.apply_symm_apply _).symm]
              rw [Equiv.piCongrLeft_apply_apply, e.symm_apply_apply]
          simp [Set.mem_preimage, Set.mem_prod, hψφ]
        rw [hpre] at this
        simpa [Measure.prod_prod] using this
      exact (indepFun_iff_map_prod_eq_prod_map_map
        (Finset.measurable_restrict _).aemeasurable
        (Finset.measurable_restrict _).aemeasurable).mpr hmap_prod
    -- Express both factors as measurable functions of `S1.restrict` and `S2.restrict`
    let S1 : Finset ℕ := Finset.range (2 ^ N)
    let S2 : Finset ℕ := Finset.Ico (2 ^ N) (2 ^ (N + 1))
    have hF1_dep : ∃ g1 : (S1 → ℝ) → ℂ, Measurable g1 ∧
        ∀ ω, g1 (S1.restrict ω) =
          Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u1 j * Y j ω : ℝ) : ℂ)) := by
      let ext0 : (S1 → ℝ) → (ℕ → ℝ) :=
        fun f i => if h : i ∈ S1 then f ⟨i, h⟩ else 0
      refine ⟨fun f => Complex.exp (Complex.I *
        ((∑ j ∈ Finset.range (2 ^ N), u1 j * Y j (ext0 f) : ℝ) : ℂ)), ?_, ?_⟩
      · have hext : Measurable ext0 := measurable_pi_lambda _ fun i => by
          by_cases h : i ∈ S1
          · simp only [ext0, h, dite_true]; exact measurable_pi_apply _
          · simp only [ext0, h, dite_false]; exact measurable_const
        have hY_meas : ∀ j, Measurable (Y j) := fun j => by
          unfold Y partialBM levelSum
          refine (Measurable.sub ?_ ?_) <;>
            exact ((measurable_pi_apply 0).mul measurable_const).add
              (Finset.measurable_sum _ fun k _ =>
                Finset.measurable_sum _ fun r _ => (measurable_pi_apply _).mul measurable_const)
        refine Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp ?_))
        exact Finset.measurable_sum _ fun j _ => measurable_const.mul ((hY_meas j).comp hext)
      · intro ω
        refine congrArg (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hp_eq : ∀ t : ℝ, partialBM N t (ext0 (S1.restrict ω)) = partialBM N t ω := by
          intro t
          unfold partialBM levelSum
          congr 1
          · have h0 : (0 : ℕ) ∈ S1 := Finset.mem_range.mpr (by positivity)
            simp [ext0, h0]
          · refine Finset.sum_congr rfl fun k hk => ?_
            refine Finset.sum_congr rfl fun r hr => ?_
            have hk' : k < N := Finset.mem_range.mp hk
            have hr' : r < 2 ^ k := Finset.mem_range.mp hr
            have hidx : 2 ^ k + r ∈ S1 := by
              change 2 ^ k + r ∈ Finset.range (2 ^ N)
              rw [Finset.mem_range]
              have : 2 ^ (k + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
              rw [pow_succ] at this
              omega
            simp [ext0, hidx]
        unfold Y
        rw [hp_eq, hp_eq]
    have hF2_dep : ∃ g2 : (S2 → ℝ) → ℂ, Measurable g2 ∧
        ∀ ω : ℕ → ℝ, g2 (S2.restrict ω) =
          Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j) : ℝ) : ℂ)) := by
      have hmem_S2 : ∀ j : Fin (2 ^ N), 2 ^ N + j.val ∈ S2 := fun j => by
        change 2 ^ N + j.val ∈ Finset.Ico (2 ^ N) (2 ^ (N + 1))
        simp only [Finset.mem_Ico]
        have := j.isLt
        rw [pow_succ]
        omega
      refine ⟨fun f => Complex.exp (Complex.I *
        ((∑ j : Fin (2 ^ N), u2 j.val * f ⟨2 ^ N + j.val, hmem_S2 j⟩ : ℝ) : ℂ)), ?_, ?_⟩
      · refine Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp ?_))
        exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply _)
      · intro ω
        refine congrArg (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) ?_
        exact (Fin.sum_univ_eq_sum_range (fun j => u2 j * ω (2 ^ N + j)) (2 ^ N))
    obtain ⟨g1, hg1, hfg1⟩ := hF1_dep
    obtain ⟨g2, hg2, hfg2⟩ := hF2_dep
    have hind : IndepFun
        (fun ω => Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u1 j * Y j ω : ℝ) : ℂ)))
        (fun ω => Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j) : ℝ) : ℂ)))
        stdGaussPi := by
      have := hindep_coord.comp hg1 hg2
      have h1 : (g1 ∘ (Finset.range (2 ^ N)).restrict) =
          fun ω => Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u1 j * Y j ω : ℝ) : ℂ)) :=
        funext hfg1
      have h2 : (g2 ∘ (Finset.Ico (2 ^ N) (2 ^ (N + 1))).restrict) =
          fun ω : ℕ → ℝ => Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j) : ℝ) : ℂ)) :=
        funext hfg2
      rwa [h1, h2] at this
    have hmem1 : AEStronglyMeasurable
        (fun ω : ℕ → ℝ => Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u1 j * Y j ω : ℝ) : ℂ)))
        stdGaussPi := by
      have := hg1.comp (Finset.measurable_restrict (X := fun _ => ℝ) S1)
      have h1 : (g1 ∘ S1.restrict) =
          fun ω : ℕ → ℝ => Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u1 j * Y j ω : ℝ) : ℂ)) :=
        funext hfg1
      exact (h1 ▸ this).aestronglyMeasurable
    have hmem2 : AEStronglyMeasurable
        (fun ω : ℕ → ℝ => Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j) : ℝ) : ℂ)))
        stdGaussPi := by
      have := hg2.comp (Finset.measurable_restrict (X := fun _ => ℝ) S2)
      have h2 : (g2 ∘ S2.restrict) =
          fun ω : ℕ → ℝ => Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j) : ℝ) : ℂ)) :=
        funext hfg2
      exact (h2 ▸ this).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hmem1 hmem2]
    rw [ih u1]
    -- Compute the second factor using `Measure.infinitePi_map_restrict`
    have hfac2 : ∫ ω, Complex.exp (Complex.I *
        ((∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j) : ℝ) : ℂ)) ∂stdGaussPi =
        Complex.exp (-(∑ j ∈ Finset.range (2 ^ N), (u2 j : ℂ) ^ 2) / 2) := by
      let S2 := Finset.Ico (2 ^ N) (2 ^ (N + 1))
      have hmap : stdGaussPi.map S2.restrict = Measure.pi (fun _ : S2 => gaussianReal 0 1) := by
        unfold stdGaussPi
        exact Measure.infinitePi_map_restrict (fun _ : ℕ => gaussianReal 0 1)
      have heq_f : ∀ ω : ℕ → ℝ,
          Complex.exp (Complex.I * ((∑ j ∈ Finset.range (2 ^ N), u2 j * ω (2 ^ N + j) : ℝ) : ℂ)) =
          ∏ j : Fin (2 ^ N), Complex.exp (Complex.I * ((u2 j.val * ω (2 ^ N + j.val) : ℝ) : ℂ)) := by
        intro ω
        rw [← Complex.exp_sum, ← Finset.mul_sum]
        congr 2
        push_cast
        exact (Fin.sum_univ_eq_sum_range (fun j => (u2 j : ℂ) * (ω (2 ^ N + j) : ℂ)) (2 ^ N)).symm
      simp_rw [heq_f]
      let e2 : Fin (2 ^ N) ≃ S2 :=
        { toFun := fun j => ⟨2 ^ N + j.val, by
            simp only [S2, Finset.mem_Ico]
            have := j.isLt; rw [pow_succ]; omega⟩
          invFun := fun ⟨i, hi⟩ => ⟨i - 2 ^ N, by
            simp only [S2, Finset.mem_Ico] at hi
            rw [pow_succ] at hi; omega⟩
          left_inv := fun j => by ext; simp
          right_inv := fun ⟨i, hi⟩ => by
            simp only [S2, Finset.mem_Ico] at hi
            ext; dsimp; omega }
      have hprod_int : ∫ ω, ∏ j : Fin (2 ^ N),
          Complex.exp (Complex.I * ((u2 j.val * ω (2 ^ N + j.val) : ℝ) : ℂ)) ∂stdGaussPi =
          ∏ j : Fin (2 ^ N), ∫ x, Complex.exp (Complex.I * ((u2 j.val * x : ℝ) : ℂ)) ∂gaussianReal 0 1 := by
        have hstep1 : ∫ ω, ∏ j : Fin (2 ^ N),
            Complex.exp (Complex.I * ((u2 j.val * ω (2 ^ N + j.val) : ℝ) : ℂ)) ∂stdGaussPi =
            ∫ f : S2 → ℝ, ∏ j : Fin (2 ^ N),
              Complex.exp (Complex.I * ((u2 j.val * f (e2 j) : ℝ) : ℂ))
              ∂(Measure.pi fun _ : S2 => gaussianReal 0 1) := by
          rw [← hmap, integral_map (Finset.measurable_restrict S2).aemeasurable]
          · rfl
          · exact (by fun_prop : Continuous fun f : S2 → ℝ => ∏ j : Fin (2 ^ N),
              Complex.exp (Complex.I * ((u2 j.val * f (e2 j) : ℝ) : ℂ))).aestronglyMeasurable
        rw [hstep1]
        have hmp := measurePreserving_piCongrLeft (fun _ : S2 => gaussianReal 0 1) e2
        rw [← hmp.integral_comp' (g := fun f : S2 → ℝ => ∏ j : Fin (2 ^ N),
          Complex.exp (Complex.I * ((u2 j.val * f (e2 j) : ℝ) : ℂ)))]
        have := MeasureTheory.integral_fintype_prod_eq_prod
          (μ := fun _ : Fin (2 ^ N) => gaussianReal 0 1)
          (f := fun j x => Complex.exp (Complex.I * ((u2 j.val * x : ℝ) : ℂ)))
        have hsimp : ∀ f : Fin (2 ^ N) → ℝ,
            (∏ j : Fin (2 ^ N), Complex.exp (Complex.I *
              ((u2 j.val * (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e2 f) (e2 j) : ℝ) : ℂ))) =
            ∏ j : Fin (2 ^ N), Complex.exp (Complex.I * ((u2 j.val * f j : ℝ) : ℂ)) := by
          intro f
          refine Finset.prod_congr rfl fun j _ => ?_
          congr 2
          congr 1
          change u2 j.val * (Equiv.piCongrLeft (fun _ => ℝ) e2 f) (e2 j) = u2 j.val * f j
          rw [Equiv.piCongrLeft_apply_apply]
        simp_rw [hsimp]
        exact this
      rw [hprod_int]
      have h1d : ∀ c : ℝ,
          ∫ x, Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) ∂gaussianReal 0 1 =
          Complex.exp (-(c : ℂ) ^ 2 / 2) := by
        intro c
        have := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) c
        rw [charFun_apply_real] at this
        have hrew : ∫ x, Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) ∂gaussianReal 0 1 =
            ∫ x, Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1 := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          congr 1; push_cast; ring
        rw [hrew, this]
        congr 1; simp; ring
      simp_rw [h1d]
      rw [← Complex.exp_sum]
      congr 1
      have : ∑ j : Fin (2 ^ N), -(u2 j.val : ℂ) ^ 2 / 2 =
          -(∑ j ∈ Finset.range (2 ^ N), (u2 j : ℂ) ^ 2) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => -(u2 j : ℂ) ^ 2 / 2) (2 ^ N)]
        rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
      exact this
    rw [hfac2, ← Complex.exp_add]
    congr 1
    -- Combine the two exponents: exact parallelogram law!
    have hsum1 : ∑ j ∈ Finset.range (2 ^ N), (u1 j : ℂ) ^ 2 =
        ∑ j ∈ Finset.range (2 ^ N), ((u (2 * j) : ℂ) + (u (2 * j + 1) : ℂ)) ^ 2 / 4 := by
      refine Finset.sum_congr rfl fun j _ => by dsimp only [u1]; push_cast; ring
    have hsum2 : ∑ j ∈ Finset.range (2 ^ N), (u2 j : ℂ) ^ 2 =
        ∑ j ∈ Finset.range (2 ^ N),
          ((u (2 * j) : ℂ) - (u (2 * j + 1) : ℂ)) ^ 2 / (2 ^ (N + 2) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => by
        dsimp only [u2]
        have hh : (height N : ℂ) ^ 2 = 1 / (2 : ℂ) ^ (N + 2) := by
          rw [← Complex.ofReal_pow, height_sq]
          push_cast
          rfl
        push_cast
        rw [mul_pow, hh]
        ring
    have hpairC : ∑ i ∈ Finset.range (2 ^ (N + 1)), (u i : ℂ) ^ 2 =
        ∑ j ∈ Finset.range (2 ^ N), ((u (2 * j) : ℂ) ^ 2 + (u (2 * j + 1) : ℂ) ^ 2) := by
      rw [show 2 ^ (N + 1) = 2 * 2 ^ N by rw [pow_succ]; ring]
      induction 2 ^ N with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ihm]
        ring
    rw [hsum1, hsum2, hpairC]
    have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [show (2 : ℂ) ^ (N + 2) = 4 * (2 : ℂ) ^ N by rw [pow_add]; ring]
    rw [show (2 : ℂ) ^ (N + 1) = 2 * (2 : ℂ) ^ N by rw [pow_succ]; ring]
    rw [← Finset.sum_div, ← Finset.sum_div]
    field_simp [h2ne]
    have hsum_eq : ∑ j ∈ Finset.range (2 ^ N),
        (((u (2 * j) : ℂ) + (u (2 * j + 1) : ℂ)) ^ 2 +
         ((u (2 * j) : ℂ) - (u (2 * j + 1) : ℂ)) ^ 2) =
        2 * ∑ j ∈ Finset.range (2 ^ N), ((u (2 * j) : ℂ) ^ 2 + (u (2 * j + 1) : ℂ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [show -∑ x ∈ Finset.range (2 ^ N), ((u (2 * x) : ℂ) + (u (2 * x + 1) : ℂ)) ^ 2 +
        -∑ x ∈ Finset.range (2 ^ N), ((u (2 * x) : ℂ) - (u (2 * x + 1) : ℂ)) ^ 2 =
        -(∑ x ∈ Finset.range (2 ^ N),
          (((u (2 * x) : ℂ) + (u (2 * x + 1) : ℂ)) ^ 2 +
           ((u (2 * x) : ℂ) - (u (2 * x + 1) : ℂ)) ^ 2)) by
      rw [← neg_add, ← Finset.sum_add_distrib]]
    rw [hsum_eq]
    ring

/-! ## Joint characteristic function of increments on `[0, 1]` -/

private lemma unitBM_increments_charFun_dyadic (N : ℕ) (a : ℕ → ℕ) (m : ℕ)
    (ha_mono : ∀ k < m, a k ≤ a (k + 1)) (ha_bound : a m ≤ 2 ^ N) (c : ℕ → ℝ) :
    ∫ ω, Complex.exp (Complex.I *
      ((∑ k ∈ Finset.range m,
        c k * (unitBM ((a (k + 1) : ℝ) / (2 : ℝ) ^ N) ω -
               unitBM ((a k : ℝ) / (2 : ℝ) ^ N) ω) : ℝ) : ℂ)) ∂stdGaussPi =
    Complex.exp (-(∑ k ∈ Finset.range m,
      (c k : ℂ) ^ 2 * (((a (k + 1) : ℝ) / (2 : ℝ) ^ N - (a k : ℝ) / (2 : ℝ) ^ N : ℝ) : ℂ)) / 2) := by
  let u : ℕ → ℝ := fun j =>
    ∑ k ∈ Finset.range m, if a k ≤ j ∧ j < a (k + 1) then c k else 0
  have ha_le : ∀ i j, i ≤ j → j ≤ m → a i ≤ a j := by
    intro i j hij hjm
    induction hij with
    | refl => exact le_rfl
    | @step j _ ih => exact le_trans (ih (by omega)) (ha_mono j (by omega))
  have htel : ∀ ω : ℕ → ℝ,
      ∑ k ∈ Finset.range m,
        c k * (unitBM ((a (k + 1) : ℝ) / (2 : ℝ) ^ N) ω -
               unitBM ((a k : ℝ) / (2 : ℝ) ^ N) ω) =
      ∑ j ∈ Finset.range (2 ^ N),
        u j * (partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω -
               partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω) := by
    intro ω
    have h1 : ∀ k ∈ Finset.range m,
        c k * (unitBM ((a (k + 1) : ℝ) / (2 : ℝ) ^ N) ω -
               unitBM ((a k : ℝ) / (2 : ℝ) ^ N) ω) =
        ∑ j ∈ Finset.range (2 ^ N),
          (if a k ≤ j ∧ j < a (k + 1) then c k else 0) *
            (partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω -
             partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω) := by
      intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [unitBM_eq_partialBM_dyadic N (a (k + 1)) ω, unitBM_eq_partialBM_dyadic N (a k) ω]
      have hsub : Finset.Ico (a k) (a (k + 1)) ⊆ Finset.range (2 ^ N) := by
        intro j hj
        rw [Finset.mem_range]
        have := (Finset.mem_Ico.mp hj).2
        have := ha_le (k + 1) m (by omega) le_rfl
        omega
      have hfilt : ∑ j ∈ Finset.range (2 ^ N),
          (if a k ≤ j ∧ j < a (k + 1) then c k else 0) *
            (partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω -
             partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω) =
          ∑ j ∈ Finset.Ico (a k) (a (k + 1)),
            c k * (partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω -
                   partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω) := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
          simp [hlo, hhi]
        · intro j _ hj
          simp only [Finset.mem_Ico, not_and] at hj
          by_cases hlo : a k ≤ j
          · simp [hlo, hj hlo]
          · simp [hlo]
      rw [hfilt, ← Finset.mul_sum]
      congr 1
      have hts := Finset.sum_Ico_eq_sub
        (f := fun j => partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω -
                       partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω)
        (ha_mono k hk_lt)
      have hpart : ∀ n : ℕ,
          ∑ j ∈ Finset.range n,
            (partialBM N (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ω -
             partialBM N ((j : ℝ) / (2 : ℝ) ^ N) ω) =
          partialBM N ((n : ℝ) / (2 : ℝ) ^ N) ω - partialBM N 0 ω := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn]
          ring
      rw [hts, hpart, hpart]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
  simp_rw [htel]
  rw [charFun_level_increment N u]
  congr 1
  have hu_sq : ∑ j ∈ Finset.range (2 ^ N), (u j : ℂ) ^ 2 =
      ∑ k ∈ Finset.range m, (c k : ℂ) ^ 2 * ((a (k + 1) - a k : ℕ) : ℂ) := by
    have hdisj : ∀ j : ℕ, ∀ k1 ∈ Finset.range m, ∀ k2 ∈ Finset.range m,
        (a k1 ≤ j ∧ j < a (k1 + 1)) → (a k2 ≤ j ∧ j < a (k2 + 1)) → k1 = k2 := by
      intro j k1 hk1 k2 hk2 h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := ha_le (k1 + 1) k2 (by omega) (by have := Finset.mem_range.mp hk2; omega)
        omega
      · have := ha_le (k2 + 1) k1 (by omega) (by have := Finset.mem_range.mp hk1; omega)
        omega
    have hsq_pt : ∀ j : ℕ, (u j : ℂ) ^ 2 =
        ∑ k ∈ Finset.range m, if a k ≤ j ∧ j < a (k + 1) then (c k : ℂ) ^ 2 else 0 := by
      intro j
      by_cases hex : ∃ k ∈ Finset.range m, a k ≤ j ∧ j < a (k + 1)
      · obtain ⟨k0, hk0, h0⟩ := hex
        have hu0 : u j = c k0 := by
          unfold u
          rw [Finset.sum_eq_single k0]
          · simp [h0]
          · intro k hk hne
            have : ¬(a k ≤ j ∧ j < a (k + 1)) := fun h => hne (hdisj j k hk k0 hk0 h h0)
            simp [this]
          · intro h; exact absurd hk0 h
        rw [hu0, Finset.sum_eq_single k0]
        · simp [h0]
        · intro k hk hne
          have : ¬(a k ≤ j ∧ j < a (k + 1)) := fun h => hne (hdisj j k hk k0 hk0 h h0)
          simp [this]
        · intro h; exact absurd hk0 h
      · push Not at hex
        have hu0 : u j = 0 := by
          unfold u
          refine Finset.sum_eq_zero fun k hk => ?_
          have : ¬(a k ≤ j ∧ j < a (k + 1)) := fun h => not_le_of_gt h.2 (hex k hk h.1)
          simp [this]
        rw [hu0]
        simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have : ¬(a k ≤ j ∧ j < a (k + 1)) := fun h => not_le_of_gt h.2 (hex k hk h.1)
        simp [this]
    simp_rw [hsq_pt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hsub : Finset.Ico (a k) (a (k + 1)) ⊆ Finset.range (2 ^ N) := by
      intro j hj
      rw [Finset.mem_range]
      have := (Finset.mem_Ico.mp hj).2
      have := ha_le (k + 1) m (by omega) le_rfl
      omega
    rw [← Finset.sum_subset hsub]
    · have : ∑ j ∈ Finset.Ico (a k) (a (k + 1)),
          (if a k ≤ j ∧ j < a (k + 1) then (c k : ℂ) ^ 2 else 0) =
          ∑ _j ∈ Finset.Ico (a k) (a (k + 1)), (c k : ℂ) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by
          have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
          simp [hlo, hhi]
      rw [this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    · intro j _ hj
      simp only [Finset.mem_Ico, not_and] at hj
      by_cases hlo : a k ≤ j
      · simp [hlo, hj hlo]
      · simp [hlo]
  rw [hu_sq]
  have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have hrhs : ∑ k ∈ Finset.range m,
      (c k : ℂ) ^ 2 * (((a (k + 1) : ℝ) / (2 : ℝ) ^ N - (a k : ℝ) / (2 : ℝ) ^ N : ℝ) : ℂ) =
      (∑ k ∈ Finset.range m, (c k : ℂ) ^ 2 * ((a (k + 1) - a k : ℕ) : ℂ)) / (2 : ℂ) ^ N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : a k ≤ a (k + 1) := ha_mono k (Finset.mem_range.mp hk)
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hrhs]
  field_simp [h2ne]

private lemma unitBM_increments_charFun (m : ℕ) (t : ℕ → ℝ)
    (ht0 : 0 ≤ t 0) (ht_mono : ∀ k < m, t k ≤ t (k + 1)) (htm : t m ≤ 1) (c : ℕ → ℝ) :
    ∫ ω, Complex.exp (Complex.I *
      ((∑ k ∈ Finset.range m, c k * (unitBM (t (k + 1)) ω - unitBM (t k) ω) : ℝ) : ℂ))
      ∂stdGaussPi =
    Complex.exp (-(∑ k ∈ Finset.range m, (c k : ℂ) ^ 2 * ((t (k + 1) - t k : ℝ) : ℂ)) / 2) := by
  haveI : IsProbabilityMeasure stdGaussPi := isProbabilityMeasure_stdGaussPi
  let a : ℕ → ℕ → ℕ := fun N k => ⌊t k * (2 : ℝ) ^ N⌋₊
  have ht_le : ∀ i j, i ≤ j → j ≤ m → t i ≤ t j := by
    intro i j hij hjm
    induction hij with
    | refl => exact le_rfl
    | @step j _ ih => exact le_trans (ih (by omega)) (ht_mono j (by omega))
  have ha_mono : ∀ N k, k < m → a N k ≤ a N (k + 1) := fun N k hk =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right (ht_mono k hk) (by positivity))
  have ha_bound : ∀ N, a N m ≤ 2 ^ N := fun N => by
    have : t m * (2 : ℝ) ^ N ≤ ((2 ^ N : ℕ) : ℝ) := by
      push_cast
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
    exact Nat.floor_le_of_le this
  have hdyad_tendsto : ∀ k ≤ m,
      Tendsto (fun N : ℕ => (a N k : ℝ) / (2 : ℝ) ^ N) atTop (nhds (t k)) := by
    intro k hk
    have hlo : 0 ≤ t k := le_trans ht0 (ht_le 0 k (Nat.zero_le k) hk)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun N : ℕ => t k - (1 / 2 : ℝ) ^ N) (h := fun _ : ℕ => t k) ?_ tendsto_const_nhds
      (fun N => ?_) (fun N => ?_)
    · have : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.sub this
    · have hfl : t k * (2 : ℝ) ^ N - 1 ≤ (a N k : ℝ) := (Nat.sub_one_lt_floor _).le
      rw [le_div_iff₀ (by positivity)]
      have hpow : (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ N = 1 := by
        rw [← mul_pow]; norm_num
      linarith
    · rw [div_le_iff₀ (by positivity)]
      exact Nat.floor_le (mul_nonneg hlo (by positivity))
  have hdyad_mem : ∀ N k, k ≤ m → (a N k : ℝ) / (2 : ℝ) ^ N ∈ Set.Icc (0 : ℝ) 1 := by
    intro N k hk
    refine ⟨by positivity, ?_⟩
    have hle1 : a N k ≤ a N m :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (ht_le k m hk le_rfl) (by positivity))
    have hle2 : a N k ≤ 2 ^ N := le_trans hle1 (ha_bound N)
    rw [div_le_one (by positivity)]
    exact_mod_cast hle2
  have hlhs_tendsto :
      Tendsto (fun N : ℕ =>
        ∫ ω, Complex.exp (Complex.I *
          ((∑ k ∈ Finset.range m,
            c k * (unitBM ((a N (k + 1) : ℝ) / (2 : ℝ) ^ N) ω -
                   unitBM ((a N k : ℝ) / (2 : ℝ) ^ N) ω) : ℝ) : ℂ)) ∂stdGaussPi)
      atTop
      (nhds (∫ ω, Complex.exp (Complex.I *
        ((∑ k ∈ Finset.range m, c k * (unitBM (t (k + 1)) ω - unitBM (t k) ω) : ℝ) : ℂ))
        ∂stdGaussPi)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro N
      refine (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp ?_))).aestronglyMeasurable
      exact Finset.measurable_sum _ fun k _ =>
        measurable_const.mul ((measurable_unitBM _).sub (measurable_unitBM _))
    · intro N
      exact ae_of_all _ fun ω => by
        rw [Complex.norm_exp_I_mul_ofReal]
    · filter_upwards [ae_continuousOn_unitBM] with ω hω
      refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
      refine tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
      refine tendsto_finsetSum _ fun k hk => ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have ht_mem1 : t (k + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans ht0 (ht_le 0 (k + 1) (Nat.zero_le _) (by omega)),
         le_trans (ht_le (k + 1) m (by omega) le_rfl) htm⟩
      have ht_mem0 : t k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans ht0 (ht_le 0 k (Nat.zero_le _) (by omega)),
         le_trans (ht_le k m (by omega) le_rfl) htm⟩
      have h1 : Tendsto (fun N => unitBM ((a N (k + 1) : ℝ) / (2 : ℝ) ^ N) ω) atTop
          (nhds (unitBM (t (k + 1)) ω)) :=
        (hω _ ht_mem1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hdyad_tendsto (k + 1) (by omega))
            (Eventually.of_forall fun N => hdyad_mem N (k + 1) (by omega)))
      have h0 : Tendsto (fun N => unitBM ((a N k : ℝ) / (2 : ℝ) ^ N) ω) atTop
          (nhds (unitBM (t k) ω)) :=
        (hω _ ht_mem0).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hdyad_tendsto k (by omega))
            (Eventually.of_forall fun N => hdyad_mem N k (by omega)))
      exact tendsto_const_nhds.mul (h1.sub h0)
  have hrhs_tendsto :
      Tendsto (fun N : ℕ =>
        Complex.exp (-(∑ k ∈ Finset.range m,
          (c k : ℂ) ^ 2 * (((a N (k + 1) : ℝ) / (2 : ℝ) ^ N - (a N k : ℝ) / (2 : ℝ) ^ N : ℝ) : ℂ)) / 2))
      atTop
      (nhds (Complex.exp (-(∑ k ∈ Finset.range m,
        (c k : ℂ) ^ 2 * ((t (k + 1) - t k : ℝ) : ℂ)) / 2))) := by
    refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    refine (Tendsto.neg ?_).div_const 2
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hdyad_tendsto (k + 1) (by omega)).sub (hdyad_tendsto k (by omega))))
  have heq : ∀ N : ℕ,
      ∫ ω, Complex.exp (Complex.I *
        ((∑ k ∈ Finset.range m,
          c k * (unitBM ((a N (k + 1) : ℝ) / (2 : ℝ) ^ N) ω -
                 unitBM ((a N k : ℝ) / (2 : ℝ) ^ N) ω) : ℝ) : ℂ)) ∂stdGaussPi =
      Complex.exp (-(∑ k ∈ Finset.range m,
        (c k : ℂ) ^ 2 * (((a N (k + 1) : ℝ) / (2 : ℝ) ^ N - (a N k : ℝ) / (2 : ℝ) ^ N : ℝ) : ℂ)) / 2) :=
    fun N => unitBM_increments_charFun_dyadic N (a N) m (ha_mono N) (ha_bound N) c
  exact tendsto_nhds_unique hlhs_tendsto (by simpa only [heq] using hrhs_tendsto)

/-! ## Gluing independent unit Brownian motions onto `[0, ∞)` -/

private abbrev BMΩ : Type := ℕ → (ℕ → ℝ)

private noncomputable def BMP : Measure BMΩ :=
  Measure.infinitePi fun _ : ℕ => stdGaussPi

private lemma isProbabilityMeasure_BMP : IsProbabilityMeasure BMP := by
  haveI : IsProbabilityMeasure stdGaussPi := isProbabilityMeasure_stdGaussPi
  unfold BMP
  infer_instance

private noncomputable def stdBM (t : ℝ) (ω : BMΩ) : ℝ :=
  (∑ k ∈ Finset.range ⌊t⌋₊, unitBM 1 (ω k)) + unitBM (t - ⌊t⌋₊) (ω ⌊t⌋₊)

private lemma stdBM_zero (ω : BMΩ) : stdBM 0 ω = 0 := by
  simp [stdBM, unitBM_zero]

private lemma stdBM_nat (n : ℕ) (ω : BMΩ) :
    stdBM n ω = ∑ k ∈ Finset.range n, unitBM 1 (ω k) := by
  simp [stdBM, unitBM_zero]

private lemma stdBM_eq_on_Icc (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ))
    (ω : BMΩ) :
    stdBM t ω = (∑ k ∈ Finset.range n, unitBM 1 (ω k)) + unitBM (t - n) (ω n) := by
  by_cases hlt : t < (n + 1 : ℕ)
  · have hfl : ⌊t⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) ht.1)).mpr
      ⟨ht.1, by exact_mod_cast hlt⟩
    simp [stdBM, hfl]
  · have heq : t = (n + 1 : ℕ) := le_antisymm ht.2 (not_lt.mp hlt)
    subst heq
    rw [stdBM_nat, Finset.sum_range_succ]
    congr 2
    push_cast
    ring

private lemma measurable_stdBM (t : ℝ) : Measurable (stdBM t) := by
  unfold stdBM
  exact (Finset.measurable_sum _ fun k _ => (measurable_unitBM 1).comp (measurable_pi_apply k)).add
    ((measurable_unitBM _).comp (measurable_pi_apply _))

private lemma ae_continuousOn_stdBM :
    ∀ᵐ ω ∂BMP, ContinuousOn (fun t => stdBM t ω) (Set.Ici 0) := by
  haveI : IsProbabilityMeasure stdGaussPi := isProbabilityMeasure_stdGaussPi
  have hcoord : ∀ n : ℕ, ∀ᵐ ω ∂BMP, ContinuousOn (fun t => unitBM t (ω n)) (Set.Icc 0 1) := by
    intro n
    have hmap : BMP.map (Function.eval n) = stdGaussPi := by
      unfold BMP
      exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => stdGaussPi) n
    have hae : ∀ᵐ x ∂stdGaussPi, ContinuousOn (fun t => unitBM t x) (Set.Icc 0 1) :=
      ae_continuousOn_unitBM
    have hnull : stdGaussPi {x | ¬ ContinuousOn (fun t => unitBM t x) (Set.Icc 0 1)} = 0 := hae
    rw [ae_iff]
    obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null hnull
    have hpre : BMP (Function.eval n ⁻¹' S) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply n) hSm, hmap, hS0]
    exact measure_mono_null (fun ω hω => hsub hω) hpre
  have hall : ∀ᵐ ω ∂BMP, ∀ n : ℕ, ContinuousOn (fun t => unitBM t (ω n)) (Set.Icc 0 1) :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with ω hω
  have hseg : ∀ n : ℕ, ContinuousOn (fun t => stdBM t ω) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro n
    refine ContinuousOn.congr ?_ (fun t ht => stdBM_eq_on_Icc n t ht ω)
    refine continuousOn_const.add ?_
    exact (hω n).comp (continuousOn_id.sub continuousOn_const) fun t ht =>
      ⟨by linarith [ht.1], by have := ht.2; push_cast at this; linarith⟩
  intro t ht
  have ht0 : 0 ≤ t := ht
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊t⌋₊ := ⟨_, rfl⟩
  have hlt : t < (n + 1 : ℕ) := by rw [hn]; push_cast; exact Nat.lt_floor_add_one t
  have hle : (n : ℝ) ≤ t := by rw [hn]; exact Nat.floor_le ht0
  clear hn
  by_cases hgt : (n : ℝ) < t
  · have hmem : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ∈ 𝓝 t :=
      Icc_mem_nhds hgt hlt
    exact ((hseg n).continuousAt hmem).continuousWithinAt
  · have hteq : t = (n : ℝ) := le_antisymm (not_lt.mp hgt) hle
    subst hteq
    cases n with
    | zero =>
      have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE (by norm_num)
      have hc := hseg 0 ((0 : ℕ) : ℝ) ⟨le_rfl, by simp⟩
      exact hc.mono_of_mem_nhdsWithin (by simpa using hmem)
    | succ m =>
      have hL : ContinuousWithinAt (fun s => stdBM s ω) (Set.Iic ((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) := by
        have hmem : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∈ 𝓝[≤] ((m + 1 : ℕ) : ℝ) :=
          Icc_mem_nhdsLE (by push_cast; linarith)
        have hc := hseg m _ ⟨by push_cast; linarith, le_rfl⟩
        exact hc.mono_of_mem_nhdsWithin (by
          filter_upwards [hmem] with x hx; exact hx)
      have hR : ContinuousWithinAt (fun s => stdBM s ω) (Set.Ici ((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) := by
        have hmem : Set.Icc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) ∈ 𝓝[≥] ((m + 1 : ℕ) : ℝ) :=
          Icc_mem_nhdsGE (by push_cast; linarith)
        have hc := hseg (m + 1) _ ⟨le_rfl, by push_cast; linarith⟩
        exact hc.mono_of_mem_nhdsWithin (by
          filter_upwards [hmem] with x hx; exact hx)
      exact (continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩).continuousWithinAt

private lemma integral_BMP_prod (M : ℕ) (G : ℕ → (ℕ → ℝ) → ℂ) (hG : ∀ n, Measurable (G n)) :
    ∫ ω, ∏ n : Fin M, G n.val (ω n.val) ∂BMP = ∏ n : Fin M, ∫ x, G n.val x ∂stdGaussPi := by
  have : IsProbabilityMeasure stdGaussPi := isProbabilityMeasure_stdGaussPi
  have hmap : BMP.map (Finset.range M).restrict =
      Measure.pi (fun _ : Finset.range M => stdGaussPi) := by
    unfold BMP
    exact Measure.infinitePi_map_restrict (fun _ : ℕ => stdGaussPi)
  have e1 : ∀ ω : BMΩ, ∏ n : Fin M, G n.val (ω n.val) =
      ∏ n : Finset.range M, G n.val ((Finset.range M).restrict ω n) := fun ω => by
    rw [Fin.prod_univ_eq_prod_range (fun n => G n (ω n)) M]
    exact (Finset.prod_coe_sort (Finset.range M) (fun n => G n (ω n))).symm
  have hm : Measurable (fun f : Finset.range M → (ℕ → ℝ) => ∏ n : Finset.range M, G n.val (f n)) :=
    Finset.measurable_prod _ fun n _ => (hG n.val).comp (measurable_pi_apply n)
  have e2 : ∫ ω, ∏ n : Finset.range M, G n.val ((Finset.range M).restrict ω n) ∂BMP =
      ∫ f, ∏ n : Finset.range M, G n.val (f n) ∂(BMP.map (Finset.range M).restrict) :=
    (integral_map (Finset.measurable_restrict (X := fun _ => ℕ → ℝ) (Finset.range M)).aemeasurable
      hm.aestronglyMeasurable).symm
  rw [integral_congr_ae (ae_of_all _ e1), e2, hmap]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Finset.range M => stdGaussPi) (f := fun n x => G n.val x),
    Fin.prod_univ_eq_prod_range (fun n => ∫ x, G n x ∂stdGaussPi) M]
  exact Finset.prod_coe_sort (Finset.range M) (fun n => ∫ x, G n x ∂stdGaussPi)

private lemma stdBM_increments_charFun (m : ℕ) (t : ℕ → ℝ)
    (ht0 : 0 ≤ t 0) (ht_mono : ∀ k < m, t k ≤ t (k + 1)) (c : ℕ → ℝ) :
    ∫ ω, Complex.exp (Complex.I *
      ((∑ k ∈ Finset.range m, c k * (stdBM (t (k + 1)) ω - stdBM (t k) ω) : ℝ) : ℂ)) ∂BMP =
    Complex.exp (-(∑ k ∈ Finset.range m, (c k : ℂ) ^ 2 * ((t (k + 1) - t k : ℝ) : ℂ)) / 2) := by
  haveI : IsProbabilityMeasure stdGaussPi := isProbabilityMeasure_stdGaussPi
  haveI : IsProbabilityMeasure BMP := isProbabilityMeasure_BMP
  have ht_le : ∀ i j, i ≤ j → j ≤ m → t i ≤ t j := by
    intro i j hij hjm
    induction hij with
    | refl => exact le_rfl
    | @step j _ ih => exact le_trans (ih (by omega)) (ht_mono j (by omega))
  -- Group increments by integer unit interval `[n, n + 1]` for `n < M`
  let M : ℕ := ⌊t m⌋₊ + 1
  have hclamp_mono : ∀ n k, k < m →
      min 1 (max 0 (t k - n)) ≤ min 1 (max 0 (t (k + 1) - n)) := fun n k hk =>
    min_le_min_left 1 (max_le_max_left 0 (sub_le_sub_right (ht_mono k hk) _))
  have hdecomp : ∀ ω : BMΩ, ∀ s : ℝ, 0 ≤ s → s ≤ t m →
      stdBM s ω = ∑ n ∈ Finset.range M, unitBM (min 1 (max 0 (s - n))) (ω n) := by
    intro ω s hs0 hsm
    have hfl_lt : ⌊s⌋₊ < M := by
      have : ⌊s⌋₊ ≤ ⌊t m⌋₊ := Nat.floor_mono hsm
      omega
    have hsplit : ∑ n ∈ Finset.range M, unitBM (min 1 (max 0 (s - n))) (ω n) =
        (∑ n ∈ Finset.range ⌊s⌋₊, unitBM 1 (ω n)) +
        unitBM (s - ⌊s⌋₊) (ω ⌊s⌋₊) +
        (∑ n ∈ Finset.Ico (⌊s⌋₊ + 1) M, unitBM 0 (ω n)) := by
      have h1 : Finset.range M =
          Finset.range (⌊s⌋₊ + 1) ∪ Finset.Ico (⌊s⌋₊ + 1) M := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range (⌊s⌋₊ + 1)) (Finset.Ico (⌊s⌋₊ + 1) M) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [h1, Finset.sum_union hd, Finset.sum_range_succ]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hle1 : (n + 1 : ℕ) ≤ ⌊s⌋₊ := Finset.mem_range.mp hn
          have hge1 : (1 : ℝ) ≤ s - n := by
            have hns : ((n + 1 : ℕ) : ℝ) ≤ s := le_trans (by exact_mod_cast hle1) (Nat.floor_le hs0)
            push_cast at hns; linarith
          simp [max_eq_right (by linarith : (0 : ℝ) ≤ s - n), min_eq_left hge1]
        · have hge0 : (0 : ℝ) ≤ s - ⌊s⌋₊ := sub_nonneg.mpr (Nat.floor_le hs0)
          have hle1 : s - ⌊s⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one s]
          simp [max_eq_right hge0, min_eq_right hle1]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hge : ⌊s⌋₊ + 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hle0 : s - n ≤ 0 := by
          have : s < (⌊s⌋₊ + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one s
          have : ((⌊s⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
          linarith
        simp [max_eq_left hle0]
    rw [hsplit]
    simp [unitBM_zero, stdBM]
  have hlen_decomp : ∀ k < m,
      t (k + 1) - t k =
      ∑ n ∈ Finset.range M,
        (min 1 (max 0 (t (k + 1) - n)) - min 1 (max 0 (t k - n))) := by
    intro k hk
    have hpt : ∀ s : ℝ, 0 ≤ s → s ≤ t m →
        s = ∑ n ∈ Finset.range M, min 1 (max 0 (s - n)) := by
      intro s hs0 hsm
      have hfl_lt : ⌊s⌋₊ < M := by have := Nat.floor_mono hsm; omega
      have h1 : Finset.range M = Finset.range (⌊s⌋₊ + 1) ∪ Finset.Ico (⌊s⌋₊ + 1) M := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range (⌊s⌋₊ + 1)) (Finset.Ico (⌊s⌋₊ + 1) M) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [h1, Finset.sum_union hd, Finset.sum_range_succ]
      have hs1 : ∑ n ∈ Finset.range ⌊s⌋₊, min 1 (max 0 (s - n)) = (⌊s⌋₊ : ℝ) := by
        have : ∑ n ∈ Finset.range ⌊s⌋₊, min 1 (max 0 (s - n)) =
            ∑ _n ∈ Finset.range ⌊s⌋₊, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hle1 : (n + 1 : ℕ) ≤ ⌊s⌋₊ := Finset.mem_range.mp hn
          have hge1 : (1 : ℝ) ≤ s - n := by
            have hns : ((n + 1 : ℕ) : ℝ) ≤ s := le_trans (by exact_mod_cast hle1) (Nat.floor_le hs0)
            push_cast at hns; linarith
          simp [max_eq_right (by linarith : (0 : ℝ) ≤ s - n), min_eq_left hge1]
        rw [this]; simp
      have hs2 : min 1 (max 0 (s - ⌊s⌋₊)) = s - ⌊s⌋₊ := by
        have hge0 : (0 : ℝ) ≤ s - ⌊s⌋₊ := sub_nonneg.mpr (Nat.floor_le hs0)
        have hle1 : s - ⌊s⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one s]
        simp [max_eq_right hge0, min_eq_right hle1]
      have hs3 : ∑ n ∈ Finset.Ico (⌊s⌋₊ + 1) M, min 1 (max 0 (s - n)) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have hge : ⌊s⌋₊ + 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hle0 : s - n ≤ 0 := by
            have : s < (⌊s⌋₊ + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one s
            have : ((⌊s⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
            linarith
          simp [max_eq_left hle0]
      rw [hs1, hs2, hs3]
      ring
    rw [Finset.sum_sub_distrib,
        ← hpt (t (k + 1)) (le_trans ht0 (ht_le 0 (k + 1) (Nat.zero_le _) (by omega)))
            (ht_le (k + 1) m (by omega) le_rfl),
        ← hpt (t k) (le_trans ht0 (ht_le 0 k (Nat.zero_le _) (by omega)))
            (ht_le k m (by omega) le_rfl)]
  let G : ℕ → (ℕ → ℝ) → ℂ := fun n x =>
    Complex.exp (Complex.I * ((∑ k ∈ Finset.range m,
      c k * (unitBM (min 1 (max 0 (t (k + 1) - n))) x -
             unitBM (min 1 (max 0 (t k - n))) x) : ℝ) : ℂ))
  have hrew' : ∀ ω : BMΩ,
      Complex.exp (Complex.I *
        ((∑ k ∈ Finset.range m, c k * (stdBM (t (k + 1)) ω - stdBM (t k) ω) : ℝ) : ℂ)) =
      ∏ n : Fin M, G n.val (ω n.val) := by
    intro ω
    unfold G
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    congr 1
    congr 1
    have hsum : ∑ k ∈ Finset.range m, c k * (stdBM (t (k + 1)) ω - stdBM (t k) ω) =
        ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range m,
          c k * (unitBM (min 1 (max 0 (t (k + 1) - n))) (ω n) -
                 unitBM (min 1 (max 0 (t k - n))) (ω n)) := by
      have : ∑ k ∈ Finset.range m, c k * (stdBM (t (k + 1)) ω - stdBM (t k) ω) =
          ∑ k ∈ Finset.range m, ∑ n ∈ Finset.range M,
            c k * (unitBM (min 1 (max 0 (t (k + 1) - n))) (ω n) -
                   unitBM (min 1 (max 0 (t k - n))) (ω n)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < m := Finset.mem_range.mp hk
        rw [hdecomp ω (t (k + 1)) (le_trans ht0 (ht_le 0 (k + 1) (Nat.zero_le _) (by omega)))
              (ht_le (k + 1) m (by omega) le_rfl),
            hdecomp ω (t k) (le_trans ht0 (ht_le 0 k (Nat.zero_le _) (by omega)))
              (ht_le k m (by omega) le_rfl),
            ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [this, Finset.sum_comm]
    rw [hsum, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rfl
  simp_rw [hrew']
  have hG_meas : ∀ n : ℕ, Measurable (G n) := fun n =>
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_sum _ fun k _ =>
          measurable_const.mul ((measurable_unitBM _).sub (measurable_unitBM _)))))
  have hfactor : ∫ ω, ∏ n : Fin M, G n.val (ω n.val) ∂BMP =
      ∏ n : Fin M, ∫ x, G n.val x ∂stdGaussPi := integral_BMP_prod M G hG_meas
  rw [hfactor]
  have hunit : ∀ n : Fin M, ∫ x, G n.val x ∂stdGaussPi =
      Complex.exp (-(∑ k ∈ Finset.range m,
        (c k : ℂ) ^ 2 * ((min 1 (max 0 (t (k + 1) - n.val)) -
                          min 1 (max 0 (t k - n.val)) : ℝ) : ℂ)) / 2) := fun n =>
    unitBM_increments_charFun m (fun k => min 1 (max 0 (t k - n.val)))
      (le_min (by norm_num) (le_max_left _ _))
      (hclamp_mono n.val)
      (min_le_left _ _) c
  simp_rw [hunit]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun n => ∑ k ∈ Finset.range m,
        (c k : ℂ) ^ 2 * ((min 1 (max 0 (t (k + 1) - n)) -
                          min 1 (max 0 (t k - n)) : ℝ) : ℂ)) M,
      Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_sum]
  congr 1
  have := hlen_decomp k (Finset.mem_range.mp hk)
  rw [this]
  push_cast
  rfl

private lemma measurable_stdBM_sub (s t : ℝ) :
    Measurable (fun ω => stdBM t ω - stdBM s ω) :=
  (measurable_stdBM t).sub (measurable_stdBM s)


private lemma stdBM_sub_law (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    BMP.map (fun ω => stdBM t ω - stdBM s ω) = gaussianReal 0 (t - s).toNNReal := by
  haveI : IsProbabilityMeasure BMP := isProbabilityMeasure_BMP
  refine Measure.ext_of_charFun ?_
  funext u
  rw [charFun_apply_real, charFun_gaussianReal,
      integral_map (measurable_stdBM_sub s t).aemeasurable
        (by fun_prop : Continuous fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
  let tp : ℕ → ℝ := fun k => if k = 0 then s else t
  have hcf := stdBM_increments_charFun 1 tp hs (fun k hk => by
    have : k = 0 := by omega
    subst this; simpa [tp] using hst) (fun _ => u)
  simp only [Finset.range_one, Finset.sum_singleton, tp, ↓reduceIte, Nat.one_ne_zero] at hcf
  have hrew : ∫ ω, Complex.exp ((u : ℂ) * ((stdBM t ω - stdBM s ω : ℝ) : ℂ) * Complex.I) ∂BMP =
      ∫ ω, Complex.exp (Complex.I * ((u * (stdBM t ω - stdBM s ω) : ℝ) : ℂ)) ∂BMP := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    congr 1; push_cast; ring
  simp only [Nat.zero_add, Nat.one_ne_zero, ite_false, zero_add, one_ne_zero] at hcf
  rw [hrew, hcf]
  congr 1
  have hnn : (((t - s).toNNReal : ℝ≥0) : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.mpr hst)
  simp [hnn]; ring

private lemma stdBM_indep_past (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (fun ω (r : Set.Icc (0 : ℝ) s) => stdBM r.val ω)
      (fun ω => stdBM t ω - stdBM s ω) BMP := by
  haveI : IsProbabilityMeasure BMP := isProbabilityMeasure_BMP
  refine indepFun_pi_of_charFun (fun (r : Set.Icc (0 : ℝ) s) ω => stdBM r.val ω) (fun ω => stdBM t ω - stdBM s ω)
    (fun r => measurable_stdBM r.val) (measurable_stdBM_sub s t) ?_
  intro I u v
  classical
  -- Sort `I.image Subtype.val ∪ {0, s}` into an increasing sequence `p_0 ≤ p_1 ≤ ... ≤ p_m = s`
  let S : Finset ℝ := (I.image Subtype.val) ∪ {0, s}
  let L : List ℝ := S.sort (· ≤ ·)
  let m : ℕ := L.length - 1
  have hL_ne : 0 < L.length := by
    have hs_mem : s ∈ L := (Finset.mem_sort _).mpr (Finset.mem_union_right _ (by simp))
    exact List.length_pos_of_mem hs_mem
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  let p : ℕ → ℝ := fun k =>
    if hk : k < L.length then L[k]'hk
    else if k = L.length then t else t
  have hmem_L : ∀ x ∈ S, ∃ k, ∃ hk : k < L.length, L[k]'hk = x := by
    intro x hx
    have hxL : x ∈ L := (Finset.mem_sort _).mpr hx
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hxL
    exact ⟨k, hk, heq⟩
  have hL_range : ∀ k (hk : k < L.length), L[k]'hk ∈ Set.Icc (0 : ℝ) s := by
    intro k hk
    have hmem : L[k]'hk ∈ S := (Finset.mem_sort _).mp (List.getElem_mem hk)
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    rcases hmem with ⟨r, _, hr⟩ | hr | hr
    · rw [← hr]; exact r.2
    · rw [hr]; exact ⟨le_rfl, hs⟩
    · rw [hr]; exact ⟨hs, le_rfl⟩
  have hp0 : 0 ≤ p 0 := by
    simp only [p, hL_ne, dite_true]
    exact (hL_range 0 hL_ne).1
  have hp_last : p m = s := by
    have hm_lt : m < L.length := by omega
    simp only [p, hm_lt, dite_true]
    have hle : L[m]'hm_lt ≤ s := (hL_range m hm_lt).2
    obtain ⟨k, hk, hkeq⟩ := hmem_L s (Finset.mem_union_right _ (by simp))
    have hge : s ≤ L[m]'hm_lt := by
      rw [← hkeq]
      by_cases heq : k = m
      · subst heq; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hL_sorted k m hk hm_lt (by omega)
    exact le_antisymm hle hge
  have hp_mono : ∀ k < m + 1, p k ≤ p (k + 1) := by
    intro k hk
    by_cases hkl : k < m
    · have hk1 : k < L.length := by omega
      have hk2 : k + 1 < L.length := by omega
      simp only [p, hk1, hk2, dite_true]
      exact List.pairwise_iff_getElem.mp hL_sorted k (k + 1) hk1 hk2 (by omega)
    · have heq : k = m := by omega
      subst heq
      rw [hp_last]
      have hnl : ¬(m + 1 < L.length) := by omega
      simp only [p, hnl, dite_false, ite_self]
      exact hst
  have h0_eq : p 0 = 0 := by
    simp only [p, hL_ne, dite_true]
    have hge : (0 : ℝ) ≤ L[0]'hL_ne := (hL_range 0 hL_ne).1
    obtain ⟨k, hk, hkeq⟩ := hmem_L 0 (Finset.mem_union_right _ (by simp))
    have hle : L[0]'hL_ne ≤ (0 : ℝ) := by
      rw [← hkeq]
      by_cases heq : k = 0
      · subst heq; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hL_sorted 0 k hL_ne hk (by omega)
    exact le_antisymm hle hge
  -- Rewrite `∑ i : I, u i * stdBM i.val ω` as a linear combination of consecutive increments on `[0, s]`
  let w : ℕ → ℝ := fun k => ∑ i : I, if p k < i.val.val then u i else 0
  have hp_sum : ∀ ω : BMΩ,
      ∑ i : I, u i * stdBM i.val.val ω =
      ∑ k ∈ Finset.range m, w k * (stdBM (p (k + 1)) ω - stdBM (p k) ω) := by
    intro ω
    have hterm : ∀ i : I,
        stdBM i.val.val ω =
        ∑ k ∈ Finset.range m,
          (if p k < i.val.val then (1 : ℝ) else 0) * (stdBM (p (k + 1)) ω - stdBM (p k) ω) := by
      intro i
      obtain ⟨ki, hki, hieq⟩ := hmem_L i.val.val
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.2))
      have hki_le : ki ≤ m := by omega
      have htel : stdBM (p ki) ω - stdBM (p 0) ω =
          ∑ k ∈ Finset.range ki, (stdBM (p (k + 1)) ω - stdBM (p k) ω) :=
        (Finset.sum_range_sub (fun k => stdBM (p k) ω) ki).symm
      have hpi : p ki = i.val.val := by simp [p, hki, hieq]
      rw [hpi, h0_eq, stdBM_zero, sub_zero] at htel
      rw [htel]
      have hsub : Finset.range ki ⊆ Finset.range m := Finset.range_mono hki_le
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < ki := Finset.mem_range.mp hk
        by_cases hlt : p k < i.val.val
        · simp [hlt]
        · -- Then `p k = p ki = p (k + 1)` because `p` is monotone!
          have heq1 : p k = i.val.val := le_antisymm (by
            have hle : p k ≤ p ki := by
              have : k ≤ ki := by omega
              simp only [p, show k < L.length by omega, hki, dite_true]
              exact List.pairwise_iff_getElem.mp hL_sorted k ki (by omega) hki hklt
            rwa [hpi] at hle) (not_lt.mp hlt)
          have heq2 : p (k + 1) = i.val.val := le_antisymm (by
            by_cases heqk : k + 1 = ki
            · rw [heqk, hpi]
            · simp only [p, show k + 1 < L.length by omega, hki, dite_true]
              rw [← hieq]
              exact List.pairwise_iff_getElem.mp hL_sorted (k + 1) ki (by omega) hki (by omega))
            (by rw [← heq1]; exact hp_mono k (by omega))
          simp [hlt, heq1, heq2]
      · intro k hk hnk
        have hkge : ki ≤ k := by
          simp only [Finset.mem_range, not_lt] at hnk; exact hnk
        have hge : i.val.val ≤ p k := by
          rw [← hpi]
          by_cases heq : ki = k
          · subst heq; exact le_rfl
          · have hkl : k < L.length := by
              have := Finset.mem_range.mp hk; omega
            simp only [p, hki, hkl, dite_true]
            exact List.pairwise_iff_getElem.mp hL_sorted ki k hki hkl (by omega)
        simp [not_lt.mpr hge]
    have hsum1 : ∑ i : I, u i * stdBM i.val.val ω =
        ∑ i : I, ∑ k ∈ Finset.range m,
          (if p k < i.val.val then u i else 0) * (stdBM (p (k + 1)) ω - stdBM (p k) ω) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hterm i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hsum1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul]
  let cFull : ℕ → ℝ := fun k => if k < m then w k else v
  have hfull := stdBM_increments_charFun (m + 1) p hp0 hp_mono cFull
  have hleft := stdBM_increments_charFun m p hp0 (fun k hk => hp_mono k (by omega)) w
  have hright := stdBM_increments_charFun 1 (fun k => if k = 0 then s else t) hs
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using hst) (fun _ => v)
  have hlhs_eq : ∀ ω : BMΩ,
      (∑ i : I, u i * stdBM i.val.val ω) + v * (stdBM t ω - stdBM s ω) =
      ∑ k ∈ Finset.range (m + 1), cFull k * (stdBM (p (k + 1)) ω - stdBM (p k) ω) := by
    intro ω
    rw [hp_sum ω, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => by simp [cFull, Finset.mem_range.mp hk]
    · have hpm1 : p (m + 1) = t := by simp [p, show ¬(m + 1 < L.length) by omega]
      simp [cFull, hp_last, hpm1]
  simp_rw [hlhs_eq, hp_sum]
  rw [hfull, hleft]
  have hright_eq :
      ∫ ω, Complex.exp (Complex.I * ((v * (stdBM t ω - stdBM s ω) : ℝ) : ℂ)) ∂BMP =
      Complex.exp (-((v : ℂ) ^ 2 * ((t - s : ℝ) : ℂ)) / 2) := by
    simpa [Finset.range_one, Finset.sum_singleton] using hright
  rw [hright_eq, ← Complex.exp_add]
  congr 1
  rw [Finset.sum_range_succ]
  have hpm1 : p (m + 1) = t := by simp [p, show ¬(m + 1 < L.length) by omega]
  have hsum_eq : ∑ k ∈ Finset.range m,
      (cFull k : ℂ) ^ 2 * ((p (k + 1) - p k : ℝ) : ℂ) =
      ∑ k ∈ Finset.range m, (w k : ℂ) ^ 2 * ((p (k + 1) - p k : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun k hk => by simp [cFull, Finset.mem_range.mp hk]
  rw [hsum_eq]
  simp [cFull, hp_last, hpm1]
  ring

private lemma stdBM_memLp_two (t : ℝ) (ht : 0 ≤ t) : MemLp (stdBM t) 2 BMP := by
  haveI : IsProbabilityMeasure BMP := isProbabilityMeasure_BMP
  have hmap : BMP.map (stdBM t) = gaussianReal 0 t.toNNReal := by
    have := stdBM_sub_law 0 t le_rfl ht
    simpa [stdBM_zero] using this
  have hmem : MemLp id 2 (gaussianReal 0 t.toNNReal) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 t.toNNReal)).memLp_two
  rw [← hmap] at hmem
  exact hmem.comp_of_map (measurable_stdBM t).aemeasurable

/-! ## ODE / `flow` / FTC helpers -/

private lemma flow_pos (A : ℝ → ℝ) (s t : ℝ) : 0 < flow A s t := Real.exp_pos _

private lemma flow_self (A : ℝ → ℝ) (s : ℝ) : flow A s s = 1 := by
  simp [flow]

private lemma flow_mul_flow (A : ℝ → ℝ) (hA : Continuous A) (s r t : ℝ) :
    flow A s r * flow A r t = flow A s t := by
  unfold flow
  rw [← Real.exp_add, intervalIntegral.integral_add_adjacent_intervals
    (hA.intervalIntegrable _ _) (hA.intervalIntegrable _ _)]

private lemma flow_inv (A : ℝ → ℝ) (hA : Continuous A) (s t : ℝ) :
    (flow A s t)⁻¹ = flow A t s := by
  unfold flow
  rw [← Real.exp_neg, ← intervalIntegral.integral_symm]

private lemma flow_mul_inv (A : ℝ → ℝ) (hA : Continuous A) (s r t : ℝ) :
    flow A s t * (flow A s r)⁻¹ = flow A r t := by
  rw [flow_inv A hA s r, mul_comm, flow_mul_flow A hA r s t]

private lemma hasDerivAt_flow (A : ℝ → ℝ) (hA : Continuous A) (s t : ℝ) :
    HasDerivAt (fun x => flow A s x) (A t * flow A s t) t := by
  have hint : HasDerivAt (fun x => ∫ r in s..x, A r) (A t) t :=
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable s t)
      (hA.stronglyMeasurableAtFilter _ _) hA.continuousAt
  simpa [flow, mul_comm] using hint.exp

private lemma hasDerivAt_flow_inv_sq_mul (A v : ℝ → ℝ) (hA : Continuous A) (hv : ContDiff ℝ 1 v)
    (t : ℝ) :
    HasDerivAt (fun r => (flow A 0 r)⁻¹ ^ 2 * v r)
      ((flow A 0 t)⁻¹ ^ 2 * (deriv v t - 2 * A t * v t)) t := by
  have hdv : HasDerivAt v (deriv v t) t := (hv.differentiable one_ne_zero t).hasDerivAt
  have hf : HasDerivAt (fun r => flow A 0 r) (A t * flow A 0 t) t := hasDerivAt_flow A hA 0 t
  have hinv : HasDerivAt (fun r => (flow A 0 r)⁻¹) (-(A t * (flow A 0 t)⁻¹)) t := by
    have h := hf.inv (flow_pos A 0 t).ne'
    refine h.congr_deriv ?_
    have := (flow_pos A 0 t).ne'
    field_simp
  have hsq : HasDerivAt (fun r => (flow A 0 r)⁻¹ ^ 2) (-2 * A t * (flow A 0 t)⁻¹ ^ 2) t := by
    have h := hinv.pow 2
    refine h.congr_deriv ?_
    ring
  have hprod := hsq.mul hdv
  refine hprod.congr_deriv ?_
  ring

private lemma ftc_var (A v : ℝ → ℝ) (hA : Continuous A) (hv : ContDiff ℝ 1 v) (s t : ℝ) :
    ∫ r in s..t, (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r) =
      (flow A 0 t)⁻¹ ^ 2 * v t - (flow A 0 s)⁻¹ ^ 2 * v s := by
  have hcont : Continuous (fun r => (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r)) := by
    have hdv : Continuous (deriv v) := hv.continuous_deriv le_rfl
    have hf : Continuous (fun r => flow A 0 r) :=
      Real.continuous_exp.comp (intervalIntegral.continuous_primitive (hA.intervalIntegrable · ·) 0)
    exact ((hf.inv₀ fun r => (flow_pos A 0 r).ne').pow 2).mul
      (hdv.sub ((continuous_const.mul hA).mul hv.continuous))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_flow_inv_sq_mul A v hA hv r) (hcont.intervalIntegrable s t)

private lemma mean_ode_sol (A a m : ℝ → ℝ) (hA : Continuous A) (ha : Continuous a)
    (hm : ContDiff ℝ 1 m) (hode : ∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t)
    (t : ℝ) (ht : 0 ≤ t) :
    flow A 0 t * m 0 + ∫ r in 0..t, flow A r t * a r = m t := by
  have hder : ∀ r ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x => (flow A 0 x)⁻¹ * m x) ((flow A 0 r)⁻¹ * a r) r := by
    intro r hr
    rw [Set.uIcc_of_le ht] at hr
    have hdm : HasDerivAt m (deriv m r) r := (hm.differentiable one_ne_zero r).hasDerivAt
    have hf : HasDerivAt (fun x => flow A 0 x) (A r * flow A 0 r) r := hasDerivAt_flow A hA 0 r
    have hinv : HasDerivAt (fun x => (flow A 0 x)⁻¹) (-(A r * (flow A 0 r)⁻¹)) r := by
      have h := hf.inv (flow_pos A 0 r).ne'
      refine h.congr_deriv ?_
      have := (flow_pos A 0 r).ne'
      field_simp
    have hprod := hinv.mul hdm
    refine hprod.congr_deriv ?_
    rw [hode r hr.1]
    ring
  have hf_cont : Continuous (fun r => flow A 0 r) :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive (hA.intervalIntegrable · ·) 0)
  have hcont : Continuous (fun r => (flow A 0 r)⁻¹ * a r) :=
    (hf_cont.inv₀ fun r => (flow_pos A 0 r).ne').mul ha
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 t)
  simp only [flow_self, inv_one, one_mul] at hftc
  have hmul : flow A 0 t * ∫ r in 0..t, (flow A 0 r)⁻¹ * a r =
      ∫ r in 0..t, flow A r t * a r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [← mul_assoc, flow_mul_inv A hA 0 r t]
  rw [← hmul, hftc]
  have hpos := (flow_pos A 0 t).ne'
  field_simp [hpos]
  ring

private lemma continuous_flow (A : ℝ → ℝ) (hA : Continuous A) (s : ℝ) :
    Continuous (fun t => flow A s t) :=
  Real.continuous_exp.comp (intervalIntegral.continuous_primitive (hA.intervalIntegrable · ·) s)

private lemma continuous_int_flow_a (A a : ℝ → ℝ) (hA : Continuous A) (ha : Continuous a) :
    Continuous (fun t => ∫ r in 0..t, flow A r t * a r) := by
  have heq : (fun t => ∫ r in 0..t, flow A r t * a r) =
      fun t => flow A 0 t * ∫ r in 0..t, (flow A 0 r)⁻¹ * a r := by
    ext t
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [← mul_assoc, flow_mul_inv A hA 0 r t]
  rw [heq]
  have hcont : Continuous (fun r => (flow A 0 r)⁻¹ * a r) :=
    ((continuous_flow A hA 0).inv₀ fun r => (flow_pos A 0 r).ne').mul ha
  exact (continuous_flow A hA 0).mul
    (intervalIntegral.continuous_primitive (hcont.intervalIntegrable · ·) 0)

private lemma continuous_flow_left (A : ℝ → ℝ) (hA : Continuous A) (t : ℝ) :
    Continuous (fun r => flow A r t) := by
  have h : (fun r => flow A r t) = fun r => (flow A t r)⁻¹ :=
    funext fun r => (flow_inv A hA t r).symm
  rw [h]
  exact (continuous_flow A hA t).inv₀ fun r => (flow_pos A t r).ne'

private lemma integral_neg_of_neg_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f)
    (h : ∀ x ∈ Set.Icc a b, f x < 0) : ∫ x in a..b, f x < 0 := by
  have h1 : 0 < ∫ x in a..b, -f x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hf.neg.intervalIntegrable a b)
      (fun x hx => by linarith [h x ⟨hx.1.le, hx.2.le⟩]) hab
  rw [intervalIntegral.integral_neg] at h1
  linarith

/-! ## Gaussian laws and independence on products -/

section Gauss

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ} {μ μ' w w' : ℝ}

private lemma gauss_affine (hw : 0 ≤ w) (hf : Measurable f)
    (h : P.map f = gaussianReal μ w.toNNReal) (c d : ℝ) :
    P.map (fun ω => c * f ω + d) = gaussianReal (c * μ + d) (c ^ 2 * w).toNNReal := by
  have h1 : P.map (fun ω => c * f ω + d) = ((P.map f).map (fun x => c * x)).map (fun x => x + d) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) hf]
    rfl
  rw [h1, h, gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hw, Real.coe_toNNReal _ (by positivity)]
  rfl

private lemma gauss_mul (hw : 0 ≤ w) (hf : Measurable f)
    (h : P.map f = gaussianReal 0 w.toNNReal) (c : ℝ) :
    P.map (fun ω => c * f ω) = gaussianReal 0 (c ^ 2 * w).toNNReal := by
  simpa using gauss_affine hw hf h c 0

private lemma gauss_add (hw : 0 ≤ w) (hw' : 0 ≤ w') (hi : IndepFun f g P)
    (h : P.map f = gaussianReal μ w.toNNReal) (h' : P.map g = gaussianReal μ' w'.toNNReal) :
    P.map (fun ω => f ω + g ω) = gaussianReal (μ + μ') (w + w').toNNReal := by
  rw [Real.toNNReal_add hw hw']
  exact gaussianReal_add_gaussianReal_of_indepFun hi h h'

private lemma gauss_memLp (hf : Measurable f) (h : P.map f = gaussianReal μ w.toNNReal) :
    MemLp f 2 P := by
  have hid : MemLp id 2 (gaussianReal μ w.toNNReal) := memLp_id_gaussianReal' 2 (by norm_num)
  rw [← h] at hid
  exact hid.comp_of_map hf.aemeasurable

private lemma gauss_mean (hf : Measurable f) (h : P.map f = gaussianReal μ w.toNNReal) :
    ∫ ω, f ω ∂P = μ := by
  have h1 : ∫ x, x ∂(P.map f) = ∫ ω, f ω ∂P :=
    integral_map hf.aemeasurable aestronglyMeasurable_id
  rw [← h1, h, integral_id_gaussianReal]

private lemma gauss_var (hw : 0 ≤ w) (hf : Measurable f)
    (h : P.map f = gaussianReal μ w.toNNReal) : Var[f; P] = w := by
  have h1 : Var[id; P.map f] = Var[id ∘ f; P] := variance_map aemeasurable_id hf.aemeasurable
  rw [h, variance_id_gaussianReal, Real.coe_toNNReal _ hw] at h1
  exact h1.symm

end Gauss

private lemma measurePreserving_mid {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (a : Measure α) (b : Measure β) (c : Measure γ)
    (d : Measure δ) [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c]
    [IsProbabilityMeasure d] :
    MeasurePreserving (fun q : (α × β) × (γ × δ) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (MeasurePreserving.id a).prod ((measurePreserving_prodAssoc b c d).symm _)
  have h3 := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have h4 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h5 := (measurePreserving_prodAssoc a c (b.prod d)).symm _
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private lemma indep_prod_prod {α β γ δ γ' δ' : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace γ'] [MeasurableSpace δ']
    {P : Measure α} {Q : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : α → γ} {Y : α → δ} {F' : β → γ'} {Y' : β → δ'}
    (hF : Measurable F) (hY : Measurable Y) (hF' : Measurable F') (hY' : Measurable Y')
    (h : IndepFun F Y P) (h' : IndepFun F' Y' Q) :
    IndepFun (fun q : α × β => (F q.1, F' q.2)) (fun q : α × β => (Y q.1, Y' q.2)) (P.prod Q) := by
  have m1 : Measurable (fun q : α × β => (F q.1, F' q.2)) := by fun_prop
  have m2 : Measurable (fun q : α × β => (Y q.1, Y' q.2)) := by fun_prop
  refine (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).mpr ?_
  have e := (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hY.aemeasurable).mp h
  have e' := (indepFun_iff_map_prod_eq_prod_map_map hF'.aemeasurable hY'.aemeasurable).mp h'
  have : IsProbabilityMeasure (P.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  have : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have : IsProbabilityMeasure (Q.map F') := Measure.isProbabilityMeasure_map hF'.aemeasurable
  have : IsProbabilityMeasure (Q.map Y') := Measure.isProbabilityMeasure_map hY'.aemeasurable
  have k1 : (P.prod Q).map (fun q : α × β => (F q.1, F' q.2)) = (P.map F).prod (Q.map F') :=
    (Measure.map_prod_map P Q hF hF').symm
  have k2 : (P.prod Q).map (fun q : α × β => (Y q.1, Y' q.2)) = (P.map Y).prod (Q.map Y') :=
    (Measure.map_prod_map P Q hY hY').symm
  have k3 : (P.prod Q).map (Prod.map (fun x => (F x, Y x)) (fun x => (F' x, Y' x))) =
      ((P.map F).prod (P.map Y)).prod ((Q.map F').prod (Q.map Y')) := by
    rw [← e, ← e']
    exact (Measure.map_prod_map P Q (hF.prodMk hY) (hF'.prodMk hY')).symm
  have hmid := measurePreserving_mid (P.map F) (P.map Y) (Q.map F') (Q.map Y')
  rw [k1, k2, ← hmid.map_eq, ← k3, Measure.map_map hmid.measurable
    ((hF.prodMk hY).prodMap (hF'.prodMk hY'))]
  rfl

private lemma indep_prod_left {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {P : Measure α} {Q : Measure β}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : β → γ} {Y : β → δ}
    (hF : Measurable F) (hY : Measurable Y) (h : IndepFun F Y Q) :
    IndepFun (fun p : α × β => (p.1, F p.2)) (fun p : α × β => Y p.2) (P.prod Q) :=
  (indep_prod_prod (P := P) (F := id) (Y := fun _ => ()) measurable_id measurable_const hF hY
    (indepFun_const_right _ _) h).comp measurable_id measurable_snd

private lemma stdBM_law (t : ℝ) (ht : 0 ≤ t) : BMP.map (stdBM t) = gaussianReal 0 t.toNNReal := by
  have := stdBM_sub_law 0 t le_rfl ht
  simpa [stdBM_zero] using this

private lemma map_comp_mp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure α} {Q : Measure β} {f : α → β} (hf : MeasurePreserving f P Q)
    {g : β → γ} (hg : Measurable g) : P.map (fun p => g (f p)) = Q.map g := by
  rw [← hf.map_eq, Measure.map_map hg hf.measurable]
  rfl

private lemma measurable_cmk {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable (fun x => (⟨f x, g x⟩ : ℂ)) :=
  Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk hg)

private lemma cint_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f P) : (∫ ω, f ω ∂P).re = ∫ ω, (f ω).re ∂P :=
  (Complex.reCLM.integral_comp_comm hf).symm

private lemma cint_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f P) : (∫ ω, f ω ∂P).im = ∫ ω, (f ω).im ∂P :=
  (Complex.imCLM.integral_comp_comm hf).symm

private lemma continuous_kernel (A b : ℝ → ℝ) (hA : Continuous A) (hb : Continuous b) (t : ℝ) :
    Continuous (fun r => flow A r t * b r) := (continuous_flow_left A hA t).mul hb

private lemma continuous_kernel_sq (A b : ℝ → ℝ) (hA : Continuous A) (hb : Continuous b) (t : ℝ) :
    Continuous (fun r => (flow A r t * b r) ^ 2) := (continuous_kernel A b hA hb t).pow 2

private lemma flow_int_split (A a : ℝ → ℝ) (hA : Continuous A) (ha : Continuous a) (s t : ℝ) :
    flow A s t * (∫ r in 0..s, flow A r s * a r) + ∫ r in s..t, flow A r t * a r =
      ∫ r in 0..t, flow A r t * a r := by
  have heq : flow A s t * (∫ r in 0..s, flow A r s * a r) = ∫ r in 0..s, flow A r t * a r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    change flow A s t * (flow A r s * a r) = flow A r t * a r
    rw [← flow_mul_flow A hA r s t]
    ring
  rw [heq]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((continuous_kernel A a hA ha t).intervalIntegrable 0 s)
    ((continuous_kernel A a hA ha t).intervalIntegrable s t)

private noncomputable def clock (A b : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in 0..t, (flow A 0 r)⁻¹ ^ 2 * b r ^ 2

private lemma continuous_clock_rate (A b : ℝ → ℝ) (hA : Continuous A) (hb : Continuous b) :
    Continuous (fun r => (flow A 0 r)⁻¹ ^ 2 * b r ^ 2) :=
  (((continuous_flow A hA 0).inv₀ fun r => (flow_pos A 0 r).ne').pow 2).mul (hb.pow 2)

private lemma continuous_clock (A b : ℝ → ℝ) (hA : Continuous A) (hb : Continuous b) :
    Continuous (clock A b) :=
  intervalIntegral.continuous_primitive
    (fun x y => (continuous_clock_rate A b hA hb).intervalIntegrable x y) 0

private lemma clock_zero (A b : ℝ → ℝ) : clock A b 0 = 0 := by simp [clock]

private lemma clock_sub (A b : ℝ → ℝ) (hA : Continuous A) (hb : Continuous b) (s t : ℝ) :
    clock A b t - clock A b s = ∫ r in s..t, (flow A 0 r)⁻¹ ^ 2 * b r ^ 2 :=
  intervalIntegral.integral_interval_sub_left
    ((continuous_clock_rate A b hA hb).intervalIntegrable 0 t)
    ((continuous_clock_rate A b hA hb).intervalIntegrable 0 s)

private lemma clock_mono (A b : ℝ → ℝ) (hA : Continuous A) (hb : Continuous b) (s t : ℝ)
    (hst : s ≤ t) : clock A b s ≤ clock A b t := by
  have h1 := clock_sub A b hA hb s t
  have h2 : 0 ≤ ∫ r in s..t, (flow A 0 r)⁻¹ ^ 2 * b r ^ 2 :=
    intervalIntegral.integral_nonneg hst fun r _ => by positivity
  linarith

private lemma clock_nonneg (A b : ℝ → ℝ) (hA : Continuous A) (hb : Continuous b) (t : ℝ)
    (ht : 0 ≤ t) : 0 ≤ clock A b t := by
  have h := clock_mono A b hA hb 0 t ht
  rwa [clock_zero] at h

private lemma kernel_int (A b : ℝ → ℝ) (hA : Continuous A) (s t : ℝ) :
    ∫ r in s..t, (flow A r t * b r) ^ 2 =
      flow A 0 t ^ 2 * ∫ r in s..t, (flow A 0 r)⁻¹ ^ 2 * b r ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  change (flow A r t * b r) ^ 2 = flow A 0 t ^ 2 * ((flow A 0 r)⁻¹ ^ 2 * b r ^ 2)
  rw [← flow_mul_inv A hA 0 r t]
  ring

private lemma clock_var (A b : ℝ → ℝ) (hA : Continuous A) (hb : Continuous b) (s t : ℝ) :
    flow A 0 t ^ 2 * (clock A b t - clock A b s) = ∫ r in s..t, (flow A r t * b r) ^ 2 := by
  rw [clock_sub A b hA hb s t, kernel_int A b hA s t]

/-! ## Real & complex mild-solution constructions (Parts 1–4) -/

private lemma exists_real_realizes (A a m v σ : ℝ → ℝ) (hA : Continuous A) (ha : Continuous a)
    (hm : ContDiff ℝ 1 m) (hv : ContDiff ℝ 1 v) (hσ : Continuous σ)
    (hv_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ v t)
    (hm_ode : ∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t)
    (hv_ode : ∀ t : ℝ, 0 ≤ t → σ t ^ 2 = deriv v t - 2 * A t * v t) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X := by
  have : IsProbabilityMeasure BMP := isProbabilityMeasure_BMP
  let P0 : Measure ℝ := gaussianReal (m 0) (v 0).toNNReal
  let P : Measure (ℝ × BMΩ) := P0.prod BMP
  let τ : ℝ → ℝ := clock A σ
  have hτ_mono : ∀ s t : ℝ, s ≤ t → τ s ≤ τ t := clock_mono A σ hA hσ
  have hτ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ τ t := clock_nonneg A σ hA hσ
  have hτ_v : ∀ t : ℝ, 0 ≤ t → (flow A 0 t) ^ 2 * (v 0 + τ t) = v t := by
    intro t ht
    have hftc := ftc_var A v hA hv 0 t
    have heq : τ t = ∫ r in 0..t, (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r) :=
      intervalIntegral.integral_congr fun r hr => by
        rw [Set.uIcc_of_le ht] at hr
        change (flow A 0 r)⁻¹ ^ 2 * σ r ^ 2 = (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r)
        rw [hv_ode r hr.1]
    rw [heq, hftc, flow_self, inv_one, one_pow, one_mul]
    have hpos := (flow_pos A 0 t).ne'
    field_simp
    ring
  let X : ℝ → (ℝ × BMΩ) → ℝ := fun t p =>
    flow A 0 t * (p.1 + stdBM (τ t) p.2) + ∫ r in 0..t, flow A r t * a r
  have hinnov : ∀ s t : ℝ, innovation A a X s t =
      fun p => flow A 0 t * (stdBM (τ t) p.2 - stdBM (τ s) p.2) := by
    intro s t
    funext p
    have hflow : flow A 0 t = flow A 0 s * flow A s t := (flow_mul_flow A hA 0 s t).symm
    have hint := flow_int_split A a hA ha s t
    change flow A 0 t * (p.1 + stdBM (τ t) p.2) + (∫ r in 0..t, flow A r t * a r) -
      (flow A s t * (flow A 0 s * (p.1 + stdBM (τ s) p.2) + ∫ r in 0..s, flow A r s * a r) +
        ∫ r in s..t, flow A r t * a r) = _
    rw [← hint, hflow]
    ring
  refine ⟨ℝ × BMΩ, inferInstance, P, inferInstance, X, ?_, ?_, ?_⟩
  · have hae : ∀ᵐ p ∂P, ContinuousOn (fun t => stdBM t p.2) (Set.Ici 0) :=
      (measurePreserving_snd (μ := P0) (ν := BMP)).quasiMeasurePreserving.ae ae_continuousOn_stdBM
    filter_upwards [hae] with p hp
    refine ((continuous_flow A hA 0).continuousOn.mul (continuousOn_const.add ?_)).add
      (continuous_int_flow_a A a hA ha).continuousOn
    exact hp.comp (continuous_clock A σ hA hσ).continuousOn fun t ht => hτ_nonneg t ht
  · intro t ht
    have hB : Measurable (fun p : ℝ × BMΩ => stdBM (τ t) p.2) :=
      (measurable_stdBM (τ t)).comp measurable_snd
    have hS : Measurable (fun p : ℝ × BMΩ => p.1 + stdBM (τ t) p.2) := measurable_fst.add hB
    have hX_meas : Measurable (X t) := (hS.const_mul _).add_const _
    have hB_map : P.map (fun p : ℝ × BMΩ => stdBM (τ t) p.2) = gaussianReal 0 (τ t).toNNReal :=
      (map_comp_mp (measurePreserving_snd (μ := P0) (ν := BMP)) (measurable_stdBM (τ t))).trans
        (stdBM_law _ (hτ_nonneg t ht))
    have hind : IndepFun (fun p : ℝ × BMΩ => p.1) (fun p : ℝ × BMΩ => stdBM (τ t) p.2) P :=
      indepFun_prod measurable_id (measurable_stdBM (τ t))
    have h1 : P.map (fun p : ℝ × BMΩ => p.1) = P0 :=
      (measurePreserving_fst (μ := P0) (ν := BMP)).map_eq
    have hsum_law := gauss_add (hv_nonneg 0 le_rfl) (hτ_nonneg t ht) hind h1 hB_map
    have hX_law : P.map (X t) = gaussianReal (m t) (v t).toNNReal := by
      have h := gauss_affine (add_nonneg (hv_nonneg 0 le_rfl) (hτ_nonneg t ht)) hS hsum_law
        (flow A 0 t) (∫ r in 0..t, flow A r t * a r)
      rw [add_zero, mean_ode_sol A a m hA ha hm hm_ode t ht, hτ_v t ht] at h
      exact h
    exact ⟨hX_meas, gauss_memLp hX_meas hX_law, hX_law, gauss_mean hX_meas hX_law,
      gauss_var (hv_nonneg t ht) hX_meas hX_law⟩
  · intro s t hs hst
    have hτst : τ s ≤ τ t := hτ_mono s t hst
    have hmY : Measurable (fun ω : BMΩ => stdBM (τ t) ω - stdBM (τ s) ω) :=
      measurable_stdBM_sub (τ s) (τ t)
    have hD : P.map (fun p : ℝ × BMΩ => stdBM (τ t) p.2 - stdBM (τ s) p.2) =
        gaussianReal 0 (τ t - τ s).toNNReal :=
      (map_comp_mp (measurePreserving_snd (μ := P0) (ν := BMP)) hmY).trans
        (stdBM_sub_law _ _ (hτ_nonneg s hs) hτst)
    have hmF : Measurable (fun ω : BMΩ => fun r : Set.Icc (0 : ℝ) (τ s) => stdBM r.val ω) :=
      measurable_pi_lambda _ fun r => measurable_stdBM r.val
    have hB_ind : IndepFun
        (fun p : ℝ × BMΩ => (p.1, fun r : Set.Icc (0 : ℝ) (τ s) => stdBM r.val p.2))
        (fun p : ℝ × BMΩ => stdBM (τ t) p.2 - stdBM (τ s) p.2) P :=
      indep_prod_left (P := P0) hmF hmY (stdBM_indep_past (τ s) (τ t) (hτ_nonneg s hs) hτst)
    rw [hinnov s t]
    refine ⟨?_, ?_⟩
    · refine (gauss_mul (sub_nonneg.mpr hτst) (hmY.comp measurable_snd) hD (flow A 0 t)).trans ?_
      rw [show flow A 0 t ^ 2 * (τ t - τ s) = ∫ r in s..t, (flow A r t * σ r) ^ 2 from
        clock_var A σ hA hσ s t]
    · let φ : (ℝ × (Set.Icc (0 : ℝ) (τ s) → ℝ)) → (Set.Icc (0 : ℝ) s → ℝ) :=
        fun q r => flow A 0 r.val * (q.1 + q.2 ⟨τ r.val, hτ_nonneg r.val r.2.1, hτ_mono r.val s r.2.2⟩) +
          ∫ u in 0..r.val, flow A u r.val * a u
      let ψ : ℝ → ℝ := fun y => flow A 0 t * y
      have hφm : Measurable φ := measurable_pi_lambda _ fun r => by
        change Measurable (fun q : ℝ × (Set.Icc (0 : ℝ) (τ s) → ℝ) => flow A 0 r.val *
          (q.1 + q.2 ⟨τ r.val, hτ_nonneg r.val r.2.1, hτ_mono r.val s r.2.2⟩) +
          ∫ u in 0..r.val, flow A u r.val * a u)
        fun_prop
      have hψm : Measurable ψ := measurable_const_mul _
      exact hB_ind.comp hφm hψm

/-! ## Complex mild-solution construction (Part 4) -/

private lemma exists_complex_realizes (A a m v : ℝ → ℝ) (σ : ℝ → ℂ)
    (hA : Continuous A) (ha : Continuous a) (hm : ContDiff ℝ 1 m) (hv : ContDiff ℝ 1 v)
    (hσ : Continuous σ)
    (hv_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ v t)
    (hm_ode : ∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t)
    (hσ_sq : ∀ t : ℝ, 0 ≤ t → σ t ^ 2 = ((deriv v t - 2 * A t * v t : ℝ) : ℂ))
    (hσ_orth : ∀ t : ℝ, (σ t).re * (σ t).im = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℂ,
        IsComplexMildSolution A a σ P X ∧
        P.map (fun ω => (X 0 ω).re) = gaussianReal (m 0) (v 0).toNNReal ∧
        (∀ᵐ ω ∂P, (X 0 ω).im = 0) ∧
        (∀ t : ℝ, 0 ≤ t →
          HasGaussianLaw (X t) P ∧
          (∫ ω, X t ω ∂P) = (m t : ℂ) ∧
          (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P) = (v t : ℂ)) := by
  have : IsProbabilityMeasure BMP := isProbabilityMeasure_BMP
  let P0 : Measure ℝ := gaussianReal (m 0) (v 0).toNNReal
  let P : Measure (ℝ × (BMΩ × BMΩ)) := P0.prod (BMP.prod BMP)
  have hσr : Continuous (fun t => (σ t).re) := Complex.continuous_re.comp hσ
  have hσi : Continuous (fun t => (σ t).im) := Complex.continuous_im.comp hσ
  let τr : ℝ → ℝ := clock A (fun t => (σ t).re)
  let τi : ℝ → ℝ := clock A (fun t => (σ t).im)
  have hτr_zero : τr 0 = 0 := clock_zero _ _
  have hτi_zero : τi 0 = 0 := clock_zero _ _
  have hτr_mono : ∀ s t : ℝ, s ≤ t → τr s ≤ τr t := clock_mono A _ hA hσr
  have hτi_mono : ∀ s t : ℝ, s ≤ t → τi s ≤ τi t := clock_mono A _ hA hσi
  have hτr_nonneg : ∀ t, 0 ≤ t → 0 ≤ τr t := clock_nonneg A _ hA hσr
  have hτi_nonneg : ∀ t, 0 ≤ t → 0 ≤ τi t := clock_nonneg A _ hA hσi
  have hτ_v : ∀ t : ℝ, 0 ≤ t → (flow A 0 t) ^ 2 * (v 0 + τr t - τi t) = v t := by
    intro t ht
    have hdiff : τr t - τi t = ∫ r in 0..t, (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r) := by
      have h := intervalIntegral.integral_sub (μ := volume)
        ((continuous_clock_rate A _ hA hσr).intervalIntegrable 0 t)
        ((continuous_clock_rate A _ hA hσi).intervalIntegrable 0 t)
      refine h.symm.trans (intervalIntegral.integral_congr fun r hr => ?_)
      rw [Set.uIcc_of_le ht] at hr
      have hre := congr_arg Complex.re (hσ_sq r hr.1)
      have hsq_re : (σ r ^ 2).re = (σ r).re ^ 2 - (σ r).im ^ 2 := by
        rw [sq, Complex.mul_re]; ring
      rw [hsq_re, Complex.ofReal_re] at hre
      change (flow A 0 r)⁻¹ ^ 2 * (σ r).re ^ 2 - (flow A 0 r)⁻¹ ^ 2 * (σ r).im ^ 2 =
        (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r)
      rw [← hre]; ring
    rw [show v 0 + τr t - τi t = v 0 + (τr t - τi t) by ring, hdiff, ftc_var A v hA hv 0 t,
        flow_self, inv_one, one_pow, one_mul]
    have hpos := (flow_pos A 0 t).ne'
    field_simp
    ring
  let Xre : ℝ → (ℝ × (BMΩ × BMΩ)) → ℝ := fun t p =>
    flow A 0 t * (p.1 + stdBM (τr t) p.2.1) + ∫ r in 0..t, flow A r t * a r
  let Xim : ℝ → (ℝ × (BMΩ × BMΩ)) → ℝ := fun t p =>
    flow A 0 t * stdBM (τi t) p.2.2
  let X : ℝ → (ℝ × (BMΩ × BMΩ)) → ℂ := fun t p => ⟨Xre t p, Xim t p⟩
  have hp1 : MeasurePreserving (fun p : ℝ × (BMΩ × BMΩ) => p.2.1) P BMP :=
    (measurePreserving_fst (μ := BMP) (ν := BMP)).comp
      (measurePreserving_snd (μ := P0) (ν := BMP.prod BMP))
  have hp2 : MeasurePreserving (fun p : ℝ × (BMΩ × BMΩ) => p.2.2) P BMP :=
    (measurePreserving_snd (μ := BMP) (ν := BMP)).comp
      (measurePreserving_snd (μ := P0) (ν := BMP.prod BMP))
  have hp0 : P.map (fun p : ℝ × (BMΩ × BMΩ) => p.1) = P0 :=
    (measurePreserving_fst (μ := P0) (ν := BMP.prod BMP)).map_eq
  have hSm : ∀ t, Measurable (fun p : ℝ × (BMΩ × BMΩ) => p.1 + stdBM (τr t) p.2.1) := fun t =>
    measurable_fst.add ((measurable_stdBM (τr t)).comp hp1.measurable)
  have hre_m : ∀ t, Measurable (Xre t) := fun t => ((hSm t).const_mul _).add_const _
  have him_m : ∀ t, Measurable (Xim t) := fun t =>
    ((measurable_stdBM (τi t)).comp hp2.measurable).const_mul _
  have hX_m : ∀ t, Measurable (X t) := fun t => measurable_cmk (hre_m t) (him_m t)
  have hVr : ∀ t, 0 ≤ t → 0 ≤ flow A 0 t ^ 2 * (v 0 + τr t) := fun t ht =>
    mul_nonneg (sq_nonneg _) (add_nonneg (hv_nonneg 0 le_rfl) (hτr_nonneg t ht))
  have hVi : ∀ t, 0 ≤ t → 0 ≤ flow A 0 t ^ 2 * τi t := fun t ht =>
    mul_nonneg (sq_nonneg _) (hτi_nonneg t ht)
  have hXre_law : ∀ t, 0 ≤ t → P.map (Xre t) =
      gaussianReal (m t) ((flow A 0 t) ^ 2 * (v 0 + τr t)).toNNReal := by
    intro t ht
    have hB1 : P.map (fun p : ℝ × (BMΩ × BMΩ) => stdBM (τr t) p.2.1) =
        gaussianReal 0 (τr t).toNNReal :=
      (map_comp_mp hp1 (measurable_stdBM (τr t))).trans (stdBM_law _ (hτr_nonneg t ht))
    have hind : IndepFun (fun p : ℝ × (BMΩ × BMΩ) => p.1)
        (fun p : ℝ × (BMΩ × BMΩ) => stdBM (τr t) p.2.1) P :=
      indepFun_prod (μ := P0) (ν := BMP.prod BMP) measurable_id
        ((measurable_stdBM (τr t)).comp measurable_fst)
    have hsum := gauss_add (hv_nonneg 0 le_rfl) (hτr_nonneg t ht) hind hp0 hB1
    have h := gauss_affine (add_nonneg (hv_nonneg 0 le_rfl) (hτr_nonneg t ht)) (hSm t) hsum
      (flow A 0 t) (∫ r in 0..t, flow A r t * a r)
    rw [add_zero, mean_ode_sol A a m hA ha hm hm_ode t ht] at h
    exact h
  have hXim_law : ∀ t, 0 ≤ t → P.map (Xim t) =
      gaussianReal 0 ((flow A 0 t) ^ 2 * τi t).toNNReal := by
    intro t ht
    have hB2 : P.map (fun p : ℝ × (BMΩ × BMΩ) => stdBM (τi t) p.2.2) =
        gaussianReal 0 (τi t).toNNReal :=
      (map_comp_mp hp2 (measurable_stdBM (τi t))).trans (stdBM_law _ (hτi_nonneg t ht))
    exact gauss_mul (hτi_nonneg t ht) ((measurable_stdBM (τi t)).comp hp2.measurable) hB2 _
  have hre_lp : ∀ t, 0 ≤ t → MemLp (Xre t) 2 P := fun t ht =>
    gauss_memLp (hre_m t) (hXre_law t ht)
  have him_lp : ∀ t, 0 ≤ t → MemLp (Xim t) 2 P := fun t ht =>
    gauss_memLp (him_m t) (hXim_law t ht)
  have hX_lp : ∀ t, 0 ≤ t → MemLp (X t) 2 P := by
    intro t ht
    have h1 : MemLp (fun p => ((Xre t p : ℝ) : ℂ)) 2 P := (hre_lp t ht).ofReal
    have h2 : MemLp (fun p => ((Xim t p : ℝ) : ℂ)) 2 P := (him_lp t ht).ofReal
    have h3 := h1.add (h2.const_mul Complex.I)
    refine h3.ae_eq (ae_of_all _ fun p => ?_)
    apply Complex.ext <;> simp [X]
  have hinnov : ∀ s t : ℝ, innovationC A a X s t = fun p =>
      (⟨flow A 0 t * (stdBM (τr t) p.2.1 - stdBM (τr s) p.2.1),
       flow A 0 t * (stdBM (τi t) p.2.2 - stdBM (τi s) p.2.2)⟩ : ℂ) := by
    intro s t
    funext p
    have hflow : flow A 0 t = flow A 0 s * flow A s t := (flow_mul_flow A hA 0 s t).symm
    have hint := flow_int_split A a hA ha s t
    unfold innovationC
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, X, Xre]
      rw [← hint, hflow]
      ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, X, Xim]
      rw [hflow]
      ring
  refine ⟨ℝ × (BMΩ × BMΩ), inferInstance, P, inferInstance, X, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 : ∀ᵐ p ∂P, ContinuousOn (fun t => stdBM t p.2.1) (Set.Ici 0) :=
      hp1.quasiMeasurePreserving.ae ae_continuousOn_stdBM
    have h2 : ∀ᵐ p ∂P, ContinuousOn (fun t => stdBM t p.2.2) (Set.Ici 0) :=
      hp2.quasiMeasurePreserving.ae ae_continuousOn_stdBM
    filter_upwards [h1, h2] with p h1 h2
    have hcre : ContinuousOn (fun t => Xre t p) (Set.Ici 0) :=
      ((continuous_flow A hA 0).continuousOn.mul
        (continuousOn_const.add (h1.comp (continuous_clock A _ hA hσr).continuousOn
          fun t ht => hτr_nonneg t ht))).add
        (continuous_int_flow_a A a hA ha).continuousOn
    have hcim : ContinuousOn (fun t => Xim t p) (Set.Ici 0) :=
      (continuous_flow A hA 0).continuousOn.mul
        (h2.comp (continuous_clock A _ hA hσi).continuousOn fun t ht => hτi_nonneg t ht)
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hcre.prodMk hcim)
  · intro t ht
    exact ⟨hX_m t, hX_lp t ht⟩
  · intro s t hs hst
    have hτrst : τr s ≤ τr t := hτr_mono s t hst
    have hτist : τi s ≤ τi t := hτi_mono s t hst
    have hmYr : Measurable (fun ω : BMΩ => stdBM (τr t) ω - stdBM (τr s) ω) :=
      measurable_stdBM_sub (τr s) (τr t)
    have hmYi : Measurable (fun ω : BMΩ => stdBM (τi t) ω - stdBM (τi s) ω) :=
      measurable_stdBM_sub (τi s) (τi t)
    rw [hinnov s t]
    refine ⟨?_, ?_⟩
    · intro c1 c2
      have hrew : (fun p : ℝ × (BMΩ × BMΩ) =>
          c1 * (⟨flow A 0 t * (stdBM (τr t) p.2.1 - stdBM (τr s) p.2.1),
            flow A 0 t * (stdBM (τi t) p.2.2 - stdBM (τi s) p.2.2)⟩ : ℂ).re +
          c2 * (⟨flow A 0 t * (stdBM (τr t) p.2.1 - stdBM (τr s) p.2.1),
            flow A 0 t * (stdBM (τi t) p.2.2 - stdBM (τi s) p.2.2)⟩ : ℂ).im) =
          fun p => (c1 * flow A 0 t) * (stdBM (τr t) p.2.1 - stdBM (τr s) p.2.1) +
                   (c2 * flow A 0 t) * (stdBM (τi t) p.2.2 - stdBM (τi s) p.2.2) := by
        funext p; ring
      rw [hrew]
      have hr_law := gauss_mul (sub_nonneg.mpr hτrst) (hmYr.comp hp1.measurable)
        ((map_comp_mp hp1 hmYr).trans (stdBM_sub_law _ _ (hτr_nonneg s hs) hτrst)) (c1 * flow A 0 t)
      have hi_law := gauss_mul (sub_nonneg.mpr hτist) (hmYi.comp hp2.measurable)
        ((map_comp_mp hp2 hmYi).trans (stdBM_sub_law _ _ (hτi_nonneg s hs) hτist)) (c2 * flow A 0 t)
      have h0 : IndepFun (fun q : BMΩ × BMΩ => stdBM (τr t) q.1 - stdBM (τr s) q.1)
          (fun q : BMΩ × BMΩ => stdBM (τi t) q.2 - stdBM (τi s) q.2) (BMP.prod BMP) :=
        indepFun_prod hmYr hmYi
      have hind12 : IndepFun
          (fun p : ℝ × (BMΩ × BMΩ) =>
            (c1 * flow A 0 t) * (stdBM (τr t) p.2.1 - stdBM (τr s) p.2.1))
          (fun p : ℝ × (BMΩ × BMΩ) =>
            (c2 * flow A 0 t) * (stdBM (τi t) p.2.2 - stdBM (τi s) p.2.2)) P :=
        (indep_prod_left (P := P0) (hmYr.comp measurable_fst) (hmYi.comp measurable_snd) h0).comp
          (φ := fun x : ℝ × ℝ => (c1 * flow A 0 t) * x.2) (ψ := fun y : ℝ => (c2 * flow A 0 t) * y)
          (by fun_prop) (by fun_prop)
      have hsum := gauss_add (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hτrst))
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hτist)) hind12 hr_law hi_law
      refine hsum.trans ?_
      have hv1 : flow A 0 t ^ 2 * (τr t - τr s) = ∫ r in s..t, (flow A r t * (σ r).re) ^ 2 :=
        clock_var A _ hA hσr s t
      have hv2 : flow A 0 t ^ 2 * (τi t - τi s) = ∫ r in s..t, (flow A r t * (σ r).im) ^ 2 :=
        clock_var A _ hA hσi s t
      have hval : (c1 * flow A 0 t) ^ 2 * (τr t - τr s) + (c2 * flow A 0 t) ^ 2 * (τi t - τi s) =
          ∫ r in s..t, (flow A r t * (c1 * (σ r).re + c2 * (σ r).im)) ^ 2 := by
        calc (c1 * flow A 0 t) ^ 2 * (τr t - τr s) + (c2 * flow A 0 t) ^ 2 * (τi t - τi s)
            = c1 ^ 2 * (flow A 0 t ^ 2 * (τr t - τr s)) +
              c2 ^ 2 * (flow A 0 t ^ 2 * (τi t - τi s)) := by ring
          _ = (∫ r in s..t, c1 ^ 2 * (flow A r t * (σ r).re) ^ 2) +
              ∫ r in s..t, c2 ^ 2 * (flow A r t * (σ r).im) ^ 2 := by
                rw [hv1, hv2, intervalIntegral.integral_const_mul,
                  intervalIntegral.integral_const_mul]
          _ = ∫ r in s..t, (c1 ^ 2 * (flow A r t * (σ r).re) ^ 2 +
                c2 ^ 2 * (flow A r t * (σ r).im) ^ 2) :=
              (intervalIntegral.integral_add
                ((continuous_const.mul (continuous_kernel_sq A _ hA hσr t)).intervalIntegrable s t)
                ((continuous_const.mul
                  (continuous_kernel_sq A _ hA hσi t)).intervalIntegrable s t)).symm
          _ = ∫ r in s..t, (flow A r t * (c1 * (σ r).re + c2 * (σ r).im)) ^ 2 := by
              refine intervalIntegral.integral_congr fun r _ => ?_
              change c1 ^ 2 * (flow A r t * (σ r).re) ^ 2 + c2 ^ 2 * (flow A r t * (σ r).im) ^ 2 =
                (flow A r t * (c1 * (σ r).re + c2 * (σ r).im)) ^ 2
              linear_combination (-2 * c1 * c2 * flow A r t ^ 2) * hσ_orth r
      rw [hval, add_zero]
    · let Fr : BMΩ → (Set.Icc (0 : ℝ) (τr s) → ℝ) := fun ω r => stdBM r.val ω
      let Fi : BMΩ → (Set.Icc (0 : ℝ) (τi s) → ℝ) := fun ω r => stdBM r.val ω
      have hmFr : Measurable Fr := measurable_pi_lambda _ fun r => measurable_stdBM r.val
      have hmFi : Measurable Fi := measurable_pi_lambda _ fun r => measurable_stdBM r.val
      have hpair := indep_prod_prod hmFr hmYr hmFi hmYi
        (stdBM_indep_past (τr s) (τr t) (hτr_nonneg s hs) hτrst)
        (stdBM_indep_past (τi s) (τi t) (hτi_nonneg s hs) hτist)
      have hind_all := indep_prod_left (P := P0)
        ((hmFr.comp measurable_fst).prodMk (hmFi.comp measurable_snd))
        ((hmYr.comp measurable_fst).prodMk (hmYi.comp measurable_snd)) hpair
      let φ : (ℝ × ((Set.Icc (0 : ℝ) (τr s) → ℝ) × (Set.Icc (0 : ℝ) (τi s) → ℝ))) →
          (Set.Icc (0 : ℝ) s → ℂ) :=
        fun q r => ⟨flow A 0 r.val * (q.1 + q.2.1 ⟨τr r.val, hτr_nonneg r.val r.2.1, hτr_mono r.val s r.2.2⟩) +
            ∫ u in 0..r.val, flow A u r.val * a u,
          flow A 0 r.val * q.2.2 ⟨τi r.val, hτi_nonneg r.val r.2.1, hτi_mono r.val s r.2.2⟩⟩
      let ψ : ℝ × ℝ → ℂ := fun y => ⟨flow A 0 t * y.1, flow A 0 t * y.2⟩
      have hφm : Measurable φ := measurable_pi_lambda _ fun r =>
        measurable_cmk (by fun_prop) (by fun_prop)
      have hψm : Measurable ψ := measurable_cmk (by fun_prop) (by fun_prop)
      exact hind_all.comp hφm hψm
  · have h0 : (fun p : ℝ × (BMΩ × BMΩ) => (X 0 p).re) = fun p => p.1 := by
      funext p; simp [X, Xre, hτr_zero, stdBM_zero, flow_self]
    rw [h0, hp0]
  · exact ae_of_all _ fun p => by simp [X, Xim, hτi_zero, stdBM_zero]
  · intro t ht
    have hre_g : HasGaussianLaw (Xre t) P := ⟨by rw [hXre_law t ht]; infer_instance⟩
    have him_g : HasGaussianLaw (Xim t) P := ⟨by rw [hXim_law t ht]; infer_instance⟩
    have hind_ri : IndepFun (Xre t) (Xim t) P :=
      (indep_prod_left (P := P0) (Q := BMP.prod BMP)
        ((measurable_stdBM (τr t)).comp measurable_fst)
        ((measurable_stdBM (τi t)).comp measurable_snd)
        (indepFun_prod (measurable_stdBM (τr t)) (measurable_stdBM (τi t)))).comp
        (φ := fun x : ℝ × ℝ => flow A 0 t * (x.1 + x.2) + ∫ r in 0..t, flow A r t * a r)
        (ψ := fun y : ℝ => flow A 0 t * y) (by fun_prop) (by fun_prop)
    have hgauss : HasGaussianLaw (X t) P :=
      (IndepFun.hasGaussianLaw hre_g him_g hind_ri).map_fun
        Complex.equivRealProdCLM.symm.toContinuousLinearMap
    have hre_mean : ∫ p, Xre t p ∂P = m t := gauss_mean (hre_m t) (hXre_law t ht)
    have him_mean : ∫ p, Xim t p ∂P = 0 := gauss_mean (him_m t) (hXim_law t ht)
    have hX_int : Integrable (X t) P := (hX_lp t ht).integrable one_le_two
    have hmean : ∫ p, X t p ∂P = (m t : ℂ) := by
      apply Complex.ext
      · rw [cint_re hX_int, Complex.ofReal_re]; exact hre_mean
      · rw [cint_im hX_int, Complex.ofReal_im]; exact him_mean
    have hre_var : ∫ p, (Xre t p - m t) ^ 2 ∂P = (flow A 0 t) ^ 2 * (v 0 + τr t) := by
      have hvar := gauss_var (hVr t ht) (hre_m t) (hXre_law t ht)
      rw [variance_eq_integral (hre_m t).aemeasurable, hre_mean] at hvar
      exact hvar
    have him_var : ∫ p, (Xim t p) ^ 2 ∂P = (flow A 0 t) ^ 2 * τi t := by
      have hvar := gauss_var (hVi t ht) (him_m t) (hXim_law t ht)
      rw [variance_eq_integral (him_m t).aemeasurable, him_mean] at hvar
      simpa using hvar
    have hcross : ∫ p, (Xre t p - m t) * Xim t p ∂P = 0 := by
      have hind_c : IndepFun (fun p => Xre t p - m t) (Xim t) P :=
        hind_ri.comp (φ := fun x : ℝ => x - m t) (ψ := fun y : ℝ => y) (by fun_prop) measurable_id
      rw [hind_c.integral_fun_mul_eq_mul_integral
            ((hre_m t).sub_const _).aestronglyMeasurable (him_m t).aestronglyMeasurable,
          him_mean, mul_zero]
    have hsub : MemLp (fun p => X t p - (m t : ℂ)) 2 P := (hX_lp t ht).sub (memLp_const _)
    have hsq_int : Integrable (fun p => (X t p - (m t : ℂ)) ^ 2) P :=
      (hsub.integrable_mul hsub).congr (ae_of_all _ fun p => (sq _).symm)
    have hi1 : Integrable (fun p => (Xre t p - m t) ^ 2) P :=
      ((hre_lp t ht).sub (memLp_const (m t))).integrable_sq
    have hi2 : Integrable (fun p => (Xim t p) ^ 2) P := (him_lp t ht).integrable_sq
    have hpvar : ∫ p, (X t p - (m t : ℂ)) ^ 2 ∂P = (v t : ℂ) := by
      apply Complex.ext
      · rw [cint_re hsq_int, Complex.ofReal_re]
        have hrew : (fun p => ((X t p - (m t : ℂ)) ^ 2).re) =
            fun p => (Xre t p - m t) ^ 2 - (Xim t p) ^ 2 := by
          funext p; simp [X, sq, Complex.mul_re]
        rw [hrew, integral_sub hi1 hi2, hre_var, him_var, ← hτ_v t ht]
        ring
      · rw [cint_im hsq_int, Complex.ofReal_im]
        have hrew : (fun p => ((X t p - (m t : ℂ)) ^ 2).im) =
            fun p => 2 * ((Xre t p - m t) * Xim t p) := by
          funext p; simp [X, sq, Complex.mul_im]; ring
        rw [hrew, integral_const_mul, hcross, mul_zero]
    exact ⟨hgauss, hmean, hpvar⟩

/-! ## Necessity lemmas for complex and real mild solutions (Parts 1, 2, 5) -/

private lemma complex_mild_mean_ode (A a m : ℝ → ℝ) (σ : ℝ → ℂ)
    (hA : Continuous A) (ha : Continuous a) (hm : ContDiff ℝ 1 m)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℂ) (hX : IsComplexMildSolution A a σ P X)
    (hmean : ∀ t : ℝ, 0 ≤ t → (∫ ω, X t ω ∂P) = (m t : ℂ)) :
    ∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t := by
  have hm_eq : ∀ t : ℝ, 0 ≤ t →
      m t = flow A 0 t * m 0 + ∫ r in 0..t, flow A r t * a r := by
    intro t ht
    have hlaw := (hX.2.2 0 t le_rfl ht).1 1 0
    simp only [one_mul, zero_mul, add_zero] at hlaw
    have hm_r : Measurable (fun ω => (innovationC A a X 0 t ω).re) :=
      Complex.continuous_re.measurable.comp
        ((hX.2.1 t ht).1.sub (((hX.2.1 0 le_rfl).1.const_mul _).add_const _))
    have hre_zero : ∫ ω, (innovationC A a X 0 t ω).re ∂P = 0 := gauss_mean hm_r hlaw
    have hXt := (hX.2.1 t ht).2.integrable one_le_two
    have hX0 := (hX.2.1 0 le_rfl).2.integrable one_le_two
    have hXt_int : Integrable (fun ω => (X t ω).re) P := hXt.re
    have hX0_int : Integrable (fun ω => (X 0 ω).re) P := hX0.re
    have hmt : ∫ ω, (X t ω).re ∂P = m t := by
      rw [← cint_re hXt, hmean t ht, Complex.ofReal_re]
    have hm0 : ∫ ω, (X 0 ω).re ∂P = m 0 := by
      rw [← cint_re hX0, hmean 0 le_rfl, Complex.ofReal_re]
    have hre_eq : ∀ ω, (innovationC A a X 0 t ω).re =
        (X t ω).re - flow A 0 t * (X 0 ω).re - ∫ r in 0..t, flow A r t * a r := by
      intro ω; unfold innovationC; simp; ring
    have hi2 : Integrable (fun ω => flow A 0 t * (X 0 ω).re) P := hX0_int.const_mul _
    have hi3 : Integrable (fun ω => (X t ω).re - flow A 0 t * (X 0 ω).re) P := hXt_int.sub hi2
    rw [integral_congr_ae (ae_of_all _ hre_eq), integral_sub hi3 (integrable_const _),
      integral_sub hXt_int hi2, integral_const_mul, hmt, hm0, integral_const] at hre_zero
    simp at hre_zero
    linarith
  have hder : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun x => flow A 0 x * m 0 + ∫ r in 0..x, flow A r x * a r)
        (A t * (flow A 0 t * m 0 + ∫ r in 0..t, flow A r t * a r) + a t) t := by
    intro t _
    have heq : (fun x => ∫ r in 0..x, flow A r x * a r) =
        fun x => flow A 0 x * ∫ r in 0..x, (flow A 0 r)⁻¹ * a r := by
      funext x
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      change flow A r x * a r = flow A 0 x * ((flow A 0 r)⁻¹ * a r)
      rw [← mul_assoc, flow_mul_inv A hA 0 r x]
    have hcont : Continuous (fun r => (flow A 0 r)⁻¹ * a r) :=
      ((continuous_flow A hA 0).inv₀ fun r => (flow_pos A 0 r).ne').mul ha
    have hf := hasDerivAt_flow A hA 0 t
    have hg : HasDerivAt (fun x => ∫ r in 0..x, (flow A 0 r)⁻¹ * a r) ((flow A 0 t)⁻¹ * a t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have h1 : HasDerivAt (fun x => flow A 0 x * m 0) (A t * flow A 0 t * m 0) t := hf.mul_const (m 0)
    have h2 : HasDerivAt (fun x => ∫ r in 0..x, flow A r x * a r)
        (A t * flow A 0 t * (∫ r in 0..t, (flow A 0 r)⁻¹ * a r) +
          flow A 0 t * ((flow A 0 t)⁻¹ * a t)) t := by
      rw [heq]; exact hf.mul hg
    refine (h1.add h2).congr_deriv ?_
    rw [congr_fun heq t]
    have hpos := (flow_pos A 0 t).ne'
    field_simp
    ring
  intro t ht
  have hdm : HasDerivAt m (deriv m t) t := (hm.differentiable one_ne_zero t).hasDerivAt
  have hrhs := hder t ht
  rw [← hm_eq t ht] at hrhs
  have heq_within : HasDerivWithinAt m (A t * m t + a t) (Set.Ici t) t :=
    (hrhs.hasDerivWithinAt).congr (fun x hx => hm_eq x (le_trans ht hx)) (hm_eq t ht)
  exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hdm.hasDerivWithinAt heq_within

private lemma complex_mild_var_step (A a m : ℝ → ℝ) (σ : ℝ → ℂ)
    (hA : Continuous A) (ha : Continuous a) (hm : ContDiff ℝ 1 m)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℂ) (hX : IsComplexMildSolution A a σ P X)
    (hmean : ∀ t : ℝ, 0 ≤ t → (∫ ω, X t ω ∂P) = (m t : ℂ))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Var[fun ω => (X t ω).re; P] =
      flow A s t ^ 2 * Var[fun ω => (X s ω).re; P] + ∫ r in s..t, (flow A r t * (σ r).re) ^ 2 ∧
    Var[fun ω => (X t ω).im; P] =
      flow A s t ^ 2 * Var[fun ω => (X s ω).im; P] + ∫ r in s..t, (flow A r t * (σ r).im) ^ 2 := by
  have hcomp_var : ∀ (c1 c2 : ℝ),
      Var[fun ω => c1 * (X t ω).re + c2 * (X t ω).im; P] =
      flow A s t ^ 2 * Var[fun ω => c1 * (X s ω).re + c2 * (X s ω).im; P] +
      ∫ r in s..t, (flow A r t * (c1 * (σ r).re + c2 * (σ r).im)) ^ 2 := by
    intro c1 c2
    have hI_law := (hX.2.2 s t hs hst).1 c1 c2
    let S : Ω → ℝ := fun ω => c1 * (X s ω).re + c2 * (X s ω).im
    let I : Ω → ℝ := fun ω => c1 * (innovationC A a X s t ω).re + c2 * (innovationC A a X s t ω).im
    have hT_eq : (fun ω => c1 * (X t ω).re + c2 * (X t ω).im) =
        fun ω => (flow A s t * S ω + I ω) + c1 * (∫ r in s..t, flow A r t * a r) := by
      funext ω
      simp only [S, I, innovationC, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hXsm := (hX.2.1 s hs).1
    have hXtm := (hX.2.1 t (le_trans hs hst)).1
    have hlin : Measurable (fun z : ℂ => c1 * z.re + c2 * z.im) := by fun_prop
    have hIm : Measurable I :=
      hlin.comp (hXtm.sub ((hXsm.const_mul _).add_const _))
    have hSlp : MemLp S 2 P := ((hX.2.1 s hs).2.re.const_mul c1).add ((hX.2.1 s hs).2.im.const_mul c2)
    have hIlp : MemLp I 2 P := gauss_memLp hIm hI_law
    have hSlp' : MemLp (fun ω => flow A s t * S ω) 2 P := hSlp.const_mul _
    have hind_SI : IndepFun (fun ω => flow A s t * S ω) I P := by
      have hpast := (hX.2.2 s t hs hst).2
      let φ : (Set.Icc (0 : ℝ) s → ℂ) → ℝ := fun f =>
        flow A s t * (c1 * (f ⟨s, hs, le_rfl⟩).re + c2 * (f ⟨s, hs, le_rfl⟩).im)
      have hφm : Measurable φ := (hlin.comp (measurable_pi_apply _)).const_mul _
      exact hpast.comp hφm hlin
    have hI_var : Var[I; P] = ∫ r in s..t, (flow A r t * (c1 * (σ r).re + c2 * (σ r).im)) ^ 2 :=
      gauss_var (intervalIntegral.integral_nonneg hst fun r _ => sq_nonneg _) hIm hI_law
    have hadd : Var[fun ω => flow A s t * S ω + I ω; P] =
        Var[fun ω => flow A s t * S ω; P] + Var[I; P] := IndepFun.variance_add hSlp' hIlp hind_SI
    have hsm : AEStronglyMeasurable (fun ω => flow A s t * S ω + I ω) P := (hSlp'.add hIlp).1
    rw [hT_eq, variance_add_const hsm, hadd, variance_const_mul, hI_var]
  constructor
  · simpa using hcomp_var 1 0
  · simpa using hcomp_var 0 1

/-! ## Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_441037_c3.main := by
  have hpart5 : ∀ A a m v : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      ∀ σ : ℝ → ℂ, Continuous σ →
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P →
      ∀ X : ℝ → Ω → ℂ, IsComplexMildSolution A a σ P X →
      (∀ t : ℝ, 0 ≤ t → (∫ ω, X t ω ∂P) = (m t : ℂ)) →
      ((∀ t : ℝ, 0 ≤ t → (∫ ω, ‖X t ω - (m t : ℂ)‖ ^ 2 ∂P) = v t) →
        (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ deriv v t - 2 * A t * v t)) ∧
      ((∀ t : ℝ, 0 ≤ t → (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P) = (v t : ℂ)) →
        ∀ t₀ : ℝ, 0 ≤ t₀ → deriv v t₀ - 2 * A t₀ * v t₀ < 0 →
        ∃ t : ℝ, t₀ < t ∧
          0 < Var[fun ω => (X t ω).im; P] ∧
          ¬ (∀ᵐ ω ∂P, (X t ω).im = 0) ∧
          v t < ∫ ω, ‖X t ω - (m t : ℂ)‖ ^ 2 ∂P) := by
    intro A a m v hA ha hm hv σ hσ Ω _ P _ X hX hmean
    have hm_ode := complex_mild_mean_ode A a m σ hA ha hm P X hX hmean
    have hσr : Continuous (fun t => (σ t).re) := Complex.continuous_re.comp hσ
    have hσi : Continuous (fun t => (σ t).im) := Complex.continuous_im.comp hσ
    have hre_mean : ∀ t, 0 ≤ t → ∫ ω, (X t ω).re ∂P = m t := fun t ht => by
      rw [← cint_re ((hX.2.1 t ht).2.integrable one_le_two), hmean t ht, Complex.ofReal_re]
    have him_mean : ∀ t, 0 ≤ t → ∫ ω, (X t ω).im ∂P = 0 := fun t ht => by
      rw [← cint_im ((hX.2.1 t ht).2.integrable one_le_two), hmean t ht, Complex.ofReal_im]
    have htrue_eq : ∀ t, 0 ≤ t →
        (∫ ω, ‖X t ω - (m t : ℂ)‖ ^ 2 ∂P) =
        Var[fun ω => (X t ω).re; P] + Var[fun ω => (X t ω).im; P] := by
      intro t ht
      have hre_lp : MemLp (fun ω => (X t ω).re) 2 P := (hX.2.1 t ht).2.re
      have him_lp : MemLp (fun ω => (X t ω).im) 2 P := (hX.2.1 t ht).2.im
      have hpt : (fun ω => ‖X t ω - (m t : ℂ)‖ ^ 2) =
          fun ω => ((X t ω).re - m t) ^ 2 + (X t ω).im ^ 2 := by
        funext ω
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      have hsq1 : Integrable (fun ω => ((X t ω).re - m t) ^ 2) P :=
        (hre_lp.sub (memLp_const (m t))).integrable_sq
      rw [hpt, integral_add hsq1 him_lp.integrable_sq,
          variance_eq_integral hre_lp.aemeasurable, variance_eq_integral him_lp.aemeasurable,
          hre_mean t ht, him_mean t ht]
      simp
    have hpseudo_re : ∀ t, 0 ≤ t →
        (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P).re =
        Var[fun ω => (X t ω).re; P] - Var[fun ω => (X t ω).im; P] := by
      intro t ht
      have hre_lp : MemLp (fun ω => (X t ω).re) 2 P := (hX.2.1 t ht).2.re
      have him_lp : MemLp (fun ω => (X t ω).im) 2 P := (hX.2.1 t ht).2.im
      have hsq_int : Integrable (fun ω => (X t ω - (m t : ℂ)) ^ 2) P := by
        have hsub : MemLp (fun ω => X t ω - (m t : ℂ)) 2 P := (hX.2.1 t ht).2.sub (memLp_const _)
        exact (hsub.integrable_mul hsub).congr (ae_of_all _ fun ω => (sq _).symm)
      rw [cint_re hsq_int]
      have hpt : (fun ω => ((X t ω - (m t : ℂ)) ^ 2).re) =
          fun ω => ((X t ω).re - m t) ^ 2 - (X t ω).im ^ 2 := by
        funext ω; simp [sq, Complex.mul_re]
      have hsq1 : Integrable (fun ω => ((X t ω).re - m t) ^ 2) P :=
        (hre_lp.sub (memLp_const (m t))).integrable_sq
      rw [hpt, integral_sub hsq1 him_lp.integrable_sq,
          variance_eq_integral hre_lp.aemeasurable, variance_eq_integral him_lp.aemeasurable,
          hre_mean t ht, him_mean t ht]
      simp
    constructor
    · intro htrue
      refine ⟨hm_ode, fun t₀ ht₀ => ?_⟩
      have hdiff : ∀ t, t₀ ≤ t →
          (flow A 0 t)⁻¹ ^ 2 * v t - (flow A 0 t₀)⁻¹ ^ 2 * v t₀ =
          ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * ((σ r).re ^ 2 + (σ r).im ^ 2) := by
        intro t ht
        have ⟨hvr, hvi⟩ := complex_mild_var_step A a m σ hA ha hm P X hX hmean t₀ t ht₀ ht
        have hvt : v t = flow A t₀ t ^ 2 * v t₀ +
            (∫ r in t₀..t, (flow A r t * (σ r).re) ^ 2) +
            (∫ r in t₀..t, (flow A r t * (σ r).im) ^ 2) := by
          rw [← htrue t (le_trans ht₀ ht), htrue_eq t (le_trans ht₀ ht), hvr, hvi,
              ← htrue t₀ ht₀, htrue_eq t₀ ht₀]
          ring
        rw [hvt]
        have hsum_int : (∫ r in t₀..t, (flow A r t * (σ r).re) ^ 2) +
            (∫ r in t₀..t, (flow A r t * (σ r).im) ^ 2) =
            flow A 0 t ^ 2 * ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * ((σ r).re ^ 2 + (σ r).im ^ 2) := by
          rw [← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.integral_add (μ := volume)
            ((continuous_kernel_sq A _ hA hσr t).intervalIntegrable t₀ t)
            ((continuous_kernel_sq A _ hA hσi t).intervalIntegrable t₀ t)).symm.trans
              (intervalIntegral.integral_congr fun r _ => ?_)
          change (flow A r t * (σ r).re) ^ 2 + (flow A r t * (σ r).im) ^ 2 =
            flow A 0 t ^ 2 * ((flow A 0 r)⁻¹ ^ 2 * ((σ r).re ^ 2 + (σ r).im ^ 2))
          rw [← flow_mul_inv A hA 0 r t]
          ring
        rw [add_assoc, hsum_int, ← flow_mul_inv A hA 0 t₀ t]
        have hpos := (flow_pos A 0 t).ne'
        field_simp [hpos]
        ring
      by_contra hneg
      push Not at hneg
      -- On a small right neighborhood `[t₀, t₀ + δ]`, `deriv v - 2 A v < 0`, contradicting `0 ≤ ∫`!
      have hcont_g : Continuous (fun r => (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r)) :=
        (((continuous_flow A hA 0).inv₀ fun r => (flow_pos A 0 r).ne').pow 2).mul
          ((hv.continuous_deriv le_rfl).sub ((continuous_const.mul hA).mul hv.continuous))
      have hlt0 : (flow A 0 t₀)⁻¹ ^ 2 * (deriv v t₀ - 2 * A t₀ * v t₀) < 0 :=
        mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr (flow_pos A 0 t₀)) 2) hneg
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_g.continuousAt
        (-((flow A 0 t₀)⁻¹ ^ 2 * (deriv v t₀ - 2 * A t₀ * v t₀))) (by linarith)
      obtain ⟨t, htdef⟩ : ∃ t, t = t₀ + δ / 2 := ⟨_, rfl⟩
      have ht_gt : t₀ < t := by linarith
      have hint_neg : (∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r)) < 0 := by
        have hle_neg : ∀ r ∈ Set.Icc t₀ t,
            (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r) < 0 := by
          intro r hr
          have hd : dist r t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
            linarith [hr.2]
          have := hδ_lt hd
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).2]
        exact integral_neg_of_neg_Icc ht_gt hcont_g hle_neg
      have hint_nn : 0 ≤ (∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * ((σ r).re ^ 2 + (σ r).im ^ 2)) :=
        intervalIntegral.integral_nonneg ht_gt.le fun r _ => by positivity
      have := ftc_var A v hA hv t₀ t
      linarith [hdiff t ht_gt.le]
    · intro hpseudo t₀ ht₀ hneg
      have hdiff : ∀ t, t₀ ≤ t →
          (flow A 0 t)⁻¹ ^ 2 * v t - (flow A 0 t₀)⁻¹ ^ 2 * v t₀ =
          ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * ((σ r).re ^ 2 - (σ r).im ^ 2) := by
        intro t ht
        have ⟨hvr, hvi⟩ := complex_mild_var_step A a m σ hA ha hm P X hX hmean t₀ t ht₀ ht
        have hvt : v t = flow A t₀ t ^ 2 * v t₀ +
            (∫ r in t₀..t, (flow A r t * (σ r).re) ^ 2) -
            (∫ r in t₀..t, (flow A r t * (σ r).im) ^ 2) := by
          have hp1 := congr_arg Complex.re (hpseudo t (le_trans ht₀ ht))
          have hp0 := congr_arg Complex.re (hpseudo t₀ ht₀)
          rw [Complex.ofReal_re, hpseudo_re t (le_trans ht₀ ht)] at hp1
          rw [Complex.ofReal_re, hpseudo_re t₀ ht₀] at hp0
          rw [← hp1, hvr, hvi, ← hp0]
          ring
        rw [hvt]
        have hsub_int : (∫ r in t₀..t, (flow A r t * (σ r).re) ^ 2) -
            (∫ r in t₀..t, (flow A r t * (σ r).im) ^ 2) =
            flow A 0 t ^ 2 * ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * ((σ r).re ^ 2 - (σ r).im ^ 2) := by
          rw [← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.integral_sub (μ := volume)
            ((continuous_kernel_sq A _ hA hσr t).intervalIntegrable t₀ t)
            ((continuous_kernel_sq A _ hA hσi t).intervalIntegrable t₀ t)).symm.trans
              (intervalIntegral.integral_congr fun r _ => ?_)
          change (flow A r t * (σ r).re) ^ 2 - (flow A r t * (σ r).im) ^ 2 =
            flow A 0 t ^ 2 * ((flow A 0 r)⁻¹ ^ 2 * ((σ r).re ^ 2 - (σ r).im ^ 2))
          rw [← flow_mul_inv A hA 0 r t]
          ring
        rw [show flow A t₀ t ^ 2 * v t₀ +
              (∫ r in t₀..t, (flow A r t * (σ r).re) ^ 2) -
              (∫ r in t₀..t, (flow A r t * (σ r).im) ^ 2) =
            flow A t₀ t ^ 2 * v t₀ +
              ((∫ r in t₀..t, (flow A r t * (σ r).re) ^ 2) -
               (∫ r in t₀..t, (flow A r t * (σ r).im) ^ 2)) by ring,
            hsub_int, ← flow_mul_inv A hA 0 t₀ t]
        have hpos := (flow_pos A 0 t).ne'
        field_simp [hpos]
        ring
      have hcont_g : Continuous (fun r => (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r)) :=
        (((continuous_flow A hA 0).inv₀ fun r => (flow_pos A 0 r).ne').pow 2).mul
          ((hv.continuous_deriv le_rfl).sub ((continuous_const.mul hA).mul hv.continuous))
      have hlt0 : (flow A 0 t₀)⁻¹ ^ 2 * (deriv v t₀ - 2 * A t₀ * v t₀) < 0 :=
        mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr (flow_pos A 0 t₀)) 2) hneg
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_g.continuousAt
        (-((flow A 0 t₀)⁻¹ ^ 2 * (deriv v t₀ - 2 * A t₀ * v t₀))) (by linarith)
      obtain ⟨t, htdef⟩ : ∃ t, t = t₀ + δ / 2 := ⟨_, rfl⟩
      have ht_gt : t₀ < t := by linarith
      have ht_nn : 0 ≤ t := le_trans ht₀ ht_gt.le
      have hint_neg : (∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r)) < 0 := by
        have hle_neg : ∀ r ∈ Set.Icc t₀ t,
            (flow A 0 r)⁻¹ ^ 2 * (deriv v r - 2 * A r * v r) < 0 := by
          intro r hr
          have hd : dist r t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
            linarith [hr.2]
          have := hδ_lt hd
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).2]
        exact integral_neg_of_neg_Icc ht_gt hcont_g hle_neg
      have hint_im_pos : 0 < ∫ r in t₀..t, (flow A r t * (σ r).im) ^ 2 := by
        have h1 : ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * ((σ r).re ^ 2 - (σ r).im ^ 2) < 0 := by
          rw [← hdiff t ht_gt.le, ← ftc_var A v hA hv t₀ t]
          exact hint_neg
        have h2 : ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * (σ r).re ^ 2 <
            ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * (σ r).im ^ 2 := by
          have hsub : (∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * ((σ r).re ^ 2 - (σ r).im ^ 2)) =
              (∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * (σ r).re ^ 2) -
              (∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * (σ r).im ^ 2) := by
            refine Eq.trans ?_ (intervalIntegral.integral_sub (μ := volume)
              ((continuous_clock_rate A _ hA hσr).intervalIntegrable t₀ t)
              ((continuous_clock_rate A _ hA hσi).intervalIntegrable t₀ t))
            exact intervalIntegral.integral_congr fun r _ => by ring
          linarith
        have hre_nn : 0 ≤ ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * (σ r).re ^ 2 :=
          intervalIntegral.integral_nonneg ht_gt.le fun r _ => by positivity
        have him_pos : 0 < ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * (σ r).im ^ 2 := by linarith
        rw [kernel_int A (fun r => (σ r).im) hA t₀ t]
        exact mul_pos (pow_pos (flow_pos A 0 t) 2) him_pos
      have ⟨_, hvi⟩ := complex_mild_var_step A a m σ hA ha hm P X hX hmean t₀ t ht₀ ht_gt.le
      have hvar_pos : 0 < Var[fun ω => (X t ω).im; P] := by
        rw [hvi]
        have : 0 ≤ flow A t₀ t ^ 2 * Var[fun ω => (X t₀ ω).im; P] :=
          mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
        linarith
      have hnot_ae : ¬ (∀ᵐ ω ∂P, (X t ω).im = 0) := by
        intro hae
        have hv0 : Var[fun ω => (X t ω).im; P] = 0 := by
          exact (variance_congr (show (fun ω => (X t ω).im) =ᵐ[P] 0 from hae)).trans (variance_zero P)
        linarith
      have hgt_v : v t < ∫ ω, ‖X t ω - (m t : ℂ)‖ ^ 2 ∂P := by
        have hp := congr_arg Complex.re (hpseudo t ht_nn)
        rw [Complex.ofReal_re, hpseudo_re t ht_nn] at hp
        linarith [htrue_eq t ht_nn]
      exact ⟨t, ht_gt, hvar_pos, hnot_ae, hgt_v⟩
  have hreal_nec : ∀ A a m v σ : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v → Continuous σ →
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P → ∀ X : ℝ → Ω → ℝ, Realizes A a m v σ P X →
      (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) ∧
      (∀ t : ℝ, 0 ≤ t → deriv v t - 2 * A t * v t = σ t ^ 2) := by
    intro A a m v σ hA ha hm hv hσ Ω _ P _ X hX
    let XC : ℝ → Ω → ℂ := fun t ω => (X t ω : ℂ)
    let σC : ℝ → ℂ := fun t => (σ t : ℂ)
    have hXC : IsComplexMildSolution A a σC P XC := by
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hX.1] with ω hω
        exact Complex.continuous_ofReal.comp_continuousOn hω
      · intro t ht
        exact ⟨Complex.continuous_ofReal.measurable.comp (hX.2.1 t ht).1,
               (hX.2.1 t ht).2.1.ofReal⟩
      · intro s t hs hst
        refine ⟨?_, ?_⟩
        · intro c1 c2
          have hrew : (fun ω => c1 * (innovationC A a XC s t ω).re +
              c2 * (innovationC A a XC s t ω).im) =
              fun ω => c1 * innovation A a X s t ω := by
            funext ω; unfold innovationC innovation; simp [XC]
          rw [hrew]
          have hmi : Measurable (innovation A a X s t) :=
            (hX.2.1 t (le_trans hs hst)).1.sub (((hX.2.1 s hs).1.const_mul _).add_const _)
          refine (gauss_mul (intervalIntegral.integral_nonneg hst fun r _ => sq_nonneg _) hmi
            (hX.2.2 s t hs hst).1 c1).trans ?_
          rw [← intervalIntegral.integral_const_mul]
          congr 2
          refine intervalIntegral.integral_congr fun r _ => ?_
          simp [σC]; ring
        · have hpast := (hX.2.2 s t hs hst).2
          have hφm : Measurable (fun f : Set.Icc (0 : ℝ) s → ℝ => fun r => (f r : ℂ)) :=
            measurable_pi_lambda _ fun r =>
              Complex.continuous_ofReal.measurable.comp (measurable_pi_apply r)
          have := hpast.comp hφm Complex.continuous_ofReal.measurable
          have h2 : (Complex.ofReal ∘ innovation A a X s t) = innovationC A a XC s t := by
            funext ω; unfold innovationC innovation; apply Complex.ext <;> simp [XC]
          rwa [h2] at this
    have hmeanC : ∀ t, 0 ≤ t → ∫ ω, XC t ω ∂P = (m t : ℂ) := fun t ht => by
      have := Complex.ofRealCLM.integral_comp_comm ((hX.2.1 t ht).2.1.integrable one_le_two)
      rw [(hX.2.1 t ht).2.2.2.1] at this
      exact this
    have hm_ode := complex_mild_mean_ode A a m σC hA ha hm P XC hXC hmeanC
    refine ⟨hm_ode, fun t₀ ht₀ => ?_⟩
    have hdiff : ∀ t, t₀ ≤ t →
        (flow A 0 t)⁻¹ ^ 2 * v t - (flow A 0 t₀)⁻¹ ^ 2 * v t₀ =
        ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * σ r ^ 2 := by
      intro t ht
      have ⟨hvr, _⟩ := complex_mild_var_step A a m σC hA ha hm P XC hXC hmeanC t₀ t ht₀ ht
      have hvt : v t = flow A t₀ t ^ 2 * v t₀ + ∫ r in t₀..t, (flow A r t * σ r) ^ 2 := by
        simpa [XC, σC, (hX.2.1 t (le_trans ht₀ ht)).2.2.2.2, (hX.2.1 t₀ ht₀).2.2.2.2] using hvr
      rw [hvt]
      have heq : ∫ r in t₀..t, (flow A r t * σ r) ^ 2 =
          flow A 0 t ^ 2 * ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * σ r ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r _ => by rw [← flow_mul_inv A hA 0 r t]; ring
      rw [heq, ← flow_mul_inv A hA 0 t₀ t]
      have hpos := (flow_pos A 0 t).ne'
      field_simp [hpos]
      ring
    have hL : HasDerivWithinAt (fun t => (flow A 0 t)⁻¹ ^ 2 * v t - (flow A 0 t₀)⁻¹ ^ 2 * v t₀)
        ((flow A 0 t₀)⁻¹ ^ 2 * (deriv v t₀ - 2 * A t₀ * v t₀)) (Set.Ici t₀) t₀ :=
      ((hasDerivAt_flow_inv_sq_mul A v hA hv t₀).sub_const _).hasDerivWithinAt
    have hcont : Continuous (fun r => (flow A 0 r)⁻¹ ^ 2 * σ r ^ 2) :=
      (((continuous_flow A hA 0).inv₀ fun r => (flow_pos A 0 r).ne').pow 2).mul (hσ.pow 2)
    have hR : HasDerivWithinAt (fun t => ∫ r in t₀..t, (flow A 0 r)⁻¹ ^ 2 * σ r ^ 2)
        ((flow A 0 t₀)⁻¹ ^ 2 * σ t₀ ^ 2) (Set.Ici t₀) t₀ :=
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t₀ t₀)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).hasDerivWithinAt
    have heq_der := (uniqueDiffWithinAt_Ici t₀).eq_deriv _
      (hL.congr (fun t ht => (hdiff t ht).symm) (hdiff t₀ le_rfl).symm) hR
    have hpos : (flow A 0 t₀)⁻¹ ^ 2 ≠ 0 :=
      (pow_pos (inv_pos.mpr (flow_pos A 0 t₀)) 2).ne'
    exact mul_left_cancel₀ hpos heq_der
  have hpart1 : ∀ A a m v : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ v t) →
      ((∃ σ : ℝ → ℝ, Continuous σ ∧
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
            IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X) ↔
        (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ deriv v t - 2 * A t * v t)) := by
    intro A a m v hA ha hm hv hv_nn
    constructor
    · rintro ⟨σ, hσ, Ω, mΩ, P, hP, X, hX⟩
      have ⟨hm_ode, hv_eq⟩ := hreal_nec A a m v σ hA ha hm hv hσ Ω mΩ P hP X hX
      exact ⟨hm_ode, fun t ht => by rw [hv_eq t ht]; exact sq_nonneg _⟩
    · rintro ⟨hm_ode, hv_nn'⟩
      let σ : ℝ → ℝ := fun t => Real.sqrt (max 0 (deriv v t - 2 * A t * v t))
      have hσ : Continuous σ := Real.continuous_sqrt.comp
        ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max ((hv.continuous_deriv le_rfl).sub
          ((continuous_const.mul hA).mul hv.continuous)))
      have hσ_sq : ∀ t : ℝ, 0 ≤ t → σ t ^ 2 = deriv v t - 2 * A t * v t := fun t ht => by
        dsimp only [σ]
        rw [Real.sq_sqrt (le_max_left _ _), max_eq_right (hv_nn' t ht)]
      exact ⟨σ, hσ, exists_real_realizes A a m v σ hA ha hm hv hσ hv_nn hm_ode hσ_sq⟩
  have hpart2 : ∀ A a m v : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ v t) →
      ((∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ t : ℝ, 0 ≤ t → σ t ≠ 0) ∧
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
            IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X) ↔
        (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) ∧
        (∀ t : ℝ, 0 ≤ t → 0 < deriv v t - 2 * A t * v t)) := by
    intro A a m v hA ha hm hv hv_nn
    constructor
    · rintro ⟨σ, hσ, hne, Ω, mΩ, P, hP, X, hX⟩
      have ⟨hm_ode, hv_eq⟩ := hreal_nec A a m v σ hA ha hm hv hσ Ω mΩ P hP X hX
      exact ⟨hm_ode, fun t ht => by rw [hv_eq t ht]; exact sq_pos_of_ne_zero (hne t ht)⟩
    · rintro ⟨hm_ode, hv_pos⟩
      let σ : ℝ → ℝ := fun t => Real.sqrt (max 0 (deriv v t - 2 * A t * v t))
      have hσ : Continuous σ := Real.continuous_sqrt.comp
        ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max ((hv.continuous_deriv le_rfl).sub
          ((continuous_const.mul hA).mul hv.continuous)))
      have hσ_pos : ∀ t : ℝ, 0 ≤ t → σ t ≠ 0 := fun t ht => by
        dsimp only [σ]
        rw [max_eq_right (hv_pos t ht).le]
        exact (Real.sqrt_pos.mpr (hv_pos t ht)).ne'
      have hσ_sq : ∀ t : ℝ, 0 ≤ t → σ t ^ 2 = deriv v t - 2 * A t * v t := fun t ht => by
        dsimp only [σ]
        rw [Real.sq_sqrt (le_max_left _ _), max_eq_right (hv_pos t ht).le]
      exact ⟨σ, hσ, hσ_pos, exists_real_realizes A a m v σ hA ha hm hv hσ hv_nn hm_ode hσ_sq⟩
  have hpart3 : ∀ m v : ℝ → ℝ, ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      (∀ t : ℝ, 0 ≤ t → 0 < v t) →
      ∃ A a σ : ℝ → ℝ, Continuous A ∧ Continuous a ∧ Continuous σ ∧
        (∀ t : ℝ, 0 < σ t) ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
          IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X := by
    intro m v hm hv hv_pos
    let A : ℝ → ℝ := fun t => (deriv v t - 1) / (2 * max (v t) (v 0))
    let A' : ℝ → ℝ := fun t => (deriv v t - 1) / (2 * v (max 0 t))
    have hA : Continuous A' :=
      ((hv.continuous_deriv le_rfl).sub continuous_const).div
        (continuous_const.mul (hv.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max continuous_id)))
        fun t => by
          have : 0 < v (max 0 t) := hv_pos (max 0 t) (le_max_left _ _)
          linarith
    let a : ℝ → ℝ := fun t => deriv m t - A' t * m t
    have ha : Continuous a := (hm.continuous_deriv le_rfl).sub (hA.mul hm.continuous)
    let σ : ℝ → ℝ := fun _ => 1
    have hm_ode : ∀ t : ℝ, 0 ≤ t → deriv m t = A' t * m t + a t := fun t _ => by
      dsimp only [a]; ring
    have hv_ode : ∀ t : ℝ, 0 ≤ t → σ t ^ 2 = deriv v t - 2 * A' t * v t := fun t ht => by
      dsimp only [σ, A']
      rw [max_eq_right ht]
      have hne : v t ≠ 0 := (hv_pos t ht).ne'
      field_simp [hne]
      ring
    exact ⟨A', a, σ, hA, ha, continuous_const, fun _ => by norm_num,
      exists_real_realizes A' a m v σ hA ha hm hv continuous_const
        (fun t ht => (hv_pos t ht).le) hm_ode hv_ode⟩
  have hpart4 : ∀ A a m v : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ v t) →
      ∃ σ : ℝ → ℂ, Continuous σ ∧
        (∀ t : ℝ, 0 ≤ t → σ t ^ 2 = ((deriv v t - 2 * A t * v t : ℝ) : ℂ)) ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
          IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℂ,
            IsComplexMildSolution A a σ P X ∧
            P.map (fun ω => (X 0 ω).re) = gaussianReal (m 0) (v 0).toNNReal ∧
            (∀ᵐ ω ∂P, (X 0 ω).im = 0) ∧
            (∀ t : ℝ, 0 ≤ t →
              HasGaussianLaw (X t) P ∧
              (∫ ω, X t ω ∂P) = (m t : ℂ) ∧
              (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P) = (v t : ℂ)) := by
    intro A a m v hA ha hm hv hm_ode hv_nn
    let g : ℝ → ℝ := fun t => deriv v t - 2 * A t * v t
    have hg : Continuous g := (hv.continuous_deriv le_rfl).sub
      ((continuous_const.mul hA).mul hv.continuous)
    let σ : ℝ → ℂ := fun t => ⟨Real.sqrt (max 0 (g t)), Real.sqrt (max 0 (-g t))⟩
    have hσ : Continuous σ :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((Real.continuous_sqrt.comp ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max hg)).prodMk
          (Real.continuous_sqrt.comp ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max hg.neg)))
    have hσ_orth : ∀ t : ℝ, (σ t).re * (σ t).im = 0 := fun t => by
      dsimp only [σ]
      by_cases h : 0 ≤ g t
      · simp [max_eq_left (by linarith : -g t ≤ 0)]
      · simp [max_eq_left (by linarith : g t ≤ 0)]
    have hσ_sq : ∀ t : ℝ, 0 ≤ t → σ t ^ 2 = ((g t : ℝ) : ℂ) := fun t _ => by
      apply Complex.ext
      · rw [sq, Complex.mul_re, Complex.ofReal_re]
        dsimp only [σ]
        rw [← sq, ← sq, Real.sq_sqrt (le_max_left _ _), Real.sq_sqrt (le_max_left _ _)]
        by_cases h : 0 ≤ g t
        · simp [max_eq_right h, max_eq_left (by linarith : -g t ≤ 0)]
        · simp [max_eq_left (by linarith : g t ≤ 0), max_eq_right (by linarith : 0 ≤ -g t)]
      · rw [sq, Complex.mul_im, Complex.ofReal_im]
        linarith [hσ_orth t]
    exact ⟨σ, hσ, hσ_sq, exists_complex_realizes A a m v σ hA ha hm hv hσ hv_nn hm_ode hσ_sq hσ_orth⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

