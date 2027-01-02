import OMAStatements.S_mo_451503_c3

/-!
Proof of `OMA.S_mo_451503_c3.main` (exact asymptotic volume of `[c/√n, 1]ⁿ ∩ B` as `n → ∞`,
https://mathoverflow.net/questions/451503).

The set definition `OMA.S_mo_451503_c3.S` is reused from `mo-451503-c2`. This proof establishes
the exact asymptotic formula missing from `mo-451503-c2` via:
1. Integration by parts for truncated Gaussian moments on `(c, ∞)`.
2. Existence, uniqueness, and minimality of the saddle point `lam > 0` with `E[Y²] = 1` and
   positivity of the variance `σsq = Var(Y²)`.
3. Scaling by `√n` and an inductive Tonelli reduction expressing the volume as an `n`-fold
   convolution `e^(lam * n) * (p^{*n} ⋆ g)(n)`.
4. Exact Fourier inversion on `h_n = p^{*n} ⋆ g` using `L¹` integrability of the Fourier transform.
5. Local cubic Taylor approximation, strict non-lattice contraction outside a neighborhood of `0`,
   exponential decay of the outer tail, and dominated convergence to the Gaussian integral.
-/

open MeasureTheory Filter Topology Real

namespace OMA.P_mo_451503_c3

/-! Section 1: Gaussian integrals on (c, ∞) and IBP -/

lemma pow_abs_le_one_add_sq_pow (k : ℕ) (y : ℝ) : |y| ^ k ≤ 1 + (y ^ 2) ^ k := by
  by_cases hy : |y| ≤ 1
  · have h1 : |y| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
    linarith [pow_nonneg (sq_nonneg y) k]
  · have hy' : 1 < |y| := not_le.mp hy
    have h1 : |y| ≤ |y| ^ 2 := by nlinarith
    have h2 : |y| ^ k ≤ (|y| ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg y) h1 k
    rw [sq_abs] at h2
    linarith

lemma norm_pow_mul_exp_neg_mul_sq_le (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖y ^ k * Real.exp (-lam * y ^ 2)‖ ≤ C * Real.exp (-(lam / 2) * y ^ 2) := by
  let a : ℝ := lam / (2 * (k + 1 : ℝ))
  have ha : 0 < a := by positivity
  refine ⟨1 + a⁻¹ ^ k, by positivity, fun y => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have h1 : |y| ^ k ≤ 1 + (y ^ 2) ^ k := pow_abs_le_one_add_sq_pow k y
  have h2 : (a * y ^ 2) ^ k ≤ Real.exp ((lam / 2) * y ^ 2) := by
    have hu : 0 ≤ a * y ^ 2 := by positivity
    have hle : a * y ^ 2 ≤ Real.exp (a * y ^ 2) := by linarith [Real.add_one_le_exp (a * y ^ 2)]
    calc (a * y ^ 2) ^ k ≤ (Real.exp (a * y ^ 2)) ^ k := pow_le_pow_left₀ hu hle k
      _ = Real.exp ((k : ℝ) * (a * y ^ 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((lam / 2) * y ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hk : (k : ℝ) * a ≤ lam / 2 := by
          dsimp [a]
          have hpos : (0 : ℝ) < 2 * (k + 1 : ℝ) := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
          nlinarith
        nlinarith [sq_nonneg y]
  have h3 : (y ^ 2) ^ k ≤ a⁻¹ ^ k * Real.exp ((lam / 2) * y ^ 2) := by
    have hmul : (y ^ 2) ^ k = a⁻¹ ^ k * (a * y ^ 2) ^ k := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
    rw [hmul]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (1 : ℝ) ≤ Real.exp ((lam / 2) * y ^ 2) := Real.one_le_exp (by positivity)
  have h5 : |y| ^ k ≤ (1 + a⁻¹ ^ k) * Real.exp ((lam / 2) * y ^ 2) := by
    calc |y| ^ k ≤ 1 + (y ^ 2) ^ k := h1
      _ ≤ 1 * Real.exp ((lam / 2) * y ^ 2) + a⁻¹ ^ k * Real.exp ((lam / 2) * y ^ 2) := by linarith
      _ = (1 + a⁻¹ ^ k) * Real.exp ((lam / 2) * y ^ 2) := by ring
  calc |y| ^ k * Real.exp (-lam * y ^ 2)
      ≤ ((1 + a⁻¹ ^ k) * Real.exp ((lam / 2) * y ^ 2)) * Real.exp (-lam * y ^ 2) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = (1 + a⁻¹ ^ k) * Real.exp (-(lam / 2) * y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integrable_pow_mul_exp_neg_mul_sq (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun y : ℝ => y ^ k * Real.exp (-lam * y ^ 2)) := by
  obtain ⟨C, _, hC⟩ := norm_pow_mul_exp_neg_mul_sq_le k hlam
  refine ((integrable_exp_neg_mul_sq (half_pos hlam)).const_mul C).mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · filter_upwards with y
    simpa [neg_mul] using hC y

lemma tendsto_pow_mul_exp_neg_mul_sq_zero (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun y : ℝ => y ^ k * Real.exp (-lam * y ^ 2)) atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := norm_pow_mul_exp_neg_mul_sq_le k hlam
  refine squeeze_zero_norm (fun y => hC y) ?_
  have h1 : Tendsto (fun y : ℝ => -(lam / 2) * y ^ 2) atTop atBot := by
    have hsq : Tendsto (fun y : ℝ => y ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact Tendsto.const_mul_atTop_of_neg (by linarith) hsq
  have h2 : Tendsto (fun y : ℝ => C * Real.exp (-(lam / 2) * y ^ 2)) atTop (nhds (C * 0)) :=
    (Real.tendsto_exp_atBot.comp h1).const_mul C
  simpa using h2

lemma Z_pos (c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    0 < ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y => (Real.exp_pos _).le)
    (integrable_exp_neg_mul_sq hlam).integrableOn]
  have hsupp : Function.support (fun y : ℝ => Real.exp (-lam * y ^ 2)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (Real.exp_pos _).ne'
  rw [hsupp, Set.univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma ibp_I2 (c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∫ y in Set.Ioi c, y ^ 2 * Real.exp (-lam * y ^ 2)) =
      (1 / (2 * lam)) * (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) +
        c / (2 * lam) * Real.exp (-lam * c ^ 2) := by
  let F : ℝ → ℝ := fun y => -(1 / (2 * lam)) * y * Real.exp (-lam * y ^ 2)
  let F' : ℝ → ℝ := fun y => (y ^ 2 - 1 / (2 * lam)) * Real.exp (-lam * y ^ 2)
  have hderiv : ∀ y ∈ Set.Ici c, HasDerivAt F (F' y) y := fun y _ => by
    have h1 : HasDerivAt (fun x : ℝ => -(1 / (2 * lam)) * x) (-(1 / (2 * lam))) y := by
      simpa using (hasDerivAt_id y).const_mul (-(1 / (2 * lam)))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-lam * x ^ 2))
        (Real.exp (-lam * y ^ 2) * (-lam * (2 * y))) y := by
      have hp : HasDerivAt (fun x : ℝ => -lam * x ^ 2) (-lam * (2 * y)) y := by
        simpa using (hasDerivAt_pow 2 y).const_mul (-lam)
      exact hp.exp
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [F']
    field_simp [hlam.ne']
    ring
  have hint2 : IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-lam * y ^ 2)) (Set.Ioi c) :=
    (integrable_pow_mul_exp_neg_mul_sq 2 hlam).integrableOn
  have hint0 : IntegrableOn (fun y : ℝ => Real.exp (-lam * y ^ 2)) (Set.Ioi c) :=
    (integrable_exp_neg_mul_sq hlam).integrableOn
  have hF'int : IntegrableOn F' (Set.Ioi c) := by
    have heq : F' = fun y => y ^ 2 * Real.exp (-lam * y ^ 2) -
        (1 / (2 * lam)) * Real.exp (-lam * y ^ 2) := by
      ext y; dsimp [F']; ring
    rw [heq]
    exact hint2.sub (hint0.const_mul _)
  have htend : Tendsto F atTop (nhds 0) := by
    have h1 := tendsto_pow_mul_exp_neg_mul_sq_zero 1 hlam
    have h2 : Tendsto (fun y : ℝ => (-(1 / (2 * lam))) * (y ^ 1 * Real.exp (-lam * y ^ 2)))
        atTop (nhds (-(1 / (2 * lam)) * 0)) := h1.const_mul _
    simp only [mul_zero] at h2
    refine h2.congr fun y => ?_
    dsimp [F]; ring
  have hI := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'int htend
  have hsplit : (∫ y in Set.Ioi c, F' y) =
      (∫ y in Set.Ioi c, y ^ 2 * Real.exp (-lam * y ^ 2)) -
      (1 / (2 * lam)) * (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) := by
    have heq : F' = fun y => y ^ 2 * Real.exp (-lam * y ^ 2) -
        (1 / (2 * lam)) * Real.exp (-lam * y ^ 2) := by
      ext y; dsimp [F']; ring
    rw [heq, integral_sub hint2 (hint0.const_mul _), integral_const_mul]
  rw [hsplit] at hI
  dsimp [F] at hI
  have hring : -(1 / (2 * lam)) * c * Real.exp (-lam * c ^ 2) =
      -(c / (2 * lam) * Real.exp (-lam * c ^ 2)) := by ring
  linarith

lemma ibp_I4 (c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∫ y in Set.Ioi c, y ^ 4 * Real.exp (-lam * y ^ 2)) =
      (3 / (2 * lam)) * (∫ y in Set.Ioi c, y ^ 2 * Real.exp (-lam * y ^ 2)) +
        c ^ 3 / (2 * lam) * Real.exp (-lam * c ^ 2) := by
  let F : ℝ → ℝ := fun y => -(1 / (2 * lam)) * y ^ 3 * Real.exp (-lam * y ^ 2)
  let F' : ℝ → ℝ := fun y => (y ^ 4 - 3 / (2 * lam) * y ^ 2) * Real.exp (-lam * y ^ 2)
  have hderiv : ∀ y ∈ Set.Ici c, HasDerivAt F (F' y) y := fun y _ => by
    have h1 : HasDerivAt (fun x : ℝ => -(1 / (2 * lam)) * x ^ 3) (-(3 / (2 * lam)) * y ^ 2) y := by
      refine ((hasDerivAt_pow 3 y).const_mul (-(1 / (2 * lam)))).congr_deriv ?_
      norm_num; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-lam * x ^ 2))
        (Real.exp (-lam * y ^ 2) * (-lam * (2 * y))) y := by
      have hp : HasDerivAt (fun x : ℝ => -lam * x ^ 2) (-lam * (2 * y)) y := by
        simpa using (hasDerivAt_pow 2 y).const_mul (-lam)
      exact hp.exp
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [F']
    field_simp [hlam.ne']
    ring
  have hint4 : IntegrableOn (fun y : ℝ => y ^ 4 * Real.exp (-lam * y ^ 2)) (Set.Ioi c) :=
    (integrable_pow_mul_exp_neg_mul_sq 4 hlam).integrableOn
  have hint2 : IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-lam * y ^ 2)) (Set.Ioi c) :=
    (integrable_pow_mul_exp_neg_mul_sq 2 hlam).integrableOn
  have hF'int : IntegrableOn F' (Set.Ioi c) := by
    have heq : F' = fun y => y ^ 4 * Real.exp (-lam * y ^ 2) -
        (3 / (2 * lam)) * (y ^ 2 * Real.exp (-lam * y ^ 2)) := by
      ext y; dsimp [F']; ring
    rw [heq]
    exact hint4.sub (hint2.const_mul _)
  have htend : Tendsto F atTop (nhds 0) := by
    have h1 := tendsto_pow_mul_exp_neg_mul_sq_zero 3 hlam
    have h2 : Tendsto (fun y : ℝ => (-(1 / (2 * lam))) * (y ^ 3 * Real.exp (-lam * y ^ 2)))
        atTop (nhds (-(1 / (2 * lam)) * 0)) := h1.const_mul _
    simp only [mul_zero] at h2
    refine h2.congr fun y => ?_
    dsimp [F]; ring
  have hI := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'int htend
  have hsplit : (∫ y in Set.Ioi c, F' y) =
      (∫ y in Set.Ioi c, y ^ 4 * Real.exp (-lam * y ^ 2)) -
      (3 / (2 * lam)) * (∫ y in Set.Ioi c, y ^ 2 * Real.exp (-lam * y ^ 2)) := by
    have heq : F' = fun y => y ^ 4 * Real.exp (-lam * y ^ 2) -
        (3 / (2 * lam)) * (y ^ 2 * Real.exp (-lam * y ^ 2)) := by
      ext y; dsimp [F']; ring
    rw [heq, integral_sub hint4 (hint2.const_mul _), integral_const_mul]
  rw [hsplit] at hI
  dsimp [F] at hI
  have hring : -(1 / (2 * lam)) * c ^ 3 * Real.exp (-lam * c ^ 2) =
      -(c ^ 3 / (2 * lam) * Real.exp (-lam * c ^ 2)) := by ring
  linarith

/-! Section 2: Saddle point existence, uniqueness, minimality, variance -/

lemma saddle_exists_unique {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ lam : ℝ, 0 < lam ∧
      (∀ lam' : ℝ, 0 < lam' →
        ((∫ y in Set.Ioi c, (y ^ 2 - 1) * Real.exp (-lam' * y ^ 2)) = 0 ↔ lam' = lam)) ∧
      (∀ lam' : ℝ, 0 < lam' →
        (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) * Real.exp lam ≤
          (∫ y in Set.Ioi c, Real.exp (-lam' * y ^ 2)) * Real.exp lam') := by
  let h : ℝ → ℝ := fun lam => ∫ y in Set.Ioi c, (y ^ 2 - 1) * Real.exp (-lam * y ^ 2)
  have hint_sub : ∀ {lam : ℝ}, 0 < lam →
      IntegrableOn (fun y : ℝ => (y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) (Set.Ioi c) := by
    intro lam hlam
    have heq : (fun y : ℝ => (y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) =
        fun y => y ^ 2 * Real.exp (-lam * y ^ 2) - Real.exp (-lam * y ^ 2) := by
      ext y; ring
    rw [heq]
    exact (integrable_pow_mul_exp_neg_mul_sq 2 hlam).integrableOn.sub
      (integrable_exp_neg_mul_sq hlam).integrableOn
  -- h(1/2) > 0
  have hhalf : 0 < h (1 / 2) := by
    have h2 := ibp_I2 c (by norm_num : (0 : ℝ) < 1 / 2)
    have hsub : h (1 / 2) = (∫ y in Set.Ioi c, y ^ 2 * Real.exp (-(1 / 2) * y ^ 2)) -
        (∫ y in Set.Ioi c, Real.exp (-(1 / 2) * y ^ 2)) := by
      dsimp [h]
      have heq : (fun y : ℝ => (y ^ 2 - 1) * Real.exp (-(1 / 2) * y ^ 2)) =
          fun y => y ^ 2 * Real.exp (-(1 / 2) * y ^ 2) - Real.exp (-(1 / 2) * y ^ 2) := by
        ext y; ring
      rw [heq, integral_sub (integrable_pow_mul_exp_neg_mul_sq 2 (by norm_num)).integrableOn
        (integrable_exp_neg_mul_sq (by norm_num)).integrableOn]
    rw [hsub, h2]
    norm_num
    positivity
  -- For large lam, h(lam) < 0
  have hneg : ∃ L : ℝ, 1 ≤ L ∧ h L < 0 := by
    let r : ℝ := (c + 1) / 2
    have hcr : c < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    let C1 : ℝ := ∫ y in Set.Ioi (1 : ℝ), y ^ 2 * Real.exp (-1 * y ^ 2)
    have hC1_nn : 0 ≤ C1 := setIntegral_nonneg measurableSet_Ioi fun y _ => by positivity
    let A : ℝ := (1 - r ^ 2) * (r - c)
    have hA : 0 < A := by
      have : 0 < 1 - r ^ 2 := by nlinarith
      have : 0 < r - c := by linarith
      positivity
    have hdiff : 0 < 1 - r ^ 2 := by nlinarith
    have htend : Tendsto (fun L : ℝ => Real.exp (1 - L * (1 - r ^ 2))) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h1 : Tendsto (fun L : ℝ => L * (-(1 - r ^ 2))) atTop atBot :=
        Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_id
      have h2 : Tendsto (fun L : ℝ => 1 + L * (-(1 - r ^ 2))) atTop atBot :=
        tendsto_atBot_add_const_left atTop 1 h1
      refine h2.congr fun L => ?_; ring
    have hev : ∀ᶠ L : ℝ in atTop, Real.exp (1 - L * (1 - r ^ 2)) * (C1 + 1) < A := by
      have hlim : Tendsto (fun L : ℝ => Real.exp (1 - L * (1 - r ^ 2)) * (C1 + 1))
          atTop (nhds (0 * (C1 + 1))) := htend.mul_const _
      rw [zero_mul] at hlim
      exact hlim.eventually (gt_mem_nhds hA)
    obtain ⟨L, hL1, hLA⟩ := (eventually_ge_atTop (1 : ℝ)).and hev |>.exists
    refine ⟨L, hL1, ?_⟩
    have hLpos : 0 < L := by linarith
    -- Split Ioi c = Ioc c 1 ∪ Ioi 1
    have hsplit1 : h L = (∫ y in Set.Ioc c 1, (y ^ 2 - 1) * Real.exp (-L * y ^ 2)) +
        (∫ y in Set.Ioi (1 : ℝ), (y ^ 2 - 1) * Real.exp (-L * y ^ 2)) := by
      dsimp [h]
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hint_sub hLpos).mono_set (Set.Ioc_subset_Ioi_self))
        ((hint_sub hLpos).mono_set (Set.Ioi_subset_Ioi hc1.le)),
        Set.Ioc_union_Ioi_eq_Ioi hc1.le]
    -- Upper bound on Ioi 1
    have hupper : ∫ y in Set.Ioi (1 : ℝ), (y ^ 2 - 1) * Real.exp (-L * y ^ 2) ≤
        Real.exp (-(L - 1)) * C1 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint_sub hLpos).mono_set (Set.Ioi_subset_Ioi hc1.le))
        (((integrable_pow_mul_exp_neg_mul_sq 2 (by norm_num : (0 : ℝ) < 1)).integrableOn).const_mul _)
        measurableSet_Ioi fun y hy => ?_
      have hy1 : 1 < y := hy
      have hy2 : 1 ≤ y ^ 2 := by nlinarith
      have hexp : Real.exp (-L * y ^ 2) ≤ Real.exp (-(L - 1)) * Real.exp (-1 * y ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc (y ^ 2 - 1) * Real.exp (-L * y ^ 2)
          ≤ y ^ 2 * Real.exp (-L * y ^ 2) := by nlinarith [Real.exp_pos (-L * y ^ 2)]
        _ ≤ y ^ 2 * (Real.exp (-(L - 1)) * Real.exp (-1 * y ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg y)
        _ = Real.exp (-(L - 1)) * (y ^ 2 * Real.exp (-1 * y ^ 2)) := by ring
    -- Upper bound on Ioc c 1 (negative!)
    have hlower : ∫ y in Set.Ioc c 1, (y ^ 2 - 1) * Real.exp (-L * y ^ 2) ≤
        -A * Real.exp (-L * r ^ 2) := by
      have hsplit2 : (∫ y in Set.Ioc c 1, (y ^ 2 - 1) * Real.exp (-L * y ^ 2)) =
          (∫ y in Set.Ioc c r, (y ^ 2 - 1) * Real.exp (-L * y ^ 2)) +
          (∫ y in Set.Ioc r 1, (y ^ 2 - 1) * Real.exp (-L * y ^ 2)) := by
        rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hint_sub hLpos).mono_set (Set.Ioc_subset_Ioi_self))
          ((hint_sub hLpos).mono_set (fun y hy => lt_trans hcr hy.1)),
          Set.Ioc_union_Ioc_eq_Ioc hcr.le hr1.le]
      have hpart2 : ∫ y in Set.Ioc r 1, (y ^ 2 - 1) * Real.exp (-L * y ^ 2) ≤ 0 := by
        refine setIntegral_nonpos measurableSet_Ioc fun y hy => ?_
        have hy0 : 0 ≤ y := by linarith [hy.1]
        have hy1 : y ^ 2 ≤ 1 := by nlinarith [hy.2]
        nlinarith [Real.exp_pos (-L * y ^ 2)]
      have hpart1 : ∫ y in Set.Ioc c r, (y ^ 2 - 1) * Real.exp (-L * y ^ 2) ≤
          -A * Real.exp (-L * r ^ 2) := by
        have hconst : ∫ _y in Set.Ioc c r, (-(1 - r ^ 2) * Real.exp (-L * r ^ 2)) =
            -A * Real.exp (-L * r ^ 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
            smul_eq_mul]
          dsimp [A]; ring
        rw [← hconst]
        refine setIntegral_mono_on
          ((hint_sub hLpos).mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Ioc fun y hy => ?_
        have hy0 : 0 ≤ y := by linarith [hy.1]
        have hyr : y ^ 2 ≤ r ^ 2 := by nlinarith [hy.2]
        have hexp : Real.exp (-L * r ^ 2) ≤ Real.exp (-L * y ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h1mr : 0 ≤ 1 - r ^ 2 := by nlinarith
        nlinarith [Real.exp_pos (-L * y ^ 2), Real.exp_pos (-L * r ^ 2)]
      linarith
    rw [hsplit1]
    have hmul : Real.exp (-(L - 1)) * C1 < A * Real.exp (-L * r ^ 2) := by
      have hpos : 0 < Real.exp (-L * r ^ 2) := Real.exp_pos _
      have heq : Real.exp (-(L - 1)) = Real.exp (1 - L * (1 - r ^ 2)) * Real.exp (-L * r ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      have hle : Real.exp (1 - L * (1 - r ^ 2)) * C1 < A := by
        calc Real.exp (1 - L * (1 - r ^ 2)) * C1
            ≤ Real.exp (1 - L * (1 - r ^ 2)) * (C1 + 1) := by
              nlinarith [Real.exp_pos (1 - L * (1 - r ^ 2))]
          _ < A := hLA
      nlinarith
    linarith
  obtain ⟨L, hL1, hLneg⟩ := hneg
  -- Continuity of h on [1/2, L]
  have hcont : ContinuousOn h (Set.Icc (1 / 2) L) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun y => (y ^ 2 + 1) * Real.exp (-(1 / 2) * y ^ 2)) ?_ ?_ ?_ ?_
    · intro lam _
      exact (((continuous_pow 2).sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    · intro lam hlam
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |y ^ 2 - 1| ≤ y ^ 2 + 1 := by
        rw [abs_le]; constructor <;> nlinarith
      have h2 : Real.exp (-lam * y ^ 2) ≤ Real.exp (-(1 / 2) * y ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hlam.1, sq_nonneg y])
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    · have heq : (fun y : ℝ => (y ^ 2 + 1) * Real.exp (-(1 / 2) * y ^ 2)) =
          fun y => y ^ 2 * Real.exp (-(1 / 2) * y ^ 2) + Real.exp (-(1 / 2) * y ^ 2) := by
        ext y; ring
      rw [heq]
      exact (integrable_pow_mul_exp_neg_mul_sq 2 (by norm_num)).integrableOn.add
        (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
    · filter_upwards with y
      exact (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_id.neg).mul continuous_const))).continuousOn
  -- Apply IVT
  have h0mem : (0 : ℝ) ∈ Set.Icc (h L) (h (1 / 2)) := ⟨hLneg.le, hhalf.le⟩
  obtain ⟨lam, hlam_mem, hlam0⟩ := intermediate_value_Icc' (by linarith) hcont h0mem
  have hlam_pos : 0 < lam := by linarith [hlam_mem.1]
  -- Minimality and strict inequality for lam' ≠ lam
  have hstrict : ∀ lam' : ℝ, 0 < lam' → lam' ≠ lam →
      (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) * Real.exp lam <
        (∫ y in Set.Ioi c, Real.exp (-lam' * y ^ 2)) * Real.exp lam' := by
    intro lam' hlam' hne
    -- Compare ∫_{Ioi c} exp(-lam'*(y^2-1)) vs ∫_{Ioi c} (1 - (lam'-lam)*(y^2-1)) * exp(-lam*(y^2-1))
    let f1 : ℝ → ℝ := fun y => Real.exp (-lam' * (y ^ 2 - 1))
    let f2 : ℝ → ℝ := fun y => (1 - (lam' - lam) * (y ^ 2 - 1)) * Real.exp (-lam * (y ^ 2 - 1))
    have hf1_eq : (∫ y in Set.Ioi c, f1 y) =
        (∫ y in Set.Ioi c, Real.exp (-lam' * y ^ 2)) * Real.exp lam' := by
      rw [← integral_mul_const]
      congr 1; ext y; dsimp [f1]; rw [← Real.exp_add]; congr 1; ring
    have hf2_eq : (∫ y in Set.Ioi c, f2 y) =
        (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) * Real.exp lam := by
      have hdecomp : f2 = fun y => Real.exp lam * Real.exp (-lam * y ^ 2) -
          (lam' - lam) * Real.exp lam * ((y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) := by
        ext y; dsimp [f2]
        have : Real.exp (-lam * (y ^ 2 - 1)) = Real.exp lam * Real.exp (-lam * y ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
      rw [hdecomp, integral_sub ((integrable_exp_neg_mul_sq hlam_pos).integrableOn.const_mul _)
        ((hint_sub hlam_pos).const_mul _), integral_const_mul, integral_const_mul]
      change Real.exp lam * (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) -
          (lam' - lam) * Real.exp lam * h lam = _
      rw [hlam0]; ring
    rw [← hf1_eq, ← hf2_eq]
    have hdiff_nn : ∀ y : ℝ, 0 ≤ f1 y - f2 y := fun y => by
      dsimp [f1, f2]
      have heq : Real.exp (-lam' * (y ^ 2 - 1)) =
          Real.exp (-(lam' - lam) * (y ^ 2 - 1)) * Real.exp (-lam * (y ^ 2 - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      have hle := Real.add_one_le_exp (-(lam' - lam) * (y ^ 2 - 1))
      nlinarith [Real.exp_pos (-lam * (y ^ 2 - 1))]
    have hdiff_int : IntegrableOn (fun y => f1 y - f2 y) (Set.Ioi c) := by
      have hf1i : IntegrableOn f1 (Set.Ioi c) := by
        have : f1 = fun y => Real.exp lam' * Real.exp (-lam' * y ^ 2) := by
          ext y; dsimp [f1]; rw [← Real.exp_add]; congr 1; ring
        rw [this]; exact (integrable_exp_neg_mul_sq hlam').integrableOn.const_mul _
      have hf2i : IntegrableOn f2 (Set.Ioi c) := by
        have : f2 = fun y => Real.exp lam * Real.exp (-lam * y ^ 2) -
            (lam' - lam) * Real.exp lam * ((y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) := by
          ext y; dsimp [f2]
          have : Real.exp (-lam * (y ^ 2 - 1)) = Real.exp lam * Real.exp (-lam * y ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
        rw [this]
        exact ((integrable_exp_neg_mul_sq hlam_pos).integrableOn.const_mul _).sub
          ((hint_sub hlam_pos).const_mul _)
      exact hf1i.sub hf2i
    have hpos : 0 < ∫ y in Set.Ioi c, (f1 y - f2 y) := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall hdiff_nn) hdiff_int]
      have hsub : Set.Ioi (1 : ℝ) ⊆ Function.support (fun y => f1 y - f2 y) ∩ Set.Ioi c := by
        intro y hy
        refine ⟨?_, lt_trans hc1 hy⟩
        rw [Function.mem_support]
        have hu : -(lam' - lam) * (y ^ 2 - 1) ≠ 0 := by
          have : y ^ 2 - 1 ≠ 0 := by nlinarith [Set.mem_Ioi.mp hy]
          exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne)) this
        have hlt : -(lam' - lam) * (y ^ 2 - 1) + 1 < Real.exp (-(lam' - lam) * (y ^ 2 - 1)) :=
          Real.add_one_lt_exp hu
        have heq : f1 y - f2 y =
            (Real.exp (-(lam' - lam) * (y ^ 2 - 1)) - (1 - (lam' - lam) * (y ^ 2 - 1))) *
              Real.exp (-lam * (y ^ 2 - 1)) := by
          dsimp [f1, f2]
          have : Real.exp (-lam' * (y ^ 2 - 1)) =
              Real.exp (-(lam' - lam) * (y ^ 2 - 1)) * Real.exp (-lam * (y ^ 2 - 1)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
        rw [heq]
        exact (mul_pos (by linarith) (Real.exp_pos _)).ne'
      calc (0 : ENNReal) < volume (Set.Ioi (1 : ℝ)) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
        _ ≤ volume (Function.support (fun y => f1 y - f2 y) ∩ Set.Ioi c) := measure_mono hsub
    have hf1i : IntegrableOn f1 (Set.Ioi c) := by
      have : f1 = fun y => Real.exp lam' * Real.exp (-lam' * y ^ 2) := by
        ext y; dsimp [f1]; rw [← Real.exp_add]; congr 1; ring
      rw [this]; exact (integrable_exp_neg_mul_sq hlam').integrableOn.const_mul _
    have hf2i : IntegrableOn f2 (Set.Ioi c) := by
      have : f2 = fun y => Real.exp lam * Real.exp (-lam * y ^ 2) -
          (lam' - lam) * Real.exp lam * ((y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) := by
        ext y; dsimp [f2]
        have : Real.exp (-lam * (y ^ 2 - 1)) = Real.exp lam * Real.exp (-lam * y ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
      rw [this]
      exact ((integrable_exp_neg_mul_sq hlam_pos).integrableOn.const_mul _).sub
        ((hint_sub hlam_pos).const_mul _)
    rw [integral_sub hf1i hf2i] at hpos
    linarith
  refine ⟨lam, hlam_pos, ?_, ?_⟩
  · intro lam' hlam'
    constructor
    · intro hlam'0
      by_contra hne
      -- Symmetric strict inequality
      have h1 := hstrict lam' hlam' hne
      -- Repeat with lam and lam' swapped:
      have h2 : (∫ y in Set.Ioi c, Real.exp (-lam' * y ^ 2)) * Real.exp lam' ≤
          (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) * Real.exp lam := by
        let f1 : ℝ → ℝ := fun y => Real.exp (-lam * (y ^ 2 - 1))
        let f2 : ℝ → ℝ := fun y => (1 - (lam - lam') * (y ^ 2 - 1)) * Real.exp (-lam' * (y ^ 2 - 1))
        have hf1_eq : (∫ y in Set.Ioi c, f1 y) =
            (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) * Real.exp lam := by
          rw [← integral_mul_const]; congr 1; ext y; dsimp [f1]; rw [← Real.exp_add]; congr 1; ring
        have hf2_eq : (∫ y in Set.Ioi c, f2 y) =
            (∫ y in Set.Ioi c, Real.exp (-lam' * y ^ 2)) * Real.exp lam' := by
          have hdecomp : f2 = fun y => Real.exp lam' * Real.exp (-lam' * y ^ 2) -
              (lam - lam') * Real.exp lam' * ((y ^ 2 - 1) * Real.exp (-lam' * y ^ 2)) := by
            ext y; dsimp [f2]
            have : Real.exp (-lam' * (y ^ 2 - 1)) = Real.exp lam' * Real.exp (-lam' * y ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [this]; ring
          rw [hdecomp, integral_sub ((integrable_exp_neg_mul_sq hlam').integrableOn.const_mul _)
            ((hint_sub hlam').const_mul _), integral_const_mul, integral_const_mul]
          rw [hlam'0]; ring
        rw [← hf1_eq, ← hf2_eq]
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun y _ => ?_
        · have : f2 = fun y => Real.exp lam' * Real.exp (-lam' * y ^ 2) -
              (lam - lam') * Real.exp lam' * ((y ^ 2 - 1) * Real.exp (-lam' * y ^ 2)) := by
            ext y; dsimp [f2]
            have : Real.exp (-lam' * (y ^ 2 - 1)) = Real.exp lam' * Real.exp (-lam' * y ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [this]; ring
          rw [this]
          exact ((integrable_exp_neg_mul_sq hlam').integrableOn.const_mul _).sub
            ((hint_sub hlam').const_mul _)
        · have : f1 = fun y => Real.exp lam * Real.exp (-lam * y ^ 2) := by
            ext y; dsimp [f1]; rw [← Real.exp_add]; congr 1; ring
          rw [this]; exact (integrable_exp_neg_mul_sq hlam_pos).integrableOn.const_mul _
        · dsimp [f1, f2]
          have heq : Real.exp (-lam * (y ^ 2 - 1)) =
              Real.exp (-(lam - lam') * (y ^ 2 - 1)) * Real.exp (-lam' * (y ^ 2 - 1)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [heq]
          have hle := Real.add_one_le_exp (-(lam - lam') * (y ^ 2 - 1))
          nlinarith [Real.exp_pos (-lam' * (y ^ 2 - 1))]
      linarith
    · rintro rfl; exact hlam0
  · intro lam' hlam'
    by_cases hne : lam' = lam
    · subst hne; exact le_rfl
    · exact (hstrict lam' hlam' hne).le

lemma variance_eq_and_pos {c lam : ℝ} (hlam : 0 < lam)
    (hsaddle : (∫ y in Set.Ioi c, (y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) = 0) :
    let Z := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
    let σsq := (3 - c ^ 2 - 2 * lam * (1 - c ^ 2)) / (2 * lam)
    (∫ y in Set.Ioi c, (y ^ 2 - 1) ^ 2 * Real.exp (-lam * y ^ 2)) = σsq * Z ∧ 0 < σsq := by
  intro Z σsq
  have hZpos : 0 < Z := Z_pos c hlam
  have hint0 := (integrable_exp_neg_mul_sq hlam).integrableOn (s := Set.Ioi c)
  have hint2 := (integrable_pow_mul_exp_neg_mul_sq 2 hlam).integrableOn (s := Set.Ioi c)
  have hint4 := (integrable_pow_mul_exp_neg_mul_sq 4 hlam).integrableOn (s := Set.Ioi c)
  have hI2eq : (∫ y in Set.Ioi c, y ^ 2 * Real.exp (-lam * y ^ 2)) = Z := by
    have heq : (fun y : ℝ => (y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) =
        fun y => y ^ 2 * Real.exp (-lam * y ^ 2) - Real.exp (-lam * y ^ 2) := by ext y; ring
    rw [heq, integral_sub hint2 hint0] at hsaddle
    linarith
  have h2 := ibp_I2 c hlam
  have h4 := ibp_I4 c hlam
  have hcexp : c * Real.exp (-lam * c ^ 2) = (2 * lam - 1) * Z := by
    rw [hI2eq] at h2
    have h2' : Z * (2 * lam) = Z + c * Real.exp (-lam * c ^ 2) := by
      have : (1 / (2 * lam) * Z + c / (2 * lam) * Real.exp (-lam * c ^ 2)) * (2 * lam) =
          Z + c * Real.exp (-lam * c ^ 2) := by field_simp [hlam.ne']
      linarith [congrArg (· * (2 * lam)) h2]
    linarith
  have hI4eq : (∫ y in Set.Ioi c, y ^ 4 * Real.exp (-lam * y ^ 2)) =
      (3 + c ^ 2 * (2 * lam - 1)) / (2 * lam) * Z := by
    rw [hI2eq] at h4
    have hc3 : c ^ 3 / (2 * lam) * Real.exp (-lam * c ^ 2) =
        c ^ 2 / (2 * lam) * (c * Real.exp (-lam * c ^ 2)) := by ring
    rw [hc3, hcexp] at h4
    rw [h4]; ring
  have hvar : (∫ y in Set.Ioi c, (y ^ 2 - 1) ^ 2 * Real.exp (-lam * y ^ 2)) = σsq * Z := by
    have heq : (fun y : ℝ => (y ^ 2 - 1) ^ 2 * Real.exp (-lam * y ^ 2)) =
        fun y => (y ^ 4 * Real.exp (-lam * y ^ 2) - 2 * (y ^ 2 * Real.exp (-lam * y ^ 2))) +
          Real.exp (-lam * y ^ 2) := by ext y; ring
    have hint_sub2 : IntegrableOn
        (fun y : ℝ => y ^ 4 * Real.exp (-lam * y ^ 2) - 2 * (y ^ 2 * Real.exp (-lam * y ^ 2)))
        (Set.Ioi c) := hint4.sub (hint2.const_mul 2)
    rw [heq, integral_add hint_sub2 hint0,
      integral_sub hint4 (hint2.const_mul 2), integral_const_mul, hI4eq, hI2eq]
    change (3 + c ^ 2 * (2 * lam - 1)) / (2 * lam) * Z - 2 * Z + Z = σsq * Z
    dsimp [σsq]; field_simp [hlam.ne']; ring
  have hvar_pos : 0 < ∫ y in Set.Ioi c, (y ^ 2 - 1) ^ 2 * Real.exp (-lam * y ^ 2) := by
    have hint : IntegrableOn (fun y : ℝ => (y ^ 2 - 1) ^ 2 * Real.exp (-lam * y ^ 2)) (Set.Ioi c) := by
      have heq : (fun y : ℝ => (y ^ 2 - 1) ^ 2 * Real.exp (-lam * y ^ 2)) =
          fun y => (y ^ 4 * Real.exp (-lam * y ^ 2) - 2 * (y ^ 2 * Real.exp (-lam * y ^ 2))) +
            Real.exp (-lam * y ^ 2) := by ext y; ring
      rw [heq]
      exact (hint4.sub (hint2.const_mul 2)).add hint0
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y => by positivity) hint]
    have hsub : Set.Ioi (max c 1) ⊆
        Function.support (fun y : ℝ => (y ^ 2 - 1) ^ 2 * Real.exp (-lam * y ^ 2)) ∩ Set.Ioi c := by
      intro y hy
      have hyc : c < y := lt_of_le_of_lt (le_max_left c 1) hy
      have hy1 : 1 < y := lt_of_le_of_lt (le_max_right c 1) hy
      refine ⟨?_, hyc⟩
      rw [Function.mem_support]
      have : 0 < (y ^ 2 - 1) ^ 2 := sq_pos_of_pos (by nlinarith)
      exact (mul_pos this (Real.exp_pos _)).ne'
    calc (0 : ENNReal) < volume (Set.Ioi (max c 1)) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
      _ ≤ volume _ := measure_mono hsub
  refine ⟨hvar, ?_⟩
  rw [hvar] at hvar_pos
  exact pos_of_mul_pos_left hvar_pos hZpos.le

/-! Section 3: Volume to convolution -/

def U_set (c : ℝ) (n : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ i, c < y i) ∧ ∑ i, y i ^ 2 ≤ x}

noncomputable def gFun (lam : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (-lam * t) else 0

noncomputable def pFun (c lam : ℝ) (u : ℝ) : ℝ :=
  if c ^ 2 < u then Real.exp (-lam * u) / (2 * Real.sqrt u) else 0

noncomputable def hFun (c lam : ℝ) : ℕ → ℝ → ℝ
  | 0 => gFun lam
  | n + 1 => fun x => ∫ u, pFun c lam u * hFun c lam n (x - u)

lemma sq_image_Ioi {c : ℝ} (hc : 0 < c) :
    (fun y : ℝ => y ^ 2) '' Set.Ioi c = Set.Ioi (c ^ 2) := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [Set.mem_Ioi] at hy ⊢
    nlinarith
  · intro hu
    simp only [Set.mem_Ioi] at hu
    have hu0 : 0 < u := lt_trans (sq_pos_of_pos hc) hu
    refine ⟨Real.sqrt u, ?_, Real.sq_sqrt hu0.le⟩
    simp only [Set.mem_Ioi]
    have h1 : Real.sqrt (c ^ 2) < Real.sqrt u := Real.sqrt_lt_sqrt (sq_nonneg c) hu
    rwa [Real.sqrt_sq hc.le] at h1

lemma integral_pFun_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c lam : ℝ} (hc : 0 < c) (F : ℝ → E) :
    (∫ u : ℝ, pFun c lam u • F u) = ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) • F (y ^ 2) := by
  have hind : (fun u : ℝ => pFun c lam u • F u) =
      Set.indicator (Set.Ioi (c ^ 2)) (fun u => (Real.exp (-lam * u) / (2 * Real.sqrt u)) • F u) := by
    ext u
    by_cases hu : c ^ 2 < u
    · simp [pFun, hu]
    · simp [pFun, hu]
  rw [hind, integral_indicator measurableSet_Ioi, ← sq_image_Ioi hc]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun y => 2 * y)
    (fun y _ => by simpa using (hasDerivAt_pow 2 y).hasDerivWithinAt)
    (fun y1 hy1 y2 hy2 heq => by
      simp only [Set.mem_Ioi] at hy1 hy2
      nlinarith)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := lt_trans hc hy
  rw [abs_of_pos (by linarith : 0 < 2 * y), Real.sqrt_sq hy0.le, smul_smul]
  congr 1
  field_simp [hy0.ne']

lemma gFun_nonneg (lam t : ℝ) : 0 ≤ gFun lam t := by
  dsimp [gFun]; split_ifs <;> positivity

lemma gFun_le_one {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : gFun lam t ≤ 1 := by
  dsimp [gFun]; split_ifs with ht
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · norm_num

lemma integrable_gFun {lam : ℝ} (hlam : 0 < lam) : Integrable (gFun lam) := by
  have hind : gFun lam = Set.indicator (Set.Ici 0) (fun t => Real.exp (-lam * t)) := by
    ext t; by_cases ht : 0 ≤ t <;> simp [gFun, ht]
  rw [hind, integrable_indicator_iff measurableSet_Ici]
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-lam * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0
  rwa [integrableOn_Ici_iff_integrableOn_Ioi]

lemma pFun_nonneg (c lam u : ℝ) : 0 ≤ pFun c lam u := by
  dsimp [pFun]; split_ifs <;> positivity

lemma integrable_pFun {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) : Integrable (pFun c lam) := by
  have hind : pFun c lam =
      Set.indicator (Set.Ioi (c ^ 2)) (fun u => Real.exp (-lam * u) / (2 * Real.sqrt u)) := by
    ext u; by_cases hu : c ^ 2 < u <;> simp [pFun, hu]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  have hbound : IntegrableOn (fun u : ℝ => (1 / (2 * c)) * Real.exp (-lam * u)) (Set.Ioi (c ^ 2)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) (c ^ 2)).const_mul _
  refine hbound.mono' ?_ ?_
  · exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).div
      (measurable_const.mul Real.continuous_sqrt.measurable)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hcu : c < Real.sqrt u := by
      have := Real.sqrt_lt_sqrt (sq_nonneg c) hu
      rwa [Real.sqrt_sq hc.le] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hinv : (2 * Real.sqrt u)⁻¹ ≤ (2 * c)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    calc Real.exp (-lam * u) / (2 * Real.sqrt u)
        = (2 * Real.sqrt u)⁻¹ * Real.exp (-lam * u) := by ring
      _ ≤ (2 * c)⁻¹ * Real.exp (-lam * u) := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      _ = 1 / (2 * c) * Real.exp (-lam * u) := by ring

lemma integral_pFun_eq_Z {c lam : ℝ} (hc : 0 < c) :
    (∫ u : ℝ, pFun c lam u) = ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) := by
  simpa using integral_pFun_mul hc (lam := lam) (fun _ => (1 : ℝ))

lemma hFun_props {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    ∀ n : ℕ,
      Integrable (hFun c lam n) ∧
      (∀ x, 0 ≤ hFun c lam n x) ∧
      (∀ x, hFun c lam n x ≤ (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) ^ n) := by
  let Z := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
  have hZnn : 0 ≤ Z := (Z_pos c hlam).le
  intro n
  induction n with
  | zero =>
    refine ⟨integrable_gFun hlam, fun x => gFun_nonneg lam x, fun x => ?_⟩
    simpa [hFun] using gFun_le_one hlam x
  | succ n ih =>
    obtain ⟨hint_n, hnn_n, hle_n⟩ := ih
    have hp := integrable_pFun hc hlam
    have hconv : hFun c lam (n + 1) =
        convolution (pFun c lam) (hFun c lam n) (ContinuousLinearMap.mul ℝ ℝ) volume := rfl
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · rw [hconv]
      exact hp.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hint_n
    · exact integral_nonneg fun u => mul_nonneg (pFun_nonneg c lam u) (hnn_n (x - u))
    · have hint_u : Integrable (fun u => pFun c lam u * hFun c lam n (x - u)) := by
        refine (hp.mul_const (Z ^ n)).mono' ?_ ?_
        · exact hp.aestronglyMeasurable.mul
            (hint_n.aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
        · filter_upwards with u
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pFun_nonneg c lam u) (hnn_n (x - u)))]
          exact mul_le_mul_of_nonneg_left (hle_n (x - u)) (pFun_nonneg c lam u)
      calc ∫ u, pFun c lam u * hFun c lam n (x - u)
          ≤ ∫ u, pFun c lam u * Z ^ n :=
            integral_mono hint_u (hp.mul_const (Z ^ n)) fun u =>
              mul_le_mul_of_nonneg_left (hle_n (x - u)) (pFun_nonneg c lam u)
        _ = (∫ u, pFun c lam u) * Z ^ n := integral_mul_const _ _
        _ = Z ^ (n + 1) := by rw [integral_pFun_eq_Z hc]; ring

lemma hFun_one_eq {c lam : ℝ} (hc : 0 < c) (x : ℝ) :
    hFun c lam 1 x = Real.exp (-lam * x) * max (Real.sqrt x - c) 0 := by
  dsimp [hFun]
  have h0 : (fun u => pFun c lam u * gFun lam (x - u)) =
      Set.indicator (Set.Ioc (c ^ 2) x) (fun u => Real.exp (-lam * x) * (1 / (2 * Real.sqrt u))) := by
    ext u
    by_cases hu : c ^ 2 < u
    · by_cases hux : u ≤ x
      · have hmem : u ∈ Set.Ioc (c ^ 2) x := ⟨hu, hux⟩
        have hsub : 0 ≤ x - u := by linarith
        simp only [pFun, gFun, if_pos hu, if_pos hsub, Set.indicator_of_mem hmem]
        have hexp : Real.exp (-lam * u) * Real.exp (-lam * (x - u)) = Real.exp (-lam * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-lam * u) / (2 * Real.sqrt u) * Real.exp (-lam * (x - u))
            = (Real.exp (-lam * u) * Real.exp (-lam * (x - u))) * (1 / (2 * Real.sqrt u)) := by ring
          _ = Real.exp (-lam * x) * (1 / (2 * Real.sqrt u)) := by rw [hexp]
      · have hmem : u ∉ Set.Ioc (c ^ 2) x := fun h => hux h.2
        have hsub : ¬ (0 ≤ x - u) := by linarith
        simp [pFun, gFun, hu, hsub, hmem]
    · have hmem : u ∉ Set.Ioc (c ^ 2) x := fun h => hu h.1
      simp [pFun, hu, hmem]
  rw [h0, integral_indicator measurableSet_Ioc, integral_const_mul]
  congr 1
  by_cases hx : c ^ 2 < x
  · have hsqrt_gt : c < Real.sqrt x := by
      have := Real.sqrt_lt_sqrt (sq_nonneg c) hx
      rwa [Real.sqrt_sq hc.le] at this
    rw [max_eq_left (by linarith)]
    have himg : (fun y : ℝ => y ^ 2) '' Set.Ioc c (Real.sqrt x) = Set.Ioc (c ^ 2) x := by
      ext u
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        have hy0 : 0 < y := lt_trans hc hy1
        have hx0 : 0 ≤ x := by linarith [sq_nonneg c]
        refine ⟨by nlinarith, ?_⟩
        calc y ^ 2 ≤ (Real.sqrt x) ^ 2 := by nlinarith
          _ = x := Real.sq_sqrt hx0
      · rintro ⟨hu1, hu2⟩
        have hu0 : 0 < u := lt_trans (sq_pos_of_pos hc) hu1
        refine ⟨Real.sqrt u, ⟨?_, Real.sqrt_le_sqrt hu2⟩, Real.sq_sqrt hu0.le⟩
        have := Real.sqrt_lt_sqrt (sq_nonneg c) hu1
        rwa [Real.sqrt_sq hc.le] at this
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (f' := fun y => 2 * y)
      (fun y _ => by simpa using (hasDerivAt_pow 2 y).hasDerivWithinAt)
      (fun y1 hy1 y2 hy2 heq => by
        have h1 : 0 < y1 := lt_trans hc hy1.1
        have h2 : 0 < y2 := lt_trans hc hy2.1
        nlinarith)]
    have hcongr : (∫ y in Set.Ioc c (Real.sqrt x), |2 * y| • (1 / (2 * Real.sqrt (y ^ 2)))) =
        ∫ _y in Set.Ioc c (Real.sqrt x), (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      have hy0 : 0 < y := lt_trans hc hy.1
      rw [smul_eq_mul, abs_of_pos (by linarith), Real.sqrt_sq hy0.le]
      field_simp [hy0.ne']
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, mul_one]
  · have hempty : Set.Ioc (c ^ 2) x = ∅ := Set.Ioc_eq_empty hx
    rw [hempty, setIntegral_empty]
    have hsqrt_le : Real.sqrt x ≤ c := by
      by_cases hx0 : 0 ≤ x
      · have := Real.sqrt_le_sqrt (show x ≤ c ^ 2 by linarith)
        rwa [Real.sqrt_sq hc.le] at this
      · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
        exact hc.le
    rw [max_eq_right (by linarith)]

lemma continuous_hFun_succ {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    ∀ n : ℕ, Continuous (hFun c lam (n + 1)) := by
  let Z := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
  intro n
  induction n with
  | zero =>
    have heq : hFun c lam 1 = fun x => Real.exp (-lam * x) * max (Real.sqrt x - c) 0 :=
      funext (hFun_one_eq hc)
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((Real.continuous_sqrt.sub continuous_const).max continuous_const)
  | succ n ih =>
    obtain ⟨_, hnn, hle⟩ := hFun_props hc hlam (n + 1)
    have hp := integrable_pFun hc hlam
    refine MeasureTheory.continuous_of_dominated
      (bound := fun u => pFun c lam u * Z ^ (n + 1)) ?_ ?_ ?_ ?_
    · intro x
      exact hp.aestronglyMeasurable.mul
        (ih.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · intro x
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pFun_nonneg c lam u) (hnn (x - u)))]
      exact mul_le_mul_of_nonneg_left (hle (x - u)) (pFun_nonneg c lam u)
    · exact hp.mul_const (Z ^ (n + 1))
    · filter_upwards with u
      exact continuous_const.mul (ih.comp (continuous_id.sub continuous_const))

lemma measurable_hFun {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    ∀ n : ℕ, Measurable (hFun c lam n)
  | 0 => Measurable.ite measurableSet_Ici
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)) measurable_const
  | n + 1 => (continuous_hFun_succ hc hlam n).measurable

lemma measurableSet_U_set (c : ℝ) (n : ℕ) (x : ℝ) : MeasurableSet (U_set c n x) := by
  have heq : U_set c n x =
      (⋂ i : Fin n, {y : Fin n → ℝ | c < y i}) ∩ {y : Fin n → ℝ | ∑ i, y i ^ 2 ≤ x} := by
    ext y; simp [U_set]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i => ?_
    exact isOpen_lt continuous_const (continuous_apply i) |>.measurableSet
  · exact isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
      continuous_const |>.measurableSet

lemma volume_U_set_eq {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    ∀ (n : ℕ) (x : ℝ),
      volume (U_set c n x) = ENNReal.ofReal (Real.exp (lam * x) * hFun c lam n x) := by
  let Z := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
  intro n
  induction n with
  | zero =>
    intro x
    by_cases hx : 0 ≤ x
    · have hU : U_set c 0 x = Set.univ := by
        ext y; simp [U_set, hx]
      rw [hU]
      have huniv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
        rw [Measure.pi_univ]
        simp
      rw [huniv]
      simp [gFun, hFun, hx, ← Real.exp_add]
    · have hU : U_set c 0 x = ∅ := by
        ext y; simp [U_set, hx]
      rw [hU]
      simp [gFun, hFun, hx]
  | succ n ih =>
    intro x
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hvol : volume (U_set c (n + 1) x) = volume (e.symm ⁻¹' U_set c (n + 1) x) :=
      (hmp.symm.measure_preimage (measurableSet_U_set c (n + 1) x).nullMeasurableSet).symm
    rw [hvol, Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_apply (e.symm.measurable (measurableSet_U_set c (n + 1) x))]
    have hslice : ∀ y : ℝ,
        volume (Prod.mk y ⁻¹' (e.symm ⁻¹' U_set c (n + 1) x)) =
          if c < y then ENNReal.ofReal (Real.exp (lam * (x - y ^ 2)) * hFun c lam n (x - y ^ 2))
          else 0 := by
      intro y
      by_cases hy : c < y
      · rw [if_pos hy, ← ih (x - y ^ 2)]
        congr 1
        ext z
        simp only [Set.mem_preimage, U_set, Set.mem_ofPred_eq, e]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun i => ?_, ?_⟩
          · have := h1 i.succ
            simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using this
          · rw [Fin.sum_univ_succ] at h2
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply] at h2
            linarith
        · rintro ⟨h1, h2⟩
          refine ⟨fun i => ?_, ?_⟩
          · refine Fin.cases ?_ ?_ i
            · simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using hy
            · intro j; simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using h1 j
          · rw [Fin.sum_univ_succ]
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
            linarith
      · rw [if_neg hy]
        have hempty : Prod.mk y ⁻¹' (e.symm ⁻¹' U_set c (n + 1) x) = ∅ := by
          ext z
          simp only [Set.mem_preimage, U_set, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, e]
          rintro ⟨h1, _⟩
          have := h1 0
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply] at this
          exact hy this
        rw [hempty, measure_empty]
    simp_rw [hslice]
    let φ : ℝ → ℝ := fun y =>
      if c < y then Real.exp (lam * (x - y ^ 2)) * hFun c lam n (x - y ^ 2) else 0
    have hφ_eq : (fun y => if c < y then
        ENNReal.ofReal (Real.exp (lam * (x - y ^ 2)) * hFun c lam n (x - y ^ 2)) else 0) =
        fun y => ENNReal.ofReal (φ y) := by
      ext y; dsimp [φ]; split_ifs <;> simp
    rw [hφ_eq]
    obtain ⟨hint_n, hnn_n, hle_n⟩ := hFun_props hc hlam n
    have hφ_nn : ∀ y, 0 ≤ φ y := fun y => by
      dsimp [φ]; split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (hnn_n _)
      · exact le_rfl
    have hφ_int : Integrable φ := by
      have hind : φ = Set.indicator (Set.Ioi c)
          (fun y => Real.exp (lam * (x - y ^ 2)) * hFun c lam n (x - y ^ 2)) := by
        ext y; dsimp [φ]; by_cases hy : c < y <;> simp [hy]
      rw [hind, integrable_indicator_iff measurableSet_Ioi]
      refine ((integrable_exp_neg_mul_sq hlam).const_mul (Real.exp (lam * x) * Z ^ n)).integrableOn.mono'
        ?_ ?_
      · have hmeas_sub : Measurable (fun y : ℝ => x - y ^ 2) :=
          measurable_const.sub (measurable_id.pow_const 2)
        have haesm : AEStronglyMeasurable (fun y : ℝ => hFun c lam n (x - y ^ 2))
            (volume.restrict (Set.Ioi c)) :=
          ((measurable_hFun hc hlam n).comp hmeas_sub).aestronglyMeasurable
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub (continuous_pow 2)))).aestronglyMeasurable.mul
          haesm
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnn_n _))]
        have hexp : Real.exp (lam * (x - y ^ 2)) = Real.exp (lam * x) * Real.exp (-lam * y ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        have hle : hFun c lam n (x - y ^ 2) ≤ Z ^ n := hle_n (x - y ^ 2)
        have hpos : 0 ≤ Real.exp (lam * x) * Real.exp (-lam * y ^ 2) := by positivity
        nlinarith
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nn)]
    congr 1
    have hind : φ = Set.indicator (Set.Ioi c)
        (fun y => Real.exp (lam * (x - y ^ 2)) * hFun c lam n (x - y ^ 2)) := by
      ext y; dsimp [φ]; by_cases hy : c < y <;> simp [hy]
    rw [hind, integral_indicator measurableSet_Ioi]
    have hfactor : (∫ y in Set.Ioi c, Real.exp (lam * (x - y ^ 2)) * hFun c lam n (x - y ^ 2)) =
        Real.exp (lam * x) * ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) * hFun c lam n (x - y ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfactor]
    congr 1
    simpa [hFun] using (integral_pFun_mul hc (lam := lam) (fun u => hFun c lam n (x - u))).symm

lemma volume_coord_eq_zero {n : ℕ} (i : Fin (n + 1)) (c : ℝ) :
    volume {y : Fin (n + 1) → ℝ | y i = c} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmeas : MeasurableSet {y : Fin (n + 1) → ℝ | y i = c} :=
    isClosed_eq (continuous_apply i) continuous_const |>.measurableSet
  have hvol : volume {y : Fin (n + 1) → ℝ | y i = c} =
      volume (e.symm ⁻¹' {y : Fin (n + 1) → ℝ | y i = c}) :=
    (hmp.symm.measure_preimage hmeas.nullMeasurableSet).symm
  have hpre : e.symm ⁻¹' {y : Fin (n + 1) → ℝ | y i = c} = ({c} : Set ℝ) ×ˢ Set.univ := by
    ext ⟨a, z⟩
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hvol, hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma volume_OMA.S_mo_451503_c3.S_ne_top (n : ℕ) {c : ℝ} (hc : 0 < c) : volume (OMA.S_mo_451503_c3.S n c) ≠ ⊤ := by
  have hsub : OMA.S_mo_451503_c3.S n c ⊆ Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    have h1 := (hx.1 i).1
    have h2 := (hx.1 i).2
    refine ⟨?_, h2⟩
    have h0 : 0 ≤ c / Real.sqrt n := by positivity
    linarith
  have hvol : volume (Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) = 1 := by
    change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
        (Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Icc]
  exact ne_top_of_le_ne_top (by rw [hvol]; exact ENNReal.one_ne_top) (measure_mono hsub)

open scoped Pointwise in
lemma volume_OMA.S_mo_451503_c3.S_toReal_eq {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {n : ℕ} (hn : 0 < n) :
    (volume (OMA.S_mo_451503_c3.S n c)).toReal =
      (Real.sqrt n ^ n)⁻¹ * Real.exp (lam * n) * hFun c lam n n := by
  let T : Set (Fin n → ℝ) := {y | (∀ i, c ≤ y i) ∧ ∑ i, y i ^ 2 ≤ (n : ℝ)}
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hscale : OMA.S_mo_451503_c3.S n c = (Real.sqrt n)⁻¹ • T := by
    ext x
    constructor
    · intro hx
      refine ⟨(Real.sqrt n) • x, ?_, ?_⟩
      · refine ⟨fun i => ?_, ?_⟩
        · have h1 := (hx.1 i).1
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [div_le_iff₀ hsqn] at h1
          linarith
        · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hnR.le]
          rw [← Finset.mul_sum]
          nlinarith [hx.2]
      · dsimp only
        rw [smul_smul, inv_mul_cancel₀ hsqn.ne', one_smul]
    · rintro ⟨y, hy, rfl⟩
      have hsum : ∑ i, ((Real.sqrt n)⁻¹ • y) i ^ 2 ≤ 1 := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hnR.le]
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left hy.2 (inv_nonneg.mpr hnR.le)
        rwa [inv_mul_cancel₀ hnR.ne'] at this
      refine ⟨fun i => ⟨?_, ?_⟩, hsum⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hy.1 i) (inv_nonneg.mpr hsqn.le)
      · have hxi_nn : 0 ≤ ((Real.sqrt n)⁻¹ • y) i := by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hsqn.le) (le_trans hc.le (hy.1 i))
        have hxi_sq : ((Real.sqrt n)⁻¹ • y) i ^ 2 ≤ 1 := by
          have hsingle := Finset.single_le_sum (fun j _ => sq_nonneg (((Real.sqrt n)⁻¹ • y) j))
            (Finset.mem_univ i)
          linarith
        nlinarith
  have hvol_scale : volume (OMA.S_mo_451503_c3.S n c) = ENNReal.ofReal ((Real.sqrt n)⁻¹ ^ n) * volume T := by
    rw [hscale, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hsqn.le) T,
      Module.finrank_fin_fun ℝ]
  have hTU : volume T = volume (U_set c n n) := by
    have hsub : U_set c n n ⊆ T := fun y hy => ⟨fun i => (hy.1 i).le, hy.2⟩
    have hdiff_null : volume (T \ U_set c n n) = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hdiff_sub : T \ U_set c (m + 1) ((m + 1 : ℕ) : ℝ) ⊆
          ⋃ i : Fin (m + 1), {y : Fin (m + 1) → ℝ | y i = c} := by
        intro y ⟨hyT, hyU⟩
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        by_contra hall
        push Not at hall
        apply hyU
        refine ⟨fun i => lt_of_le_of_ne (hyT.1 i) (Ne.symm (hall i)), hyT.2⟩
      refine measure_mono_null hdiff_sub ?_
      exact measure_iUnion_null fun i => volume_coord_eq_zero i c
    have h1 : volume T ≤ volume (U_set c n n) := by
      calc volume T ≤ volume (U_set c n n ∪ (T \ U_set c n n)) :=
            measure_mono (fun y hy => by by_cases h : y ∈ U_set c n n <;> [exact Or.inl h; exact Or.inr ⟨hy, h⟩])
        _ ≤ volume (U_set c n n) + volume (T \ U_set c n n) := measure_union_le _ _
        _ = volume (U_set c n n) := by rw [hdiff_null, add_zero]
    exact le_antisymm h1 (measure_mono hsub)
  rw [hvol_scale, hTU, volume_U_set_eq hc hlam n n, ← ENNReal.ofReal_mul (by positivity)]
  have hnn : 0 ≤ (Real.sqrt n)⁻¹ ^ n * (Real.exp (lam * ↑n) * hFun c lam n ↑n) :=
    mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le ((hFun_props hc hlam n).2.1 ↑n))
  rw [ENNReal.toReal_ofReal hnn, inv_pow]
  ring

/-! Section 4: Fourier transform and Fourier inversion -/

open scoped FourierTransform

noncomputable def gFunC (lam : ℝ) (t : ℝ) : ℂ := (gFun lam t : ℂ)

noncomputable def pFunC (c lam : ℝ) (u : ℝ) : ℂ := (pFun c lam u : ℂ)

noncomputable def hFunC (c lam : ℝ) : ℕ → ℝ → ℂ
  | 0 => gFunC lam
  | n + 1 => convolution (pFunC c lam) (hFunC c lam n) (ContinuousLinearMap.mul ℂ ℂ) volume

lemma hFunC_eq_ofReal (c lam : ℝ) : ∀ n x, hFunC c lam n x = (hFun c lam n x : ℂ) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    dsimp only [hFunC, hFun, convolution]
    simp_rw [ContinuousLinearMap.mul_apply', pFunC, ih, ← Complex.ofReal_mul]
    exact integral_ofReal

lemma integrable_gFunC {lam : ℝ} (hlam : 0 < lam) : Integrable (gFunC lam) :=
  (integrable_gFun hlam).ofReal

lemma integrable_pFunC {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) : Integrable (pFunC c lam) :=
  (integrable_pFun hc hlam).ofReal

lemma integrable_hFunC {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (n : ℕ) :
    Integrable (hFunC c lam n) := by
  have heq : hFunC c lam n = fun x => (hFun c lam n x : ℂ) := funext (hFunC_eq_ofReal c lam n)
  rw [heq]
  exact (hFun_props hc hlam n).1.ofReal

lemma continuous_hFunC_succ {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (n : ℕ) :
    Continuous (hFunC c lam (n + 1)) := by
  have heq : hFunC c lam (n + 1) = fun x => (hFun c lam (n + 1) x : ℂ) :=
    funext (hFunC_eq_ofReal c lam (n + 1))
  rw [heq]
  exact Complex.continuous_ofReal.comp (continuous_hFun_succ hc hlam n)

lemma fourier_gFunC {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ) :
    𝓕 (gFunC lam) ξ = ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)⁻¹ := by
  let a : ℂ := (lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I
  have ha_re : a.re = lam := by simp [a]
  have ha_ne : a ≠ 0 := fun h => by have := congrArg Complex.re h; simp [a] at this; linarith
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hind : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • gFunC lam v) =
      Set.indicator (Set.Ici 0) (fun v : ℝ => Complex.exp (-a * (v : ℂ))) := by
    ext v
    by_cases hv : 0 ≤ v
    · simp only [gFunC, gFun, if_pos hv, Set.indicator_of_mem (Set.mem_Ici.mpr hv), smul_eq_mul,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; dsimp [a]; push_cast; ring
    · simp [gFunC, gFun, hv]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  let F : ℝ → ℂ := fun v => -a⁻¹ * Complex.exp (-a * (v : ℂ))
  have hderiv : ∀ v ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-a * (v : ℂ))) v := fun v _ => by
    have h1 : HasDerivAt (fun x : ℝ => -a * (x : ℂ)) (-a) v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-a * (x : ℂ)))
        (Complex.exp (-a * (v : ℂ)) * (-a)) v := h1.cexp
    refine (h2.const_mul (-a⁻¹)).congr_deriv ?_
    have : -a⁻¹ * (Complex.exp (-a * (v : ℂ)) * -a) = (a⁻¹ * a) * Complex.exp (-a * (v : ℂ)) := by ring
    rw [this, inv_mul_cancel₀ ha_ne, one_mul]
  have hint : IntegrableOn (fun v : ℝ => Complex.exp (-a * (v : ℂ))) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · filter_upwards with v
      rw [Complex.norm_exp]
      have hre : (-a * (v : ℂ)).re = -lam * v := by simp [a]
      rw [hre]
  have htend : Tendsto F atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun v : ℝ => ‖a⁻¹‖ * Real.exp (-lam * v)) (fun v => ?_) ?_
    · dsimp [F]
      rw [norm_mul, norm_neg, Complex.norm_exp]
      have hre : (-a * (v : ℂ)).re = -lam * v := by simp [a]
      rw [hre]
    · have h1 : Tendsto (fun v : ℝ => -lam * v) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul ‖a⁻¹‖
      simpa using h2
  have hI := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  dsimp [F] at hI
  simpa [a] using hI

lemma fourier_pFunC {c lam : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (pFunC c lam) ξ =
      ∫ y in Set.Ioi c, Complex.exp (-((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) * (y ^ 2 : ℝ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun u : ℝ => Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) • pFunC c lam u) =
      fun u => pFun c lam u • Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) := by
    ext u; simp [pFunC, Complex.real_smul, mul_comm]
  rw [heq, integral_pFun_mul hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma norm_fourier_pFunC_le_Z {c lam : ℝ} (hc : 0 < c) (_hlam : 0 < lam) (ξ : ℝ) :
    ‖𝓕 (pFunC c lam) ξ‖ ≤ ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) := by
  rw [fourier_pFunC hc ξ]
  calc ‖∫ y in Set.Ioi c, Complex.exp (-((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) * (y ^ 2 : ℝ))‖
      ≤ ∫ y in Set.Ioi c, ‖Complex.exp (-((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) * (y ^ 2 : ℝ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
        rw [Complex.norm_exp]
        congr 1
        simp [-Complex.ofReal_pow]

lemma integrableOn_inv_sq_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Ioi c) := by
  have h1 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc
  refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy0 : 0 < y := lt_trans hc hy
  change y ^ (-2 : ℝ) = (y ^ 2)⁻¹
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]

lemma integral_inv_sq_Ioi {c : ℝ} (hc : 0 < c) :
    (∫ y in Set.Ioi c, (y ^ 2)⁻¹) = c⁻¹ := by
  let F : ℝ → ℝ := fun y => (-1 : ℝ) * y⁻¹
  have hderiv : ∀ y ∈ Set.Ici c, HasDerivAt F ((y ^ 2)⁻¹) y := fun y hy => by
    have hy0 : y ≠ 0 := (lt_of_lt_of_le hc hy).ne'
    refine ((hasDerivAt_inv hy0).const_mul (-1 : ℝ)).congr_deriv ?_
    ring
  have htend : Tendsto F atTop (nhds 0) := by
    have h0 : Tendsto (fun y : ℝ => (-1 : ℝ) * y⁻¹) atTop (nhds ((-1 : ℝ) * 0)) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-1 : ℝ)
    simpa [F] using h0
  have hI := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_inv_sq_Ioi hc) htend
  simpa [F] using hI

lemma norm_fourier_pFunC_le_inv {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (ξ : ℝ) :
    ‖𝓕 (pFunC c lam) ξ‖ ≤ (c * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ := by
  let a : ℂ := (lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I
  have ha_re : a.re = lam := by simp [a]
  have ha_ne : a ≠ 0 := fun h => by have := congrArg Complex.re h; simp [a] at this; linarith
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  rw [fourier_pFunC hc ξ]
  let F : ℝ → ℂ := fun y => (-(2 * a)⁻¹ * (y : ℂ)⁻¹) * Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))
  let F' : ℝ → ℂ := fun y =>
    Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ)) +
      (2 * a * ((y ^ 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))
  have hderiv : ∀ y ∈ Set.Ici c, HasDerivAt F (F' y) y := fun y hy => by
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hc hy).ne'
    have h1 : HasDerivAt (fun x : ℝ => -(2 * a)⁻¹ * (x : ℂ)⁻¹)
        ((2 * a * ((y ^ 2 : ℝ) : ℂ))⁻¹) y := by
      have hinv : HasDerivAt (fun x : ℝ => (x : ℂ)⁻¹) (-((y : ℂ) ^ 2)⁻¹) y := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv hy0).comp_ofReal
      refine (hinv.const_mul (-(2 * a)⁻¹)).congr_deriv ?_
      push_cast; field_simp [ha_ne, hy0]
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-a * ((x ^ 2 : ℝ) : ℂ)))
        (Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ)) * (-a * (2 * (y : ℂ)))) y := by
      have hsq : HasDerivAt (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) (2 * (y : ℂ)) y := by
        have hp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (y : ℂ)) y := by
          simpa using (hasDerivAt_pow 2 (y : ℂ)).comp_ofReal
        exact hp.congr_of_eventuallyEq (Eventually.of_forall fun x => Complex.ofReal_pow x 2)
      exact (hsq.const_mul (-a)).cexp
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [F']
    push_cast
    field_simp [ha_ne, hy0]
    ring
  have hint1 : IntegrableOn (fun y : ℝ => Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))) (Set.Ioi c) := by
    refine (integrable_exp_neg_mul_sq hlam).integrableOn.mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2)))).aestronglyMeasurable
    · filter_upwards with y
      rw [Complex.norm_exp]
      have : (-a * ((y ^ 2 : ℝ) : ℂ)).re = -lam * y ^ 2 := by simp [a, -Complex.ofReal_pow]
      rw [this]
  have hint2 : IntegrableOn
      (fun y : ℝ => (2 * a * ((y ^ 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))) (Set.Ioi c) := by
    have hinv_int : IntegrableOn (fun y : ℝ => (2 * ‖a‖)⁻¹ * (y ^ 2)⁻¹) (Set.Ioi c) :=
      (integrableOn_inv_sq_Ioi hc).const_mul (2 * ‖a‖)⁻¹
    refine hinv_int.mono' ?_ ?_
    · exact (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2))).measurable.inv).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2)))).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg y), Complex.norm_exp]
      have hre : (-a * ((y ^ 2 : ℝ) : ℂ)).re = -lam * y ^ 2 := by simp [a, -Complex.ofReal_pow]
      rw [hre]
      have hexp_le : Real.exp (-lam * y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
      calc (2 * ‖a‖ * y ^ 2)⁻¹ * Real.exp (-lam * y ^ 2)
          ≤ (2 * ‖a‖ * y ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (2 * ‖a‖)⁻¹ * (y ^ 2)⁻¹ := by rw [mul_one, mul_inv]
  have htend : Tendsto F atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ => (2 * ‖a‖ * c)⁻¹ * Real.exp (-lam * y ^ 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop c] with y hy
      dsimp [F]
      rw [norm_mul, norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_ofNat, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (le_trans hc.le hy), Complex.norm_exp]
      have hre : (-a * ((y ^ 2 : ℝ) : ℂ)).re = -lam * y ^ 2 := by simp [a, -Complex.ofReal_pow]
      rw [hre]
      have hinv : (2 * ‖a‖)⁻¹ * y⁻¹ ≤ (2 * ‖a‖ * c)⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    · have h1 : Tendsto (fun y : ℝ => -lam * y ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (2 * ‖a‖ * c)⁻¹
      simpa using h2
  have hI := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2) htend
  rw [integral_add hint1 hint2] at hI
  have hsolve : (∫ y in Set.Ioi c, Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))) =
      -F c - ∫ y in Set.Ioi c, (2 * a * ((y ^ 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ)) := by
    linear_combination hI
  rw [hsolve]
  have hFc : ‖-F c‖ ≤ (2 * c * ‖a‖)⁻¹ := by
    dsimp [F]
    rw [norm_neg, norm_mul, norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_ofNat, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.norm_exp]
    have hre : (-a * ((c ^ 2 : ℝ) : ℂ)).re = -lam * c ^ 2 := by simp [a, -Complex.ofReal_pow]
    rw [hre]
    have hexp_le : Real.exp (-lam * c ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg c])
    calc (2 * ‖a‖)⁻¹ * c⁻¹ * Real.exp (-lam * c ^ 2)
        ≤ (2 * ‖a‖)⁻¹ * c⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (2 * c * ‖a‖)⁻¹ := by rw [mul_one, ← mul_inv]; ring_nf
  have hrem : ‖∫ y in Set.Ioi c, (2 * a * ((y ^ 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))‖ ≤
      (2 * c * ‖a‖)⁻¹ := by
    calc ‖∫ y in Set.Ioi c, (2 * a * ((y ^ 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))‖
        ≤ ∫ y in Set.Ioi c, ‖(2 * a * ((y ^ 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Set.Ioi c, (2 * ‖a‖)⁻¹ * (y ^ 2)⁻¹ := by
          refine setIntegral_mono_on hint2.norm ((integrableOn_inv_sq_Ioi hc).const_mul (2 * ‖a‖)⁻¹)
            measurableSet_Ioi fun y hy => ?_
          rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg y), Complex.norm_exp]
          have hre : (-a * ((y ^ 2 : ℝ) : ℂ)).re = -lam * y ^ 2 := by simp [a, -Complex.ofReal_pow]
          rw [hre]
          have hexp_le : Real.exp (-lam * y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
          calc (2 * ‖a‖ * y ^ 2)⁻¹ * Real.exp (-lam * y ^ 2)
              ≤ (2 * ‖a‖ * y ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = (2 * ‖a‖)⁻¹ * (y ^ 2)⁻¹ := by rw [mul_one, mul_inv]
      _ = (2 * ‖a‖)⁻¹ * c⁻¹ := by rw [integral_const_mul, integral_inv_sq_Ioi hc]
      _ = (2 * c * ‖a‖)⁻¹ := by rw [← mul_inv]; ring_nf
  calc ‖-F c - ∫ y in Set.Ioi c, (2 * a * ((y ^ 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))‖
      ≤ ‖-F c‖ + ‖∫ y in Set.Ioi c, (2 * a * ((y ^ 2 : ℝ) : ℂ))⁻¹ * Complex.exp (-a * ((y ^ 2 : ℝ) : ℂ))‖ :=
        norm_sub_le _ _
    _ ≤ (2 * c * ‖a‖)⁻¹ + (2 * c * ‖a‖)⁻¹ := add_le_add hFc hrem
    _ = (c * ‖a‖)⁻¹ := by field_simp [hc.ne', ha_norm_pos.ne']; ring

lemma fourier_hFunC {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    ∀ n ξ, 𝓕 (hFunC c lam n) ξ = (𝓕 (pFunC c lam) ξ) ^ n * 𝓕 (gFunC lam) ξ := by
  intro n
  induction n with
  | zero => intro ξ; simp [hFunC]
  | succ n ih =>
    intro ξ
    change 𝓕 (convolution (pFunC c lam) (hFunC c lam n) (ContinuousLinearMap.mul ℂ ℂ) volume) ξ = _
    rw [Real.fourier_mul_convolution_eq (integrable_pFunC hc hlam) (integrable_hFunC hc hlam n), ih]
    ring

lemma integrable_inv_norm_sq_add {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun ξ : ℝ => (‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2)⁻¹) := by
  let M : ℝ := max (lam ^ 2)⁻¹ ((2 * Real.pi) ^ 2)⁻¹
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine (integrable_inv_one_add_sq.const_mul M).mono' ?_ ?_
  · exact ((continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).norm.pow 2).measurable.inv.aestronglyMeasurable
  · filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnsq : ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2 =
        lam ^ 2 + (2 * Real.pi * ξ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [hnsq]
    have hlow : M⁻¹ * (1 + ξ ^ 2) ≤ lam ^ 2 + (2 * Real.pi * ξ) ^ 2 := by
      have h1 : M⁻¹ ≤ lam ^ 2 := by
        rw [inv_le_comm₀ hM (by positivity)]
        exact le_max_left _ _
      have h2 : M⁻¹ ≤ (2 * Real.pi) ^ 2 := by
        rw [inv_le_comm₀ hM (by positivity)]
        exact le_max_right _ _
      calc M⁻¹ * (1 + ξ ^ 2) = M⁻¹ + M⁻¹ * ξ ^ 2 := by ring
        _ ≤ lam ^ 2 + (2 * Real.pi) ^ 2 * ξ ^ 2 := by nlinarith [sq_nonneg ξ]
        _ = lam ^ 2 + (2 * Real.pi * ξ) ^ 2 := by ring
    have hpos : 0 < M⁻¹ * (1 + ξ ^ 2) := by positivity
    calc (lam ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹
        ≤ (M⁻¹ * (1 + ξ ^ 2))⁻¹ := inv_anti₀ hpos hlow
      _ = M * (1 + ξ ^ 2)⁻¹ := by rw [mul_inv, inv_inv]

lemma integrable_fourier_hFunC_succ {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (n : ℕ) :
    Integrable (𝓕 (hFunC c lam (n + 1))) := by
  let Z := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
  have hZnn : 0 ≤ Z := (Z_pos c hlam).le
  refine ((integrable_inv_norm_sq_add hlam).const_mul (Z ^ n * c⁻¹)).mono' ?_ ?_
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner (integrable_hFunC hc hlam (n + 1))).aestronglyMeasurable
  · filter_upwards with ξ
    rw [fourier_hFunC hc hlam (n + 1) ξ, fourier_gFunC hlam ξ, norm_mul, norm_pow, norm_inv]
    have h1 := norm_fourier_pFunC_le_inv hc hlam ξ
    have h2 := norm_fourier_pFunC_le_Z hc hlam ξ
    have hpow : ‖𝓕 (pFunC c lam) ξ‖ ^ (n + 1) ≤ Z ^ n * (c * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 n) h1 (norm_nonneg _) (by positivity)
    have hnorm_pos : 0 ≤ ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖⁻¹ := by positivity
    calc ‖𝓕 (pFunC c lam) ξ‖ ^ (n + 1) * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖⁻¹
        ≤ (Z ^ n * (c * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹) *
            ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖⁻¹ :=
          mul_le_mul_of_nonneg_right hpow hnorm_pos
      _ = Z ^ n * c⁻¹ * (‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2)⁻¹ := by
          rw [mul_inv]; ring

noncomputable def Zval (c lam : ℝ) : ℝ :=
  ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)

noncomputable def psi (c lam : ℝ) (ξ : ℝ) : ℂ :=
  ((Zval c lam : ℝ) : ℂ)⁻¹ *
    (Complex.exp ((2 * Real.pi * ξ : ℝ) * Complex.I) * 𝓕 (pFunC c lam) ξ)

lemma norm_psi_le_one {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (ξ : ℝ) :
    ‖psi c lam ξ‖ ≤ 1 := by
  have hZpos : 0 < Zval c lam := Z_pos c hlam
  dsimp [psi]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZpos.le,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc (Zval c lam)⁻¹ * ‖𝓕 (pFunC c lam) ξ‖
      ≤ (Zval c lam)⁻¹ * Zval c lam :=
        mul_le_mul_of_nonneg_left (norm_fourier_pFunC_le_Z hc hlam ξ) (by positivity)
    _ = 1 := inv_mul_cancel₀ hZpos.ne'

lemma norm_psi_le_inv {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (ξ : ℝ) :
    ‖psi c lam ξ‖ ≤ (c * Zval c lam * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ := by
  have hZpos : 0 < Zval c lam := Z_pos c hlam
  dsimp [psi]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZpos.le,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc (Zval c lam)⁻¹ * ‖𝓕 (pFunC c lam) ξ‖
      ≤ (Zval c lam)⁻¹ * (c * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ :=
        mul_le_mul_of_nonneg_left (norm_fourier_pFunC_le_inv hc hlam ξ) (by positivity)
    _ = (c * Zval c lam * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ := by
        rw [← mul_inv]; ring_nf

lemma psi_eq_integral {c lam : ℝ} (hc : 0 < c) (ξ : ℝ) :
    psi c lam ξ =
      ((Zval c lam : ℝ) : ℂ)⁻¹ *
        ∫ y in Set.Ioi c,
          ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) *
            Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I) := by
  dsimp [psi]
  congr 1
  rw [fourier_pFunC hc ξ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma hFun_fourier_inversion {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {n : ℕ} (hn : 0 < n) :
    (hFun c lam n n : ℂ) =
      ((Zval c lam : ℝ) : ℂ) ^ n *
        ∫ ξ : ℝ, psi c lam ξ ^ n / ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hinv := (continuous_hFunC_succ hc hlam m).fourierInv_fourier_eq
    (integrable_hFunC hc hlam (m + 1)) (integrable_fourier_hFunC_succ hc hlam m)
  have hat := congrFun hinv ((m + 1 : ℕ) : ℝ)
  rw [hFunC_eq_ofReal] at hat
  rw [← hat, Real.fourierInv_eq']
  have hZne : ((Zval c lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Z_pos c hlam).ne'
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_hFunC hc hlam (m + 1) ξ, fourier_gFunC hlam ξ]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  dsimp [psi]
  rw [mul_pow, mul_pow, inv_pow, ← Complex.exp_nat_mul]
  have hexp : Complex.exp (↑(2 * Real.pi * (↑(m + 1) * ξ)) * Complex.I) =
      Complex.exp (↑(m + 1) * (↑(2 * Real.pi * ξ) * Complex.I)) := by
    congr 1; push_cast; ring
  rw [hexp, div_eq_mul_inv]
  have hZcancel : ((Zval c lam : ℝ) : ℂ) ^ (m + 1) * (((Zval c lam : ℝ) : ℂ) ^ (m + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hZne)
  calc Complex.exp (↑(m + 1) * (↑(2 * Real.pi * ξ) * Complex.I)) *
        (𝓕 (pFunC c lam) ξ ^ (m + 1) * ((lam : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I)⁻¹)
      = 1 * (Complex.exp (↑(m + 1) * (↑(2 * Real.pi * ξ) * Complex.I)) *
          𝓕 (pFunC c lam) ξ ^ (m + 1) * ((lam : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I)⁻¹) := by ring
    _ = (((Zval c lam : ℝ) : ℂ) ^ (m + 1) * (((Zval c lam : ℝ) : ℂ) ^ (m + 1))⁻¹) *
          (Complex.exp (↑(m + 1) * (↑(2 * Real.pi * ξ) * Complex.I)) *
            𝓕 (pFunC c lam) ξ ^ (m + 1) * ((lam : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I)⁻¹) := by
          rw [hZcancel]
    _ = ((Zval c lam : ℝ) : ℂ) ^ (m + 1) *
          ((((Zval c lam : ℝ) : ℂ) ^ (m + 1))⁻¹ * (Complex.exp (↑(m + 1) * (↑(2 * Real.pi * ξ) * Complex.I)) *
            𝓕 (pFunC c lam) ξ ^ (m + 1)) * ((lam : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I)⁻¹) := by ring

/-! Section 5: Saddle-point asymptotics and main theorem -/

lemma norm_cexp_I_mul_sub_quad_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) -
      (1 + (θ : ℂ) * Complex.I - (((θ ^ 2 : ℝ) : ℂ) / 2))‖ ≤ 4 * |θ| ^ 3 := by
  by_cases hθ : |θ| ≤ 1
  · have hx : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      exact hθ
    have hb := Complex.exp_bound hx (n := 3) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 3, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
        1 + (θ : ℂ) * Complex.I - (((θ ^ 2 : ℝ) : ℂ) / 2) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsum] at hb
    have hnorm : ‖(θ : ℂ) * Complex.I‖ = |θ| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [hnorm] at hb
    have hcoeff : ((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 * 3 : ℕ) : ℝ)⁻¹ ≤ 4 := by
      norm_num [Nat.factorial]
    calc ‖Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I - ↑(θ ^ 2) / 2)‖
        ≤ |θ| ^ 3 * ((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 * 3 : ℕ) : ℝ)⁻¹ := by
          simpa [mul_assoc] using hb
      _ = |θ| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 * 3 : ℕ) : ℝ)⁻¹) := by ring
      _ ≤ |θ| ^ 3 * 4 := mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = 4 * |θ| ^ 3 := by ring
  · have hθ1 : 1 < |θ| := not_le.mp hθ
    have hsq : 1 < |θ| ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ |θ| ^ 3 := by nlinarith
    have h2 : |θ| ≤ |θ| ^ 3 := by nlinarith
    have h3 : |θ| ^ 2 / 2 ≤ |θ| ^ 3 := by nlinarith
    have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have htri : ‖Complex.exp ((θ : ℂ) * Complex.I) -
        (1 + (θ : ℂ) * Complex.I - (((θ ^ 2 : ℝ) : ℂ) / 2))‖ ≤
        ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ +
          ‖(θ : ℂ) * Complex.I‖ + ‖(((θ ^ 2 : ℝ) : ℂ) / 2)‖ := by
      calc ‖Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I - ↑(θ ^ 2) / 2)‖
          ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖1 + (θ : ℂ) * Complex.I - ↑(θ ^ 2) / 2‖ :=
            norm_sub_le _ _
        _ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + (‖1 + (θ : ℂ) * Complex.I‖ + ‖(↑(θ ^ 2) : ℂ) / 2‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ((‖(1 : ℂ)‖ + ‖(θ : ℂ) * Complex.I‖) + ‖(↑(θ ^ 2) : ℂ) / 2‖) := by
            gcongr; exact norm_add_le _ _
        _ = _ := by ring
    have hn1 : ‖(1 : ℂ)‖ = 1 := norm_one
    have hn2 : ‖(θ : ℂ) * Complex.I‖ = |θ| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hn3 : ‖(((θ ^ 2 : ℝ) : ℂ) / 2)‖ = |θ| ^ 2 / 2 := by
      rw [norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg (sq_nonneg θ), sq_abs]
    linarith

lemma psi_taylor_bound {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hsaddle : (∫ y in Set.Ioi c, (y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) = 0) :
    let σsq := (3 - c ^ 2 - 2 * lam * (1 - c ^ 2)) / (2 * lam)
    ∃ K : ℝ, 0 < K ∧ ∀ ξ : ℝ,
      ‖psi c lam ξ - ((1 - 2 * Real.pi ^ 2 * σsq * ξ ^ 2 : ℝ) : ℂ)‖ ≤ K * |ξ| ^ 3 := by
  intro σsq
  let Z : ℝ := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
  have hZpos : 0 < Z := Z_pos c hlam
  obtain ⟨hvar, hσpos⟩ := variance_eq_and_pos hlam hsaddle
  let M3 : ℝ := ∫ y in Set.Ioi c, (y ^ 2 + 1) ^ 3 * Real.exp (-lam * y ^ 2)
  have hM3_int : IntegrableOn (fun y : ℝ => (y ^ 2 + 1) ^ 3 * Real.exp (-lam * y ^ 2)) (Set.Ioi c) := by
    have heq : (fun y : ℝ => (y ^ 2 + 1) ^ 3 * Real.exp (-lam * y ^ 2)) =
        fun y => ((y ^ 6 * Real.exp (-lam * y ^ 2) + 3 * (y ^ 4 * Real.exp (-lam * y ^ 2))) +
          3 * (y ^ 2 * Real.exp (-lam * y ^ 2))) + Real.exp (-lam * y ^ 2) := by ext y; ring
    rw [heq]
    exact ((((integrable_pow_mul_exp_neg_mul_sq 6 hlam).integrableOn).add
      ((integrable_pow_mul_exp_neg_mul_sq 4 hlam).integrableOn.const_mul 3)).add
      ((integrable_pow_mul_exp_neg_mul_sq 2 hlam).integrableOn.const_mul 3)).add
      (integrable_exp_neg_mul_sq hlam).integrableOn
  have hM3_nn : 0 ≤ M3 := setIntegral_nonneg measurableSet_Ioi fun y _ => by positivity
  let K : ℝ := 4 * (2 * Real.pi) ^ 3 * M3 / Z + 1
  have hKpos : 0 < K := by positivity
  refine ⟨K, hKpos, fun ξ => ?_⟩
  rw [psi_eq_integral hc ξ]
  let f : ℝ → ℂ := fun y =>
    ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) *
      Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)
  let q : ℝ → ℂ := fun y =>
    ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) *
      (1 + ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) : ℂ) * Complex.I -
        ((((-(2 * Real.pi * ξ * (y ^ 2 - 1))) ^ 2 : ℝ) : ℂ) / 2))
  have hint_f : IntegrableOn f (Set.Ioi c) := by
    refine (integrable_exp_neg_mul_sq hlam).integrableOn.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_pow 2).sub continuous_const)).neg).mul
          continuous_const))).aestronglyMeasurable
    · filter_upwards with y
      dsimp [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint_0 : IntegrableOn (fun y : ℝ => ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ)) (Set.Ioi c) :=
    (integrable_exp_neg_mul_sq hlam).integrableOn.ofReal
  have hint_1 : IntegrableOn
      (fun y : ℝ => ((Real.exp (-lam * y ^ 2) * (y ^ 2 - 1) : ℝ) : ℂ)) (Set.Ioi c) := by
    have h1 : IntegrableOn (fun y : ℝ => Real.exp (-lam * y ^ 2) * (y ^ 2 - 1)) (Set.Ioi c) := by
      have heq : (fun y : ℝ => Real.exp (-lam * y ^ 2) * (y ^ 2 - 1)) =
          fun y => y ^ 2 * Real.exp (-lam * y ^ 2) - Real.exp (-lam * y ^ 2) := by ext y; ring
      rw [heq]
      exact (integrable_pow_mul_exp_neg_mul_sq 2 hlam).integrableOn.sub
        (integrable_exp_neg_mul_sq hlam).integrableOn
    exact h1.ofReal
  have hint_2 : IntegrableOn
      (fun y : ℝ => ((Real.exp (-lam * y ^ 2) * (y ^ 2 - 1) ^ 2 : ℝ) : ℂ)) (Set.Ioi c) := by
    have h2 : IntegrableOn (fun y : ℝ => Real.exp (-lam * y ^ 2) * (y ^ 2 - 1) ^ 2) (Set.Ioi c) := by
      have heq : (fun y : ℝ => Real.exp (-lam * y ^ 2) * (y ^ 2 - 1) ^ 2) =
          fun y => (y ^ 4 * Real.exp (-lam * y ^ 2) - 2 * (y ^ 2 * Real.exp (-lam * y ^ 2))) +
            Real.exp (-lam * y ^ 2) := by ext y; ring
      rw [heq]
      exact ((integrable_pow_mul_exp_neg_mul_sq 4 hlam).integrableOn.sub
        ((integrable_pow_mul_exp_neg_mul_sq 2 hlam).integrableOn.const_mul 2)).add
        (integrable_exp_neg_mul_sq hlam).integrableOn
    exact h2.ofReal
  have hq_decomp : q = fun y =>
      ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) +
        (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-lam * y ^ 2) * (y ^ 2 - 1) : ℝ) : ℂ) -
        ((2 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) *
          ((Real.exp (-lam * y ^ 2) * (y ^ 2 - 1) ^ 2 : ℝ) : ℂ) := by
    ext y; dsimp [q]; push_cast; ring
  have hint_01 : IntegrableOn
      (fun y : ℝ => ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) +
        (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-lam * y ^ 2) * (y ^ 2 - 1) : ℝ) : ℂ)) (Set.Ioi c) :=
    hint_0.add (hint_1.const_mul _)
  have hint_2m : IntegrableOn
      (fun y : ℝ => ((2 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) *
        ((Real.exp (-lam * y ^ 2) * (y ^ 2 - 1) ^ 2 : ℝ) : ℂ)) (Set.Ioi c) :=
    hint_2.const_mul _
  have hint_q : IntegrableOn q (Set.Ioi c) := by
    rw [hq_decomp]
    exact hint_01.sub hint_2m
  have hq_int : (∫ y in Set.Ioi c, q y) = ((Z * (1 - 2 * Real.pi ^ 2 * σsq * ξ ^ 2) : ℝ) : ℂ) := by
    rw [hq_decomp]
    dsimp only
    rw [integral_sub hint_01 hint_2m, integral_add hint_0 (hint_1.const_mul _),
      integral_const_mul, integral_const_mul]
    have h0c : (∫ a in Set.Ioi c, ((Real.exp (-lam * a ^ 2) : ℝ) : ℂ)) = (Z : ℂ) :=
      integral_ofReal
    have h1c : (∫ a in Set.Ioi c, ((Real.exp (-lam * a ^ 2) * (a ^ 2 - 1) : ℝ) : ℂ)) =
        ((∫ a in Set.Ioi c, Real.exp (-lam * a ^ 2) * (a ^ 2 - 1) : ℝ) : ℂ) :=
      integral_ofReal
    have h2c : (∫ a in Set.Ioi c, ((Real.exp (-lam * a ^ 2) * (a ^ 2 - 1) ^ 2 : ℝ) : ℂ)) =
        ((∫ a in Set.Ioi c, Real.exp (-lam * a ^ 2) * (a ^ 2 - 1) ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [h0c, h1c, h2c]
    have h1z : (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) * (y ^ 2 - 1)) = 0 := by
      simpa [mul_comm] using hsaddle
    have h2z : (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) * (y ^ 2 - 1) ^ 2) = σsq * Z := by
      rw [← hvar]; congr 1; ext y; ring
    rw [h1z, h2z]
    push_cast; ring
  have hdiff : ((Zval c lam : ℂ)⁻¹ * ∫ y in Set.Ioi c, f y) - ((1 - 2 * Real.pi ^ 2 * σsq * ξ ^ 2 : ℝ) : ℂ) =
      (Z : ℂ)⁻¹ * ∫ y in Set.Ioi c, (f y - q y) := by
    change ((Z : ℂ)⁻¹ * ∫ y in Set.Ioi c, f y) - _ = _
    rw [integral_sub hint_f hint_q, hq_int, mul_sub]
    congr 1
    have hZne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hZne, one_mul]
  change ‖((Zval c lam : ℂ)⁻¹ * ∫ y in Set.Ioi c, f y) - ((1 - 2 * Real.pi ^ 2 * σsq * ξ ^ 2 : ℝ) : ℂ)‖ ≤ _
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
  have hint_fq_norm : IntegrableOn (fun y : ℝ => ‖f y - q y‖) (Set.Ioi c) :=
    (hint_f.sub hint_q).norm
  have hpt : ∀ y ∈ Set.Ioi c,
      ‖f y - q y‖ ≤ (4 * (2 * Real.pi) ^ 3 * |ξ| ^ 3) * ((y ^ 2 + 1) ^ 3 * Real.exp (-lam * y ^ 2)) := by
    intro y _
    set θ : ℝ := -(2 * Real.pi * ξ * (y ^ 2 - 1))
    have hfq : f y - q y =
        ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) *
          (Complex.exp ((θ : ℂ) * Complex.I) -
            (1 + (θ : ℂ) * Complex.I - (((θ ^ 2 : ℝ) : ℂ) / 2))) := by
      dsimp [f, q]; rw [← mul_sub]
    rw [hfq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have htb := norm_cexp_I_mul_sub_quad_le θ
    have habs : |θ| ≤ (2 * Real.pi) * |ξ| * (y ^ 2 + 1) := by
      dsimp [θ]
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hy : |y ^ 2 - 1| ≤ y ^ 2 + 1 := by rw [abs_le]; constructor <;> nlinarith
      exact mul_le_mul_of_nonneg_left hy (by positivity)
    have hpow3 : |θ| ^ 3 ≤ (2 * Real.pi) ^ 3 * |ξ| ^ 3 * (y ^ 2 + 1) ^ 3 := by
      calc |θ| ^ 3
          ≤ (2 * Real.pi * |ξ| * (y ^ 2 + 1)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
        _ = (2 * Real.pi) ^ 3 * |ξ| ^ 3 * (y ^ 2 + 1) ^ 3 := by ring
    calc Real.exp (-lam * y ^ 2) *
          ‖Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I - (((θ ^ 2 : ℝ) : ℂ) / 2))‖
        ≤ Real.exp (-lam * y ^ 2) * (4 * |θ| ^ 3) :=
          mul_le_mul_of_nonneg_left htb (Real.exp_pos _).le
      _ ≤ Real.exp (-lam * y ^ 2) * (4 * ((2 * Real.pi) ^ 3 * |ξ| ^ 3 * (y ^ 2 + 1) ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow3 (by norm_num)) (Real.exp_pos _).le
      _ = (4 * (2 * Real.pi) ^ 3 * |ξ| ^ 3) * ((y ^ 2 + 1) ^ 3 * Real.exp (-lam * y ^ 2)) := by ring
  have hbound : ‖∫ y in Set.Ioi c, (f y - q y)‖ ≤ 4 * (2 * Real.pi) ^ 3 * M3 * |ξ| ^ 3 := by
    have h1 : ‖∫ y in Set.Ioi c, (f y - q y)‖ ≤ ∫ y in Set.Ioi c, ‖f y - q y‖ :=
      norm_integral_le_integral_norm _
    have h2 : (∫ y in Set.Ioi c, ‖f y - q y‖) ≤
        ∫ y in Set.Ioi c, (4 * (2 * Real.pi) ^ 3 * |ξ| ^ 3) * ((y ^ 2 + 1) ^ 3 * Real.exp (-lam * y ^ 2)) :=
      setIntegral_mono_on hint_fq_norm (hM3_int.const_mul (4 * (2 * Real.pi) ^ 3 * |ξ| ^ 3))
        measurableSet_Ioi hpt
    have h3 : (∫ y in Set.Ioi c, (4 * (2 * Real.pi) ^ 3 * |ξ| ^ 3) * ((y ^ 2 + 1) ^ 3 * Real.exp (-lam * y ^ 2))) =
        4 * (2 * Real.pi) ^ 3 * M3 * |ξ| ^ 3 := by
      rw [integral_const_mul]; dsimp [M3]; ring
    linarith
  calc Z⁻¹ * ‖∫ y in Set.Ioi c, (f y - q y)‖
      ≤ Z⁻¹ * (4 * (2 * Real.pi) ^ 3 * M3 * |ξ| ^ 3) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hZpos.le)
    _ = (4 * (2 * Real.pi) ^ 3 * M3 / Z) * |ξ| ^ 3 := by ring
    _ ≤ K * |ξ| ^ 3 := by
        dsimp [K]
        nlinarith [pow_nonneg (abs_nonneg ξ) 3]

lemma continuous_psi {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Continuous (psi c lam) := by
  show Continuous (fun ξ : ℝ =>
    ((Zval c lam : ℝ) : ℂ)⁻¹ *
      (Complex.exp ((2 * Real.pi * ξ : ℝ) * Complex.I) * 𝓕 (pFunC c lam) ξ))
  refine continuous_const.mul ((Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).mul ?_)
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner (integrable_pFunC hc hlam)

lemma norm_psi_lt_one {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖psi c lam ξ‖ < 1 := by
  by_cases h0 : psi c lam ξ = 0
  · rw [h0, norm_zero]; norm_num
  let Z : ℝ := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
  have hZpos : 0 < Z := Z_pos c hlam
  let ω : ℂ := (psi c lam ξ)⁻¹ * (‖psi c lam ξ‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
  have hω_psi : (ω * psi c lam ξ).re = ‖psi c lam ξ‖ := by
    have : ω * psi c lam ξ = (‖psi c lam ξ‖ : ℂ) := by
      dsimp [ω]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    rw [this, Complex.ofReal_re]
  let g : ℝ → ℝ := fun y =>
    Real.exp (-lam * y ^ 2) *
      (1 - (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)).re)
  have hg_nn : ∀ y : ℝ, 0 ≤ g y := fun y => by
    dsimp [g]
    have hre : (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)).re ≤ 1 := by
      calc (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)).re
          ≤ ‖ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)‖ :=
            Complex.re_le_norm _
        _ = 1 := by rw [norm_mul, hω_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hg_cont : Continuous g := by
    dsimp [g]
    refine (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
      (continuous_const.sub (Complex.continuous_re.comp (continuous_const.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_pow 2).sub continuous_const)).neg).mul
          continuous_const)))))
  have hg_int : IntegrableOn g (Set.Ioi c) := by
    refine ((integrable_exp_neg_mul_sq hlam).const_mul 2).integrableOn.mono'
      hg_cont.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y)]
    dsimp [g]
    have hre : -1 ≤ (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)).re := by
      have h1 := Complex.abs_re_le_norm (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I))
      have h2 : ‖ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)‖ = 1 := by
        rw [norm_mul, hω_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h2, abs_le] at h1
      exact h1.1
    nlinarith [Real.exp_pos (-lam * y ^ 2)]
  -- Show there exists y0 > c with g y0 > 0
  have hex : ∃ y0 ∈ Set.Ioi c, 0 < g y0 := by
    let y1 : ℝ := c + 1
    have hy1c : c < y1 := by dsimp [y1]; linarith
    have hy1pos : 0 < y1 := by dsimp [y1]; linarith
    let y2 : ℝ := Real.sqrt (y1 ^ 2 + (2 * |ξ|)⁻¹)
    have hstep : 0 < (2 * |ξ|)⁻¹ := by positivity
    have hy2sq : y2 ^ 2 = y1 ^ 2 + (2 * |ξ|)⁻¹ := Real.sq_sqrt (by positivity)
    have hy2gt : y1 < y2 := by
      have hlt : y1 ^ 2 < y1 ^ 2 + (2 * |ξ|)⁻¹ := by linarith
      have := Real.sqrt_lt_sqrt (sq_nonneg y1) hlt
      rwa [Real.sqrt_sq hy1pos.le] at this
    have hy2c : c < y2 := lt_trans hy1c hy2gt
    have hneg : Complex.exp ((-(2 * Real.pi * ξ * (y2 ^ 2 - 1)) : ℝ) * Complex.I) =
        -Complex.exp ((-(2 * Real.pi * ξ * (y1 ^ 2 - 1)) : ℝ) * Complex.I) := by
      have hdiff : -(2 * Real.pi * ξ * (y2 ^ 2 - 1)) =
          -(2 * Real.pi * ξ * (y1 ^ 2 - 1)) + (if 0 < ξ then -Real.pi else Real.pi) := by
        rw [hy2sq]
        split_ifs with hξp
        · rw [abs_of_pos hξp]; field_simp [hξp.ne']; ring
        · have hξn : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξp) hξ
          rw [abs_of_neg hξn]; field_simp [hξn.ne]; ring
      rw [hdiff]
      push_cast
      rw [add_mul, Complex.exp_add]
      split_ifs
      · rw [Complex.ofReal_neg, show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I]; ring
      · rw [Complex.exp_pi_mul_I]; ring
    have hsum_zero :
        (ω * Complex.exp ((-(2 * Real.pi * ξ * (y1 ^ 2 - 1)) : ℝ) * Complex.I)).re +
        (ω * Complex.exp ((-(2 * Real.pi * ξ * (y2 ^ 2 - 1)) : ℝ) * Complex.I)).re = 0 := by
      rw [hneg, mul_neg, Complex.neg_re]; ring
    by_cases h1 : (ω * Complex.exp ((-(2 * Real.pi * ξ * (y1 ^ 2 - 1)) : ℝ) * Complex.I)).re < 1
    · exact ⟨y1, hy1c, mul_pos (Real.exp_pos _) (by linarith)⟩
    · refine ⟨y2, hy2c, mul_pos (Real.exp_pos _) ?_⟩
      linarith
  have hg_pos : 0 < ∫ y in Set.Ioi c, g y := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int]
    obtain ⟨y0, hy0c, hy0pos⟩ := hex
    have hopen : IsOpen ({y : ℝ | 0 < g y} ∩ Set.Ioi c) :=
      (isOpen_lt continuous_const hg_cont).inter isOpen_Ioi
    have hsub : {y : ℝ | 0 < g y} ∩ Set.Ioi c ⊆ Function.support g ∩ Set.Ioi c :=
      fun y ⟨hy1, hy2⟩ => ⟨hy1.ne', hy2⟩
    calc (0 : ENNReal) < volume ({y : ℝ | 0 < g y} ∩ Set.Ioi c) :=
          hopen.measure_pos volume ⟨y0, hy0pos, hy0c⟩
      _ ≤ volume (Function.support g ∩ Set.Ioi c) := measure_mono hsub
  have hint_eq : (∫ y in Set.Ioi c, g y) = Z * (1 - ‖psi c lam ξ‖) := by
    have hpsi_re : ‖psi c lam ξ‖ =
        Z⁻¹ * ∫ y in Set.Ioi c,
          Real.exp (-lam * y ^ 2) *
            (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)).re := by
      rw [← hω_psi, psi_eq_integral hc ξ]
      have hpull : ω * ((Zval c lam : ℂ)⁻¹ * ∫ y in Set.Ioi c,
            ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) *
              Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)) =
          (Z : ℂ)⁻¹ * ∫ y in Set.Ioi c,
            ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) *
              (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)) := by
        change ω * ((Z : ℂ)⁻¹ * _) = _
        rw [← mul_assoc, mul_comm ω (Z : ℂ)⁻¹, mul_assoc, ← integral_const_mul]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
      rw [hpull]
      have hre_mul : ((Z : ℂ)⁻¹ * ∫ y in Set.Ioi c,
            ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) *
              (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I))).re =
          Z⁻¹ * (∫ y in Set.Ioi c,
            ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) *
              (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I))).re := by
        rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      rw [hre_mul]
      congr 1
      have hintC : IntegrableOn
          (fun y : ℝ => ((Real.exp (-lam * y ^ 2) : ℝ) : ℂ) *
            (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I))) (Set.Ioi c) := by
        refine (integrable_exp_neg_mul_sq hlam).integrableOn.mono' ?_ ?_
        · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2)))).mul (continuous_const.mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul ((continuous_pow 2).sub continuous_const)).neg).mul
              continuous_const)))).aestronglyMeasurable
        · filter_upwards with y
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            norm_mul, hω_norm, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hintC]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [Complex.reCLM_apply, Complex.re_ofReal_mul]
    have hg_split : (∫ y in Set.Ioi c, g y) =
        Z - ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) *
          (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)).re := by
      have heq : g = fun y => Real.exp (-lam * y ^ 2) - Real.exp (-lam * y ^ 2) *
          (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)).re := by
        ext y; dsimp [g]; ring
      have hint_r : IntegrableOn (fun y : ℝ => Real.exp (-lam * y ^ 2) *
          (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)).re) (Set.Ioi c) := by
        refine (integrable_exp_neg_mul_sq hlam).integrableOn.mono' ?_ ?_
        · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
            (Complex.continuous_re.comp (continuous_const.mul
              (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                (continuous_const.mul ((continuous_pow 2).sub continuous_const)).neg).mul
                continuous_const))))).aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 := Complex.abs_re_le_norm (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I))
          have h2 : ‖ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)‖ = 1 := by
            rw [norm_mul, hω_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [h2] at h1
          nlinarith [Real.exp_pos (-lam * y ^ 2)]
      rw [heq, integral_sub (integrable_exp_neg_mul_sq hlam).integrableOn hint_r]
    rw [hg_split, hpsi_re]
    set J := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2) *
      (ω * Complex.exp ((-(2 * Real.pi * ξ * (y ^ 2 - 1)) : ℝ) * Complex.I)).re
    have hZcancel : Z * (Z⁻¹ * J) = J := by rw [← mul_assoc, mul_inv_cancel₀ hZpos.ne', one_mul]
    linarith
  rw [hint_eq] at hg_pos
  have h1m : 0 < 1 - ‖psi c lam ξ‖ := pos_of_mul_pos_right hg_pos hZpos.le
  linarith

lemma exists_rho_lt_one {c lam δ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ ξ : ℝ, δ ≤ |ξ| → ‖psi c lam ξ‖ ≤ ρ := by
  let Z : ℝ := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
  have hZpos : 0 < Z := Z_pos c hlam
  let R : ℝ := max (δ + 1) (2 / (c * Z * (2 * Real.pi)) + 1)
  have hRδ : δ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRpos : 0 < R := lt_trans hδ hRδ
  have hRbound : (c * Z * (2 * Real.pi * R))⁻¹ ≤ 1 / 2 := by
    have h1 : 2 / (c * Z * (2 * Real.pi)) ≤ R :=
      le_trans (by linarith) (le_max_right _ _)
    have hpos : 0 < c * Z * (2 * Real.pi) := by positivity
    rw [div_le_iff₀ hpos] at h1
    have h2 : (2 : ℝ) ≤ c * Z * (2 * Real.pi * R) := by linarith
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
    linarith
  let Kset : Set ℝ := Set.Icc (-R) (-δ) ∪ Set.Icc δ R
  have hKcomp : IsCompact Kset := isCompact_Icc.union isCompact_Icc
  have hKne : Kset.Nonempty := ⟨δ, Or.inr ⟨le_rfl, hRδ.le⟩⟩
  have hcont : ContinuousOn (fun ξ => ‖psi c lam ξ‖) Kset :=
    (continuous_psi hc hlam).norm.continuousOn
  obtain ⟨ξ0, hξ0mem, hξ0max⟩ := hKcomp.exists_isMaxOn hKne hcont
  have hξ0ne : ξ0 ≠ 0 := by
    rcases hξ0mem with h1 | h2
    · linarith [h1.2]
    · linarith [h2.1]
  have hρ0lt : ‖psi c lam ξ0‖ < 1 := norm_psi_lt_one hc hlam hξ0ne
  refine ⟨max ‖psi c lam ξ0‖ (1 / 2), le_trans (by norm_num) (le_max_right _ _),
    max_lt hρ0lt (by norm_num), fun ξ hξ => ?_⟩
  by_cases hleR : |ξ| ≤ R
  · have hmem : ξ ∈ Kset := by
      rcases le_or_gt 0 ξ with hpos | hneg
      · rw [abs_of_nonneg hpos] at hξ hleR
        exact Or.inr ⟨hξ, hleR⟩
      · rw [abs_of_neg hneg] at hξ hleR
        exact Or.inl ⟨by linarith, by linarith⟩
    exact le_trans (hξ0max hmem) (le_max_left _ _)
  · have hgtR : R < |ξ| := not_le.mp hleR
    have hnorm_a : 2 * Real.pi * R ≤ ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ := by
      have him : |((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I).im| ≤
          ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ := Complex.abs_im_le_norm _
      have him_eq : ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I).im = 2 * Real.pi * ξ := by simp
      rw [him_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at him
      nlinarith [Real.pi_pos]
    have hpsi_le : ‖psi c lam ξ‖ ≤ (c * Z * (2 * Real.pi * R))⁻¹ := by
      have h1 : ‖psi c lam ξ‖ ≤ (c * Z * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ :=
        norm_psi_le_inv hc hlam ξ
      have h2 : (c * Z * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ ≤
          (c * Z * (2 * Real.pi * R))⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm_a (by positivity))
      exact le_trans h1 h2
    exact le_trans (le_trans hpsi_le hRbound) (le_max_right _ _)

lemma tendsto_sqrt_mul_fourier_integral {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hsaddle : (∫ y in Set.Ioi c, (y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) = 0) :
    let σsq := (3 - c ^ 2 - 2 * lam * (1 - c ^ 2)) / (2 * lam)
    Tendsto
      (fun n : ℕ =>
        ((Real.sqrt n : ℝ) : ℂ) *
          ∫ ξ : ℝ, psi c lam ξ ^ n / ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I))
      atTop (nhds (((lam * Real.sqrt (2 * Real.pi * σsq))⁻¹ : ℝ) : ℂ)) := by
  intro σsq
  let Z : ℝ := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
  have hZpos : 0 < Z := Z_pos c hlam
  obtain ⟨hvar, hσpos⟩ := variance_eq_and_pos hlam hsaddle
  obtain ⟨K, hKpos, hK⟩ := psi_taylor_bound hc hlam hsaddle
  -- Choose delta > 0
  let δ : ℝ := min (1 / (2 * Real.pi * Real.sqrt σsq + 1)) (Real.pi ^ 2 * σsq / K)
  have hδpos : 0 < δ := by
    refine lt_min ?_ ?_ <;> positivity
  have hδ1 : 2 * Real.pi ^ 2 * σsq * δ ^ 2 ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * Real.pi * Real.sqrt σsq + 1) := min_le_left _ _
    have h2 : 2 * Real.pi * Real.sqrt σsq * δ ≤ 1 := by
      have hpos : 0 < 2 * Real.pi * Real.sqrt σsq + 1 := by positivity
      rw [le_div_iff₀ hpos] at h1
      nlinarith
    have hsq : (2 * Real.pi * Real.sqrt σsq * δ) ^ 2 ≤ 1 := by nlinarith [show 0 ≤ 2 * Real.pi * Real.sqrt σsq * δ by positivity]
    have hexp : (2 * Real.pi * Real.sqrt σsq * δ) ^ 2 = 4 * Real.pi ^ 2 * σsq * δ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hσpos.le]; ring
    linarith
  have hδ2 : K * δ ≤ Real.pi ^ 2 * σsq := by
    have h1 : δ ≤ Real.pi ^ 2 * σsq / K := min_le_right _ _
    rwa [le_div_iff₀ hKpos, mul_comm] at h1
  -- Local bound on |ξ| ≤ δ
  have hlocal : ∀ ξ : ℝ, |ξ| ≤ δ → ‖psi c lam ξ‖ ≤ Real.exp (-Real.pi ^ 2 * σsq * ξ ^ 2) := by
    intro ξ hξ
    have ht := hK ξ
    have h1m_nn : 0 ≤ 1 - 2 * Real.pi ^ 2 * σsq * ξ ^ 2 := by
      have hsq : ξ ^ 2 ≤ δ ^ 2 := by rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
      nlinarith [Real.pi_pos]
    have htri : ‖psi c lam ξ‖ ≤ (1 - 2 * Real.pi ^ 2 * σsq * ξ ^ 2) + K * |ξ| ^ 3 := by
      have hsub := norm_sub_norm_le (psi c lam ξ) ((1 - 2 * Real.pi ^ 2 * σsq * ξ ^ 2 : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg h1m_nn] at hsub
      linarith
    have hcub : K * |ξ| ^ 3 ≤ Real.pi ^ 2 * σsq * ξ ^ 2 := by
      calc K * |ξ| ^ 3 = (K * |ξ|) * |ξ| ^ 2 := by ring
        _ ≤ (K * δ) * ξ ^ 2 := by
            rw [sq_abs]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ hKpos.le) (sq_nonneg ξ)
        _ ≤ (Real.pi ^ 2 * σsq) * ξ ^ 2 := mul_le_mul_of_nonneg_right hδ2 (sq_nonneg ξ)
        _ = Real.pi ^ 2 * σsq * ξ ^ 2 := by ring
    have hexp := Real.add_one_le_exp (-Real.pi ^ 2 * σsq * ξ ^ 2)
    linarith
  obtain ⟨ρ, hρnn, hρlt, hρbound⟩ := exists_rho_lt_one hc hlam hδpos
  let f : ℕ → ℝ → ℂ := fun n ξ => psi c lam ξ ^ n / ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)
  have hnorm_a_ge : ∀ ξ : ℝ, lam ≤ ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ := fun ξ => by
    have hre : ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I).re = lam := by simp
    calc lam = |((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I).re| := by rw [hre, abs_of_pos hlam]
      _ ≤ ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ := Complex.abs_re_le_norm _
  have hpsi_le_one : ∀ ξ : ℝ, ‖psi c lam ξ‖ ≤ 1 := norm_psi_le_one hc hlam
  have hf_int : ∀ n ≥ 1, Integrable (f n) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    refine ((integrable_inv_norm_sq_add hlam).const_mul (c * Z)⁻¹).mono' ?_ ?_
    · exact (((continuous_psi hc hlam).pow (m + 1)).div
        (continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const))
        (fun ξ h => by
          dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq] at h
          have := hnorm_a_ge ξ; rw [h, norm_zero] at this; linarith)).aestronglyMeasurable
    · filter_upwards with ξ
      dsimp [f]
      rw [norm_div, norm_pow]
      have h1 : ‖psi c lam ξ‖ ^ (m + 1) ≤ (c * Z * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ := by
        rw [pow_succ]
        have hpow : ‖psi c lam ξ‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) (hpsi_le_one ξ)
        have hinv : ‖psi c lam ξ‖ ≤ (c * Z * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ :=
          norm_psi_le_inv hc hlam ξ
        calc ‖psi c lam ξ‖ ^ m * ‖psi c lam ξ‖
            ≤ 1 * (c * Z * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ :=
              mul_le_mul hpow hinv (norm_nonneg _) (by norm_num)
          _ = _ := one_mul _
      have ha_pos : 0 < ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ :=
        lt_of_lt_of_le hlam (hnorm_a_ge ξ)
      calc ‖psi c lam ξ‖ ^ (m + 1) / ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖
          ≤ (c * Z * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ /
              ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ :=
            div_le_div_of_nonneg_right h1 ha_pos.le
        _ = (c * Z)⁻¹ * (‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, mul_assoc, ← sq, ← inv_pow]
  -- Split into inner (Icc (-δ) δ) and outer ((Icc (-δ) δ)ᶜ)
  let inner : ℕ → ℂ := fun n => ((Real.sqrt n : ℝ) : ℂ) * ∫ ξ in Set.Icc (-δ) δ, f n ξ
  let outer : ℕ → ℂ := fun n => ((Real.sqrt n : ℝ) : ℂ) * ∫ ξ in (Set.Icc (-δ) δ)ᶜ, f n ξ
  have hsplit : ∀ᶠ n : ℕ in atTop,
      ((Real.sqrt n : ℝ) : ℂ) * (∫ ξ : ℝ, f n ξ) = inner n + outer n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [inner, outer]
    rw [← mul_add, integral_add_compl measurableSet_Icc (hf_int n hn)]
  -- 1. Inner integral tends to (lam * √(2π σsq))⁻¹
  have hinner : Tendsto inner atTop (nhds (((lam * Real.sqrt (2 * Real.pi * σsq))⁻¹ : ℝ) : ℂ)) := by
    let F : ℕ → ℝ → ℂ := fun n u =>
      if |u| ≤ δ * Real.sqrt n then
        psi c lam (u / Real.sqrt n) ^ n / ((lam : ℂ) + (2 * Real.pi * (u / Real.sqrt n) : ℝ) * Complex.I)
      else 0
    have hinner_eq : ∀ᶠ n : ℕ in atTop, inner n = ∫ u : ℝ, F n u := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
      dsimp [inner]
      rw [← integral_indicator measurableSet_Icc]
      have hch := Measure.integral_comp_mul_left
        (g := Set.indicator (Set.Icc (-δ) δ) (f n)) (Real.sqrt n)⁻¹
      rw [inv_inv, abs_of_pos hsqn, Complex.real_smul] at hch
      rw [← hch]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hmem : (Real.sqrt n)⁻¹ * u ∈ Set.Icc (-δ) δ ↔ |u| ≤ δ * Real.sqrt n := by
        rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos (inv_pos.mpr hsqn),
          inv_mul_le_iff₀ hsqn, mul_comm]
      by_cases hu : |u| ≤ δ * Real.sqrt n
      · dsimp only
        rw [Set.indicator_of_mem (hmem.mpr hu)]
        simp only [F, if_pos hu, f, div_eq_inv_mul]
      · dsimp only
        rw [Set.indicator_of_notMem (fun h => hu (hmem.mp h))]
        simp only [F, if_neg hu]
    -- Apply DCT to F n
    have hlim_F : Tendsto (fun n : ℕ => ∫ u : ℝ, F n u) atTop
        (nhds (∫ u : ℝ, ((Real.exp (-2 * Real.pi ^ 2 * σsq * u ^ 2) : ℝ) : ℂ) / (lam : ℂ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun u => lam⁻¹ * Real.exp (-Real.pi ^ 2 * σsq * u ^ 2)) ?_ ?_ ?_ ?_
      · intro n
        have hcont_fn : Continuous (fun u : ℝ =>
            psi c lam (u / Real.sqrt n) ^ n /
              ((lam : ℂ) + (2 * Real.pi * (u / Real.sqrt n) : ℝ) * Complex.I)) :=
          (((continuous_psi hc hlam).comp (continuous_id.div_const _)).pow n).div
            (continuous_const.add ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.div_const _))).mul continuous_const))
            (fun u h => by have := hnorm_a_ge (u / Real.sqrt n); rw [h, norm_zero] at this; linarith)
        have hset : MeasurableSet {u : ℝ | |u| ≤ δ * Real.sqrt n} :=
          isClosed_le continuous_abs continuous_const |>.measurableSet
        have hF_ind : F n = Set.indicator {u : ℝ | |u| ≤ δ * Real.sqrt n}
            (fun u => psi c lam (u / Real.sqrt n) ^ n /
              ((lam : ℂ) + (2 * Real.pi * (u / Real.sqrt n) : ℝ) * Complex.I)) := by
          ext u; by_cases hu : |u| ≤ δ * Real.sqrt n <;> simp [F, hu]
        rw [hF_ind]
        exact hcont_fn.aestronglyMeasurable.indicator hset
      · have hpos_b : 0 < Real.pi ^ 2 * σsq := by positivity
        simpa [neg_mul] using (integrable_exp_neg_mul_sq hpos_b).const_mul lam⁻¹
      · intro n
        filter_upwards with u
        dsimp [F]
        split_ifs with hu
        · by_cases hn0 : n = 0
          · subst hn0
            simp at hu
            subst hu
            simp [norm_inv, Real.norm_of_nonneg hlam.le]
          · have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
            have hξ : |u / Real.sqrt n| ≤ δ := by
              rw [abs_div, abs_of_pos hsqn, div_le_iff₀ hsqn]
              exact hu
            rw [norm_div, norm_pow]
            have hnum : ‖psi c lam (u / Real.sqrt n)‖ ^ n ≤ Real.exp (-Real.pi ^ 2 * σsq * u ^ 2) := by
              calc ‖psi c lam (u / Real.sqrt n)‖ ^ n
                  ≤ (Real.exp (-Real.pi ^ 2 * σsq * (u / Real.sqrt n) ^ 2)) ^ n :=
                    pow_le_pow_left₀ (norm_nonneg _) (hlocal _ hξ) n
                _ = Real.exp ((n : ℝ) * (-Real.pi ^ 2 * σsq * (u / Real.sqrt n) ^ 2)) := by
                    rw [← Real.exp_nat_mul]
                _ = Real.exp (-Real.pi ^ 2 * σsq * u ^ 2) := by
                    congr 1
                    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
                    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
                    field_simp [hnR]
            have hden := hnorm_a_ge (u / Real.sqrt n)
            calc ‖psi c lam (u / Real.sqrt n)‖ ^ n /
                  ‖(lam : ℂ) + (2 * Real.pi * (u / Real.sqrt n) : ℝ) * Complex.I‖
                ≤ Real.exp (-Real.pi ^ 2 * σsq * u ^ 2) / lam :=
                  div_le_div₀ (Real.exp_pos _).le hnum hlam hden
              _ = lam⁻¹ * Real.exp (-Real.pi ^ 2 * σsq * u ^ 2) := by ring
        · rw [norm_zero]; positivity
      · filter_upwards with u
        -- Show F n u → exp(-2π² σsq u²) / lam
        have hpow_lim : Tendsto (fun n : ℕ => psi c lam (u / Real.sqrt n) ^ n) atTop
            (nhds (Complex.exp ((-(2 * Real.pi ^ 2 * σsq * u ^ 2) : ℝ) : ℂ))) := by
          refine Complex.tendsto_pow_exp_of_isLittleO_sub_add_div
            ((-(2 * Real.pi ^ 2 * σsq * u ^ 2) : ℝ) : ℂ) ?_
          rw [Asymptotics.isLittleO_iff]
          intro ε hε
          have htend0 : Tendsto (fun n : ℕ => K * |u| ^ 3 / Real.sqrt n) atTop (nhds 0) := by
            have h1 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
            have h2 := h1.const_mul (K * |u| ^ 3)
            simpa [div_eq_mul_inv] using h2
          filter_upwards [eventually_ge_atTop 1, htend0.eventually (gt_mem_nhds hε)] with n hn hlt
          have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
          have heq_quad : ((1 : ℂ) + ((-(2 * Real.pi ^ 2 * σsq * u ^ 2) : ℝ) : ℂ) / (n : ℂ)) =
              ((1 - 2 * Real.pi ^ 2 * σsq * (u / Real.sqrt n) ^ 2 : ℝ) : ℂ) := by
            rw [div_pow, Real.sq_sqrt hnR.le]
            push_cast
            field_simp [hnR.ne']
            ring
          rw [heq_quad]
          have ht := hK (u / Real.sqrt n)
          have habs : |u / Real.sqrt n| ^ 3 = |u| ^ 3 / (Real.sqrt n * n) := by
            rw [abs_div, abs_of_pos hsqn, div_pow]
            have h3 : Real.sqrt n ^ 3 = Real.sqrt n * n := by
              rw [pow_succ, Real.sq_sqrt hnR.le, mul_comm]
            rw [h3]
          rw [habs] at ht
          have hnorm_inv : ‖(1 : ℂ) / (n : ℂ)‖ = (n : ℝ)⁻¹ := by
            simp [norm_inv]
          rw [hnorm_inv]
          calc ‖psi c lam (u / Real.sqrt n) - ((1 - 2 * Real.pi ^ 2 * σsq * (u / Real.sqrt n) ^ 2 : ℝ) : ℂ)‖
              ≤ K * (|u| ^ 3 / (Real.sqrt n * n)) := ht
            _ = (K * |u| ^ 3 / Real.sqrt n) * (n : ℝ)⁻¹ := by ring
            _ ≤ ε * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hlt.le (by positivity)
        have hden_lim : Tendsto
            (fun n : ℕ => (lam : ℂ) + (2 * Real.pi * (u / Real.sqrt n) : ℝ) * Complex.I)
            atTop (nhds (lam : ℂ)) := by
          have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * (u / Real.sqrt n)) atTop (nhds 0) := by
            have h0 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
            have h2 := h0.const_mul (2 * Real.pi * u)
            simpa [div_eq_mul_inv, mul_assoc] using h2
          have h2 : Tendsto
              (fun n : ℕ => (lam : ℂ) + ((2 * Real.pi * (u / Real.sqrt n) : ℝ) : ℂ) * Complex.I)
              atTop (nhds ((lam : ℂ) + (0 : ℂ) * Complex.I)) :=
            tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp h1).mul tendsto_const_nhds)
          simpa using h2
        have hquot := hpow_lim.div hden_lim (Complex.ofReal_ne_zero.mpr hlam.ne')
        have hreal_exp : Complex.exp ((-(2 * Real.pi ^ 2 * σsq * u ^ 2) : ℝ) : ℂ) =
            ((Real.exp (-2 * Real.pi ^ 2 * σsq * u ^ 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hreal_exp] at hquot
        have hev_in : ∀ᶠ n : ℕ in atTop, |u| ≤ δ * Real.sqrt n := by
          have ht : Tendsto (fun n : ℕ => δ * Real.sqrt n) atTop atTop :=
            Tendsto.const_mul_atTop hδpos (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
          exact ht.eventually_ge_atTop |u|
        refine hquot.congr' ?_
        filter_upwards [hev_in] with n hu
        simp only [F, if_pos hu, Pi.div_apply]
    have hgauss : (∫ u : ℝ, ((Real.exp (-2 * Real.pi ^ 2 * σsq * u ^ 2) : ℝ) : ℂ) / (lam : ℂ)) =
        (((lam * Real.sqrt (2 * Real.pi * σsq))⁻¹ : ℝ) : ℂ) := by
      have h1 : (fun u : ℝ => ((Real.exp (-2 * Real.pi ^ 2 * σsq * u ^ 2) : ℝ) : ℂ) / (lam : ℂ)) =
          fun u => (((Real.exp (-(2 * Real.pi ^ 2 * σsq) * u ^ 2) / lam : ℝ) : ℂ)) := by
        ext u; push_cast; ring_nf
      rw [h1]
      have h2 : (∫ u : ℝ, ((Real.exp (-(2 * Real.pi ^ 2 * σsq) * u ^ 2) / lam : ℝ) : ℂ)) =
          ((∫ u : ℝ, Real.exp (-(2 * Real.pi ^ 2 * σsq) * u ^ 2) / lam : ℝ) : ℂ) :=
        integral_ofReal
      rw [h2, integral_div, integral_gaussian]
      congr 1
      have hsq : Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σsq)) = (Real.sqrt (2 * Real.pi * σsq))⁻¹ := by
        have hdiv : Real.pi / (2 * Real.pi ^ 2 * σsq) = (2 * Real.pi * σsq)⁻¹ := by
          field_simp [Real.pi_pos.ne', hσpos.ne']
        rw [hdiv, Real.sqrt_inv]
      rw [hsq, div_eq_mul_inv, mul_inv, mul_comm]
    rw [hgauss] at hlim_F
    exact hlim_F.congr' (hinner_eq.mono fun n hn => hn.symm)
  -- 2. Outer integral tends to 0
  have houter : Tendsto outer atTop (nhds 0) := by
    let I0 : ℝ := ∫ ξ : ℝ, (‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2)⁻¹
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => by positivity
    refine squeeze_zero_norm'
      (a := fun n : ℕ => ((c * Z)⁻¹ * I0) * ((n : ℝ) * ρ ^ (n - 1))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      dsimp [outer]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hbound_int : ‖∫ ξ in (Set.Icc (-δ) δ)ᶜ, f (m + 1) ξ‖ ≤ (c * Z)⁻¹ * I0 * ρ ^ m := by
        calc ‖∫ ξ in (Set.Icc (-δ) δ)ᶜ, f (m + 1) ξ‖
            ≤ ∫ ξ in (Set.Icc (-δ) δ)ᶜ, ‖f (m + 1) ξ‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ ξ in (Set.Icc (-δ) δ)ᶜ,
                ((c * Z)⁻¹ * ρ ^ m) * (‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2)⁻¹ := by
              refine setIntegral_mono_on (hf_int (m + 1) (by omega)).integrableOn.norm
                ((integrable_inv_norm_sq_add hlam).integrableOn.const_mul _)
                measurableSet_Icc.compl fun ξ hξ => ?_
              have hδξ : δ ≤ |ξ| := by
                have hnot : ¬ (-δ ≤ ξ ∧ ξ ≤ δ) := hξ
                rw [← abs_le] at hnot
                exact (not_le.mp hnot).le
              dsimp [f]
              rw [norm_div, norm_pow, pow_succ]
              have h1 : ‖psi c lam ξ‖ ^ m ≤ ρ ^ m := pow_le_pow_left₀ (norm_nonneg _) (hρbound ξ hδξ) m
              have h2 : ‖psi c lam ξ‖ ≤ (c * Z * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹ :=
                norm_psi_le_inv hc hlam ξ
              have ha_pos : 0 < ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ :=
                lt_of_lt_of_le hlam (hnorm_a_ge ξ)
              calc ‖psi c lam ξ‖ ^ m * ‖psi c lam ξ‖ /
                    ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖
                  ≤ (ρ ^ m * (c * Z * ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖)⁻¹) /
                      ‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hρnn m)) ha_pos.le
                _ = ((c * Z)⁻¹ * ρ ^ m) * (‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2)⁻¹ := by
                    rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
          _ ≤ ∫ ξ : ℝ,
                ((c * Z)⁻¹ * ρ ^ m) * (‖(lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I‖ ^ 2)⁻¹ := by
              refine setIntegral_le_integral ((integrable_inv_norm_sq_add hlam).const_mul _)
                (Eventually.of_forall fun _ => by positivity)
          _ = (c * Z)⁻¹ * I0 * ρ ^ m := by
              rw [integral_const_mul]; dsimp [I0]; ring
      have hsq_le : Real.sqrt (m + 1 : ℕ) ≤ (m + 1 : ℕ) := by
        have hge1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
        calc Real.sqrt (m + 1 : ℕ) ≤ Real.sqrt ((m + 1 : ℕ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (m + 1 : ℕ) := Real.sqrt_sq (by linarith)
      calc Real.sqrt ↑(m + 1) * ‖∫ ξ in (Set.Icc (-δ) δ)ᶜ, f (m + 1) ξ‖
          ≤ ↑(m + 1) * ((c * Z)⁻¹ * I0 * ρ ^ m) :=
            mul_le_mul hsq_le hbound_int (norm_nonneg _) (by positivity)
        _ = (c * Z)⁻¹ * I0 * (↑(m + 1) * ρ ^ m) := by ring
    · have h1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ρ ^ m) atTop (nhds 0) := by
        have ha := tendsto_self_mul_const_pow_of_lt_one hρnn hρlt
        have hb := tendsto_pow_atTop_nhds_zero_of_lt_one hρnn hρlt
        have hadd := ha.add hb
        rw [add_zero] at hadd
        refine hadd.congr fun m => ?_
        push_cast; ring
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) * ρ ^ (n - 1)) atTop (nhds 0) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        exact h1.congr fun m => by simp
      have h3 := h2.const_mul ((c * Z)⁻¹ * I0)
      simpa using h3
  have hsum := hinner.add houter
  rw [add_zero] at hsum
  exact hsum.congr' (hsplit.mono fun n hn => hn.symm)

theorem main_proof :
    ∀ c : ℝ, 0 < c → c < 1 →
      ∃ lam : ℝ, 0 < lam ∧
        (∀ lam' : ℝ, 0 < lam' →
          ((∫ y in Set.Ioi c, (y ^ 2 - 1) * Real.exp (-lam' * y ^ 2)) = 0 ↔ lam' = lam)) ∧
        (∀ lam' : ℝ, 0 < lam' →
          (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) * Real.exp lam ≤
            (∫ y in Set.Ioi c, Real.exp (-lam' * y ^ 2)) * Real.exp lam') ∧
        let Z := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
        let σsq := (3 - c ^ 2 - 2 * lam * (1 - c ^ 2)) / (2 * lam)
        0 < Z ∧ 0 < σsq ∧
        (∀ n : ℕ, volume (OMA.S_mo_451503_c3.S n c) ≠ ⊤) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            (volume (OMA.S_mo_451503_c3.S n c)).toReal /
              ((Z * Real.exp lam) ^ n /
                (Real.sqrt n ^ n * lam * Real.sqrt (2 * Real.pi * σsq * n))))
          Filter.atTop (nhds 1) := by
  intro c hc0 hc1
  obtain ⟨lam, hlam, huniq, hmin⟩ := saddle_exists_unique hc0 hc1
  have hsaddle : (∫ y in Set.Ioi c, (y ^ 2 - 1) * Real.exp (-lam * y ^ 2)) = 0 :=
    (huniq lam hlam).mpr rfl
  let Z := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
  let σsq := (3 - c ^ 2 - 2 * lam * (1 - c ^ 2)) / (2 * lam)
  have hZpos : 0 < Z := Z_pos c hlam
  obtain ⟨_, hσpos⟩ := variance_eq_and_pos hlam hsaddle
  refine ⟨lam, hlam, huniq, hmin, hZpos, hσpos, fun n => volume_OMA.S_mo_451503_c3.S_ne_top n hc0, ?_⟩
  have hlimC := tendsto_sqrt_mul_fourier_integral hc0 hlam hsaddle
  have hlimR : Tendsto
      (fun n : ℕ =>
        (((Real.sqrt n : ℝ) : ℂ) *
          ∫ ξ : ℝ, psi c lam ξ ^ n / ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)).re)
      atTop (nhds (lam * Real.sqrt (2 * Real.pi * σsq))⁻¹) := by
    have h := (Complex.continuous_re.tendsto _).comp hlimC
    rw [Complex.ofReal_re] at h
    exact h
  have hlim1 : Tendsto
      (fun n : ℕ =>
        (lam * Real.sqrt (2 * Real.pi * σsq)) *
          (((Real.sqrt n : ℝ) : ℂ) *
            ∫ ξ : ℝ, psi c lam ξ ^ n / ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)).re)
      atTop (nhds 1) := by
    have hmul := hlimR.const_mul (lam * Real.sqrt (2 * Real.pi * σsq))
    have hne : lam * Real.sqrt (2 * Real.pi * σsq) ≠ 0 := by positivity
    rwa [mul_inv_cancel₀ hne] at hmul
  refine hlim1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hvol := volume_OMA.S_mo_451503_c3.S_toReal_eq hc0 hlam (by omega : 0 < n)
  have hinv := hFun_fourier_inversion hc0 hlam (by omega : 0 < n)
  have hZne : Z ≠ 0 := hZpos.ne'
  have hre : hFun c lam n n =
      Z ^ n * (∫ ξ : ℝ, psi c lam ξ ^ n / ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)).re := by
    have h0 := congrArg Complex.re hinv
    rw [Complex.ofReal_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at h0
    exact h0
  rw [hvol, hre, Complex.re_ofReal_mul]
  set I := (∫ ξ : ℝ, psi c lam ξ ^ n / ((lam : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)).re
  change lam * Real.sqrt (2 * Real.pi * σsq) * (Real.sqrt ↑n * I) =
    (Real.sqrt ↑n ^ n)⁻¹ * Real.exp (lam * ↑n) * (Z ^ n * I) /
      ((Z * Real.exp lam) ^ n / (Real.sqrt ↑n ^ n * lam * Real.sqrt (2 * Real.pi * σsq * ↑n)))
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_mul : Real.sqrt (2 * Real.pi * σsq * n) = Real.sqrt (2 * Real.pi * σsq) * Real.sqrt n :=
    Real.sqrt_mul (by positivity) (n : ℝ)
  have hexp_n : Real.exp (lam * n) = Real.exp lam ^ n := by
    rw [← Real.exp_nat_mul, mul_comm]
  rw [hsq_mul, hexp_n, mul_pow]
  have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
  have hsq2_ne : Real.sqrt (2 * Real.pi * σsq) ≠ 0 := by positivity
  have hexp_ne : Real.exp lam ^ n ≠ 0 := pow_ne_zero n (Real.exp_pos lam).ne'
  field_simp [hZne, hlam.ne', hsqn_ne, hsq2_ne, hexp_ne]

end OMA.P_mo_451503_c3


theorem OMA.solution : type_of% @OMA.S_mo_451503_c3.main :=
  OMA.P_mo_451503_c3.main_proof
