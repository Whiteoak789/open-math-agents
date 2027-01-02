import OMAStatements.S_mo_140151

-- Problem: Conjectured bound on Kummer's function (confluent hypergeometric function)
-- Upstream: formal-conjectures statements/mo-140151.lean:0 (declaration OMA.S_mo_140151.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.KummerBound

open Finset OMA.S_mo_140151 MeasureTheory Set Filter

noncomputable def coeff (c b : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval c / (ascPochhammer ℝ n).eval b

lemma coeff_zero (c b : ℝ) : coeff c b 0 = 1 := by
  simp [coeff]

lemma coeff_succ (c b : ℝ) (n : ℕ) :
    coeff c b (n + 1) = coeff c b n * ((c + n) / (b + n)) := by
  simp only [coeff, ascPochhammer_succ_eval]
  exact mul_div_mul_comm ..

lemma pochhammer_succ_left (c : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval c = c * (ascPochhammer ℝ n).eval (c + 1) := by
  simp [ascPochhammer_succ_left]

lemma coeff_succ_left (c b : ℝ) (n : ℕ) :
    coeff c b (n + 1) = (c / b) * coeff (c + 1) (b + 1) n := by
  simp only [coeff, pochhammer_succ_left]
  exact mul_div_mul_comm ..

lemma coeff_shift_den (c b : ℝ) (hb : 0 < b) (n : ℕ) :
    coeff c (b + 1) n = coeff c b n * (b / (b + n)) := by
  have he := (pochhammer_succ_left b n).symm.trans (ascPochhammer_succ_eval n b)
  rw [coeff, coeff, eq_div_of_mul_eq hb.ne' ((mul_comm ..).trans he), div_div_eq_mul_div,
    mul_div_mul_comm]

lemma coeff_pos (c b : ℝ) (hc : 0 < c) (hb : 0 < b) (n : ℕ) : 0 < coeff c b n :=
  div_pos (ascPochhammer_pos _ _ hc) (ascPochhammer_pos _ _ hb)

noncomputable def binomialConvolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * (f ij.1 * g ij.2)

lemma binomialConvolution_succ (f g : ℕ → ℝ) (n : ℕ) :
    binomialConvolution f g (n + 1) =
      ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
        (f ij.1 * g (ij.2 + 1) + f (ij.1 + 1) * g ij.2) := by
  unfold binomialConvolution
  rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j ↦ f i * g j) n, ← sum_add_distrib]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [← Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm, mul_add]

-- The coefficients of the product with the exponential satisfy the Kummer transformation.
lemma binomial_transform (c b : ℝ) (hb : 0 < b) (n : ℕ) :
    binomialConvolution (fun k ↦ (-1 : ℝ)^k * coeff c b k) (fun _ ↦ 1) n =
      coeff (b - c) b n := by
  induction n generalizing c b with
  | zero => simp [binomialConvolution, coeff_zero]
  | succ n ih =>
    rw [binomialConvolution_succ]
    calc
      _ = binomialConvolution (fun k ↦ (-1 : ℝ)^k * coeff c b k) (fun _ ↦ 1) n -
          (c / b) * binomialConvolution
            (fun k ↦ (-1 : ℝ)^k * coeff (c + 1) (b + 1) k) (fun _ ↦ 1) n := by
        simp only [binomialConvolution, mul_one, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun ij _ ↦ ?_
        rw [pow_succ, coeff_succ_left]
        ring
      _ = coeff (b - c) b (n + 1) := by
        rw [ih c b hb, ih (c + 1) (b + 1) (by positivity), add_sub_add_right_eq_sub,
          coeff_shift_den _ _ hb, coeff_succ]
        have hb' : 0 < b + (n : ℝ) := by positivity
        field_simp
        ring

lemma binomial_bound (a b : ℝ) (ha : 0 ≤ a) (hb : a < b) (n : ℕ) :
    binomialConvolution (coeff (b + a) b) (coeff (b - a) b) n ≤ (2 : ℝ)^n := by
  have hb0 : 0 < b := ha.trans_lt hb
  let f := coeff (b + a) b
  let g := coeff (b - a) b
  have hf (i : ℕ) : 0 < f i := coeff_pos _ _ (by linarith) hb0 _
  have hg (i : ℕ) : 0 < g i := coeff_pos _ _ (by linarith) hb0 _
  have hf_succ (i : ℕ) : f (i + 1) = f i * (1 + a / (b + i)) := by
    have hi : 0 < b + (i : ℝ) := by positivity
    rw [one_add_div hi.ne', add_right_comm b]
    exact coeff_succ ..
  have hg_succ (i : ℕ) : g (i + 1) = g i * (1 - a / (b + i)) := by
    have hi : 0 < b + (i : ℝ) := by positivity
    rw [one_sub_div hi.ne', ← sub_add_eq_add_sub]
    exact coeff_succ ..
  have hm : Monotone f := monotone_nat_of_le_succ fun i ↦ by
    rw [hf_succ]
    exact le_mul_of_one_le_right (hf i).le (le_add_of_nonneg_right (by positivity))
  have hn : Antitone g := antitone_nat_of_succ_le fun i ↦ by
    rw [hg_succ]
    exact mul_le_of_le_one_right (hg i).le (sub_le_self _ (by positivity))
  -- Pair the change at (i, j) with the change at (j, i).
  let correction (i j : ℕ) : ℝ := f i * g j * a * ((b + i)⁻¹ - (b + j)⁻¹)
  have hpair (i j : ℕ) : correction i j + correction j i ≤ 0 := by
    wlog h : i ≤ j generalizing i j
    · rw [add_comm]
      exact this j i (le_of_not_ge h)
    have h₁ : f i * g j ≤ f j * g i := mul_le_mul (hm h) (hn h) (hg j).le (hf j).le
    have h₂ : (b + (j : ℝ))⁻¹ ≤ (b + (i : ℝ))⁻¹ := by gcongr
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) ha)
      (sub_nonneg.mpr h₂)
    dsimp [correction]
    linear_combination this
  change binomialConvolution f g n ≤ _
  induction n with
  | zero => simp [binomialConvolution, f, g, coeff_zero]
  | succ n ih =>
    have hswap : (∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * correction ij.2 ij.1) =
        ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * correction ij.1 ij.2 := by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      exact sum_congr rfl fun ij hij ↦ congrArg (fun k : ℕ ↦ (k : ℝ) * _)
        (Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm).symm
    have hnonpos : (∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * correction ij.1 ij.2) ≤ 0 := by
      have h := sum_nonpos (s := antidiagonal n) fun ij _ ↦
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (n.choose ij.1)) (hpair ij.1 ij.2)
      simp only [mul_add, sum_add_distrib, hswap] at h
      linarith
    have hstep : binomialConvolution f g (n + 1) = 2 * binomialConvolution f g n +
        ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * correction ij.1 ij.2 := by
      rw [binomialConvolution_succ]
      simp only [binomialConvolution, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun ij _ ↦ ?_
      rw [hf_succ, hg_succ]
      dsimp [correction]
      ring
    rw [hstep, pow_succ]
    linarith

noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

noncomputable def weightedTerm (f : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ := f n * expTerm x n

lemma exp_series (x : ℝ) : HasSum (expTerm x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma hyp_sum (c b x : ℝ) : hyp1F1 c b x = ∑' n, weightedTerm (coeff c b) x n := by
  simp only [hyp1F1, weightedTerm, coeff, expTerm, mul_div_assoc]

lemma weighted_summable (c b x : ℝ) :
    Summable fun n ↦ ‖weightedTerm (coeff c b) x n‖ := by
  have h := (tendsto_add_mul_div_add_mul_atTop_nhds c b 1 one_ne_zero).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul x)
  refine summable_of_ratio_norm_eventually_le (r := 2⁻¹) (by norm_num) ?_
  filter_upwards [h.norm.eventually_le_const (u := 2⁻¹) (by norm_num)] with n hn
  have e : weightedTerm (coeff c b) x (n + 1) =
      weightedTerm (coeff c b) x n * ((c + 1 * n) / (b + 1 * n) * (x * (1 / (n + 1)))) := by
    rw [weightedTerm, weightedTerm, coeff_succ, expTerm, expTerm, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, one_mul]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [norm_norm, norm_norm, e, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

lemma expTerm_mul (x : ℝ) {i j n : ℕ} (h : i + j = n) :
    expTerm x i * expTerm x j = (n.choose i : ℝ) * expTerm x n := by
  subst h
  simp only [expTerm, Nat.cast_add_choose, pow_add]
  field_simp

lemma cauchy_product (f g : ℕ → ℝ) (x : ℝ)
    (hf : Summable fun n ↦ ‖weightedTerm f x n‖)
    (hg : Summable fun n ↦ ‖weightedTerm g x n‖) :
    HasSum (weightedTerm (binomialConvolution f g) x)
      ((∑' n, weightedTerm f x n) * ∑' n, weightedTerm g x n) := by
  have e : (fun n ↦ ∑ ij ∈ antidiagonal n, weightedTerm f x ij.1 * weightedTerm g x ij.2) =
      weightedTerm (binomialConvolution f g) x := funext fun n ↦ by
    simp only [weightedTerm, binomialConvolution, sum_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    rw [mul_mul_mul_comm, expTerm_mul x (mem_antidiagonal.mp hij)]
    ring
  rw [← e, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm.hasSum

lemma kummer_transform (c b x : ℝ) (hb : 0 < b) :
    hyp1F1 c b (-x) * Real.exp x = hyp1F1 (b - c) b x := by
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ)^n * coeff c b n
  have hf : weightedTerm f x = weightedTerm (coeff c b) (-x) := funext fun n ↦ by
    simp only [f, weightedTerm, expTerm, neg_pow x]
    ring
  have h1 : weightedTerm (fun _ ↦ 1) x = expTerm x := funext fun n ↦ one_mul _
  rw [hyp_sum, hyp_sum, ← (exp_series x).tsum_eq, ← hf, ← h1,
    ← (cauchy_product f (fun _ ↦ 1) x (hf ▸ weighted_summable ..)
      (h1 ▸ (exp_series x).summable.norm)).tsum_eq]
  exact tsum_congr fun n ↦ congrArg (· * _) (binomial_transform c b hb n)

lemma positive_product (a b x : ℝ) (ha : 0 ≤ a) (hb : a < b) (hx : 0 ≤ x) :
    hyp1F1 (b + a) b x * hyp1F1 (b - a) b x ≤ Real.exp (2 * x) := by
  rw [hyp_sum, hyp_sum]
  refine hasSum_le (fun n ↦ ?_) (cauchy_product _ _ _ (weighted_summable ..) (weighted_summable ..))
    (exp_series (2 * x))
  refine (mul_le_mul_of_nonneg_right (binomial_bound a b ha hb n) ?_).trans_eq ?_
  · unfold expTerm; positivity
  · simp only [expTerm, mul_pow, mul_div_assoc]

-- Expand the exponential and integrate against the power weight.
lemma gamma_hasSum (a z : ℝ) (ha : 0 < a) (hz : 0 < z) :
    HasSum (fun n ↦ ∫ t in (0 : ℝ)..z, expTerm (-t) n * t ^ (a - 1)) (lowerGamma a z) := by
  unfold lowerGamma
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t ↦ expTerm z n * t ^ (a - 1)) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
  · unfold expTerm; fun_prop
  · refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hz.le] at ht
    have ht0 : 0 < t := ht.1
    rw [expTerm, expTerm, norm_mul, norm_div, norm_pow, norm_neg, Real.norm_natCast,
      Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    gcongr
    exact ht.2
  · exact Eventually.of_forall fun t _ ↦ ((exp_series z).mul_right (t ^ (a - 1))).summable
  · simp only [tsum_mul_right, (exp_series z).tsum_eq]
    exact (intervalIntegral.intervalIntegrable_rpow' (show -1 < a - 1 by linarith)).const_mul _
  · exact Eventually.of_forall fun t _ ↦ by
      simpa only [mul_comm (Real.exp (-t))] using (exp_series (-t)).mul_right (t ^ (a - 1))

lemma gamma_moment (a z : ℝ) (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    (∫ t in (0 : ℝ)..z, expTerm (-t) n * t ^ (a - 1)) =
      ((-1 : ℝ)^n / (n.factorial : ℝ)) * (z ^ (a + (n : ℝ)) / (a + n)) := by
  have han : 0 < a + (n : ℝ) := by positivity
  rw [intervalIntegral.integral_congr_ae (g := fun t ↦ (-1)^n / (n.factorial : ℝ) * t ^ (a + n - 1)),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (show -1 < a + n - 1 by linarith)), sub_add_cancel,
    Real.zero_rpow han.ne', sub_zero]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [uIoc_of_le hz.le] at ht
  rw [add_sub_right_comm, Real.rpow_add_natCast ht.1.ne', expTerm, neg_pow]
  ring

lemma coeff_gamma (a : ℝ) (ha : 0 < a) (n : ℕ) : coeff a (1 + a) n = a / (a + n) := by
  rw [add_comm, coeff_shift_den a a ha,
    show coeff a a n = 1 from div_self (ascPochhammer_pos n a ha).ne', one_mul]

lemma gamma_hyp (a z : ℝ) (ha : 0 < a) (hz : 0 < z) :
    a * z ^ (-a) * lowerGamma a z = hyp1F1 a (1 + a) (-z) := by
  rw [hyp_sum]
  refine (((gamma_hasSum a z ha hz).mul_left (a * z ^ (-a))).congr_fun fun n ↦ ?_).tsum_eq.symm
  rw [weightedTerm, coeff_gamma a ha, gamma_moment a z ha hz, Real.rpow_add hz a (n : ℝ),
    Real.rpow_natCast, Real.rpow_neg hz.le, expTerm, neg_pow]
  have hza : 0 < z ^ a := Real.rpow_pos_of_pos hz _
  have han : 0 < a + (n : ℝ) := by positivity
  field_simp

end OMA.KummerBound

open OMA.S_mo_140151 OMA.KummerBound in
theorem OMA.solution : type_of% @OMA.S_mo_140151.main := by
  intro a z ha hz
  rcases hz.eq_or_lt with rfl | hz
  · simp [lowerGamma]
  rw [gamma_hyp a z ha hz]
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (2 * z))
  have h : 0 < 1 + a := by positivity
  rw [one_mul, two_mul z, Real.exp_add, mul_mul_mul_comm, kummer_transform _ _ _ h,
    kummer_transform _ _ _ h, ← Real.exp_add, ← two_mul, sub_neg_eq_add]
  exact positive_product a _ z ha.le (by linarith) hz.le
