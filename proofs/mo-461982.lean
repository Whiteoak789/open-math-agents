import OMAStatements.S_mo_461982

open Real Set MeasureTheory Filter OMA.S_mo_461982
open scoped Topology

private lemma logmoment :
    (∫ t in Ioi (0:ℝ), exp (-t)*log t) = -eulerMascheroniConstant := by
  have h := (Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)).congr_of_eventuallyEq
    (((Complex.continuous_re.tendsto 1).eventually_const_lt (u := 0) (by simp)).mono
      fun _ => Complex.Gamma_eq_integral)
  exact Complex.ofReal_injective <| by
    simpa [← integral_complex_ofReal,mul_comm] using h.unique Complex.hasDerivAt_Gamma_one

private lemma moment : (∫ t in Ioi (0:ℝ), exp (-t)*t) = 1 := by
  rw [← Real.Gamma_two,Real.Gamma_eq_integral two_pos]
  norm_num

private lemma logint : IntegrableOn (fun t : ℝ => exp (-t)*log t) (Ioi 0) :=
  .of_integral_ne_zero <| logmoment ▸
    neg_ne_zero.2 (one_half_pos.trans Real.one_half_lt_eulerMascheroniConstant).ne'

private lemma major : IntegrableOn (fun t => exp (-t) * (1+|log t|+t)) (Ioi 0) :=
  (((integrableOn_exp_neg_Ioi 0).add logint.abs).add (integrable_of_integral_eq_one moment)).congr <|
    .of_forall fun t => by simp [abs_mul,mul_add]

private lemma rem_bound {e t : ℝ} (he : 0<e) (he1 : e≤1) (ht : 0<t) :
    ‖remainder e t‖ ≤ exp (-t) * (1+|log t|+t) := by
  have hA := arctan_nonneg.mpr (div_pos he ht).le
  have hratio : t/e * arctan (e/t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((le_tan hA (arctan_lt_pi_div_two _)).trans_eq (tan_arctan _))
      (by positivity : 0 ≤ t/e)).trans_eq (by field_simp)
  have hL : 2*log t ≤ log (t^2+e^2) := by
    simpa [log_pow] using log_le_log (sq_pos_of_pos ht) (le_add_of_nonneg_right (sq_nonneg e))
  have hU : log (t^2+e^2) ≤ 2*t := by
    rw [log_le_iff_le_exp (by positivity),two_mul,exp_add]
    nlinarith [mul_self_le_mul_self (by positivity) (add_one_le_exp t),pow_le_one₀ (n:=2) he.le he1]
  simp only [remainder,norm_eq_abs,abs_mul,abs_exp]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [abs_le]; constructor <;>
    linarith [abs_nonneg (log t),neg_abs_le (log t),mul_nonneg (div_pos ht he).le hA]

private lemma rem_int {e : ℝ} (he : 0<e) (he1 : e≤1) : IntegrableOn (remainder e) (Ioi 0) :=
  major.mono' (by unfold remainder; fun_prop) <|
    (ae_restrict_mem measurableSet_Ioi).mono fun _ => rem_bound he he1

private noncomputable def primitive (e t : ℝ) :=
  exp (-t)*((1+t)*arctan (t/e) - e/2*log (t^2+e^2))

private lemma decomp {e : ℝ} (he : 0<e) (he1 : e≤1) :
    value e = π/2 + e*log e + e*(∫ t in Ioi (0:ℝ), remainder e t) := by
  have h1 := (integrable_of_integral_eq_one moment).const_mul (π/2)
  have h2 := (rem_int he he1).const_mul e
  have kInt : IntegrableOn (fun t => e*exp (-t)/(t^2+e^2)) (Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).const_mul e⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)
    rw [norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [sq_nonneg t]
  have hir (t : ℝ) (ht : 0<t) : arctan (e/t) = π/2 - arctan (t/e) := by
    simpa using arctan_inv_of_pos (div_pos ht he)
  have deriv : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (primitive e) (e*exp (-t)/(t^2+e^2) - (π/2*(exp (-t)*t) + e*remainder e t)) t := by
    intro t ht
    have hd := (hasDerivAt_id t).neg.exp.mul
      ((((hasDerivAt_id t).const_add 1).mul ((hasDerivAt_id t).div_const e).arctan).sub
        ((((hasDerivAt_id t).pow 2).add_const (e^2)).log
          (by positivity : t^2+e^2 ≠ 0) |>.const_mul (e/2)))
    convert! hd using 1
    simp [remainder,hir t ht]
    field_simp
    ring
  have fi : IntegrableOn (primitive e) (Ioi 0) := by
    refine (((integrableOn_exp_neg_Ioi 0).mul_bdd (g := fun t => arctan (t/e)) (c := π/2) (by fun_prop)
      (.of_forall fun _ => abs_le.2 ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩)).add
        (h1.add h2)).congr <| (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    simp [primitive,remainder,hir t ht]
    field_simp
    ring
  have hcont : Continuous (primitive e) := by
    unfold primitive
    fun_prop (disch := intro x; positivity)
  have dInt := kInt.sub (h1.add h2)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
    deriv dInt (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi deriv dInt fi)
  erw [integral_sub kInt (h1.add h2),integral_add h1 h2] at hFTC
  unfold value
  simp [integral_const_mul,moment,primitive,log_pow] at hFTC
  linarith

private lemma rem_lim : Tendsto (fun e => ∫ t in Ioi (0:ℝ), remainder e t) (𝓝[>] 0)
    (𝓝 (∫ t in Ioi (0:ℝ), exp (-t)*(-1-log t))) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => by unfold remainder; fun_prop) ?_ major ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with e he
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ => rem_bound he.1 he.2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0<t)
  have hr := (((hasDerivAt_id (0:ℝ)).div_const t).arctan.tendsto_slope_zero_right).const_mul t
  have hl : ContinuousAt (fun e : ℝ => log (t^2+e^2)/2) 0 := by fun_prop (disch := positivity)
  convert (hr.neg.sub hl.continuousWithinAt).const_mul (exp (-t)) using 2
  · simp [remainder]; ring
  · simp [log_pow,ht.ne']

theorem OMA.solution : type_of% @OMA.S_mo_461982.main := by
  refine ⟨fun e he => ⟨rem_int he.1 he.2,decomp he.1 he.2⟩,?_⟩
  have h : (∫ t in Ioi (0:ℝ), exp (-t)*(-1-log t)) = eulerMascheroniConstant-1 := by
    simp_rw [mul_sub]
    rw [integral_sub ((integrableOn_exp_neg_Ioi 0).mul_const _) logint,integral_mul_const,integral_exp_neg_Ioi_zero,logmoment]
    ring
  rw [← h]
  apply rem_lim.congr'
  filter_upwards [Ioc_mem_nhdsGT one_pos] with e he
  rw [decomp he.1 he.2]
  field_simp [he.1.ne']
  ring
