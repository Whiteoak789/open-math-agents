import OMAStatements.S_mo_371999_c2
import Mathlib

/-!
Expand the kernel and the exponential in power series, integrate term by term with the beta integrals
`∫ (t²-x²)^k x^(2m) dx`, and regroup by `k + m` with the binomial theorem.
-/

namespace KGKernel

open Finset MeasureTheory intervalIntegral OMA.S_mo_371999_c2
open scoped Nat

private lemma beta_rec (t : ℝ) (k m : ℕ) :
    (2 * m + 1 : ℝ) * ∫ x in (-t)..t, (t ^ 2 - x ^ 2) ^ (k + 1) * x ^ (2 * m) =
      2 * (k + 1) * ∫ x in (-t)..t, (t ^ 2 - x ^ 2) ^ k * x ^ (2 * (m + 1)) := by
  have d : ∀ x ∈ Set.uIcc (-t) t, HasDerivAt (fun x : ℝ => (t ^ 2 - x ^ 2) ^ (k + 1) * x ^ (2 * m + 1))
      ((2 * m + 1) * ((t ^ 2 - x ^ 2) ^ (k + 1) * x ^ (2 * m)) -
        2 * (k + 1) * ((t ^ 2 - x ^ 2) ^ k * x ^ (2 * (m + 1)))) x := by
    intro x _
    have a := (((hasDerivAt_pow 2 x).const_sub (t ^ 2)).pow (k + 1)).mul (hasDerivAt_pow (2 * m + 1) x)
    refine a.congr_deriv ?_
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    ring
  have h := integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have e : (t ^ 2 - t ^ 2) ^ (k + 1) * t ^ (2 * m + 1) -
      (t ^ 2 - (-t) ^ 2) ^ (k + 1) * (-t) ^ (2 * m + 1) = 0 := by
    rw [neg_sq, sub_self, zero_pow (Nat.succ_ne_zero k)]; ring
  rw [e] at h
  linarith

private lemma beta (t : ℝ) (k : ℕ) : ∀ m : ℕ,
    ∫ x in (-t)..t, (t ^ 2 - x ^ 2) ^ k * x ^ (2 * m) =
      2 * 4 ^ k * k ! * (2 * m)! * (k + m)! * t ^ (2 * (k + m) + 1) / (m ! * (2 * (k + m) + 1)!) := by
  induction k with
  | zero =>
    intro m
    have h1 : ((2 * m + 1)! : ℝ) = (2 * m + 1) * (2 * m)! := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : (-t) ^ (2 * m + 1) = - t ^ (2 * m + 1) := Odd.neg_pow ⟨m, rfl⟩ t
    simp only [pow_zero, one_mul, integral_pow, zero_add, h2, h1, Nat.factorial_zero]
    have := Nat.factorial_ne_zero m
    have := Nat.factorial_ne_zero (2 * m)
    push_cast
    field_simp
    ring
  | succ k ih =>
    intro m
    have r := beta_rec t k m
    rw [ih (m + 1)] at r
    have h1 : ((2 * (m + 1))! : ℝ) = (2 * (m + 1)) * ((2 * m + 1) * (2 * m)!) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have h2 : ((m + 1)! : ℝ) = (m + 1) * m ! := by rw [Nat.factorial_succ]; push_cast; ring
    have h3 : ((k + 1)! : ℝ) = (k + 1) * k ! := by rw [Nat.factorial_succ]; push_cast; ring
    have e : k + (m + 1) = k + 1 + m := by ring
    rw [e, h1, h2] at r
    rw [h3]
    have p : (2 * m + 1 : ℝ) ≠ 0 := by positivity
    refine mul_left_cancel₀ p (r.trans ?_)
    have := Nat.factorial_ne_zero m
    have := Nat.factorial_ne_zero (2 * (k + 1 + m) + 1)
    have : (m + 1 : ℝ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    ring

private lemma term_bound {t x : ℝ} {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1 / k !)
    (hx : x ∈ Set.Icc (-t) t) (k : ℕ) : ‖c k * (t ^ 2 - x ^ 2) ^ k‖ ≤ (t ^ 2) ^ k / k ! := by
  have h0 : 0 ≤ t ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  calc |c k| * (t ^ 2 - x ^ 2) ^ k ≤ 1 / k ! * (t ^ 2) ^ k := by
        gcongr
        · exact hc k
        · nlinarith [sq_nonneg x]
    _ = _ := by ring

private lemma cos_bound {t x ξ : ℝ} (hx : x ∈ Set.Icc (-t) t) (m : ℕ) :
    ‖(-1) ^ m * (x * ξ) ^ (2 * m) / ((2 * m)! : ℝ)‖ ≤ (t * |ξ|) ^ (2 * m) / ((2 * m)! : ℝ) := by
  have : |x| ≤ t := abs_le.2 hx
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_mul,
    Real.norm_natCast]
  simp only [Real.norm_eq_abs]
  gcongr

private lemma bound_summable (t ξ : ℝ) (ht : 0 < t) : Summable fun p : ℕ × ℕ =>
    (t * |ξ|) ^ (2 * p.1) / ((2 * p.1)! : ℝ) * ((t ^ 2) ^ p.2 / (p.2)!) :=
  (Real.hasSum_cosh (t * |ξ|)).summable.mul_of_nonneg (Real.summable_pow_div_factorial (t ^ 2))
    (fun _ => by positivity) (fun _ => by positivity)

private lemma core (t ξ : ℝ) (ht : 0 < t) (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1 / k !) :
    HasSum (fun p : ℕ × ℕ => (-1) ^ p.1 * ξ ^ (2 * p.1) / ((2 * p.1)! : ℝ) * c p.2 *
      (2 * 4 ^ p.2 * (p.2)! * (2 * p.1)! * (p.2 + p.1)! * t ^ (2 * (p.2 + p.1) + 1) /
        ((p.1)! * (2 * (p.2 + p.1) + 1)!)))
      (∫ x in (-t)..t, Real.cos (x * ξ) * ∑' k, c k * (t ^ 2 - x ^ 2) ^ k) := by
  have sub : ∀ x ∈ Set.uIoc (-t) t, x ∈ Set.Icc (-t) t := fun x hx => by
    rw [Set.uIoc_of_le (by linarith)] at hx; exact Set.Ioc_subset_Icc_self hx
  have pb : ∀ x ∈ Set.Icc (-t) t, ∀ p : ℕ × ℕ,
      ‖(-1) ^ p.1 * (x * ξ) ^ (2 * p.1) / ((2 * p.1)! : ℝ) * (c p.2 * (t ^ 2 - x ^ 2) ^ p.2)‖ ≤
        (t * |ξ|) ^ (2 * p.1) / ((2 * p.1)! : ℝ) * ((t ^ 2) ^ p.2 / (p.2)!) := fun x hx p => by
    rw [norm_mul]
    exact mul_le_mul (cos_bound hx _) (term_bound hc hx _) (norm_nonneg _) (by positivity)
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (a := -t) (b := t)
    (F := fun (p : ℕ × ℕ) x =>
      (-1) ^ p.1 * (x * ξ) ^ (2 * p.1) / ((2 * p.1)! : ℝ) * (c p.2 * (t ^ 2 - x ^ 2) ^ p.2))
    (f := fun x => Real.cos (x * ξ) * ∑' k, c k * (t ^ 2 - x ^ 2) ^ k)
    (fun p _ => (t * |ξ|) ^ (2 * p.1) / ((2 * p.1)! : ℝ) * ((t ^ 2) ^ p.2 / (p.2)!))
    (fun p => Continuous.aestronglyMeasurable (by fun_prop))
    (fun p => Filter.Eventually.of_forall fun x hx => pb x (sub x hx) p)
    (Filter.Eventually.of_forall fun x _ => bound_summable t ξ ht)
    (continuous_const.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun x hx =>
      (Real.hasSum_cos (x * ξ)).mul
        (Summable.of_norm_bounded (Real.summable_pow_div_factorial (t ^ 2))
          (term_bound hc (sub x hx))).hasSum
        (Summable.of_norm_bounded (bound_summable t ξ ht) (pb x (sub x hx))))
  refine h.congr_fun fun p => ?_
  rw [← beta, ← intervalIntegral.integral_const_mul]
  congr 1
  ext x
  rw [mul_pow]; ring

private lemma regroup {f : ℕ × ℕ → ℝ} {a : ℝ} (h : HasSum f a) :
    HasSum (fun n => ∑ p ∈ antidiagonal n, f p) a :=
  (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 h).sigma fun n => (HasAntidiagonal.antidiagonal n).hasSum f

private lemma choose_cast (k m : ℕ) : ((k + m)! : ℝ) = (k + m).choose m * k ! * m ! := by
  exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k m).symm

/-- even kernels: the exponential may be replaced by the cosine -/
private lemma to_cos {t : ℝ} (ξ : ℝ) {g : ℝ → ℝ} (ht : 0 < t) (hg : ContinuousOn g (Set.Icc (-t) t))
    (he : ∀ x, g (-x) = g x) :
    ∫ x in (-t)..t, ((g x : ℝ) : ℂ) * Complex.exp (-(x * ξ * Complex.I)) =
      ((∫ x in (-t)..t, Real.cos (x * ξ) * g x : ℝ) : ℂ) := by
  have hu : Set.uIcc (-t) t = Set.Icc (-t) t := Set.uIcc_of_le (by linarith)
  have i1 : IntervalIntegrable (fun x => Real.cos (x * ξ) * g x) volume (-t) t :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact ContinuousOn.mul (by fun_prop) hg)
  have i2 : IntervalIntegrable (fun x => Real.sin (x * ξ) * g x) volume (-t) t :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact ContinuousOn.mul (by fun_prop) hg)
  have odd : ∫ x in (-t)..t, Real.sin (x * ξ) * g x = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -t) (b := t) (fun x => Real.sin (x * ξ) * g x)
    simp only [he, neg_mul, Real.sin_neg, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  have e : ∀ x : ℝ, ((g x : ℝ) : ℂ) * Complex.exp (-(x * ξ * Complex.I)) =
      ((Real.cos (x * ξ) * g x : ℝ) : ℂ) - ((Real.sin (x * ξ) * g x : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [show -((x : ℂ) * ξ * Complex.I) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp only [e]
  have j1 : IntervalIntegrable (fun x => ((Real.cos (x * ξ) * g x : ℝ) : ℂ)) volume (-t) t :=
    ⟨i1.1.ofReal, i1.2.ofReal⟩
  have j2 : IntervalIntegrable (fun x => ((Real.sin (x * ξ) * g x : ℝ) : ℂ)) volume (-t) t :=
    ⟨i2.1.ofReal, i2.2.ofReal⟩
  rw [intervalIntegral.integral_sub j1 (j2.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, odd]
  simp

private lemma series_cont {t : ℝ} {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1 / k !) :
    ContinuousOn (fun x : ℝ => ∑' k, c k * (t ^ 2 - x ^ 2) ^ k) (Set.Icc (-t) t) :=
  continuousOn_tsum (fun k => by fun_prop) (Real.summable_pow_div_factorial (t ^ 2))
    fun k _ hx => term_bound hc hx k

private noncomputable def c0 (k : ℕ) : ℝ := (-1) ^ k / (2 * 4 ^ k * k ! * k !)
private noncomputable def c1 (k : ℕ) : ℝ := (-1) ^ k / (4 ^ (k + 1) * k ! * (k + 1)!)

private lemma c0_le (k : ℕ) : |c0 k| ≤ 1 / k ! := by
  rw [c0, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_pos k
  have h3 : (1 : ℝ) ≤ 2 * 4 ^ k * k ! := by nlinarith
  nlinarith

private lemma c1_le (k : ℕ) : |c1 k| ≤ 1 / k ! := by
  rw [c1, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1 : (1 : ℝ) ≤ 4 ^ (k + 1) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_pos k
  have h3 : (1 : ℝ) ≤ (k + 1)! := by exact_mod_cast Nat.factorial_pos (k + 1)
  calc (k ! : ℝ) = 1 * k ! * 1 := by ring
    _ ≤ _ := by gcongr

private lemma bessel0 {s : ℝ} (hs : 0 ≤ s) : besselJ 0 √s / 2 = ∑' k, c0 k * s ^ k := by
  rw [besselJ, ← tsum_div_const]
  congr 1; ext k
  simp only [add_zero]
  rw [pow_mul, div_pow, Real.sq_sqrt hs, div_pow, c0]
  norm_num
  field_simp

private lemma bessel1 {s : ℝ} (hs : 0 < s) : besselJ 1 √s / (2 * √s) = ∑' k, c1 k * s ^ k := by
  rw [besselJ, ← tsum_div_const]
  congr 1; ext k
  have := (Real.sqrt_pos.2 hs).ne'
  rw [pow_succ, pow_mul, div_pow, Real.sq_sqrt hs.le, div_pow, c1]
  norm_num
  rw [pow_succ]
  field_simp
  norm_num

private lemma sine (t ξ : ℝ) (ht : 0 < t) :
    ∫ x in (-t)..t, Real.cos (x * ξ) * ∑' k, c0 k * (t ^ 2 - x ^ 2) ^ k =
      Real.sin (t * √(1 + ξ ^ 2)) / √(1 + ξ ^ 2) := by
  have hw : 0 < √(1 + ξ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h := regroup (core t ξ ht c0 c0_le)
  refine h.unique (((Real.hasSum_sin (t * √(1 + ξ ^ 2))).div_const √(1 + ξ ^ 2)).congr_fun fun n => ?_)
  have e : √(1 + ξ ^ 2) ^ (2 * n) = ∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * ξ ^ (2 * p.1) := by
    rw [pow_mul, Real.sq_sqrt (by positivity), add_comm,
      (Commute.all (ξ ^ 2) 1).add_pow', ]
    refine sum_congr rfl fun p _ => ?_
    rw [one_pow, mul_one, nsmul_eq_mul, pow_mul]
  rw [mul_pow, pow_succ √(1 + ξ ^ 2), e]
  have : ∀ S : ℝ, (-1) ^ n * (t ^ (2 * n + 1) * (S * √(1 + ξ ^ 2))) / ((2 * n + 1)! : ℝ) / √(1 + ξ ^ 2)
      = (-1) ^ n * t ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) * S := fun S => by field_simp
  rw [this, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨m, k⟩ := p
  have hn : k + m = n := by rw [add_comm]; exact mem_antidiagonal.1 hp
  subst hn
  simp only [c0]
  rw [choose_cast k m, pow_add (-1 : ℝ)]
  field_simp

private lemma cosine (t ξ : ℝ) (ht : 0 < t) :
    -t * ∫ x in (-t)..t, Real.cos (x * ξ) * ∑' k, c1 k * (t ^ 2 - x ^ 2) ^ k =
      Real.cos (t * √(1 + ξ ^ 2)) - Real.cos (t * ξ) := by
  have h := (regroup (core t ξ ht c1 c1_le)).mul_left (-t)
  have h' := (hasSum_nat_add_iff' 1).2
    ((Real.hasSum_cos (t * √(1 + ξ ^ 2))).sub (Real.hasSum_cos (t * ξ)))
  simp only [range_one, sum_singleton, mul_zero, pow_zero, sub_self, sub_zero] at h'
  refine h.unique (h'.congr_fun fun n => ?_)
  have e : √(1 + ξ ^ 2) ^ (2 * (n + 1)) - ξ ^ (2 * (n + 1)) =
      ∑ p ∈ antidiagonal n, ((n + 1).choose p.1 : ℝ) * ξ ^ (2 * p.1) := by
    rw [pow_mul, Real.sq_sqrt (by positivity), add_comm, add_pow, sum_range_succ,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => ((n + 1).choose i : ℝ) * ξ ^ (2 * i))]
    simp only [Nat.choose_self, one_pow, mul_one, Nat.cast_one, pow_mul, Nat.succ_eq_add_one,
      add_sub_cancel_right]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have : (-1) ^ (n + 1) * (t * √(1 + ξ ^ 2)) ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ) -
      (-1) ^ (n + 1) * (t * ξ) ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ) =
      (-1) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ) *
        (√(1 + ξ ^ 2) ^ (2 * (n + 1)) - ξ ^ (2 * (n + 1))) := by
    rw [mul_pow, mul_pow]; ring
  rw [this, e, mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨m, k⟩ := p
  have hn : k + m = n := by rw [add_comm]; exact mem_antidiagonal.1 hp
  subst hn
  simp only [c1]
  have q := choose_cast (k + 1) m
  rw [show k + 1 + m = k + m + 1 by ring, Nat.factorial_succ] at q
  have q2 : ((2 * (k + m + 1))! : ℝ) = (2 * (k + m + 1)) * (2 * (k + m) + 1)! := by
    rw [show 2 * (k + m + 1) = 2 * (k + m) + 1 + 1 by ring, Nat.factorial_succ]; push_cast; ring
  rw [q2]
  push_cast at q
  have q3 : ((k + m + 1).choose m : ℝ) = (k + m + 1) * (k + m)! / ((k + 1)! * m !) := by
    rw [q]; field_simp
  rw [q3]
  have : (k + m + 1 : ℝ) ≠ 0 := by positivity
  rw [pow_succ (-1 : ℝ), pow_add (-1 : ℝ), pow_succ (4 : ℝ)]
  field_simp
  ring

end KGKernel

open intervalIntegral OMA.S_mo_371999_c2 KGKernel in
theorem OMA.solution : type_of% @OMA.S_mo_371999_c2.main := by
  intro t ξ ht
  have pos : ∀ x ∈ Set.Ioo (-t) t, 0 < t ^ 2 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  constructor
  · rw [← sine t ξ ht, ← to_cos ξ ht (series_cont c0_le) (fun x => by rw [neg_sq])]
    refine integral_congr_Ioo_of_le (by linarith) fun x hx => ?_
    simp only [bessel0 (pos x hx).le]
  · have h := cosine t ξ ht
    have e : ∫ x in (-t)..t, ((-(t * besselJ 1 √(t ^ 2 - x ^ 2) / (2 * √(t ^ 2 - x ^ 2))) : ℝ) : ℂ)
              * Complex.exp (-(x * ξ * Complex.I)) =
        ((-t * ∫ x in (-t)..t, Real.cos (x * ξ) * ∑' k, c1 k * (t ^ 2 - x ^ 2) ^ k : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← to_cos ξ ht (series_cont c1_le) (fun x => by rw [neg_sq]),
        ← intervalIntegral.integral_const_mul]
      refine integral_congr_Ioo_of_le (by linarith) fun x hx => ?_
      rw [← bessel1 (pos x hx), ← mul_assoc]
      congr 1
      push_cast
      ring
    rw [e, h]
    have c : Complex.cos (t * ξ) = (Complex.exp (t * ξ * Complex.I) + Complex.exp (-(t * ξ) * Complex.I)) / 2 := rfl
    push_cast
    rw [c]
    simp only [neg_mul, neg_neg]
    ring
