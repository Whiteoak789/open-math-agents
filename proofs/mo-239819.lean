import OMAStatements.S_mo_239819
import Mathlib.Analysis.Calculus.SmoothSeries

section
open OMA.S_mo_239819 MeasureTheory Set

noncomputable abbrev A := besselI0
noncomputable abbrev B := besselI1
noncomputable abbrev a (x : ℝ) (k : ℕ) := (x ^ 2 / 4) ^ k / (k.factorial : ℝ) ^ 2
noncomputable abbrev c (x : ℝ) (k : ℕ) := a x k / (2 * (k + 1))
noncomputable abbrev integrand (n x : ℝ) := Real.exp (-x) * A (x / n) ^ (n - 1) * B (x / n)

lemma a0 (x : ℝ) (k : ℕ) : 0 ≤ a x k := by
  unfold a
  positivity

lemma c0 (x : ℝ) (k : ℕ) : 0 ≤ c x k := div_nonneg (a0 x k) (by positivity)

lemma c_le (x : ℝ) (k : ℕ) : c x k ≤ a x k :=
  div_le_self (a0 x k) (by linarith [k.cast_nonneg (α := ℝ)])

lemma sa (x : ℝ) : Summable (a x) :=
  (Real.summable_pow_div_factorial _).of_nonneg_of_le (a0 x) fun k =>
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_self_pow₀ (mod_cast k.factorial_pos) two_ne_zero)

lemma sc (x : ℝ) : Summable (c x) := (sa x).of_nonneg_of_le (c0 x) (c_le x)

lemma am {x T : ℝ} (h : |x| ≤ T) (k : ℕ) : a x k ≤ a T k := by
  unfold a
  rw [← sq_abs x]
  gcongr

lemma B_eq (x : ℝ) : B x = x * ∑' k, c x k := by
  unfold B besselI1
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold c a
  rw [Nat.factorial_succ]
  push_cast
  field_simp

lemma seriesD {g g' : ℕ → ℝ → ℝ} {u : ℝ → ℕ → ℝ}
    (hs : ∀ x, Summable fun k => g k x) (hu : ∀ T, Summable (u T))
    (hd : ∀ k x, HasDerivAt (g k) (g' k x) x)
    (hb : ∀ k x T, |x| ≤ T → ‖g' k x‖ ≤ u T k) (x : ℝ) :
    HasDerivAt (fun x => ∑' k, g k x) (∑' k, g' k x) x :=
  have hx : x ∈ Ioo (-(|x| + 1)) (|x| + 1) := abs_lt.1 (lt_add_one _)
  hasDerivAt_tsum_of_isPreconnected (hu _) isOpen_Ioo isPreconnected_Ioo (fun k y _ => hd k y)
    (fun k y hy => hb k y _ (abs_lt.2 hy).le) hx (hs x) hx

lemma da (x : ℝ) : HasDerivAt A (B x) x := by
  rw [show A = fun y => 1 + ∑' k, a y (k+1) from
    funext fun y => (sa y).tsum_eq_zero_add.trans (by simp [a]), B_eq, ← tsum_mul_left]
  refine (seriesD (g := fun k x => a x (k+1)) (g' := fun k x => x * c x k) (u := fun T k => T * c T k)
    (fun x => (sa x).comp_injective Nat.succ_injective) (fun T => (sc T).mul_left T)
    (fun k x => ?_) (fun k x T h => ?_) x).const_add 1
  · refine ((((hasDerivAt_pow 2 x).div_const 4).pow (k+1)).div_const _).congr_deriv ?_
    simp [c, a, Nat.factorial_succ]
    field_simp
    ring
  · rw [norm_mul, Real.norm_of_nonneg (c0 x k)]
    exact mul_le_mul h (div_le_div_of_nonneg_right (am h k) (by positivity)) (c0 x k)
      ((abs_nonneg x).trans h)

lemma db (x : ℝ) : HasDerivAt B (A x - ∑' k, c x k) x := by
  rw [funext B_eq]
  simp only [← tsum_mul_left]
  refine (seriesD (g := fun k x => x * c x k) (g' := fun k x => a x k - c x k)
    (fun x => (sc x).mul_left x) sa (fun k x => ?_)
    (fun k x T h => abs_sub_le_of_nonneg_of_le (a0 x k) (am h k) (c0 x k) ((c_le x k).trans (am h k)))
    x).congr_deriv ((sa x).tsum_sub (sc x))
  refine ((hasDerivAt_id x).mul
    (((((hasDerivAt_pow 2 x).div_const 4).pow k).div_const _).div_const _)).congr_deriv ?_
  cases k <;> simp [c, a, pow_succ] <;> field_simp <;> ring

lemma A0 : A 0 = 1 := (tsum_eq_single 0 fun k hk => by simp [hk]).trans (by simp)

lemma B0 : B 0 = 0 := by simp [B_eq]

lemma A_pos (x : ℝ) : 0 < A x := (sa x).tsum_pos (a0 x) 0 (by simp [a])

lemma B_ge {x : ℝ} (hx : 0 ≤ x) : x / 2 ≤ B x := by
  rw [B_eq, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (le_of_eq_of_le (by simp [c, a]) ((sc x).le_tsum 0 fun k _ => c0 x k)) hx

lemma B_pos {x : ℝ} (hx : 0 < x) : 0 < B x := (half_pos hx).trans_le (B_ge hx.le)

lemma mn {f g : ℝ → ℝ} (hd : ∀ x ≥ 0, HasDerivAt f (g x) x) (h : ∀ x > 0, 0 ≤ g x) {t : ℝ}
    (ht : 0 ≤ t) : f 0 ≤ f t :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (HasDerivAt.continuousOn hd)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h x (by simpa using hx)) self_mem_Ici ht ht

lemma hn {t : ℝ} (ht : 0 ≤ t) : 1 ≤ A t ^ 2 - t * B t := by
  have := mn (fun x _ => ((da x).pow 2).sub ((hasDerivAt_id x).mul (db x))) (fun x hx => ?_) ht
  · simpa [A0, B0] using this
  · simp
    nlinarith [B_eq x, mul_nonneg (A_pos x).le (by linarith [B_ge hx.le] : 0 ≤ 2 * B x - x)]

lemma gn {t : ℝ} (ht : 0 < t) : (A t + 1) * B t ≤ t * (A t ^ 2 - B t ^ 2) := by
  by_contra! h
  have d := fun x => ((hasDerivAt_id x).mul (((da x).pow 2).sub ((db x).pow 2))).sub
    (((da x).add_const 1).mul (db x))
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht.le)
    (HasDerivAt.continuousOn fun x _ => d x)
  have hg := (hm (right_mem_Icc.2 ht.le)).trans_lt (sub_neg.2 h)
  have hy0 : 0 < y := hy.1.lt_of_ne' fun e => by simp [e, B0] at hg
  have := hm.localize.hasFDerivWithinAt_nonneg (d y).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc 0 t).segment_subset hy (left_mem_Icc.2 ht.le)))
  have := hn hy0.le
  have := A_pos y
  have := B_pos hy0
  simp [B_eq y] at *
  nlinarith

lemma D_lower {t : ℝ} (ht : 0 ≤ t) : 1 ≤ t * (B t / A t) - Real.log (A t) + (A t)⁻¹ := by
  have := mn (fun x _ => (((hasDerivAt_id x).mul ((db x).div (da x) (A_pos x).ne')).sub
    ((da x).log (A_pos x).ne')).add ((da x).inv (A_pos x).ne')) (fun x hx => ?_) ht
  · simpa [A0, B0] using this
  · have := gn hx
    have := A_pos x
    simp
    rw [B_eq x] at *
    field_simp
    nlinarith

lemma BA {t : ℝ} (ht : 0 < t) : B t < A t :=
  lt_of_pow_lt_pow_left₀ 2 (A_pos t).le (sub_pos.1 (pos_of_mul_pos_right
    ((mul_pos (add_pos (A_pos t) one_pos) (B_pos ht)).trans_le (gn ht)) ht.le))

lemma log_upper {t : ℝ} (ht : 0 ≤ t) : Real.log (A t) ≤ t - Real.log (1 + t) / 2 := by
  have := mn (fun x hx => ((hasDerivAt_id x).sub ((da x).log (A_pos x).ne')).sub
    ((((hasDerivAt_id x).const_add 1).log (by linarith : 0 < 1 + x).ne').div_const 2))
    (fun x hx => ?_) ht
  · simp [A0] at this
    linarith
  · have := A_pos x
    have := BA hx
    have : B x ≤ 2 * x * (A x - B x) :=
      le_of_mul_le_mul_left
        (by nlinarith [gn hx, B_pos hx, mul_nonneg hx.le (sq_nonneg (A x - B x))]) (A_pos x)
    simp
    field_simp
    nlinarith

lemma integrable_work {n : ℝ} (hn : 3 ≤ n) : IntegrableOn (integrand n) (Ioi 0) := by
  have hn' : 0 < n := by linarith
  have cA : Continuous A := Differentiable.continuous fun x => (da x).differentiableAt
  have cB : Continuous B := Differentiable.continuous fun x => (db x).differentiableAt
  have ht := continuous_id.div_const n
  refine ((integrableOn_add_rpow_Ioi_of_lt (a := -n / 2) (m := n) (by linarith) (by linarith)).mul_const
    ((1 / n) ^ (-n / 2))).mono' (Continuous.aestronglyMeasurable
      (((Real.continuous_exp.comp continuous_neg).mul
        ((cA.comp ht).rpow_const fun _ => .inl (A_pos _).ne')).mul (cB.comp ht)))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
  have ht := div_pos hx hn'
  have := A_pos (x / n)
  have := B_pos ht
  rw [← Real.mul_rpow (by positivity) (by positivity), Real.norm_of_nonneg (by positivity),
    show (x + n) * (1 / n) = 1 + x / n by
      field_simp
      ring, Real.rpow_def_of_pos (by positivity)]
  calc integrand n x ≤ Real.exp (-x) * A (x / n) ^ (n - 1) * A (x / n) :=
        mul_le_mul_of_nonneg_left (BA ht).le (by positivity)
    _ = Real.exp (n * Real.log (A (x / n)) - x) := by
        rw [mul_assoc, ← Real.rpow_add_one (A_pos _).ne', sub_add_cancel,
          Real.rpow_def_of_pos (A_pos _), ← Real.exp_add]
        ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left (log_upper ht.le) hn'.le
        rw [mul_sub, mul_div_cancel₀ _ hn'.ne'] at this
        linarith)

lemma point_anti {x u v : ℝ} (hx : 0 < x) (hu : 3 ≤ u) (huv : u < v) :
    v * integrand v x < u * integrand u x := by
  let M := fun t => Real.log (B t) + (x / t - 1) * Real.log (A t) - Real.log t
  have e : ∀ n ≥ 3, n * integrand n x = Real.exp (M (x / n)) * (x * Real.exp (-x)) := by
    intro n hn
    have : 0 < n := by linarith
    have ht := div_pos hx this
    simp only [M, Real.exp_sub, Real.exp_add, Real.exp_log ht, Real.exp_log (B_pos ht),
      div_div_cancel₀ hx.ne', mul_comm (n - 1), ← Real.rpow_def_of_pos (A_pos _), integrand]
    field_simp
  have d := fun t (ht : 0 < t) => (((db t).log (B_pos ht).ne').add
    ((((hasDerivAt_inv ht.ne').const_mul x).sub_const 1).mul ((da t).log (A_pos t).ne'))).sub
    (Real.hasDerivAt_log ht.ne')
  have h : StrictMonoOn M (Ioo 0 x) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
      (HasDerivAt.continuousOn fun t ht => d t ht.1)
      (fun t ht => (d t (interior_subset ht).1).hasDerivWithinAt) (fun t ht => ?_)
    rw [interior_Ioo] at ht
    obtain ⟨ht, htx⟩ := ht
    have hA : 1 < A t := by nlinarith [hn ht.le, mul_pos ht (B_pos ht), A_pos t]
    have := B_pos ht
    have := inv_lt_one_of_one_lt₀ hA
    have := D_lower ht.le
    have : 1 + (A t)⁻¹ + t * (B t / A t) ≤ t * (A t / B t) := by
      have := A_pos t
      field_simp
      nlinarith [gn ht]
    have : 1 < x / t := (one_lt_div ht).2 htx
    refine (mul_pos (inv_pos.2 ht) (?_ :
      0 < t * (A t / B t) - t * (B t / A t) - 2 + x / t * (t * (B t / A t) - Real.log (A t)))).trans_eq ?_
    · nlinarith [mul_pos (sub_pos.2 ‹1 < x / t›) (sub_pos.2 ‹(A t)⁻¹ < 1›), mul_le_mul_of_nonneg_left
        (by linarith : 1 - (A t)⁻¹ ≤ t * (B t / A t) - Real.log (A t)) (div_pos hx ht).le]
    · rw [show ∑' k, c t k = B t / t by simp [B_eq, ht.ne']]
      have := A_pos t
      field_simp
      ring
  have m : ∀ n ≥ 3, x / n ∈ Ioo 0 x := fun n hn =>
    ⟨div_pos hx (by linarith), div_lt_self hx (by linarith)⟩
  have hv : 3 ≤ v := hu.trans huv.le
  rw [e v hv, e u hu]
  exact mul_lt_mul_of_pos_right
    (Real.exp_lt_exp.2 (h (m v hv) (m u hu) (div_lt_div_of_pos_left hx (by linarith) huv)))
    (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_239819.main := by
  intro u hu v hv huv
  have hiu := (integrable_work hu).const_mul u
  have hiv := (integrable_work hv).const_mul v
  have h := fun x (hx : x ∈ Ioi (0 : ℝ)) => sub_pos.2 (point_anti hx hu huv)
  change v * (∫ x in Ioi (0 : ℝ), integrand v x) < u * ∫ x in Ioi (0 : ℝ), integrand u x
  rw [← integral_const_mul, ← integral_const_mul, ← sub_pos, ← integral_sub hiu hiv]
  exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    fun x hx => (h x hx).le) (hiu.sub hiv)).2 (lt_of_lt_of_le (by simp)
      (measure_mono fun x (hx : x ∈ Ioi (0 : ℝ)) => ⟨(h x hx).ne', hx⟩))
end
