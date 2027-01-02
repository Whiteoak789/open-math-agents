import OMAStatements.S_mo_371247_c2

open OMA.S_mo_371247_c2
open MeasureTheory

namespace OMA.P_mo_371247_c2

noncomputable def weight (L y x : ℝ) : ℝ :=
  (x - y) * (x - y - L) / 2

theorem weight_hasDerivAt (L y x : ℝ) :
    HasDerivAt (weight L y) (x - y - L / 2) x := by
  have h := (hasDerivAt_id' x).sub (hasDerivAt_const x y)
  have h' : HasDerivAt (weight L y) ((x - y - L + (x - y)) / 2) x := by
    change HasDerivAt (fun z : ℝ => (z - y) * (z - y - L) / 2) _ x
    simpa only [Pi.mul_def, Pi.sub_def, sub_zero, one_mul, mul_one] using
      (h.mul (h.sub (hasDerivAt_const x L))).div_const 2
  rw [show x - y - L / 2 = (x - y - L + (x - y)) / 2 by ring]
  exact h'

end OMA.P_mo_371247_c2

open OMA.P_mo_371247_c2

theorem OMA.solution : type_of% @OMA.S_mo_371247_c2.main := by
  let L : ℝ := 2 * Real.pi
  have hL : 0 < L := mul_pos (by norm_num) Real.pi_pos
  refine ⟨fun x y => (0, -(weight L y x / L)), fun _ _ _ => rfl, ?_⟩
  intro f lam hf hp hlam he y
  let g := weight L y
  let k : ℝ → ℝ := fun x => x - y - L / 2
  let F : ℝ → ℝ := fun x =>
    (k x * deriv f x - g x * deriv (deriv f) x - f x) / (L * lam)
  have h₁ : ContDiff ℝ 1 f := hf.of_le le_top
  have h₂ : ContDiff ℝ 2 f := hf.of_le le_top
  have h₃ : ContDiff ℝ 3 f := hf.of_le le_top
  have hv : ContDiff ℝ 2 (deriv f) := h₃.deriv'
  have hdv := hv.differentiable_deriv_two
  have hu : ContDiff ℝ 1 (deriv f) := h₂.deriv'
  have huv := hu.differentiable (by norm_num)
  have hfv := h₁.differentiable (by norm_num)
  have hperiod : f (y + L) = f y := hp y
  have huperiod : deriv f (y + L) = deriv f y := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun u : ℝ → ℝ => deriv u y) (funext hp)
  have hF (x : ℝ) : HasDerivAt F (g x / L * deriv f x) x := by
    have hk : HasDerivAt k 1 x := by
      simpa only [k, Pi.sub_def, sub_zero] using
        (((hasDerivAt_id' x).sub (hasDerivAt_const x y)).sub
          (hasDerivAt_const x (L / 2)))
    have hg : HasDerivAt g (k x) x := weight_hasDerivAt L y x
    have hdf := (hfv x).hasDerivAt
    have hdu := (huv x).hasDerivAt
    have hs : deriv (deriv (deriv f)) x = -(lam * deriv f x) := by
      have hx := he x
      unfold laplace at hx
      linarith
    have h := (((hk.mul hdu).sub (hg.mul (hdv x).hasDerivAt)).sub hdf).div_const (L * lam)
    have heq :
        (1 * deriv f x + k x * deriv (deriv f) x -
          (k x * deriv (deriv f) x + g x * deriv (deriv (deriv f)) x) -
          deriv f x) / (L * lam) = g x / L * deriv f x := by
      rw [hs]
      field_simp [hL.ne', hlam.ne'] <;> ring
    rw [heq] at h
    simpa only [F, Pi.sub_def, Pi.mul_def] using h
  have hgc : Continuous g := continuous_iff_continuousAt.mpr
    (fun x => (weight_hasDerivAt L y x).continuousAt)
  have hi : IntervalIntegrable (fun x => g x / L * deriv f x) volume y (y + L) :=
    ((hgc.div_const L).mul hu.continuous).intervalIntegrable _ _
  have hleft : g y = 0 := by simp [g, weight]
  have hright : g (y + L) = 0 := by simp [g, weight]
  simp only [applyKernel, fiber, neg_neg]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (le_add_of_nonneg_right hL.le)]
  change (∫ x in y..y + L, g x / L * deriv f x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hi]
  simp only [F, hleft, hright, huperiod, hperiod, zero_mul, sub_zero, k, add_sub_cancel_left]
  field_simp [hL.ne', hlam.ne']
  <;> ring
