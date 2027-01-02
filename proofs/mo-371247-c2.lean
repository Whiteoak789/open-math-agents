import OMAStatements.S_mo_371247_c2
-- Upstream: lefttosolve statements/mo-371247-c2.lean (declaration OMA.S_mo_371247_c2.main)
-- Credit: @TataSatyaPratheek
-- Idea: take the classical periodic Green kernel K(x,y) = (x-y)(x-y-2π)/(4π) as the dy-coefficient;
-- since u = f' satisfies u'' = -λu and f is periodic, K·u has an explicit antiderivative (FTC).

namespace OMA.MO371247C2

open Real

noncomputable def kerB (x y : ℝ) : ℝ := (x - y) * (x - y - 2 * π) / (4 * π)

noncomputable def gam : ℝ → ℝ → ℝ × ℝ := fun x y => (0, -kerB x y)

end OMA.MO371247C2

open OMA.S_mo_371247_c2 OMA.MO371247C2 Real ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_371247_c2.main := by
  refine ⟨gam, fun y x _ => rfl, ?_⟩
  intro f lam hf hfp hlam heig y
  have hinf : ContDiff ℝ ∞ f := hf.of_le le_top
  obtain ⟨hd0, h1⟩ := contDiff_infty_iff_deriv.mp hinf
  obtain ⟨hd1, h2⟩ := contDiff_infty_iff_deriv.mp h1
  obtain ⟨hd2, _⟩ := contDiff_infty_iff_deriv.mp h2
  have h3 : ∀ x, deriv (deriv (deriv f)) x = -(lam * deriv f x) := fun x => by
    have := heig x
    unfold laplace at this
    linarith
  have hpi : 0 < π := Real.pi_pos
  have hlam0 : lam ≠ 0 := hlam.ne'
  set G : ℝ → ℝ := fun x => -lam⁻¹ * ((x - y) * (x - y - 2 * π) / (4 * π) * deriv (deriv f) x
      - ((x - y) - π) / (2 * π) * deriv f x + f x / (2 * π)) with hGdef
  have hG : ∀ x, HasDerivAt G (kerB x y * deriv f x) x := by
    intro x
    have e1 : HasDerivAt (fun x : ℝ => x - y) 1 x := (hasDerivAt_id x).sub_const y
    have hK := (e1.mul (e1.sub_const (2 * π))).div_const (4 * π)
    have hK' := (e1.sub_const π).div_const (2 * π)
    have hu : HasDerivAt (deriv f) (deriv (deriv f) x) x := (hd1 x).hasDerivAt
    have hu' : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x := (hd2 x).hasDerivAt
    have hf0 : HasDerivAt f (deriv f x) x := (hd0 x).hasDerivAt
    have hGx := (((hK.mul hu').sub (hK'.mul hu)).add (hf0.div_const (2 * π))).const_mul (-lam⁻¹)
    refine hGx.congr_deriv ?_
    rw [h3 x]
    simp only [Pi.mul_apply]
    unfold kerB
    have hinv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam0
    linear_combination (x - y) * (x - y - 2 * π) / (4 * π) * deriv f x * hinv
  have hcont : Continuous (fun x => kerB x y * deriv f x) := by
    show Continuous (fun x => (x - y) * (x - y - 2 * π) / (4 * π) * deriv f x)
    exact (((continuous_id.sub continuous_const).mul
      ((continuous_id.sub continuous_const).sub continuous_const)).div_const _).mul hd1.continuous
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := y + 2 * π)
    (fun x _ => hG x) (hcont.intervalIntegrable _ _)
  have hper : (fun x => f (x + 2 * π)) = f := funext hfp
  have hup : deriv f (y + 2 * π) = deriv f y := by
    rw [← deriv_comp_add_const, hper]
  have hfy : f (y + 2 * π) = f y := hfp y
  unfold applyKernel fiber
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hint : (∫ x in y..y + 2 * π, -(gam x y).2 * deriv f x)
      = ∫ x in y..y + 2 * π, kerB x y * deriv f x := by
    congr 1
    funext x
    simp [gam]
  rw [hint, hFTC, hGdef]
  simp only
  rw [hup, hfy]
  field_simp
  ring

