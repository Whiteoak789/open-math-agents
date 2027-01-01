import OMAStatements.S_mo_307511_c2
import Mathlib

namespace W4g307511
open OMA.S_mo_307511_c2

theorem det_assoc {n : ℕ} (k : Fin n → ℤ) (g : Circle → Circle) (z : Circle) :
    (associated k g z).det = (g z : ℂ) ^ (∑ j, k j) := by
  have h : ∀ s : Finset (Fin n), ∏ j ∈ s, ((g z ^ k j : Circle) : ℂ) = (g z : ℂ) ^ (∑ j ∈ s, k j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (Circle.coe_ne_zero _),
        Circle.coe_zpow]
  rw [associated, Matrix.det_diagonal, h]

theorem winding_zpow (f : ℝ → ℂ) (h0 : ∀ t, f t ≠ 0) (hf : Differentiable ℝ f) (m : ℤ) :
    winding (fun t => f t ^ m) = m * winding f := by
  have key : ∀ t, deriv (fun t => f t ^ m) t / f t ^ m = m * (deriv f t / f t) := by
    intro t
    have h1 : HasDerivAt (fun t => f t ^ m) (deriv f t • ((m : ℂ) * f t ^ (m - 1))) t :=
      HasDerivAt.scomp t (hasDerivAt_zpow m (f t) (Or.inl (h0 t))) (hf t).hasDerivAt
    rw [h1.deriv, smul_eq_mul, zpow_sub_one₀ (h0 t)]
    have := h0 t
    have h2 : f t ^ m ≠ 0 := zpow_ne_zero _ this
    field_simp
  unfold winding
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem formula {n : ℕ} (k : Fin n → ℤ) (g : Circle → Circle) (hg : Smooth g) :
    vectorChern (associated k g) = (∑ j, k j : ℤ) * principalChern g := by
  unfold vectorChern principalChern
  simp_rw [det_assoc]
  exact winding_zpow _ (fun t => Circle.coe_ne_zero _) (hg.differentiable (by norm_num)) _

theorem smooth_id : Smooth id := by
  unfold Smooth
  simp only [id, Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff).mul contDiff_const).cexp

theorem chern_id : principalChern id = 1 := by
  have key : ∀ t : ℝ, deriv (fun t : ℝ => Complex.exp (t * Complex.I)) t /
      Complex.exp (t * Complex.I) = Complex.I := by
    intro t
    have h : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I) * (1 * Complex.I)) t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
    rw [h.deriv, one_mul, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  unfold principalChern winding
  simp only [id, Circle.coe_exp]
  simp_rw [key]
  rw [intervalIntegral.integral_const]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have := Complex.I_ne_zero
  simp only [sub_zero, Complex.real_smul]
  push_cast
  field_simp

theorem iffOne {n : ℕ} (k : Fin n → ℤ) (g : Circle → Circle) (hg : Smooth g) :
    vectorChern (associated k g) = principalChern g ↔ ∑ j, k j = 1 ∨ principalChern g = 0 := by
  rw [formula k g hg]
  constructor
  · intro h
    by_cases h0 : principalChern g = 0
    · exact Or.inr h0
    · left
      have : ((∑ j, k j : ℤ) : ℂ) = 1 := mul_right_cancel₀ h0 (by rw [h, one_mul])
      exact_mod_cast this
  · rintro (h | h)
    · rw [h]; simp
    · rw [h]; simp

end W4g307511

open W4g307511 in
theorem OMA.solution : type_of% @OMA.S_mo_307511_c2.main := by
  intro n k
  refine ⟨formula k, iffOne k, ⟨fun h => ?_, fun h g hg => (iffOne k g hg).2 (Or.inl h)⟩,
    smooth_id, chern_id⟩
  rcases (iffOne k id smooth_id).1 (h id smooth_id) with h | h
  · exact h
  · rw [chern_id] at h; exact absurd h one_ne_zero
