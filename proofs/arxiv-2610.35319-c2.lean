import OMAStatements.S_arxiv_2610_35319_c2
import Mathlib

namespace Kd0Tank

open Real OMA.S_arxiv_2610_35319_c2

lemma integral_mode (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, Real.sqrt 2 * Real.sin (n * π * x) = beta n := by
  have hc : (n : ℝ) * π ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hc]
  rw [integral_sin]
  simp only [mul_zero, mul_one, Real.cos_zero, smul_eq_mul]
  rw [Real.cos_nat_mul_pi]
  unfold beta
  field_simp

lemma beta_even (n : ℕ) (h : Even n) : beta n = 0 := by
  unfold beta; rw [h.neg_one_pow]; simp

lemma beta_odd (n : ℕ) (h : Odd n) : beta n ≠ 0 := by
  unfold beta
  rw [h.neg_one_pow]
  have hn : (0 : ℝ) < n := by
    obtain ⟨k, rfl⟩ := h; push_cast; positivity
  have : (0 : ℝ) < Real.sqrt 2 := by positivity
  have : (0 : ℝ) < n * π := by positivity
  apply ne_of_gt
  apply div_pos _ this
  nlinarith

end Kd0Tank

open Real OMA.S_arxiv_2610_35319_c2 Kd0Tank in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319_c2.main := by
  refine ⟨integral_mode, beta_even, beta_odd, ?_⟩
  intro n hn f a b ha hb ha0 hb0
  have hβ := beta_even n hn
  let E : ℝ → ℝ := fun t => a t ^ 2 + b t ^ 2
  have hE : ∀ t, HasDerivAt E 0 t := by
    intro t
    have h : HasDerivAt (fun s => a s ^ 2 + b s ^ 2)
        (((2 : ℕ) : ℝ) * a t ^ (2 - 1) * (-(n * π) * b t) +
          ((2 : ℕ) : ℝ) * b t ^ (2 - 1) * (n * π * a t - beta n * f t)) t :=
      ((ha t).pow 2).add ((hb t).pow 2)
    exact h.congr_deriv (by rw [hβ]; push_cast; ring)
  have hconst : ∀ t, E t = E 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt)
      (fun s => (hE s).deriv) t 0
  intro t
  have h0 : E t = 0 := by rw [hconst t]; simp [E, ha0, hb0]
  simp only [E] at h0
  constructor <;> nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
