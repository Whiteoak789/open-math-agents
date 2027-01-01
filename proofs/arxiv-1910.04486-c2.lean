import OMAStatements.S_arxiv_1910_04486_c2
import Mathlib

open Set Real

namespace WF

open OMA.S_arxiv_1910_04486_c2



theorem cos_pos_of (s x : ℝ) (hs : 0 ≤ s) (hs2 : s < π) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < Real.cos (s * (x - 1 / 2)) := by
  apply Real.cos_pos_of_mem_Ioo
  have h1 : |x - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have h2 : |s * (x - 1 / 2)| < π / 2 := by
    rw [abs_mul, abs_of_nonneg hs]
    calc s * |x - 1 / 2| ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left h1 hs
      _ < π / 2 := by linarith
  rw [abs_lt] at h2
  exact ⟨h2.1, h2.2⟩

theorem exist (lam : ℝ) (h0 : 0 ≤ lam) (hl : lam < π ^ 2) :
    ∃ u u1 u2 : ℝ → ℝ, IsClassicalSolution 2 lam u u1 u2 := by
  set s := Real.sqrt lam with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsπ : s < π := by
    rw [hs, Real.sqrt_lt' Real.pi_pos]; exact hl
  have hss : s ^ 2 = lam := Real.sq_sqrt h0
  set C : ℝ → ℝ := fun x => Real.cos (s * (x - 1 / 2))
  set S : ℝ → ℝ := fun x => Real.sin (s * (x - 1 / 2))
  have dA : ∀ x, HasDerivAt (fun x => s * (x - 1 / 2)) s x := fun x => by
    simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul s
  have dC : ∀ x, HasDerivAt C (-S x * s) x := fun x => (Real.hasDerivAt_cos _).comp x (dA x)
  have dS : ∀ x, HasDerivAt S (C x * s) x := fun x => (Real.hasDerivAt_sin _).comp x (dA x)
  have Cpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < C x := fun x hx => cos_pos_of s x hs0 hsπ hx
  refine ⟨fun x => Real.log (C x) - Real.log (C 0), fun x => -s * (S x / C x),
    fun x => -(s ^ 2) / (C x) ^ 2, ?_, ?_, ?_, by simp, ?_⟩
  · apply ContinuousOn.sub _ continuousOn_const
    exact ContinuousOn.log (by fun_prop) (fun x hx => (Cpos x hx).ne')
  · apply ContinuousOn.mul continuousOn_const
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => (Cpos x hx).ne')
  · intro x hx
    have hc := Cpos x (Ioo_subset_Icc_self hx)
    refine ⟨?_, ?_, ?_⟩
    · have := ((dC x).log hc.ne').sub_const (Real.log (C 0))
      refine this.congr_deriv ?_
      field_simp
    · have := ((dS x).div (dC x) hc.ne').const_mul (-s)
      refine this.congr_deriv ?_
      have e : S x ^ 2 + C x ^ 2 = 1 := by simp only [S, C]; exact Real.sin_sq_add_cos_sq _
      field_simp
      linear_combination (-(s ^ 2)) * e
    · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      have e : S x ^ 2 + C x ^ 2 = 1 := by simp only [S, C]; exact Real.sin_sq_add_cos_sq _
      field_simp
      rw [← hss]
      linear_combination (-(s ^ 2)) * e
  · have : C 1 = C 0 := by
      simp only [C]
      rw [show s * (0 - 1 / 2) = -(s * (1 - 1 / 2)) by ring, Real.cos_neg]
    simp [this]

theorem nonexist (lam : ℝ) (hl : π ^ 2 ≤ lam) (u u1 u2 : ℝ → ℝ)
    (h : IsClassicalSolution 2 lam u u1 u2) : False := by
  obtain ⟨cu, cu1, hd, h0, h1⟩ := h
  set G : ℝ → ℝ := fun x => u1 x * Real.exp (u x) * Real.sin (π * x)
    - Real.exp (u x) * (π * Real.cos (π * x))
  set G' : ℝ → ℝ := fun x => (π ^ 2 - lam) * Real.exp (u x) * Real.sin (π * x)
  have dP : ∀ x, HasDerivAt (fun x => π * x) π x := fun x => by
    simpa using (hasDerivAt_id x).const_mul π
  have hG : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' x) x := by
    intro x hx
    obtain ⟨d1, d2, e⟩ := hd x hx
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] at e
    have dE := d1.exp
    have ds := (Real.hasDerivAt_sin _).comp x (dP x)
    have dc := (Real.hasDerivAt_cos _).comp x (dP x)
    have := ((d2.mul dE).mul ds).sub (dE.mul (dc.const_mul π))
    refine this.congr_deriv ?_
    simp only [G', Function.comp, Pi.mul_apply]
    have : u2 x = -(u1 x ^ 2 + lam) := by linarith
    rw [this]
    ring
  have hcG : ContinuousOn G (Icc 0 1) := by
    simp only [G]
    apply ContinuousOn.sub
    · exact ((cu1.mul (Real.continuous_exp.comp_continuousOn cu)).mul (by fun_prop))
    · exact (Real.continuous_exp.comp_continuousOn cu).mul (by fun_prop)
  have hcG' : ContinuousOn G' (Icc 0 1) := by
    simp only [G']
    exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn cu)).mul (by fun_prop)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcG hG
    (hcG'.intervalIntegrable_of_Icc zero_le_one)
  have hv : G 1 - G 0 = 2 * π := by
    simp only [G, h0, h1, Real.exp_zero, mul_one, mul_zero, Real.sin_pi, Real.cos_pi,
      Real.sin_zero, Real.cos_zero]
    ring
  have hle : ∫ x in (0 : ℝ)..1, G' x ≤ 0 := by
    have := intervalIntegral.integral_mono_on zero_le_one (hcG'.intervalIntegrable_of_Icc zero_le_one)
      (by simp : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume 0 1) (fun x hx => by
        simp only [G']
        have a1 : π ^ 2 - lam ≤ 0 := by linarith
        have a2 : 0 ≤ Real.sin (π * x) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos, hx.1]) (by nlinarith [Real.pi_pos, hx.2])
        have a3 := Real.exp_pos (u x)
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg a1 a3.le) a2)
    simpa using this
  linarith [Real.pi_pos]

theorem exist_neg (lam : ℝ) (h0 : lam < 0) :
    ∃ u u1 u2 : ℝ → ℝ, IsClassicalSolution 2 lam u u1 u2 := by
  set s := Real.sqrt (-lam) with hs
  have hss : s ^ 2 = -lam := Real.sq_sqrt (by linarith)
  set C : ℝ → ℝ := fun x => Real.cosh (s * (x - 1 / 2))
  set S : ℝ → ℝ := fun x => Real.sinh (s * (x - 1 / 2))
  have dA : ∀ x, HasDerivAt (fun x => s * (x - 1 / 2)) s x := fun x => by
    simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul s
  have dC : ∀ x, HasDerivAt C (S x * s) x := fun x => (Real.hasDerivAt_cosh _).comp x (dA x)
  have dS : ∀ x, HasDerivAt S (C x * s) x := fun x => (Real.hasDerivAt_sinh _).comp x (dA x)
  have Cpos : ∀ x, 0 < C x := fun x => Real.cosh_pos _
  have e : ∀ x, C x ^ 2 - S x ^ 2 = 1 := fun x => by simp only [S, C]; exact Real.cosh_sq_sub_sinh_sq _
  refine ⟨fun x => Real.log (C x) - Real.log (C 0), fun x => s * (S x / C x),
    fun x => (s ^ 2) / (C x) ^ 2, ?_, ?_, ?_, by simp, ?_⟩
  · apply ContinuousOn.sub _ continuousOn_const
    exact ContinuousOn.log (by fun_prop) (fun x _ => (Cpos x).ne')
  · apply ContinuousOn.mul continuousOn_const
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x _ => (Cpos x).ne')
  · intro x hx
    have hc := Cpos x
    refine ⟨?_, ?_, ?_⟩
    · have := ((dC x).log hc.ne').sub_const (Real.log (C 0))
      refine this.congr_deriv ?_
      field_simp
    · have := ((dS x).div (dC x) hc.ne').const_mul s
      refine this.congr_deriv ?_
      field_simp
      linear_combination (s ^ 2) * e x
    · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      have := e x
      field_simp
      linear_combination (s ^ 2) * e x - hss * C x ^ 2
  · have : C 1 = C 0 := by
      simp only [C]
      rw [show s * (0 - 1 / 2) = -(s * (1 - 1 / 2)) by ring, Real.cosh_neg]
    simp [this]

theorem main :
    ∀ lam : ℝ, (∃ u u1 u2 : ℝ → ℝ, IsClassicalSolution 2 lam u u1 u2) ↔ lam < π ^ 2 := by
  intro lam
  constructor
  · rintro ⟨u, u1, u2, h⟩
    by_contra hl
    exact nonexist lam (not_lt.1 hl) u u1 u2 h
  · intro hl
    rcases lt_or_ge lam 0 with h | h
    · exact exist_neg lam h
    · exact exist lam h hl

end WF

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04486_c2.main := WF.main
