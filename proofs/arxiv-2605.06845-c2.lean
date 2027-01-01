import OMAStatements.S_arxiv_2605_06845_c2
import Mathlib

namespace L06845

open MeasureTheory ProbabilityTheory Matrix OMA.S_arxiv_2605_06845_c2

lemma exp_diff (a b : ℝ) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * max (Real.exp (-a)) (Real.exp (-b)) := by
  rcases le_total a b with h | h
  · have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 := Real.add_one_le_exp (-(b - a))
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), max_eq_left h1, h2]
    have := Real.exp_pos (-a)
    nlinarith
  · have h1 : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-a) = Real.exp (-b) * Real.exp (-(a - b)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 := Real.add_one_le_exp (-(a - b))
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), max_eq_right h1, h2]
    have := Real.exp_pos (-b)
    nlinarith

lemma Φ_eq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) (ξ : EuclideanSpace ℝ (Fin d)) :
    Φ d S ξ = ((Real.exp (-(ξ ⬝ᵥ S *ᵥ ξ / 2)) : ℝ) : ℂ) := by
  unfold Φ
  rw [charFun_multivariateGaussian hS]
  push_cast
  simp

lemma norm_Φ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Φ d S ξ‖ = Real.exp (-(ξ ⬝ᵥ S *ᵥ ξ / 2)) := by
  rw [Φ_eq S hS, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma quad_diff {d : ℕ} (S S' : Matrix (Fin d) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    |ξ ⬝ᵥ S' *ᵥ ξ - ξ ⬝ᵥ S *ᵥ ξ| ≤ opNorm (S - S') * ‖ξ‖ ^ 2 := by
  have e : ξ ⬝ᵥ S' *ᵥ ξ - ξ ⬝ᵥ S *ᵥ ξ = -(inner ℝ ξ (Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S') ξ)) := by
    rw [inner_toEuclideanCLM, sub_mulVec, dotProduct_sub]; ring
  rw [e, abs_neg]
  calc |inner ℝ ξ (Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S') ξ)|
      ≤ ‖ξ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S') ξ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (opNorm (S - S') * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = opNorm (S - S') * ‖ξ‖ ^ 2 := by ring

end L06845

open Matrix L06845 OMA.S_arxiv_2605_06845_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845_c2.main := by
  intro d lmin lmax _ _
  refine ⟨?_, ?_⟩
  · intro S hS ξ
    rw [norm_Φ S hS.1 ξ]
    obtain ⟨h1, h2⟩ := hS.2 ξ
    constructor
    · apply Real.exp_le_exp.mpr; linarith
    · apply Real.exp_le_exp.mpr; linarith
  · intro S hS S' hS' ξ
    rw [norm_Φ S hS.1 ξ, norm_Φ S' hS'.1 ξ, Φ_eq S hS.1 ξ, Φ_eq S' hS'.1 ξ, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    refine (exp_diff _ _).trans ?_
    have hq := quad_diff S S' ξ
    have hm : 0 ≤ max (Real.exp (-(ξ ⬝ᵥ S' *ᵥ ξ / 2))) (Real.exp (-(ξ ⬝ᵥ S *ᵥ ξ / 2))) :=
      le_max_of_le_left (Real.exp_pos _).le
    have : |ξ ⬝ᵥ S' *ᵥ ξ / 2 - ξ ⬝ᵥ S *ᵥ ξ / 2| = |ξ ⬝ᵥ S' *ᵥ ξ - ξ ⬝ᵥ S *ᵥ ξ| / 2 := by
      rw [← sub_div, abs_div, abs_two]
    rw [this]
    calc |ξ ⬝ᵥ S' *ᵥ ξ - ξ ⬝ᵥ S *ᵥ ξ| / 2 * max _ _
        ≤ opNorm (S - S') * ‖ξ‖ ^ 2 / 2 * max (Real.exp (-(ξ ⬝ᵥ S' *ᵥ ξ / 2)))
            (Real.exp (-(ξ ⬝ᵥ S *ᵥ ξ / 2))) := by gcongr
      _ = _ := by ring
