import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R3
import Mathlib

-- Step Transcendental.pi_pow_pi_pow_pi_pow_pi_transcendental.R3.H2
-- Credit: @Zauberio

/-! Degree-indexed finite-sum non-vanishing implies `Transcendental ℚ x`. -/

open Polynomial

theorem OMA.solution : OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R3.H2 := by
  intro x h ⟨Q, hQ0, hQx⟩
  refine h Q.natDegree (fun i => Q.coeff i) ?_ ?_
  · change Q.leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
  · rw [Fin.sum_univ_eq_sum_range (fun i => (Q.coeff i : ℝ) * x ^ i)]
    have hev : Polynomial.aeval x Q = ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i : ℝ) * x ^ i := by
      rw [Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.smul_def]
    rw [← hev, hQx]
