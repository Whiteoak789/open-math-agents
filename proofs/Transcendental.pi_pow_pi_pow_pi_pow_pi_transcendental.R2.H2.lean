import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R2
import Mathlib

-- Step Transcendental.pi_pow_pi_pow_pi_pow_pi_transcendental.R2.H2
-- Credit: @Zauberio

/-! Clearing denominators bridges `ℤ[X]` non-vanishing to `Transcendental ℚ x`. -/

open Polynomial

theorem OMA.solution : OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R2.H2 := by
  intro x hZ ⟨Q, hQ0, hQx⟩
  let D : ℕ := ∏ i ∈ Q.support, (Q.coeff i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (Q.coeff i).pos
  have hDne : (D : ℚ) ≠ 0 := by positivity
  let P : Polynomial ℤ :=
    ∑ i ∈ Q.support, Polynomial.monomial i ((Q.coeff i).num * ((D / (Q.coeff i).den : ℕ) : ℤ))
  have hmap : P.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * Q := by
    ext j
    simp only [P, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul, eq_intCast]
    by_cases hj : j ∈ Q.support
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hdvd : (Q.coeff j).den ∣ D := Finset.dvd_prod_of_mem _ hj
        have hmul : ((D / (Q.coeff j).den : ℕ) : ℚ) * ((Q.coeff j).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hden : ((Q.coeff j).den : ℚ) ≠ 0 := by exact_mod_cast (Q.coeff j).den_nz
        rw [Int.cast_mul, Int.cast_natCast]
        have hq : Q.coeff j = ((Q.coeff j).num : ℚ) / ((Q.coeff j).den : ℚ) := (Rat.num_div_den (Q.coeff j)).symm
        conv_rhs => rw [hq, ← hmul]
        field_simp
      · intro i _ hij; simp [hij]
      · intro hnot; exact absurd hj hnot
    · rw [Finset.sum_eq_zero (fun i hi => by simp [show i ≠ j from fun h => hj (h ▸ hi)])]
      have h0 : Q.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      simp [h0]
  have hP0 : P ≠ 0 := by
    intro h0
    have hCQ : Polynomial.C (D : ℚ) * Q = 0 := by rw [← hmap, h0, Polynomial.map_zero]
    rcases mul_eq_zero.mp hCQ with hC | hQ
    · exact hDne (Polynomial.C_eq_zero.mp hC)
    · exact hQ0 hQ
  have hPx : Polynomial.aeval x P = 0 := by
    have heq : Polynomial.aeval x P = Polynomial.aeval x (P.map (algebraMap ℤ ℚ)) := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [heq, hmap, map_mul, hQx, mul_zero]
  exact hZ P hP0 hPx
