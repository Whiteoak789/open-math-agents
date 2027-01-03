import OMAStatements.S_mo_388982_c2
import Mathlib

/-!
Proof: with `t = q r - a M`, `t² - q²(m² + 2) = j M`. If `j = 0` then `q ∣ t`, and `u = t/q`
satisfies `u² - m² = 2`, impossible by parity of `u - m` and `u + m`. If `j < 0` then
`q²(m²+2) ≥ M`, against the hypothesis; so `j ≥ 1` and `t² ≥ M`.
-/

namespace W8MO388982

lemma not_sq_diff_two (u m : ℤ) : u ^ 2 - m ^ 2 ≠ 2 := by
  intro h
  have e : (u - m) * (u + m) = 2 := by linear_combination h
  rcases Int.even_or_odd (u - m) with ⟨k, hk⟩ | hodd
  · have : 4 ∣ (2 : ℤ) := ⟨k * (k + m), by
      rw [← e]; have hu : u = k + k + m := by linarith
      rw [hu]; ring⟩
    norm_num at this
  · have hodd2 : Odd (u + m) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + m, by linear_combination hk⟩
    have : Odd ((u - m) * (u + m)) := hodd.mul hodd2
    rw [e] at this
    norm_num at this

end W8MO388982

theorem OMA.solution : type_of% @OMA.S_mo_388982_c2.main := by
  intro M m r q a hq hr hM
  set t := q * r - a * M with ht
  have h1 : t ≡ q * r [ZMOD M] := by
    rw [ht, Int.modEq_iff_dvd]
    exact ⟨a, by ring⟩
  have h2 : t ^ 2 ≡ q ^ 2 * (m ^ 2 + 2) [ZMOD M] := by
    have := h1.pow 2
    rw [mul_pow] at this
    exact this.trans ((Int.ModEq.refl _).mul hr)
  obtain ⟨j, hj⟩ := (Int.ModEq.dvd h2.symm)
  rcases lt_trichotomy j 0 with hj0 | hj0 | hj0
  · have : (M : ℤ) * j ≤ -M := by nlinarith
    nlinarith [sq_nonneg t]
  · subst hj0
    have e : t ^ 2 = q ^ 2 * (m ^ 2 + 2) := by linarith
    have hdvd : q ∣ t := by
      have : q ^ 2 ∣ t ^ 2 := ⟨m ^ 2 + 2, e⟩
      exact (Int.pow_dvd_pow_iff (by norm_num)).1 this
    obtain ⟨u, hu⟩ := hdvd
    rw [hu, mul_pow] at e
    have hq2 : q ^ 2 ≠ 0 := by positivity
    have : u ^ 2 = m ^ 2 + 2 := mul_left_cancel₀ hq2 e
    exact absurd (by linarith) (W8MO388982.not_sq_diff_two u m)
  · have : (M : ℤ) ≤ M * j := by
      have : (0 : ℤ) ≤ M := by positivity
      nlinarith
    nlinarith [sq_nonneg q, sq_nonneg m]
