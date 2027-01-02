import OMAReductions.R_oeis_a350755_R1_H1_R2_H2_R1

/-!
The length-5 equation forces `p * t = 11111 = 41 * 271`.
The two prime choices of `p` each miss one of the forced residue conditions.
-/

theorem OMA.solution : OMA.R_oeis_a350755_R1_H1_R2_H2_R1.H1 := by
  intro p t k hp _ _ h9 _ _ hp_eq hpow
  have hpow' : 100000 = 1 + 9 * p * t := by
    simpa [show (10 : ℕ) ^ 5 = 100000 by norm_num] using hpow
  have hmul : 9 * p * t = 99999 := by
    have hsum : 1 + 9 * p * t = 1 + 99999 := by rw [← hpow']
    exact Nat.add_left_cancel hsum
  have hpt : p * t = 11111 := by
    have : 9 * (p * t) = 9 * 11111 := by
      simpa [mul_assoc, show (9 : ℕ) * 11111 = 99999 by norm_num] using hmul
    exact Nat.mul_left_cancel (by decide : (0 : ℕ) < 9) this
  have hsplit : (11111 : ℕ) = 41 * 271 := by norm_num
  have hdiv : p ∣ 41 * 271 := by
    rw [← hsplit]
    exact ⟨t, hpt.symm⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdiv with h41 | h271
  · have hp41 : p = 41 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 41)).mp h41
    subst hp41
    have ht : t = 271 := by
      have hmul41 : (41 : ℕ) * 271 = 11111 := by norm_num
      have : 41 * t = 41 * 271 := by rw [hmul41]; exact hpt
      exact Nat.mul_left_cancel (by decide : (0 : ℕ) < 41) this
    rw [ht] at h9
    norm_num at h9
  · have hp271 : p = 271 :=
      (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 271)).mp h271
    subst hp271
    have ht : t = 41 := by
      have hmul271 : (271 : ℕ) * 41 = 11111 := by norm_num
      have : 271 * t = 271 * 41 := by rw [hmul271]; exact hpt
      exact Nat.mul_left_cancel (by decide : (0 : ℕ) < 271) this
    subst ht
    have heq : 271 = 1 + 369 * k := by
      simpa [show (9 : ℕ) * 41 = 369 by norm_num] using hp_eq
    have h270 : 369 * k = 270 := by
      have : 1 + 369 * k = 1 + 270 := by rw [← heq]
      exact Nat.add_left_cancel this
    have hle : 369 ≤ 270 :=
      Nat.le_of_dvd (by decide : (0 : ℕ) < 270) ⟨k, h270.symm⟩
    norm_num at hle
