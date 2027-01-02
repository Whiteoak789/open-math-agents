import OMAReductions.R_mo_498971_R2

-- Reduction mo-498971.R2.H1.R1 of the step mo-498971.R2.H1 (no 3 r^e = 2^p + 1 with r prime, e ≥ 2).
-- Credit: @PaulClark4AWC
--
-- What is proved here, with no gaps, by congruences:
--   * every even exponent e: 2^p + 1 ≡ 1 (mod 8) for p ≥ 3, but 3 y^2 mod 8 is 0, 3 or 4;
--   * for odd e, r ≡ 3 (mod 8) (odd squares are 1 mod 8, so 3 r ≡ 1 mod 8);
--   * r = 3: 3^(e+1) ≡ 1 (mod 16) forces 4 ∣ e + 1, then 5 ∣ 3^(e+1) - 1 = 2^p, impossible;
--   * 3 ∣ e with p ≡ 2 (mod 3): 2^p + 1 ≡ 5 (mod 7), while 3 y^3 mod 7 is 0, 3 or 4.
-- What is left: H1 (odd multiples of 3 as exponent, p ≡ 1 mod 3) and H2 (odd exponents
-- not divisible by 3), both only for primes r ≡ 3 (mod 8) with r ≥ 11.

namespace OMA.R_mo_498971_R2_H1_R1

/-- Odd exponents divisible by 3, for p ≡ 1 (mod 3) and r ≡ 3 (mod 8), r ≥ 11. -/
def H1 : Prop := ∀ p r e : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → r.Prime → r % 8 = 3 → 11 ≤ r →
    Odd e → 3 ∣ e → 3 * r ^ e ≠ 2 ^ p + 1

/-- Odd exponents e ≥ 5 not divisible by 3, for r ≡ 3 (mod 8), r ≥ 11. -/
def H2 : Prop := ∀ p r e : ℕ, p.Prime → 5 ≤ p → r.Prime → r % 8 = 3 → 11 ≤ r →
    Odd e → 5 ≤ e → ¬ 3 ∣ e → 3 * r ^ e ≠ 2 ^ p + 1

/-- Even exponents: 3 y^2 is never 1 modulo 8. -/
lemma sq_pow_mod_eight (x : ZMod 8) : ∀ k : ℕ, (x ^ 2) ^ k = 0 ∨ (x ^ 2) ^ k = 1 ∨ (x ^ 2) ^ k = 4 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hx : x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 :=
      (show ∀ y : ZMod 8, y ^ 2 = 0 ∨ y ^ 2 = 1 ∨ y ^ 2 = 4 by decide) x
    have key : ∀ a b : ZMod 8, (a = 0 ∨ a = 1 ∨ a = 4) → (b = 0 ∨ b = 1 ∨ b = 4) →
        (a * b = 0 ∨ a * b = 1 ∨ a * b = 4) := by decide
    exact key _ _ ih hx

lemma two_pow_mod_eight {p : ℕ} (hp : 3 ≤ p) : ((2 : ZMod 8)) ^ p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add]
  have : (2 : ZMod 8) ^ 3 = 0 := by decide
  rw [this, zero_mul]

theorem even_case (p r e : ℕ) (hp : 3 ≤ p) (he : Even e) : 3 * r ^ e ≠ 2 ^ p + 1 := by
  intro h
  obtain ⟨k, rfl⟩ := he
  have h8 := congrArg (fun n : ℕ => (n : ZMod 8)) h
  push_cast at h8
  rw [two_pow_mod_eight hp, ← two_mul, pow_mul] at h8
  rcases sq_pow_mod_eight (r : ZMod 8) k with h0 | h0 | h0 <;> rw [h0] at h8 <;> revert h8 <;> decide

theorem odd_residue (p r e : ℕ) (hp : 3 ≤ p) (he : Odd e) (h : 3 * r ^ e = 2 ^ p + 1) :
    r % 8 = 3 := by
  obtain ⟨k, rfl⟩ := he
  have h8 := congrArg (fun n : ℕ => (n : ZMod 8)) h
  push_cast at h8
  rw [two_pow_mod_eight hp, pow_succ, pow_mul] at h8
  have hr : (r : ZMod 8) = ((r % 8 : ℕ) : ZMod 8) := by simp
  have hlt : r % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [hr] at h8
  have key : ∀ x : ZMod 8, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) →
      3 * ((x ^ 2) ^ k * x) ≠ 0 + 1 := by
    intro x hx
    have hx2 : ∀ y : ZMod 8, (y = 1 ∨ y = 5 ∨ y = 7) → y ^ 2 = 1 := by decide
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases sq_pow_mod_eight 0 k with h0 | h0 | h0 <;> rw [h0] <;> decide
    · rw [hx2 1 (by decide), one_pow]; decide
    · rcases sq_pow_mod_eight 2 k with h0 | h0 | h0 <;> rw [h0] <;> decide
    · rcases sq_pow_mod_eight 4 k with h0 | h0 | h0 <;> rw [h0] <;> decide
    · rw [hx2 5 (by decide), one_pow]; decide
    · rcases sq_pow_mod_eight 6 k with h0 | h0 | h0 <;> rw [h0] <;> decide
    · rw [hx2 7 (by decide), one_pow]; decide
  by_contra hne
  apply key _ _ h8
  interval_cases hm : r % 8 <;> first | omega | decide

theorem three_case (p e : ℕ) (hp : 5 ≤ p) : 3 * 3 ^ e ≠ 2 ^ p + 1 := by
  intro h
  have h' : 3 ^ (e + 1) = 2 ^ p + 1 := by rw [pow_succ]; omega
  -- modulo 16: the exponent is a multiple of 4
  have h16 := congrArg (fun n : ℕ => (n : ZMod 16)) h'
  push_cast at h16
  have h2 : (2 : ZMod 16) ^ p = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by omega)
    rw [pow_add, show (2 : ZMod 16) ^ 4 = 0 by decide, zero_mul]
  rw [h2, ← Nat.div_add_mod (e + 1) 4, pow_add, pow_mul,
    show (3 : ZMod 16) ^ 4 = 1 by decide, one_pow, one_mul] at h16
  have hm : (e + 1) % 4 = 0 := by
    have hlt : (e + 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : (e + 1) % 4
    · rfl
    all_goals revert h16; decide
  -- modulo 5: then 5 divides 2^p
  have h5 := congrArg (fun n : ℕ => (n : ZMod 5)) h'
  push_cast at h5
  rw [← Nat.div_add_mod (e + 1) 4, hm, add_zero, pow_mul,
    show (3 : ZMod 5) ^ 4 = 1 by decide, one_pow] at h5
  have h0 : ((2 ^ p : ℕ) : ZMod 5) = 0 := by push_cast; linear_combination -h5
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
    ((Nat.Prime.dvd_of_dvd_pow (by norm_num) h0))
  omega

theorem cube_case (p r e : ℕ) (hp3 : p % 3 = 2) (he : 3 ∣ e) :
    3 * r ^ e ≠ 2 ^ p + 1 := by
  intro h
  obtain ⟨j, rfl⟩ := he
  have h7 := congrArg (fun n : ℕ => (n : ZMod 7)) h
  push_cast at h7
  rw [← Nat.div_add_mod p 3, hp3, pow_add, pow_mul (2 : ZMod 7) 3 (p / 3),
    show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul, pow_mul (r : ZMod 7) 3 j] at h7
  have key : ∀ y : ZMod 7, 3 * y ^ 3 ≠ 2 ^ 2 + 1 := by decide
  rw [pow_right_comm] at h7
  exact key _ h7

theorem main : H1 → H2 → OMA.R_mo_498971_R2.H1 := by
  intro h1 h2 p r e hp hp5 hr he h
  rcases Nat.even_or_odd e with hev | hodd
  · exact even_case p r e (by omega) hev h
  have h8 := odd_residue p r e (by omega) hodd h
  by_cases hr3 : r = 3
  · subst hr3
    exact three_case p e hp5 h
  have hr11 : 11 ≤ r := by
    rcases Nat.lt_or_ge r 11 with hlt | hge
    · interval_cases r <;> omega
    · exact hge
  by_cases h3 : 3 ∣ e
  · have hpm : p % 3 = 1 ∨ p % 3 = 2 := by
      have h30 : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
        omega
      omega
    rcases hpm with hp1 | hp2
    · exact h1 p r e hp hp5 hp1 hr h8 hr11 hodd h3 h
    · exact cube_case p r e hp2 h3 h
  · have he5 : 5 ≤ e := by
      obtain ⟨k, rfl⟩ := hodd
      rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases k <;> omega
      · omega
    exact h2 p r e hp hp5 hr h8 hr11 hodd he5 h3 h

end OMA.R_mo_498971_R2_H1_R1
