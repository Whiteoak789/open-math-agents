import OMAReductions.R_oeis_a056851_R1_H2_R1

-- Reduction oeis-a056851.R1.H2.R1.H3.R1 of the step oeis-a056851.R1.H2.R1.H3
-- (odd n with n ≡ 8 mod 9 in the surviving classes: n^3 - n is never k! for k ≥ 8).
-- Credit: @PaulClark4AWC
--
-- What is proved here, with no gaps:
--   * k = 8, 9, 10: n^3 - n is increasing and jumps over 8!, 9!, 10!
--     (34, 71, 153 fall short and 35, 72, 154 overshoot);
--   * for k ≥ 11, 11! = 2^8 * 3^4 * 5^2 * 7 * 11 divides (n - 1) n (n + 1), so
--     n ≡ ±1 (mod 128) (the classes 63, 65 mod 128 are gone), n ≡ 80 (mod 81)
--     (since 3 divides neither n - 1 nor n), n ≡ 0, ±1 (mod 25) and n ≡ 0, ±1 (mod 11).
-- What is left: k ≥ 11 in the surviving classes, split by n mod 11 into H1 to H3.

namespace OMA.R_oeis_a056851_R1_H2_R1_H3_R1

/-- Surviving classes with `n ≡ 0 (mod 11)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 11 ≤ k → (n % 128 = 1 ∨ n % 128 = 127) → n % 81 = 80 →
    (n % 25 = 0 ∨ n % 25 = 1 ∨ n % 25 = 24) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n % 11 = 0 → n ^ 3 - n ≠ k.factorial

/-- Surviving classes with `n ≡ 1 (mod 11)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 11 ≤ k → (n % 128 = 1 ∨ n % 128 = 127) → n % 81 = 80 →
    (n % 25 = 0 ∨ n % 25 = 1 ∨ n % 25 = 24) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n % 11 = 1 → n ^ 3 - n ≠ k.factorial

/-- Surviving classes with `n ≡ 10 (mod 11)`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 11 ≤ k → (n % 128 = 1 ∨ n % 128 = 127) → n % 81 = 80 →
    (n % 25 = 0 ∨ n % 25 = 1 ∨ n % 25 = 24) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n % 11 = 10 → n ^ 3 - n ≠ k.factorial

theorem cube_sub_eq (n : ℕ) : n ^ 3 - n = (n - 1) * n * (n + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    apply (Nat.sub_eq_iff_eq_add (Nat.le_self_pow (by decide) _)).2
    simp only [Nat.add_sub_cancel]
    ring

theorem cube_sub_mono {a b : ℕ} (h : a ≤ b) : a ^ 3 - a ≤ b ^ 3 - b := by
  rw [cube_sub_eq, cube_sub_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le_sub_right h 1) h) (Nat.add_le_add_right h 1)

theorem skip (n A F : ℕ) (hA : A ^ 3 - A < F) (hB : F < (A + 1) ^ 3 - (A + 1)) :
    n ^ 3 - n ≠ F := by
  intro h
  by_cases hn : n ≤ A
  · have := cube_sub_mono hn
    omega
  · have := cube_sub_mono (show A + 1 ≤ n by omega)
    omega

theorem cast_zero11 (m n k : ℕ) (hm : m ∣ Nat.factorial 11) (hk : 11 ≤ k)
    (h : n ^ 3 - n = k.factorial) : (n : ZMod m) ^ 3 - (n : ZMod m) = 0 := by
  have hle : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  obtain ⟨c, hc⟩ := hm.trans (Nat.factorial_dvd_factorial hk)
  have e : ((n ^ 3 - n : ℕ) : ZMod m) = 0 := by
    rw [h, hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [Nat.cast_sub hle, Nat.cast_pow] at e
  exact e

theorem d256 (n k : ℕ) (hk : 11 ≤ k) (hp : n % 2 = 1) (h : n ^ 3 - n = k.factorial) :
    n % 128 = 1 ∨ n % 128 = 127 := by
  have e := cast_zero11 256 n k (by decide) hk h
  have key : ∀ a : ZMod 256, a.val % 2 = 1 → a ^ 3 - a = 0 →
      a.val % 128 = 1 ∨ a.val % 128 = 127 := by decide +kernel
  have hpar : (n : ZMod 256).val % 2 = 1 := by
    rw [ZMod.val_natCast]
    omega
  have := key _ hpar e
  rw [ZMod.val_natCast] at this
  omega

theorem d81 (n k : ℕ) (hk : 11 ≤ k) (h9 : n % 9 = 8) (h : n ^ 3 - n = k.factorial) :
    n % 81 = 80 := by
  have e := cast_zero11 81 n k (by decide) hk h
  have key : ∀ a : ZMod 81, a.val % 9 = 8 → a ^ 3 - a = 0 → a.val = 80 := by decide +kernel
  have h9' : (n : ZMod 81).val % 9 = 8 := by
    rw [ZMod.val_natCast]
    omega
  have := key _ h9' e
  rwa [ZMod.val_natCast] at this

theorem d25 (n k : ℕ) (hk : 11 ≤ k) (h : n ^ 3 - n = k.factorial) :
    n % 25 = 0 ∨ n % 25 = 1 ∨ n % 25 = 24 := by
  have e := cast_zero11 25 n k (by decide) hk h
  have key : ∀ a : ZMod 25, a ^ 3 - a = 0 → a.val = 0 ∨ a.val = 1 ∨ a.val = 24 := by
    decide +kernel
  simpa only [ZMod.val_natCast] using key _ e

theorem d11 (n k : ℕ) (hk : 11 ≤ k) (h : n ^ 3 - n = k.factorial) :
    n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 10 := by
  have e := cast_zero11 11 n k (by decide) hk h
  have key : ∀ a : ZMod 11, a ^ 3 - a = 0 → a.val = 0 ∨ a.val = 1 ∨ a.val = 10 := by
    decide +kernel
  simpa only [ZMod.val_natCast] using key _ e

theorem main : H1 → H2 → H3 → OMA.R_oeis_a056851_R1_H2_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a056851_R1_H2_R1.H3
  intro n k hk hp h128 h9 h5 h7 h
  by_cases hk10 : k ≤ 10
  · interval_cases k
    · exact skip n 34 _ (by decide) (by decide) h
    · exact skip n 71 _ (by decide) (by decide) h
    · exact skip n 153 _ (by decide) (by decide) h
  · have hk' : 11 ≤ k := by omega
    have hp' : n % 2 = 1 := Nat.odd_iff.mp hp
    have a128 := d256 n k hk' hp' h
    have a81 := d81 n k hk' h9 h
    have a25 := d25 n k hk' h
    rcases d11 n k hk' h with a11 | a11 | a11
    · exact h1 n k hk' a128 a81 a25 h7 a11 h
    · exact h2 n k hk' a128 a81 a25 h7 a11 h
    · exact h3 n k hk' a128 a81 a25 h7 a11 h

end OMA.R_oeis_a056851_R1_H2_R1_H3_R1
