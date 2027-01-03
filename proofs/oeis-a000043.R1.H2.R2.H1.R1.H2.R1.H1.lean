import OMAReductions.R_oeis_a000043_R1_H2_R2_H1_R1_H2_R1

-- Step oeis-a000043.R1.H2.R2.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- The only base-2 Fermat pseudoprimes in (301, 602] are 341 and 561
-- (https://oeis.org/A001567). For both, (k-1)^(2^k-2) is not 1 modulo 2^k-1, as witnessed by a
-- proper divisor of 2^k-1.

namespace OMA.P_oeis_a000043_R1_H2_R2_H1_R1_H2_R1_H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/oeis-a141229.R1.H2.R1.H1.lean#L10-L48 (via LTS Wiki)
-- Credit: @Stewasev (https://github.com/lefttosolve2/open-math-agents/pull/368133)
private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, b, m =>
    if b = 0 then 1 % m
    else
      let h := powModFuel fuel a (b / 2) m
      if b % 2 = 0 then (h * h) % m else (a * ((h * h) % m)) % m

private def powMod (a b m : ℕ) : ℕ := powModFuel 10 a b m

private theorem powModFuel_eq (fuel a b m : ℕ) (hb : b < 2 ^ fuel) :
    powModFuel fuel a b m = a ^ b % m := by
  induction fuel generalizing b with
  | zero =>
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with hb0 hbe
    · subst hb0; simp
    · have hbd : b / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (b / 2) hbd]
      have hsq : (a ^ (b / 2) % m * (a ^ (b / 2) % m)) % m = a ^ (b / 2 + b / 2) % m := by
        rw [← Nat.mul_mod, ← pow_add]
      rw [hsq]
      congr 2; omega
    · have hbd : b / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (b / 2) hbd]
      have hsq : (a * ((a ^ (b / 2) % m * (a ^ (b / 2) % m)) % m)) % m =
          a ^ (b / 2 + b / 2 + 1) % m := by
        have h1 : (a ^ (b / 2) % m * (a ^ (b / 2) % m)) % m = a ^ (b / 2 + b / 2) % m := by
          rw [← Nat.mul_mod, ← pow_add]
        rw [h1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ']
      rw [hsq]
      congr 2; omega

private def chk (k : ℕ) : Bool :=
  decide k.Prime || (powModFuel 10 2 k k != 2) || k == 341 || k == 561

private def blk (lo : ℕ) : Bool := (List.range 100).all fun i => chk (lo + i)

private theorem blk_sound {lo k : ℕ} (h : blk lo = true) (h1 : lo ≤ k) (h2 : k < lo + 100) :
    chk k = true := by
  have := List.all_eq_true.mp h (k - lo) (List.mem_range.mpr (by omega))
  rwa [show lo + (k - lo) = k by omega] at this

set_option maxRecDepth 10000 in
private theorem b0 : blk 302 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem b1 : blk 402 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem b2 : blk 502 = true := by decide +kernel

private theorem only_two (k : ℕ) (hlo : 301 < k) (hhi : k ≤ 602) (hnp : ¬ k.Prime)
    (hd : k ∣ 2 ^ k - 2) : k = 341 ∨ k = 561 := by
  have hc : chk k = true := by
    by_cases c0 : k < 402
    · exact blk_sound b0 (by omega) c0
    by_cases c1 : k < 502
    · exact blk_sound b1 (by omega) c1
    by_cases c2 : k < 602
    · exact blk_sound b2 (by omega) c2
    obtain rfl : k = 602 := by omega
    decide +kernel
  simp only [chk, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  rcases hc with ((h | h) | h) | h
  · exact absurd h hnp
  · rw [powModFuel_eq 10 2 k k (by omega)] at h
    have hge : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm : 2 ≡ 2 ^ k [MOD k] := (Nat.modEq_iff_dvd' hge).mpr hd
    exact absurd (Eq.trans hm.symm (Nat.mod_eq_of_lt (by omega))) h
  · exact Or.inl h
  · exact Or.inr h

private theorem not_modeq (a e m d : ℕ) (he : e < 2 ^ 600) (hd : d ∣ m) (hd1 : 1 < d)
    (h : powModFuel 600 a e d ≠ 1) : ¬ (a ^ e ≡ 1 [MOD m]) := by
  intro hm
  rw [powModFuel_eq 600 a e d he] at h
  exact h (Eq.trans (hm.of_dvd hd) (Nat.mod_eq_of_lt hd1))

set_option maxRecDepth 10000 in
private theorem c341 : ¬ ((341 - 1) ^ (2 ^ 341 - 2) ≡ 1 [MOD 2 ^ 341 - 1]) :=
  not_modeq _ _ _ 5560125493425335999 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem c561 : ¬ ((561 - 1) ^ (2 ^ 561 - 2) ≡ 1 [MOD 2 ^ 561 - 1]) :=
  not_modeq _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end OMA.P_oeis_a000043_R1_H2_R2_H1_R1_H2_R1_H1

open OMA.P_oeis_a000043_R1_H2_R2_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hnp hd _ _ _
  rcases only_two k hlo hhi hnp hd with rfl | rfl
  · exact c341
  · exact c561
