import OMAReductions.R_oeis_a014197_R1_H2_R1
import Mathlib

/-!
# Reduction #1 of step oeis-a014197.R1.H2.R1.H2: the 504-club kills the clean world

Credit: @El-Mallakh.

Target: H2 of reduction R1.H2.R1 (@hafidh561, PR #131958): x > 0,
1806^2 | x, 8 never divides x, and every switch prime p in
{5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257}
that divides x does so at least squared - find a partner y != x with
phi(y) = phi(x). (Carmichael's totient conjecture, via @loopstudioapp's R1:
a unique preimage x of phi is forced onto the 1806^2 world by the Carmichael
switches; the proved child R1.H2.R1.H1 supplies the partner (p-1)*x/p whenever
a switch prime divides x exactly once.)

THE KERNEL KILL (the "504 club"): phi(1764) = phi(19 * 29) = phi(3 * 7 * 43)
= 504, all kernel-proved here (phi1764, phi551; the 903 identity is a
docstring curiosity, not needed). In the clean world
    27 never divides x, 343 never divides x, 19 never divides x,
    29 never divides x,
write x = 1764 * m (1764 = 2^2 * 3^2 * 7^2 | 1806^2 = 1764 * 1849 | x).
Then m is coprime to 42 (the case conditions force v_2(x) = 2, v_3(x) = 2,
v_7(x) = 2 exactly) and to 19 and 29, and
    y := 551 * m = 19 * 29 * m
is a partner: phi(y) = phi(19) * phi(29) * phi(m) = 18 * 28 * phi(m)
= 504 * phi(m) = phi(1764) * phi(m) = phi(x), y != x since 551 != 1764
and m > 0. That is partner_551 below - the WHOLE clean world is closed.

THE TWO HYPOTHESES (exhaustive by classical case split, wire kernel-proven):
* H1: the deep-3/7 world: 27 | x or 343 | x.
* H2: the gated world: v_3(x) = v_7(x) = 2 exactly and 19 | x or 29 | x
  (the step's gate then forces 19^2 | x or 29^2 | x, derivable in-context).

NUMERIC PROBE (this turn, phi-sieve to 1.2e7): partners are abundant -
71 to 121 distinct partners below 1.2e7 for every representative
x = 2^2 * 3^b * 7^c * 43^d tested (b, c in {2, 3}, d in {1, 2}).
Verified block swaps found in the fiber data (all phi-exact, small cases):
  2^2 * 3^2 * 7^2  <-> 19 * 29            (504 = 504, the 504 club);
  2^2 * 3^2 * 7^2 * 43^2 <-> 127 * 173 * 43  (910224 = 910224);
  2^2 * 3^3 * 7^2 * 43 <-> 19 * 29 * 127  (63504 = 63504).
The wall is uniformity across (v_3, v_7, v_43, w), not existence.

The wire H1 -> H2 -> parent H2 is kernel-proven; the two hypotheses are
the new open steps.
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R1

lemma phi4 : Nat.totient 4 = 2 := by decide
lemma phi9 : Nat.totient 9 = 6 := by decide
lemma phi49 : Nat.totient 49 = 42 := by decide
lemma phi19 : Nat.totient 19 = 18 := by decide
lemma phi29 : Nat.totient 29 = 28 := by decide

/-- The 504 club, member 1: phi(1764) = 504. -/
lemma phi1764 : Nat.totient 1764 = 504 := by
  have h : (1764 : ℕ) = 4 * (9 * 49) := by norm_num
  rw [h, Nat.totient_mul (by decide : Nat.Coprime 4 (9 * 49)),
    Nat.totient_mul (by decide : Nat.Coprime 9 49), phi4, phi9, phi49]

/-- The 504 club, member 2: phi(19 * 29) = 504. -/
lemma phi551 : Nat.totient 551 = 504 := by
  have h : (551 : ℕ) = 19 * 29 := by norm_num
  rw [h, Nat.totient_mul (by decide : Nat.Coprime 19 29), phi19, phi29]

/-- Coprimality assembly: m free of 2, 3, 7, 19, 29 is coprime to 1764 and 551. -/
lemma coprime_of_clean (m : ℕ) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h7 : ¬ 7 ∣ m)
    (h19 : ¬ 19 ∣ m) (h29 : ¬ 29 ∣ m) :
    Nat.Coprime 1764 m ∧ Nat.Coprime 551 m := by
  have c2 : Nat.Coprime 2 m := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr h2
  have c4 : Nat.Coprime 4 m := c2.pow_left 2
  have c3 : Nat.Coprime 3 m := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3
  have c9 : Nat.Coprime 9 m := c3.pow_left 2
  have c7 : Nat.Coprime 7 m := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7
  have c49 : Nat.Coprime 49 m := c7.pow_left 2
  have h1764 : (1764 : ℕ) = 4 * (9 * 49) := by norm_num
  have c1764 : Nat.Coprime 1764 m := by
    rw [h1764]
    exact Nat.coprime_mul_iff_left.mpr ⟨c4, Nat.coprime_mul_iff_left.mpr ⟨c9, c49⟩⟩
  have c19 : Nat.Coprime 19 m := (by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr h19
  have c29 : Nat.Coprime 29 m := (by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr h29
  have h551 : (551 : ℕ) = 19 * 29 := by norm_num
  have c551 : Nat.Coprime 551 m := by
    rw [h551]
    exact Nat.coprime_mul_iff_left.mpr ⟨c19, c29⟩
  exact ⟨c1764, c551⟩

/-- THE 504-CLUB PARTNER: x = 1764 * m with m positive, coprime to 42, 19, 29
    has the partner y = 551 * m. -/
lemma partner_551 (x m : ℕ) (hm : x = 1764 * m) (hm0 : 0 < m)
    (hm2 : ¬ 2 ∣ m) (hm3 : ¬ 3 ∣ m) (hm7 : ¬ 7 ∣ m)
    (hm19 : ¬ 19 ∣ m) (hm29 : ¬ 29 ∣ m) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨hc1764, hc551⟩ := coprime_of_clean m hm2 hm3 hm7 hm19 hm29
  refine ⟨551 * m, mul_pos (by norm_num) hm0, ?_, ?_⟩
  · intro h
    rw [hm] at h
    omega
  · rw [hm, Nat.totient_mul hc551, Nat.totient_mul hc1764, phi551, phi1764]

/-- THE CLEAN WORLD, closed: 27, 343, 19, 29 never divide x. Standalone lemma
    (slim context - the fat gate hypothesis of the parent step breaks omega/ring
    there, t79 lesson). -/
lemma clean_world (x : ℕ) (hx : 0 < x) (hd : 1806 ^ 2 ∣ x) (h8 : ¬ 8 ∣ x)
    (h27 : ¬ 27 ∣ x) (h343 : ¬ 343 ∣ x) (h19 : ¬ 19 ∣ x) (h29 : ¬ 29 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hdiv : 1764 ∣ 1806 ^ 2 := ⟨1849, by norm_num⟩
  have h1764 : 1764 ∣ x := Nat.dvd_trans hdiv hd
  obtain ⟨m, hm⟩ := h1764
  clear hd hdiv
  have hm0 : 0 < m := by
    cases m with
    | zero => omega
    | succ m' => exact Nat.succ_pos m'
  have hm2 : ¬ 2 ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h8 ⟨441 * k, by rw [hm, hk]; ring⟩
  have hm3 : ¬ 3 ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h27 ⟨196 * k, by rw [hm, hk]; ring⟩
  have hm7 : ¬ 7 ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h343 ⟨36 * k, by rw [hm, hk]; ring⟩
  have hm19 : ¬ 19 ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h19 ⟨1764 * k, by rw [hm, hk]; ring⟩
  have hm29 : ¬ 29 ∣ m := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h29 ⟨1764 * k, by rw [hm, hk]; ring⟩
  exact partner_551 x m hm hm0 hm2 hm3 hm7 hm19 hm29

/-- H1: the deep world - 27 | x or 343 | x. -/
def H1 : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → 27 ∣ x ∨ 343 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- H2: the gated world - v_3(x) = v_7(x) = 2 exactly, and 19 | x or 29 | x
    (the parent step's gate then forces 19^2 | x or 29^2 | x in-context). -/
def H2 : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → ¬ 27 ∣ x → ¬ 343 ∣ x →
    19 ∣ x ∨ 29 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

-- The wire: the clean world dies by the 504 club (clean_world), the other
-- two worlds are H1 and H2. Exhaustive by classical case split.
theorem main : H1 → H2 → OMA.R_oeis_a014197_R1_H2_R1.H2 := by
  intro h1 h2 x hx hd h8 hgate
  by_cases h27 : 27 ∣ x
  · exact h1 x hx hd h8 (Or.inl h27)
  · by_cases h343 : 343 ∣ x
    · exact h1 x hx hd h8 (Or.inr h343)
    · by_cases h19 : 19 ∣ x
      · exact h2 x hx hd h8 h27 h343 (Or.inl h19)
      · by_cases h29 : 29 ∣ x
        · exact h2 x hx hd h8 h27 h343 (Or.inr h29)
        · exact clean_world x hx hd h8 h27 h343 h19 h29

end OMA.R_oeis_a014197_R1_H2_R1_H2_R1
