import OMAReductions.R_oeis_a336344_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open OMA.S_oeis_a336344

/- One Euclidean step. -/
private lemma cfStep (a b : ℕ) (hb : 0 < b) : cfLen a b = cfLen b (a % b) + 1 := by
  cases b with
  | zero => omega
  | succ b =>
    simp [cfLen]

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n k hk r hgcd hlen
  have hk0 : k ≠ 0 := by omega
  have hr : r = n % k ^ 2 := rfl
  have hsqpos : 0 < k ^ 2 := Nat.pow_pos (by omega)
  have hmod : r % k = n % k := by
    rw [hr, Nat.mod_mod_of_dvd n (dvd_pow (dvd_refl k) (by decide : (2 : ℕ) ≠ 0))]
  have hgcdnk : Nat.gcd n k = 1 := by
    rw [Nat.gcd_comm]
    have hdvd : Nat.gcd k n ∣ r := by
      rw [hr]
      exact (Nat.dvd_mod_iff ((Nat.gcd_dvd_left k n).trans
        (dvd_pow (dvd_refl k) (by decide : (2 : ℕ) ≠ 0)))).2 (Nat.gcd_dvd_right k n)
    have hone : Nat.gcd k n ∣ 1 := by
      rw [← hgcd]
      exact dvd_gcd (Nat.gcd_dvd_left k n) hdvd
    exact Nat.eq_one_of_dvd_one hone
  have hpow : n ^ 2 % k ^ 2 = r ^ 2 % k ^ 2 := by
    rw [hr]
    exact Nat.pow_mod n 2 (k ^ 2)
  have hsq : cfLen (n ^ 2) (k ^ 2) = cfLen (k ^ 2) (r ^ 2 % k ^ 2) + 1 := by
    rw [cfStep (n ^ 2) (k ^ 2) hsqpos, hpow]
  have hlin : cfLen n k = cfLen k (n % k) + 1 := cfStep n k hk
  refine ⟨hgcdnk, ?_⟩
  rw [hsq, hlen, hmod, hlin]
  omega
