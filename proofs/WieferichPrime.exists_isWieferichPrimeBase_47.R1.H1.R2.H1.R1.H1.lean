import OMAReductions.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R2_H1_R1

-- Step WieferichPrime.exists_isWieferichPrimeBase_47.R1.H1.R2.H1.R1.H1
-- Credit: @Cube-Oakley
/-!
For each admissible even base y with 1 < y ≤ 11 we exhibit a known base-y Wieferich prime d
and the multiplicative order n of y^2 modulo d, so that d^2 divides the repunit of length n in
base y^2 while d does not divide n. Triples (y, n, d): (2, 182, 1093), (4, 91, 1093), (6, 33080, 66161), (8, 182, 1093), (10, 243, 487).
See the tables of Wieferich primes in other bases:
https://en.wikipedia.org/wiki/Wieferich_prime
-/

namespace OMA.RepunitSqEven

open Finset

/-- Binary modular exponentiation with fuel. -/
def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e % 2 = 1 then b * mpow m f (b * b % m) (e / 2) % m
    else mpow m f (b * b % m) (e / 2)

lemma mpow_eq (m f : ℕ) : ∀ b e : ℕ, e < 2 ^ f → mpow m f b e = b ^ e % m := by
  induction f with
  | zero =>
    intro b e h
    have : e = 0 := by simpa using h
    subst this
    simp [mpow]
  | succ f ih =>
    intro b e h
    have he : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have key : mpow m f (b * b % m) (e / 2) = b ^ (2 * (e / 2)) % m := by
      rw [ih _ _ he, ← Nat.pow_mod, ← pow_two, ← pow_mul]
    simp only [mpow, key]
    split_ifs with h2
    · rw [Nat.mul_mod_mod, ← pow_succ']
      congr 2
      omega
    · congr 2
      omega

lemma witness (y n d : ℕ) (hy : 1 < y) (hd : 1 < d)
    (hc : Nat.Coprime (d ^ 2) (y ^ 2 - 1)) (hn : n < 2 ^ 20)
    (hp : mpow (d ^ 2) 20 (y ^ 2) n = 1) (hnd : ¬ d ∣ n) :
    ∃ n d : ℕ, d ^ 2 ∣ (∑ i ∈ range n, (y ^ 2) ^ i) ∧ ¬ d ∣ n := by
  refine ⟨n, d, ?_, hnd⟩
  apply hc.dvd_of_dvd_mul_right
  have h1 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [geom_sum_mul_of_one_le h1]
  rw [mpow_eq _ _ _ _ hn] at hp
  have hm : 1 < d ^ 2 := Nat.one_lt_pow (by norm_num) hd
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp
  unfold Nat.ModEq
  rw [hp, Nat.mod_eq_of_lt hm]

end OMA.RepunitSqEven

theorem OMA.solution : OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R2_H1_R1.H1 := by
  intro y hlo hhi hpar hsq _
  interval_cases y
  · exact OMA.RepunitSqEven.witness 2 182 1093 (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact OMA.RepunitSqEven.witness 4 91 1093 (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact OMA.RepunitSqEven.witness 6 33080 66161 (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact OMA.RepunitSqEven.witness 8 182 1093 (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd hpar (by decide)
  · exact OMA.RepunitSqEven.witness 10 243 487 (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact absurd hpar (by decide)
