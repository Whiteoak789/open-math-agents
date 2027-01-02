import OMAReductions.R_oeis_a373848_c2_R1
import Mathlib

/-!
Reduction of oeis-a373848-c2.R1.H2: for odd `k ≥ 1`, `D (L k) = k ↔ k = 5`.

Proved here outright:
* `k = 5` is a fixed point: `L 5 = 6` and `D 6 = 5`.
* For odd `k`, each prime `p ∣ k` is odd, so `primorial (p - 1) ≡ 2 (mod 4)` and
  `L k ≡ 2 Ω(k) (mod 4)`, where `Ω(k) = ∑ p, k.factorization p`.
  If `Ω(k)` is even (this includes `k = 1`), then `4 ∣ L k`, so every term of `D (L k)` is even
  and `D (L k) ≠ k` because `k` is odd.
* If `Ω(k)` is odd, `L k` is even and nonzero, so `D (L k) ≥ L k / 2`; hence `D (L k) ≠ k`
  whenever `L k > 2 k` (this covers every odd prime `k ≥ 7`).

What is left: odd `k` with `Ω(k)` odd and `L k ≤ 2 k`, split by whether `3 ∣ k`.
Python check for odd `k < 300000`: 290 instances of `H1` and 128 of `H2` (with `k ≠ 5`),
and `D (L k) ≠ k` in every one.
-/

namespace OMA.R_oeis_a373848_c2_R1_H2_R1

open OMA.S_oeis_a373848_c2

/-- Odd multiples of 3 with an odd number of prime factors (with multiplicity) and `L k ≤ 2k`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 2 = 1 → 3 ∣ k → (∑ p ∈ k.primeFactors, k.factorization p) % 2 = 1 →
    L k ≤ 2 * k → D (L k) ≠ k

/-- The same for odd `k` prime to 3, other than `k = 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 2 = 1 → ¬ 3 ∣ k → k ≠ 5 → (∑ p ∈ k.primeFactors, k.factorization p) % 2 = 1 →
    L k ≤ 2 * k → D (L k) ≠ k

theorem primorial_mod_four {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : primorial (p - 1) % 4 = 2 := by
  have h3 := hp.two_le
  have hmem : 2 ∈ (Finset.range (p - 1 + 1)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.prime_two⟩
  rw [primorial, ← Finset.mul_prod_erase _ _ hmem]
  have hQ : ¬ 2 ∣ ∏ q ∈ ((Finset.range (p - 1 + 1)).filter Nat.Prime).erase 2, q := by
    intro h
    obtain ⟨q, hq, hdq⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 h
    rw [Finset.mem_erase, Finset.mem_filter] at hq
    exact hq.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq.2.2).1 hdq).symm
  omega

theorem L_mod_four {k : ℕ} (hk : k % 2 = 1) :
    L k % 4 = 2 * (∑ p ∈ k.primeFactors, k.factorization p) % 4 := by
  have hterm : ∀ p ∈ k.primeFactors, k.factorization p * primorial (p - 1) =
      4 * (k.factorization p * (primorial (p - 1) / 4)) + 2 * k.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by rintro rfl; omega
    obtain ⟨X, hX⟩ : ∃ X, primorial (p - 1) = 4 * X + 2 :=
      ⟨primorial (p - 1) / 4, by have := primorial_mod_four hpp hp2; omega⟩
    have hdiv : (4 * X + 2) / 4 = X := by omega
    rw [hX, hdiv]; ring
  unfold L
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  omega

theorem D_even {n : ℕ} (h : 4 ∣ n) : 2 ∣ D n := by
  unfold D
  apply Finset.dvd_sum
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  apply Dvd.dvd.mul_left
  rcases hpp.eq_two_or_odd with rfl | hodd
  · obtain ⟨t, rfl⟩ := h
    exact ⟨t, by omega⟩
  · have h2n : 2 ∣ n := dvd_trans (by norm_num) h
    obtain ⟨m, hm⟩ := hpd
    rw [hm, Nat.mul_div_cancel_left _ hpp.pos]
    rw [hm] at h2n
    have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpp).2 (by omega)
    exact (Nat.Coprime.dvd_mul_left hc).1 h2n

theorem D_ge {n : ℕ} (h : 2 ∣ n) (h0 : n ≠ 0) : n / 2 ≤ D n := by
  unfold D
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h, h0⟩
  have hpos : 1 ≤ n.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two h0).1 h
  calc n / 2 ≤ n.factorization 2 * (n / 2) := Nat.le_mul_of_pos_left _ hpos
    _ ≤ _ := Finset.single_le_sum (f := fun p => n.factorization p * (n / p))
        (fun _ _ => Nat.zero_le _) hmem

theorem L_five : L 5 = 6 := by
  have h5 : Nat.Prime 5 := by norm_num
  rw [L, h5.primeFactors, Finset.sum_singleton, h5.factorization_self]
  decide

theorem D_six : D 6 = 5 := by
  have hf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl
  rw [D, hf, Finset.sum_pair (by norm_num)]
  rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.prime_two.factorization_self, Nat.prime_three.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd]

theorem main : H1 → H2 → OMA.R_oeis_a373848_c2_R1.H2 := by
  intro h1 h2 k hk _
  have hk1 : k % 2 = 1 := by omega
  constructor
  · intro hfix
    by_contra h5
    have hmod := L_mod_four hk1
    rcases Nat.mod_two_eq_zero_or_one (∑ p ∈ k.primeFactors, k.factorization p) with he | ho
    · have h4 : 4 ∣ L k := by omega
      have := D_even h4
      omega
    · have h2L : 2 ∣ L k := by omega
      have h0 : L k ≠ 0 := by omega
      by_cases hbig : L k ≤ 2 * k
      · by_cases h3 : 3 ∣ k
        · exact h1 k hk1 h3 ho hbig hfix
        · exact h2 k hk1 h3 h5 ho hbig hfix
      · have := D_ge h2L h0
        omega
  · rintro rfl
    rw [L_five, D_six]

end OMA.R_oeis_a373848_c2_R1_H2_R1
