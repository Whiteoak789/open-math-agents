import OMAStatements.S_oeis_a387160
open OMA.S_oeis_a387160

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a387160.main) := by
  intro h
  have np (p q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime q) : nextPrime p = q := by
    show Nat.nth Nat.Prime (Nat.count Nat.Prime (p + 1)) = q; rw [hc, Nat.nth_count hq]
  have dA (n p q : ℕ) (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0) (hq : nextPrime p = q) : q ∣ A003961 n := by
    have hm : p ∈ n.factorization.support := by rw [Nat.support_factorization, Nat.mem_primeFactors]; exact ⟨hp, hd, hn⟩
    rw [← hq]; unfold A003961 Finsupp.prod
    exact (dvd_pow_self _ (Finsupp.mem_support_iff.1 hm)).trans (Finset.dvd_prod_of_mem (fun a => nextPrime a ^ n.factorization a) hm)
  have pv (p n v : ℕ) (hp : p.Prime) (hn : n ≠ 0) (h1 : p ^ v ∣ n) (h2 : ¬p ^ (v + 1) ∣ n) : padicValNat p n = v := by
    haveI : Fact p.Prime := ⟨hp⟩
    have := (padicValNat_dvd_iff_le hn).1 h1
    have : ¬(v + 1 ≤ padicValNat p n) := fun h => h2 ((padicValNat_dvd_iff_le hn).2 h); omega
  have pve (p a b v : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) (h1 : p ^ v ∣ a) (h2 : ¬p ^ (v + 1) ∣ a) (h3 : p ^ v ∣ b) (h4 : ¬p ^ (v + 1) ∣ b) :
      padicValNat p a = padicValNat p b := by rw [pv p a v hp ha h1 h2, pv p b v hp hb h3 h4]
  have s2 p (hp : p.Prime) : ArithmeticFunction.sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hs : ArithmeticFunction.sigma 1 (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 61) = 2 * 3 * 3 * 7 * 13 * 13 * 31 * 31 * 61 * 67 * 67 := by
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num), hm.map_mul_of_coprime (by norm_num), s2 3 (by norm_num), s2 5 (by norm_num),
      s2 13 (by norm_num), s2 29 (by norm_num), s2 37 (by norm_num), ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors (by norm_num)]
    norm_num
  refine h (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 61) ⟨⟨by norm_num, ?_⟩, 61, 209235, by norm_num, by norm_num⟩
    ⟨Nat.odd_iff.2 (by norm_num), 61, 0, 209235, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rintro ⟨p, hp, hp2, hd, hnd, hv⟩
  rw [hs] at hd hv; simp only [hp.dvd_mul, or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h | h | h | h | h <;>
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h <;>
    first
      | exact hp2 rfl
      | (refine hnd (dA _ 5 _ ?_ ?_ ?_ (np 5 7 (by norm_num) (by decide))) <;> norm_num; done)
      | (refine hnd (dA _ 29 _ ?_ ?_ ?_ (np 29 31 (by norm_num) (by decide))) <;> norm_num; done)
      | (refine hnd (dA _ 61 _ ?_ ?_ ?_ (np 61 67 (by norm_num) (by decide))) <;> norm_num; done)
      | (refine hv (pve _ _ _ 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> norm_num; done)
      | (refine hv (pve _ _ _ 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> norm_num; done)
