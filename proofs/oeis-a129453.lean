import OMAStatements.S_oeis_a129453

open scoped BigOperators
open OMA.S_oeis_a129453 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a129453.main := by
  classical
  have h2 (n : ℕ) : table 2 n = ∏ x : Fin n, ∏ y : Fin n, Nat.gcd (x.1 + 1) (y.1 + 1) := by
    have ht {n : ℕ} (v : Fin 2 → Fin n) : tupleGCD v = Nat.gcd ((v 0).1 + 1) ((v 1).1 + 1) := by
      simp [tupleGCD, show (univ : Finset (Fin 2)) = {0, 1} by decide, gcd_eq_nat_gcd]
    unfold table; simp_rw [ht]; rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv (finTwoArrowEquiv (Fin n)) _ _ fun _ => rfl
  have hnz (n : ℕ) : table 2 n ≠ 0 := by
    rw [h2]; exact prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ => Nat.gcd_ne_zero_left (Nat.succ_ne_zero _)
  have hfac (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p n < b) :
      (table 2 n).factorization p = ∑ i ∈ Ico 1 b, (n / p ^ i) ^ 2 := by
    rw [h2, Nat.factorization_prod_apply fun _ _ => prod_ne_zero_iff.2 fun _ _ => Nat.gcd_ne_zero_left (Nat.succ_ne_zero _)]
    simp_rw [Nat.factorization_prod_apply fun _ _ => Nat.gcd_ne_zero_left (Nat.succ_ne_zero _)]
    have hfg (x y : Fin n) : (Nat.gcd (x.1 + 1) (y.1 + 1)).factorization p =
        ∑ i ∈ Ico 1 b, if p ^ i ∣ x.1 + 1 ∧ p ^ i ∣ y.1 + 1 then 1 else 0 := by
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (Nat.gcd_pos_of_pos_left _ (by omega))
        (((Nat.gcd_le_left _ (by omega)).trans (by omega : x.1 + 1 ≤ n)).trans_lt (Nat.lt_pow_of_log_lt hp.one_lt hb))]
      simp [Nat.dvd_gcd_iff]
    simp_rw [hfg, sum_comm (s := univ) (t := Ico 1 b)]
    refine sum_congr rfl fun i _ => ?_
    have h1 : (∑ x : Fin n, if p ^ i ∣ x.1 + 1 then 1 else 0) = n / p ^ i := by
      rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => if p ^ i ∣ x + 1 then (1 : ℕ) else 0) n]
      simpa using Nat.card_multiples n (p ^ i)
    rw [← h1, pow_two, sum_mul_sum, sum_comm]
    simp only [ite_and, mul_ite, ite_mul, one_mul, zero_mul, ite_self]
  intro n k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have hc := (Nat.choose_pos (show k ≤ k + m by omega)).ne'
  have hA := hnz (k + m)
  have hB := mul_ne_zero (mul_ne_zero (hnz m) (hnz k)) hc
  have hprime (p : ℕ) (hp : p.Prime) : ∃ e : ℕ, (table 2 (k + m)).factorization p =
      (table 2 m * table 2 k * (k + m).choose k).factorization p + 2 * e := by
    let b := Nat.log p (k + m) + 1
    have hlog : Nat.log p (k + m) < b := Nat.lt_succ_self _
    let c (i : ℕ) := if p ^ i ≤ k % p ^ i + m % p ^ i then 1 else 0
    let half (i : ℕ) := (k / p ^ i) * (m / p ^ i) + c i * (k / p ^ i + m / p ^ i)
    refine ⟨∑ i ∈ Ico 1 b, half i, ?_⟩
    rw [Nat.factorization_mul (mul_ne_zero (hnz m) (hnz k)) hc, Nat.factorization_mul (hnz m) (hnz k)]
    simp only [Finsupp.add_apply]
    rw [hfac _ _ _ hp hlog, hfac _ _ b hp ((Nat.log_mono_right (Nat.le_add_left m k)).trans_lt hlog),
      hfac _ _ b hp ((Nat.log_mono_right (Nat.le_add_right k m)).trans_lt hlog),
      Nat.factorization_choose hp (by omega) hlog, Nat.add_sub_cancel_left]
    have lc (i : ℕ) : ((k + m) / p ^ i) ^ 2 = (m / p ^ i) ^ 2 + (k / p ^ i) ^ 2 + c i + 2 * half i := by
      rw [Nat.add_div (pow_pos hp.pos i)]; dsimp [half, c]; split <;> ring
    simpa [c, sum_add_distrib, ← mul_sum] using sum_congr (s₁ := Ico 1 b) rfl fun i _ => lc i
  let s := (range (table 2 (k + m) + table 2 m * table 2 k * (k + m).choose k + 1)).filter Nat.Prime
  let e (p : ℕ) := ((table 2 (k + m)).factorization p - (table 2 m * table 2 k * (k + m).choose k).factorization p) / 2
  have hexp (v : ℕ) (hv : v ≠ 0) (hv' : v < table 2 (k + m) + table 2 m * table 2 k * (k + m).choose k + 1) :
      v = ∏ p ∈ s, p ^ v.factorization p :=
    (Nat.prod_pow_prime_padicValNat v hv _ hv').symm.trans <| prod_congr rfl fun p hp => by
      rw [Nat.factorization_def v (mem_filter.1 hp).2]
  refine ⟨∏ p ∈ s, p ^ e p, ?_⟩
  calc table 2 (k + m) = ∏ p ∈ s, p ^ (table 2 (k + m)).factorization p := hexp _ hA (by omega)
    _ = ∏ p ∈ s, p ^ (table 2 m * table 2 k * (k + m).choose k).factorization p * (p ^ e p) ^ 2 :=
        prod_congr rfl fun p hp => by
          obtain ⟨t, ht⟩ := hprime p (mem_filter.1 hp).2
          rw [show e p = t by dsimp [e]; omega, ht, pow_add, mul_comm 2 t, pow_mul]
    _ = _ := by rw [prod_mul_distrib, prod_pow, ← hexp _ hB (by omega)]
