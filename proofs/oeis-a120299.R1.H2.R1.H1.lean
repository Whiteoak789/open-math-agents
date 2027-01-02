import OMAReductions.R_oeis_a120299_R1_H2_R1

open OMA.S_oeis_a120299

lemma gpf_of_dvd_bound {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n)
    (hbound : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) : gpf n = p := by
  unfold gpf
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro q hq
    exact hbound q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  · exact Finset.le_sup (s := n.primeFactors) (f := fun q : ℕ => q)
      (Nat.Prime.mem_primeFactors hp hd hn)

theorem OMA.solution : OMA.R_oeis_a120299_R1_H2_R1.H1 := by
  intro n _ _ rfl
  have hp : Nat.Prime 18858053 := by norm_num
  have hb : b 21 = 2 ^ 14 * 3 ^ 9 * 5 ^ 4 * 7 ^ 2 * 18858053 := by decide
  have hsumZ : ∑ i ∈ Finset.Icc (1 : ℕ) 21, 232792560 / i = 848612385 := by
    decide
  have hpiece : ∀ i ∈ Finset.Icc (1 : ℕ) 21,
      (1 : ℚ) / i = ((232792560 / i : ℕ) : ℚ) / 232792560 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ 21 := (Finset.mem_Icc.mp hi).2
    have hid : i ∣ 232792560 := by
      interval_cases i <;> decide
    apply (div_eq_iff (by exact_mod_cast (show i ≠ 0 by omega))).mpr
    have hmul : (i : ℚ) * ((232792560 / i : ℕ) : ℚ) = 232792560 := by
      exact_mod_cast Nat.mul_div_cancel' hid
    have hrew : ((232792560 / i : ℕ) : ℚ) / 232792560 * i =
        (i : ℚ) * ((232792560 / i : ℕ) : ℚ) / 232792560 := by
      ring
    rw [hrew, hmul]
    norm_num
  have hsum : ∑ i ∈ Finset.Icc (1 : ℕ) 21, (1 : ℚ) / i =
      (848612385 : ℚ) / 232792560 := by
    rw [Finset.sum_congr rfl hpiece, ← Finset.sum_div, ← Nat.cast_sum, hsumZ]
    rfl
  have hrat : (21 : ℚ) * ∑ i ∈ Finset.Icc (1 : ℕ) 21, (1 : ℚ) / i =
      (56574159 : ℚ) / 739024 := by
    rw [hsum]
    norm_num
  have hc0 : c 21 = 56574159 := by
    unfold c
    have hnum := Rat.num_div_eq_of_coprime (a := (56574159 : ℤ)) (b := (739024 : ℤ))
      (by decide) (by decide)
    have hnat : ((56574159 : ℚ) / 739024).num.natAbs = 56574159 := by
      simpa using congrArg Int.natAbs hnum
    exact (congrArg (fun q : ℚ => q.num.natAbs) hrat).trans hnat
  have hc : c 21 = 3 * 18858053 := by
    rw [hc0]
  have hgb : gpf (b 21) = 18858053 := by
    apply gpf_of_dvd_bound hp
    · decide
    · rw [hb]
      exact dvd_mul_left _ _
    · intro q hq hdiv
      rw [hb] at hdiv
      rcases (Nat.Prime.dvd_mul hq).mp hdiv with hS | hE
      · rcases (Nat.Prime.dvd_mul hq).mp hS with hR | h7
        · rcases (Nat.Prime.dvd_mul hq).mp hR with hQ | h5
          · rcases (Nat.Prime.dvd_mul hq).mp hQ with h2 | h3
            · have : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq (by decide) h2
              omega
            · have : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq (by decide) h3
              omega
          · have : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq (by decide) h5
            omega
        · have : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq (by decide) h7
          omega
      · have : q = 18858053 := (Nat.prime_dvd_prime_iff_eq hq hp).mp hE
        omega
  have hgc : gpf (c 21) = 18858053 := by
    rw [hc]
    apply gpf_of_dvd_bound hp
    · decide
    · exact dvd_mul_left _ _
    · intro q hq hdiv
      rcases (Nat.Prime.dvd_mul hq).mp hdiv with h3 | hE
      · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3
        omega
      · have : q = 18858053 := (Nat.prime_dvd_prime_iff_eq hq hp).mp hE
        omega
  unfold a
  rw [hgb, hgc]
