import OMAReductions.R_mo_368675_R2_H2_R1

-- Step mo-368675.R2.H2.R1.H3: hypothesis H3 of reduction mo-368675.R2.H2.R1
-- Credit: @MonMothma1ABY
-- H3 := ∀ n : ℕ, n % 3 = 2 → 1 < n → Odd n → ArithmeticFunction.sigma 1 n = 2 * n →     ∃ p : ℕ, p.Prime ∧ n.factorization p = 1

theorem OMA.solution : OMA.R_mo_368675_R2_H2_R1.H3 := by
  unfold OMA.R_mo_368675_R2_H2_R1.H3
  intro n hn3 _hn1 _hodd hsig
  exfalso
  -- residues mod 3 whose product is 2 are 1 and 2, so they sum to 0 mod 3
  have hres : ∀ a, a < 3 → ∀ b, b < 3 → a * b % 3 = 2 → (a + b) % 3 = 0 := by
    decide
  -- each pair of complementary divisors sums to a multiple of 3
  have key : ∀ d ∈ n.divisors, 3 ∣ d + n / d := by
    intro d hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have h2 : (d % 3) * ((n / d) % 3) % 3 = 2 := by
      rw [← Nat.mul_mod, hmul, hn3]
    have h0 := hres (d % 3) (Nat.mod_lt _ (by norm_num)) ((n / d) % 3)
      (Nat.mod_lt _ (by norm_num)) h2
    omega
  have hsum : 3 ∣ ∑ d ∈ n.divisors, (d + n / d) := Finset.dvd_sum key
  have hrev : ∑ d ∈ n.divisors, n / d = ∑ d ∈ n.divisors, d :=
    Nat.sum_div_divisors n (fun d => d)
  rw [Finset.sum_add_distrib, hrev] at hsum
  rw [ArithmeticFunction.sigma_one_apply] at hsig
  -- 3 divides 2 * sigma n = 4 * n, impossible for n % 3 = 2
  omega

