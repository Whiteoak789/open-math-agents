import OMAReductions.R_Erdos647_erdos_647_R5_H2_R1
import Mathlib

/-!
Proves the near-boundary divisor budget `1 ≤ k ≤ 6` for `Erdos647.erdos_647.R5.H2.R1.H1`:
for `t ≥ 2`, if `120 * t - 1`, `60 * t - 1`, `40 * t - 1`, `30 * t - 1`, `24 * t - 1`, and
`20 * t - 1` are prime, then each `120 * t - k = k * ((120 / k) * t - 1)` is a coprime product
of `k` and a prime greater than `6`, giving `σ 0 (120 * t - k) = σ 0 k * 2 ≤ k + 2`.
-/

open ArithmeticFunction.sigma

private lemma sigma_zero_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 0 p = 2 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  norm_num

private lemma coprime_of_pos_lt_prime {m p : ℕ} (hm : 0 < m) (hlt : m < p) (hp : p.Prime) :
    m.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun hdvd => not_lt_of_ge (Nat.le_of_dvd hm hdvd) hlt).symm

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R5_H2_R1.H1 := by
  have hs2 : ArithmeticFunction.sigma 0 2 = 2 := by decide
  have hs3 : ArithmeticFunction.sigma 0 3 = 2 := by decide
  have hs4 : ArithmeticFunction.sigma 0 4 = 3 := by decide
  have hs5 : ArithmeticFunction.sigma 0 5 = 2 := by decide
  have hs6 : ArithmeticFunction.sigma 0 6 = 4 := by decide
  intro t ht ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ k hk1 hk6
  interval_cases k
  · rw [sigma_zero_prime hp1]
    omega
  · have hmul : 120 * t - 2 = 2 * (60 * t - 1) := by omega
    rw [hmul, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (coprime_of_pos_lt_prime (by omega) (by omega) hp2), hs2, sigma_zero_prime hp2]
    omega
  · have hmul : 120 * t - 3 = 3 * (40 * t - 1) := by omega
    rw [hmul, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (coprime_of_pos_lt_prime (by omega) (by omega) hp3), hs3, sigma_zero_prime hp3]
    omega
  · have hmul : 120 * t - 4 = 4 * (30 * t - 1) := by omega
    rw [hmul, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (coprime_of_pos_lt_prime (by omega) (by omega) hp4), hs4, sigma_zero_prime hp4]
    omega
  · have hmul : 120 * t - 5 = 5 * (24 * t - 1) := by omega
    rw [hmul, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (coprime_of_pos_lt_prime (by omega) (by omega) hp5), hs5, sigma_zero_prime hp5]
    omega
  · have hmul : 120 * t - 6 = 6 * (20 * t - 1) := by omega
    rw [hmul, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (coprime_of_pos_lt_prime (by omega) (by omega) hp6), hs6, sigma_zero_prime hp6]
    omega
