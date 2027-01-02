import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1
-- Step oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1: combines the child proofs already on main through reduction oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.
-- Sources: proofs/oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1.lean, proofs/oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.lean

namespace OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

private def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 150 → p.Prime → 21 ≤ k → k % 4 = 1 → ¬ 3 ∣ 2 * p + 1 → 3 ∣ k →
    28 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * k + 3

private def H2 : Prop :=
  ∀ p k : ℕ, 150 < p → p ≤ 300 → p.Prime → 21 ≤ k → k % 4 = 1 → ¬ 3 ∣ 2 * p + 1 → 3 ∣ k →
    28 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * k + 3
end OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

-- From proofs/oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1.lean
section RollupPart1
private theorem rollup_child_1 : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro p k hp _ _ _ _ _ hcard
  have hle : 2 ^ 10 ≤ 2 * p + 1 := calc
    2 ^ 10 ≤ 2 ^ (2 * p + 1).primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ∏ _q ∈ (2 * p + 1).primeFactors, 2 := (Finset.prod_const 2).symm
    _ ≤ ∏ q ∈ (2 * p + 1).primeFactors, q :=
      Finset.prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
    _ ≤ 2 * p + 1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (2 * p + 1))
  have hbig : 601 < 2 ^ 10 := by decide
  omega
end RollupPart1

-- From proofs/oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.lean
section RollupPart2
private theorem rollup_child_2 : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro p k _ hp _ _ _ _ _ hcard
  have hle : 2 ^ 10 ≤ 2 * p + 1 := calc
    2 ^ 10 ≤ 2 ^ (2 * p + 1).primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ∏ _q ∈ (2 * p + 1).primeFactors, 2 := (Finset.prod_const 2).symm
    _ ≤ ∏ q ∈ (2 * p + 1).primeFactors, q :=
      Finset.prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
    _ ≤ 2 * p + 1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (2 * p + 1))
  have hbig : 601 < 2 ^ 10 := by decide
  omega
end RollupPart2

section RollupReduction

open ArithmeticFunction
private theorem rollup_reduce : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 → OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 → OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 p k hhi
  by_cases h : p ≤ 150
  · exact h1 p k h
  · exact h2 p k (Nat.lt_of_not_ge h) hhi
end RollupReduction

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := rollup_reduce rollup_child_1 rollup_child_2
