import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R10.H2.R1.H2.R1.H2.R1
-- Splits the finiteness of unitary perfect numbers with v2(n) >= 6 into v2(n) = 6 and v2(n) >= 7.

namespace OMA.R_Erdos1052_erdos_1052_R10_H2_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Unitary perfect numbers with exact 2-adic valuation 6. -/
def H1 : Prop :=
  {n : ℕ | (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) ∧
    padicValNat 2 n = 6 ∧ 5 ≤ n.primeFactors.card ∧
    2 ≤ n.factorization 3 ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ q ∈ n.primeFactors.erase 2, padicValNat 2 (1 + q ^ n.factorization q) =
      padicValNat 2 n + 1}.Finite

/-- Unitary perfect numbers with 2-adic valuation at least 7. -/
def H2 : Prop :=
  {n : ℕ | (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) ∧
    7 ≤ padicValNat 2 n ∧ 5 ≤ n.primeFactors.card ∧
    2 ≤ n.factorization 3 ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ q ∈ n.primeFactors.erase 2, padicValNat 2 (1 + q ^ n.factorization q) =
      padicValNat 2 n + 1}.Finite

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R10_H2_R1_H2_R1.H2 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro n ⟨ha, h6, hcard, h3, hdv, hsum⟩
  by_cases hv : padicValNat 2 n = 6
  · exact Or.inl ⟨ha, hv, hcard, h3, hdv, hsum⟩
  · exact Or.inr ⟨ha, by omega, hcard, h3, hdv, hsum⟩

end OMA.R_Erdos1052_erdos_1052_R10_H2_R1_H2_R1_H2_R1
