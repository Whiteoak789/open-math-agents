import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1

/-! Separate the base case N = 1 from higher odd bounds N >= 3. -/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1_H2_R1

open Filter Topology
open OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1

/-- Base case N = 1. -/
def H1 : Prop :=
  ∀ (ε δ : ℝ), 0 < ε → 0 < δ →
    ∃ s : ℝ, 1 < s ∧ s ≤ 1 + δ ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 1 < p) →
        ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, p.Prime ∧ 1 < p) ∧
          ∀ c : ℝ, Tendsto (fun t : ℝ => (t-1) *
            ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^t else 0)
            (𝓝[>] 1) (𝓝 c) →
            (∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^s else 0) ≤ ε + c/(s-1)

/-- Higher odd bounds N >= 3. -/
def H2 : Prop :=
  ∀ (N : ℕ) (ε δ : ℝ), N % 2 ≠ 0 → 3 ≤ N → 0 < ε → 0 < δ →
    ∃ s : ℝ, 1 < s ∧ s ≤ 1 + δ ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ N < p) →
        ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, p.Prime ∧ N < p) ∧
          ∀ c : ℝ, Tendsto (fun t : ℝ => (t-1) *
            ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^t else 0)
            (𝓝[>] 1) (𝓝 c) →
            (∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^s else 0) ≤ ε + c/(s-1)

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 N ε δ hodd hε hδ
  by_cases h1n : N = 1
  · subst h1n; exact h1 ε δ hε hδ
  · exact h2 N ε δ hodd (by omega) hε hδ

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1_H2_R1
