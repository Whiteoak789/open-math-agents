import OMAStatements.S_arxiv_2207_14053_c2

-- Reduction arxiv-2207.14053-c2.R1 of Distribution of primes represented by polynomials and Multiple Dedekind zeta functions
-- Credit: @adavidzh

namespace OMA.R_arxiv_2207_14053_c2_R1
open OMA.S_arxiv_2207_14053_c2
open Filter MeasureTheory Polynomial Set
open scoped Topology Interval

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : ℤ[X]), n % 2 = 0 → 0 < n →
    ((Irreducible p ∧ p.natDegree = n) ∨ (n = 1 ∧ IsUnit p)) →
    (∀ q : ℕ, q.Prime → ∃ a b : ℤ, ¬ (q : ℤ) ∣ binaryValue n p a b) →
    ∀ T T₀ : ℝ, 0 < T → T < T₀ → 0 < slopeMass n p T₀ →
    Tendsto (fun M : ℕ ↦ (primeCount n p M T : ℝ) / primeCount n p M T₀)
      atTop (𝓝 (slopeMass n p T / slopeMass n p T₀))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p : ℤ[X]), n % 2 ≠ 0 → 0 < n →
    ((Irreducible p ∧ p.natDegree = n) ∨ (n = 1 ∧ IsUnit p)) →
    (∀ q : ℕ, q.Prime → ∃ a b : ℤ, ¬ (q : ℤ) ∣ binaryValue n p a b) →
    ∀ T T₀ : ℝ, 0 < T → T < T₀ → 0 < slopeMass n p T₀ →
    Tendsto (fun M : ℕ ↦ (primeCount n p M T : ℝ) / primeCount n p M T₀)
      atTop (𝓝 (slopeMass n p T / slopeMass n p T₀))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2207_14053_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n p
  by_cases hc : n % 2 = 0
  · exact @h1 n p hc
  · exact @h2 n p hc

end OMA.R_arxiv_2207_14053_c2_R1
