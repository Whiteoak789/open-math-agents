import FormalConjectures.ErdosProblems.«679»

namespace OMA.R_Erdos679_erdos_679_parts_i_R2

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N,
    ∀ k : ℕ, K < k → k < n →
      (ArithmeticFunction.cardDistinctFactors (n - k) : ℝ) <
        (1 + ε) * Real.log k / Real.log (Real.log k)

def H2 : Prop :=
  ∀ P : ℕ → Prop, (∀ N : ℕ, ∃ n ≥ N, P n) → ∃ᶠ n in Filter.atTop, P n

theorem main : H1 → H2 → type_of% @Erdos679.erdos_679.parts.i := by
  intro h1 h2 ε hε
  obtain ⟨K, hK⟩ := h1 ε hε
  exact ⟨K, h2 _ hK⟩

end OMA.R_Erdos679_erdos_679_parts_i_R2
