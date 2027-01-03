import OMAStatements.S_arxiv_2407_20169_c2

-- Reduction arxiv-2407.20169-c2.R1 of On separability in discrete geometry
-- Credit: @adavidzh

namespace OMA.R_arxiv_2407_20169_c2_R1
open OMA.S_arxiv_2407_20169_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ K : Set (EuclideanSpace ℝ (Fin d)),
      Convex ℝ K → IsCompact K → (interior K).Nonempty →
      ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (τ : Fin n → ℝ),
        (∀ i, 0 < τ i) → NonSeparable (fun i => homothet K (x i) (τ i)) →
        ∃ z : EuclideanSpace ℝ (Fin d),
          (⋃ i, homothet K (x i) (τ i)) ⊆ homothet K z (c * ∑ i, τ i)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ K : Set (EuclideanSpace ℝ (Fin d)),
      Convex ℝ K → IsCompact K → (interior K).Nonempty →
      ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (τ : Fin n → ℝ),
        (∀ i, 0 < τ i) → NonSeparable (fun i => homothet K (x i) (τ i)) →
        ∃ z : EuclideanSpace ℝ (Fin d),
          (⋃ i, homothet K (x i) (τ i)) ⊆ homothet K z (c * ∑ i, τ i)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2407_20169_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_arxiv_2407_20169_c2_R1
