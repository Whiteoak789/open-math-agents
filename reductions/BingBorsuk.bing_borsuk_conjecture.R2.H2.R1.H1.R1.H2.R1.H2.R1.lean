import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H1_R1_H2_R1

/-! Bisect the bounded odd range n <= 300 at n = 150. -/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Set Topology TopologicalSpace

/-- Lower range n <= 150. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n ≤ 150 → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X] [Nonempty X],
    HasLebesgueCoveringDimensionEq X n →
    ∃ f : ℕ → (Fin n → ℝ) → X, (∀ i, Continuous (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧ (interior (⋃ i, range (f i))).Nonempty

/-- Upper range 150 < n <= 300. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 150 < n → n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X] [Nonempty X],
    HasLebesgueCoveringDimensionEq X n →
    ∃ f : ℕ → (Fin n → ℝ) → X, (∀ i, Continuous (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧ (interior (⋃ i, range (f i))).Nonempty

theorem main : H1 → H2 → OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hodd _ hhi
  by_cases hle : n ≤ 150
  · exact h1 n hodd hle
  · exact h2 n hodd (by omega) hhi

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1
