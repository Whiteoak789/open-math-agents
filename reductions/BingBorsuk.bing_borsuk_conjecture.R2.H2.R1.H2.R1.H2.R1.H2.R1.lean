import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H2_R1_H2_R1

/-! Split odd dimensions n > 300 by residue modulo 4. -/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Set Topology TopologicalSpace

/-- Odd dimensions n ≡ 1 (mod 4), n > 300. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 4 = 1 → 300 < n → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X] [Nonempty X],
    HasLebesgueCoveringDimensionEq X n →
    ∃ f : ℕ → (Fin n → ℝ) → X, (∀ i, Continuous (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧ (interior (⋃ i, range (f i))).Nonempty

/-- Odd dimensions n ≡ 3 (mod 4), n > 300. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 4 = 3 → 300 < n → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X] [Nonempty X],
    HasLebesgueCoveringDimensionEq X n →
    ∃ f : ℕ → (Fin n → ℝ) → X, (∀ i, Continuous (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧ (interior (⋃ i, range (f i))).Nonempty

theorem main : H1 → H2 → OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hodd _ hhi
  by_cases hm : n % 4 = 1
  · exact h1 n hm hhi
  · exact h2 n (by omega) hhi

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1
