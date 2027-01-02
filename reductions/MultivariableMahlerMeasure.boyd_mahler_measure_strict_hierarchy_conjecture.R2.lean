import FormalConjectures.Wikipedia.MultivariableMahlerMeasure
import Mathlib

-- Reduction MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture.R2 of MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture
-- Credit: @Zauberio

/-!
# Inclusion-Plus-Separation Formulation of Boyd's Strict Hierarchy Conjecture
-/

namespace OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R2

open MultivariableMahlerMeasure

/-- For `n ≥ 1`, `L_n ⊆ L_{n+1}` and there exists a value `m ∈ L_{n+1} \ L_n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    intLogMahlerSet n ⊆ intLogMahlerSet (n + 1) ∧
    ∃ m : ℝ, m ∈ intLogMahlerSet (n + 1) ∧ m ∉ intLogMahlerSet n

/-- Set-theoretic strict-subset criterion `A ⊆ B ∧ (∃ m ∈ B, m ∉ A) → A ⊂ B`. -/
def H2 : Prop :=
  ∀ A B : Set ℝ, A ⊆ B → (∃ m : ℝ, m ∈ B ∧ m ∉ A) → A ⊂ B

theorem main : H1 → H2 → type_of% @MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture := by
  intro h1 h2 n hn
  obtain ⟨hsub, hsep⟩ := h1 n hn
  exact h2 _ _ hsub hsep

end OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R2
