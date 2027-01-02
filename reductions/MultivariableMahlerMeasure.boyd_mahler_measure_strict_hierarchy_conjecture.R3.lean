import FormalConjectures.Wikipedia.MultivariableMahlerMeasure
import Mathlib

-- Reduction MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture.R3 of MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture
-- Credit: @Zauberio

/-!
# Explicit Polynomial-Witness Formulation of Boyd's Strict Hierarchy Conjecture
-/

namespace OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R3

open MultivariableMahlerMeasure

/-- For `n ≥ 1`, `L_n ⊆ L_{n+1}` and some nonzero `P ∈ ℤ[X_0,...,X_n]` has `m(P) ∉ L_n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    intLogMahlerSet n ⊆ intLogMahlerSet (n + 1) ∧
    ∃ P : MvPolynomial (Fin (n + 1)) ℤ,
      P ≠ 0 ∧ MvPolynomial.logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P) ∉ intLogMahlerSet n

/-- Witnessing polynomial `P ≠ 0` outside `intLogMahlerSet n` certifies strict inclusion `L_n ⊂ L_{n+1}`. -/
def H2 : Prop :=
  ∀ n : ℕ,
    intLogMahlerSet n ⊆ intLogMahlerSet (n + 1) →
    (∃ P : MvPolynomial (Fin (n + 1)) ℤ,
      P ≠ 0 ∧ MvPolynomial.logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P) ∉ intLogMahlerSet n) →
    intLogMahlerSet n ⊂ intLogMahlerSet (n + 1)

theorem main : H1 → H2 → type_of% @MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture := by
  intro h1 h2 n hn
  obtain ⟨hsub, hwit⟩ := h1 n hn
  exact h2 n hsub hwit

end OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R3
