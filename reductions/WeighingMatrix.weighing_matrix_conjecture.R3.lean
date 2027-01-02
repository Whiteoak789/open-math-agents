import FormalConjectures.Wikipedia.WeighingMatrix
import Mathlib

-- Reduction WeighingMatrix.weighing_matrix_conjecture.R3 of WeighingMatrix.weighing_matrix_conjecture
-- Credit: @Zauberio

/-!
# Nontrivial-Weight Reduction (`2 ≤ w ≤ 4 * m`) for the Weighing Matrix Conjecture
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R3

open WeighingMatrix

/-- Weighing matrix conjecture for nontrivial weights `2 ≤ w ≤ 4 * m`. -/
def H1 : Prop :=
  ∀ m w : ℕ, 1 ≤ m → 2 ≤ w → w ≤ 4 * m → ∃ W, IsWeighingMatrix (n := 4 * m) w W

/-- Trivial weights `w = 0` (zero matrix) and `w = 1` (identity matrix) exist in every order `4 * m`. -/
def H2 : Prop :=
  ∀ m : ℕ, (∃ W, IsWeighingMatrix (n := 4 * m) 0 W) ∧ (∃ W, IsWeighingMatrix (n := 4 * m) 1 W)

theorem main : H1 → H2 → type_of% @WeighingMatrix.weighing_matrix_conjecture := by
  intro h1 h2 m w hm hw
  rcases (by omega : w = 0 ∨ w = 1 ∨ 2 ≤ w) with rfl | rfl | hw2
  · exact (h2 m).1
  · exact (h2 m).2
  · exact h1 m w hm hw2 hw

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R3
