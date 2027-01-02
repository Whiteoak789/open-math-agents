import FormalConjectures.Wikipedia.Singmaster
import Mathlib

-- Reduction Singmaster.singmaster.R3 of Singmaster.singmaster
-- Credit: @Zauberio

/-!
# Upper-Triangular Pascal Symmetry Reduction (`2 * k ≤ n`) for Singmaster's Conjecture
-/

namespace OMA.R_Singmaster_singmaster_R3

open Singmaster

/-- Uniform multiplicity bound `M` in the left half of Pascal's triangle (`1 ≤ k ∧ 2 * k ≤ n`). -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ t : ℕ, 1 < t →
    {p : ℕ × ℕ | 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = t}.Finite ∧
    {p : ℕ × ℕ | 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = t}.ncard ≤ M

/-- Symmetry doubling via `Nat.choose_symm`: a left-half bound `M` gives full Singmaster bound `2 * M`. -/
def H2 : Prop :=
  ∀ (M t : ℕ), 1 < t →
    {p : ℕ × ℕ | 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = t}.Finite →
    {p : ℕ × ℕ | 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = t}.ncard ≤ M →
    (Singmaster.solutions t).Finite ∧ (Singmaster.solutions t).ncard ≤ 2 * M

theorem main : H1 → H2 → type_of% @Singmaster.singmaster := by
  rintro ⟨M, hM⟩ hSym
  refine ⟨2 * M, fun t ht => ?_⟩
  obtain ⟨hfin, hcard⟩ := hM t ht
  exact hSym M t ht hfin hcard

end OMA.R_Singmaster_singmaster_R3
