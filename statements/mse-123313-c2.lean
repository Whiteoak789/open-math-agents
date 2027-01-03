-- corrects: mse-123313
import Mathlib

/-!
# Does the order of the vertices matter for an inscribed square?

Source: https://math.stackexchange.com/questions/123313

The question asks for a Jordan curve that needs the freedom to ignore
vertex order. Exhibiting one square traversed out of order leaves open the
possibility of a different square in order on that same curve.

Parametrize the curve once on [0,1], identifying only the endpoints.
Use [0,1) for the four parameters so each vertex has one representative.
A square is nondegenerate. Both directions around its boundary are allowed,
and the starting vertex is free.
-/

namespace OMA.S_mse_123313_c2

def jordan (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1)

def square (a b c d : ℂ) : Prop :=
  a ≠ b ∧ c = b + (d - a) ∧
    (d - a = Complex.I * (b - a) ∨ d - a = -Complex.I * (b - a))

def inscribed (γ : ℝ → ℂ) : Prop :=
  ∃ r s t u : ℝ, r ∈ Set.Ico (0 : ℝ) 1 ∧ s ∈ Set.Ico (0 : ℝ) 1 ∧
    t ∈ Set.Ico (0 : ℝ) 1 ∧ u ∈ Set.Ico (0 : ℝ) 1 ∧
    square (γ r) (γ s) (γ t) (γ u)

def inOrder (γ : ℝ → ℂ) : Prop :=
  ∃ r s t u : ℝ, 0 ≤ r ∧ r < s ∧ s < t ∧ t < u ∧ u < 1 ∧
    square (γ r) (γ s) (γ t) (γ u)

theorem main :
    ∃ γ : ℝ → ℂ, jordan γ ∧ inscribed γ ∧ ¬ inOrder γ := by sorry

end OMA.S_mse_123313_c2
