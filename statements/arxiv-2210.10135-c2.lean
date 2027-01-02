-- corrects: arxiv-2210.10135
import Mathlib

/-!
# Non-nested monochromatic matchings in 2-colored ordered complete graphs

Source: https://arxiv.org/abs/2210.10135, "Monochromatic spanning trees and matchings in ordered
complete graphs", version 2, Conjecture 2.5: "Every 2-colored ordered complete graph on [3n - 1]
contains a monochromatic non-nested matching of size n."

**What was wrong.** The old statement was the negation of Conjecture 4.1 of the source, for any number
of colors. That conjecture has a counterexample for each number of colors from three on and each size
from three on (Hexagon preprint 2610.00329, October 2026), so its negation is settled.

**What changed.** This is the conjecture for two colors, Conjecture 2.5 of the source. The
counterexamples need a third color, and their author says that the two-color problem is outside
their scope. It is also Problem 1.1 of the open problems in arXiv:2511.02892 (November 2025).

Notes.
* The vertices are 0, ..., 3n - 2 in their usual order. The edge with the ends a < b has the color
  c a b. The values c a b with b ≤ a are not used.
* A matching of size n is given by the left ends a 0, ..., a (n - 1) and the right ends
  b 0, ..., b (n - 1), all different.
* Two edges are nested if both ends of one lie strictly between the ends of the other.
* The source proves the case n ≤ 3, and the result with 4n - 3 vertices. With 3n - 2 vertices it is
  false, even without the condition on nested edges.
-/

namespace OMA.S_arxiv_2210_10135_c2

/-- The edges {a i, b i} with a i < b i form a matching: no two of them have a common end. -/
def IsMatching {m n : ℕ} (a b : Fin n → Fin m) : Prop :=
  (∀ i, a i < b i) ∧
    ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ b j

/-- No edge lies strictly between the two ends of another edge. -/
def NonNested {m n : ℕ} (a b : Fin n → Fin m) : Prop :=
  ∀ i j, ¬ (a i < a j ∧ b j < b i)

/-- Every 2-coloring of the edges of the ordered complete graph on 3n - 1 vertices has a
monochromatic non-nested matching with n edges. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ c : Fin (3 * n - 1) → Fin (3 * n - 1) → Fin 2,
      ∃ (color : Fin 2) (a b : Fin n → Fin (3 * n - 1)),
        IsMatching a b ∧ NonNested a b ∧ ∀ i, c (a i) (b i) = color := by sorry

end OMA.S_arxiv_2210_10135_c2
