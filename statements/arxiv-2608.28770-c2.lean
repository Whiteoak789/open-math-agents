-- corrects: arxiv-2608.28770
import Mathlib

/-!
# Minkowski sums with strictly convex Lipschitz graphs

Source: https://arxiv.org/abs/2608.28770 (Iosevich, Li, Palsson, Taylor and Yavicoli, Minkowski sums
with convex curves without pointwise Fourier decay), Question 7.5: "Does every strictly convex
Lipschitz graph Γ ⊂ R^2 satisfy T(Γ) = 1?"

**What was wrong.** The statement was the theorem of the abstract, the existence of one strictly
convex Lipschitz graph with T(Γ) = 1 and no Fourier decay, which the source proves.

**What changed.** Question 7.5 is stated, for every strictly convex Lipschitz graph.

Notes.
* This is a yes/no question of the source, stated on its affirmative side. A disproof answers it too.
* T(Γ) is the infimum of the t such that E + Γ has positive area for each compact set E in the plane
  of Hausdorff dimension larger than t, as in (1.2). The source notes T(Γ) ≥ 1 for every graph
  over an interval of positive length (1.3).
-/

open scoped Pointwise ENNReal NNReal
open MeasureTheory Set

namespace OMA.S_arxiv_2608_28770_c2

/-- The graph of f over the set s, as a subset of the plane. -/
def graphOver (f : ℝ → ℝ) (s : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun x : ℝ => !₂[x, f x]) '' s

/-- The threshold T(Γ) of (1.2). -/
noncomputable def T (Γ : Set (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E →
    t < dimH E → 0 < volume (E + Γ)}

/-- Question 7.5: every strictly convex Lipschitz graph over a compact interval has threshold 1. -/
theorem main : ∀ (a b : ℝ) (f : ℝ → ℝ), a < b → StrictConvexOn ℝ (Icc a b) f →
    (∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b)) → T (graphOver f (Icc a b)) = 1 := by sorry

end OMA.S_arxiv_2608_28770_c2
