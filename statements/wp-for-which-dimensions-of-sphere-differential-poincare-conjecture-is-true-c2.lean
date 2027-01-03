-- corrects: wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true
import Mathlib

/-!
# The dimensions above 4 in which the smooth Poincaré conjecture is true

Source: https://en.wikipedia.org/wiki/Generalized_Poincar%C3%A9_conjecture
In the smooth category the generalized Poincaré conjecture says that a smooth n-manifold homotopy
equivalent to the n-sphere is diffeomorphic to it. The source: "True in some dimensions including
1, 2, 3, 5, 6, 12, 56 and 61. This list includes all odd dimensions for which the conjecture is
true. For even dimensions, it is true only for those on the list, possibly dimension 4, and possibly
some additional dimensions ≥ 64 (though it is conjectured that there are none such)."
The conjecture is Conjecture 1.17 of Wang and Xu, *The triviality of the 61-stem in the stable
homotopy groups of spheres*, https://arxiv.org/abs/1601.02184: in dimensions above 4 the only
spheres with a unique smooth structure are those of dimension 5, 6, 12, 56 and 61.

**What was wrong.** The list of dimensions was compared with all natural numbers, and it forgot
dimension 0, where the conjecture is true for a trivial reason. The accepted disproof uses only
dimension 0. The manifolds were also not assumed to be Hausdorff.

**What changed.** The dimension is at least 5, as in the conjecture of Wang and Xu, and the manifolds
are Hausdorff. Dimension 4 is a separate open problem.

Notes.
* A Hausdorff n-manifold homotopy equivalent to the n-sphere is compact, so no other condition on
  the manifold is needed.
* In dimensions above 4 a homotopy sphere is homeomorphic to the sphere, so the two forms of the
  question (homotopy spheres, and smooth structures on the sphere) agree.
* All odd dimensions are known, and so are the even dimensions below 140 (Behrens, Hill, Hopkins and
  Mahowald, https://arxiv.org/abs/1708.06854). The open part is that there is an exotic sphere in
  every even dimension from 140 on.
-/

namespace OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true_c2

/-- The smooth Poincaré conjecture in dimension `n`: every Hausdorff smooth `n`-manifold homotopy
equivalent to the `n`-sphere is diffeomorphic to it. -/
def SmoothPoincare (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M],
    ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M n

/-- Above dimension 4 the smooth Poincaré conjecture is true exactly for 5, 6, 12, 56 and 61. -/
theorem main : ∀ n : ℕ, 4 < n →
    (SmoothPoincare n ↔ n = 5 ∨ n = 6 ∨ n = 12 ∨ n = 56 ∨ n = 61) := by sorry

end OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true_c2
