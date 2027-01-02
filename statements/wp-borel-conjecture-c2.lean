-- corrects: wp-borel-conjecture
import Mathlib

/-!
# Borel conjecture

Source: https://en.wikipedia.org/wiki/Borel_conjecture , section on the precise formulation: for
closed aspherical topological manifolds M and N and a homotopy equivalence f from M to N, "The Borel
conjecture states that the map f is homotopic to a homeomorphism."

**What was wrong.** The first statement asked only that M and N are homeomorphic. The source gives
this as a consequence of the conjecture, so it is weaker.

**What changed.** The homeomorphism is now homotopic to the given homotopy equivalence f.

Notes.
* A closed manifold of dimension n is a compact, connected, Hausdorff, second countable space that
  is locally modelled on ℝⁿ, without boundary.
* Aspherical: path connected, and the homotopy groups of degree k ≥ 2 are trivial.
* The dimensions of M and N are not assumed to be equal. This follows from the homotopy equivalence.
-/

namespace OMA.S_wp_borel_conjecture_c2

/-- `M` is a closed topological manifold of dimension `n`. -/
class ClosedManifold (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop where
  compact : CompactSpace M
  connected : ConnectedSpace M
  t2 : T2Space M
  secondCountable : SecondCountableTopology M

/-- `M` is aspherical. -/
def Aspherical (M : Type) [TopologicalSpace M] : Prop :=
  PathConnectedSpace M ∧ ∀ (k : ℕ), 2 ≤ k → ∀ x : M, Subsingleton (HomotopyGroup (Fin k) M x)

/-- **Borel's conjecture.** Every homotopy equivalence between closed aspherical manifolds is
homotopic to a homeomorphism. -/
theorem main :
    ∀ (m n : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
      ClosedManifold m M → ClosedManifold n N → Aspherical M → Aspherical N →
      ∀ f : ContinuousMap.HomotopyEquiv M N, ∃ h : M ≃ₜ N,
        ContinuousMap.Homotopic f.toFun h.toHomotopyEquiv.toFun := by
  sorry

end OMA.S_wp_borel_conjecture_c2
