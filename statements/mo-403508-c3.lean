-- corrects: mo-403508-c2
import Mathlib

/-!
# The Koszul differential of a top form on a complement

Source: https://mathoverflow.net/questions/403508

This states the full scalar Koszul differential identity on the ambient Lie algebra.
The mixed-input trace calculation in `mo-403508-c2` accounts for its component
with one subalgebra input. Here the top form is pulled back along the projection
to the complement, and the right side is the wedge with the trace covector.
The bracket sign in one-based indices is `(-1)^(i+j)`. The trace is on the
quotient by the subalgebra, identified linearly with the complement, as in the
quotient determinant character used on page 140 of the cited paper.

A linear complement suffices. This includes the case of a complement that is
itself a Lie subalgebra.
-/

namespace OMA.S_mo_403508_c3

variable {G K R : Type} [LieRing G] [LieAlgebra ℝ G]
  [LieRing K] [LieAlgebra ℝ K] [AddCommGroup R] [Module ℝ R]

/-- Insert the bracket of the first two arguments in the first slot of the form. -/
noncomputable def bracketInsert {m : ℕ} (v : G [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    G →ₗ[ℝ] G →ₗ[ℝ] G [⋀^Fin m]→ₗ[ℝ] ℝ :=
  { toFun := fun x => v.curryLeft ∘ₗ LieAlgebra.ad ℝ G x
    map_add' := by intro x y; ext z; simp [add_lie]
    map_smul' := by intro c x; ext z; simp [smul_lie] }

/-- The scalar Chevalley–Eilenberg differential. In positive degree, the two
alternating sums count each unordered pair twice. For zero-based indices
`i < j`, removing `i` first gives the sign `(-1)^(i+j-1)` before the
overall minus sign. Degree zero has zero differential. -/
noncomputable def koszul : {n : ℕ} →
    (G [⋀^Fin n]→ₗ[ℝ] ℝ) → (G [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ)
  | 0, _ => 0
  | _ + 1, v =>
      (- (2 : ℝ)⁻¹) •
        AlternatingMap.alternatizeUncurryFin
          (AlternatingMap.alternatizeUncurryFinLM ∘ₗ bracketInsert v)

/-- Exterior multiplication by a covector on the left. -/
noncomputable def wedgeCovector {n : ℕ} (t : G →ₗ[ℝ] ℝ) (v : G [⋀^Fin n]→ₗ[ℝ] ℝ) :
    G [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ :=
  AlternatingMap.alternatizeUncurryFin (t.smulRight v)

/-- The adjoint action of the subalgebra on the quotient in complement coordinates. -/
noncomputable def quotientAction (a : K →ₗ⁅ℝ⁆ G) (b : R →ₗ[ℝ] G) (p : G →ₗ[ℝ] R) (k : K) :
    R →ₗ[ℝ] R :=
  p ∘ₗ ((LieAlgebra.ad ℝ G (a k)) ∘ₗ b)

/-- The trace character of the quotient, extended by zero on the complement
using the dual basis of the subalgebra. -/
noncomputable def traceCovector {ι : Type} [Fintype ι]
    (B : Module.Basis ι ℝ K) (a : K →ₗ⁅ℝ⁆ G) (b : R →ₗ[ℝ] G) (e : G ≃ₗ[ℝ] K × R) :
    G →ₗ[ℝ] ℝ :=
  ∑ i, LinearMap.trace ℝ R (quotientAction a b (LinearMap.snd ℝ K R ∘ₗ e.toLinearMap) (B i)) •
    (B.coord i ∘ₗ LinearMap.fst ℝ K R ∘ₗ e.toLinearMap)

theorem main : ∀ [FiniteDimensional ℝ R] {ι : Type} [Fintype ι]
    (a : K →ₗ⁅ℝ⁆ G) (b : R →ₗ[ℝ] G) (e : G ≃ₗ[ℝ] K × R)
    (ha : ∀ k, e (a k) = (k, 0)) (hb : ∀ r, e (b r) = (0, r))
    (B : Module.Basis ι ℝ K) {n : ℕ} (hn : Module.finrank ℝ R = n)
    (v : R [⋀^Fin n]→ₗ[ℝ] ℝ),
    let v' := v.compLinearMap (LinearMap.snd ℝ K R ∘ₗ e.toLinearMap)
    koszul v' = -wedgeCovector (traceCovector B a b e) v' := by sorry

end OMA.S_mo_403508_c3
