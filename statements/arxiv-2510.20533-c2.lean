-- corrects: arxiv-2510.20533
import Mathlib

/-!
# Existence of an optimal domain for the helicity isoperimetric problem

Source: https://arxiv.org/abs/2510.20533, Introduction, (1.10) and (1.11): "find
sup_{vol(Ω) = V} λ₊(Ω) where the supremum is taken among bounded smooth domains of fixed volume
[...] The existence of optimal domains for (1.11) remains an open problem". The problem goes back to
Cantarella, DeTurck, Gluck and Teytel (J. Math. Phys. 41 (2000), 5615).

**What was wrong.** The statement was an elementary estimate for (1 - √(1 - z)) / z from the proof
of Lemma 3.5 of the source. Domains and helicity did not appear.

**What changed.** The existence of an optimal domain is stated, for each volume V > 0.

Notes.
* The helicity of a vector field B on Ω is H(B) = ∫_Ω B · BS(B), where BS(B)(x) =
  (1 / 4π) ∫_Ω B(y) × (x - y) / |x - y|³ dy. The product B(x) · (B(y) × (x - y)) is the determinant
  with the rows B(x), B(y), x - y.
* By (1.10) of the source, λ₊(Ω) is the supremum of H(B) / ‖B‖² over the fields B ≠ 0 on Ω that
  are free of divergence and tangent to the boundary, and it is attained by an eigenfield that is
  smooth up to the boundary. So Ω is optimal if and only if there is such a smooth field B on Ω
  whose quotient H(B) / ‖B‖² is at least the quotient of each smooth field B' on each domain Ω'
  with the
  same volume. This is the statement, with the denominators multiplied out.
* A bounded smooth domain is a connected bounded open set {ρ < 0}, where ρ is a smooth function on
  ℝ³ whose derivative is not 0 at the zeros of ρ. The boundary is then {ρ = 0}, and B is tangent to
  it if the derivative of ρ along B is 0 there. Each bounded domain with a smooth boundary has
  such a
  function. A field that is smooth up to the boundary is the restriction of a smooth field on ℝ³.
* By scaling, the answer does not depend on V.
* The source gives no expected answer. Existence is stated here. A proof that no optimal domain
  exists would answer the question too. Known: an optimal domain exists in the class of the convex
  domains and in the class of the domains with a uniform ball condition.
-/

namespace OMA.S_arxiv_2510_20533_c2

open MeasureTheory
open scoped ContDiff

/-- The space ℝ³ with the Euclidean norm. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Ω is a bounded domain with smooth boundary, and ρ is a defining function. -/
def IsSmoothDomain (Ω : Set Space) (ρ : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ Ω = {x | ρ x < 0} ∧ (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧
  IsConnected Ω ∧ Bornology.IsBounded Ω

/-- B is a smooth field without divergence on Ω that is tangent to the boundary. -/
def IsAdmissible (Ω : Set Space) (ρ : Space → ℝ) (B : Space → Space) : Prop :=
  ContDiff ℝ ∞ B ∧
  (∀ x ∈ Ω, ∑ i : Fin 3, (fderiv ℝ B x (EuclideanSpace.single i 1)) i = 0) ∧
  ∀ x, ρ x = 0 → fderiv ℝ ρ x (B x) = 0

/-- The triple product u · (v × w). -/
noncomputable def triple (u v w : Space) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The helicity of B on Ω. -/
noncomputable def helicity (Ω : Set Space) (B : Space → Space) : ℝ :=
  1 / (4 * Real.pi) * ∫ x in Ω, ∫ y in Ω, triple (B x) (B y) (x - y) / ‖x - y‖ ^ 3

/-- The square of the L² norm of B on Ω. -/
noncomputable def energy (Ω : Set Space) (B : Space → Space) : ℝ :=
  ∫ x in Ω, ‖B x‖ ^ 2

/-- For each volume there is a domain with the largest quotient of helicity and energy. -/
theorem main : ∀ V : ℝ, 0 < V →
    ∃ (Ω : Set Space) (ρ : Space → ℝ) (B : Space → Space),
      IsSmoothDomain Ω ρ ∧ volume Ω = ENNReal.ofReal V ∧ IsAdmissible Ω ρ B ∧ 0 < energy Ω B ∧
      ∀ (Ω' : Set Space) (ρ' : Space → ℝ) (B' : Space → Space),
        IsSmoothDomain Ω' ρ' → volume Ω' = ENNReal.ofReal V → IsAdmissible Ω' ρ' B' →
          helicity Ω' B' * energy Ω B ≤ helicity Ω B * energy Ω' B' := by
  sorry

end OMA.S_arxiv_2510_20533_c2
