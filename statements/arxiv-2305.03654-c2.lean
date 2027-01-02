-- corrects: arxiv-2305.03654
import Mathlib

/-!
# Monotonicity of the speed and of the reaction width of traveling flame fronts

Source: https://arxiv.org/abs/2305.03654 (version 1), Section 4, Conjecture 4.1: "The velocity of
propagation c*(θ, Λ, α) is a decreasing function of all of its arguments whereas the reaction width
R*(θ, Λ, α) is a decreasing function of θ and an increasing function of Λ and α."

**What was wrong.** The statement was the pair of integral identities (2.16)-(2.17) of the source,
which are routine.

**What changed.** Conjecture 4.1 is stated, for the front problem (2.1)-(2.5) of the source.

Notes.
* The parameters are the ignition temperature θ in (0, 1), the inverse Lewis number Λ > 0 and the
  reaction order α in (0, 1). For each triple, a traveling front exists and it is unique, with its
  speed c and its width R (Theorem 2.1 of the source and the earlier work quoted there). So c* and
  R* are functions of the parameters. In the statement they are given by the fronts themselves.
* Problem (2.1)-(2.5): u'' - c u' = 0 and Λ v'' - c v' = 0 for x < -R; u'' - c u' = -v^α and
  Λ v'' - c v' = v^α for -R < x < 0; v > 0 for x < 0; u → 0 and v → 1 as x → -∞; u, v, u', v' are
  continuous at -R; u(-R) = θ; u = 1, u' = 0, v = v' = 0 at x = 0.
* The functions p and q are the derivatives of u and v. The functions are extended by u = 1, v = 0
  for x ≥ 0, as in the source. So u and v are differentiable on the whole line with continuous
  derivatives, and the conditions at -R and at 0 are contained in this.
* Monotone is understood strictly. Two parameters are fixed and the third one increases.
* A numerical solution gives the conjectured signs for θ from 0.2 to 0.8, Λ from 0.2 to 5 and α from
  0.1 to 0.6. A computation by hand of the limits Λ → 0 and Λ → ∞ gives the same signs.
-/

namespace OMA.S_arxiv_2305_03654_c2

open Filter Topology

/-- There is a traveling front with speed c and reaction width R for the ignition temperature θ, the
inverse Lewis number Λ and the reaction order α. -/
def IsFront (θ Λ α c R : ℝ) : Prop :=
  0 < c ∧ 0 < R ∧ ∃ u v p q : ℝ → ℝ,
    (∀ x, HasDerivAt u (p x) x) ∧ (∀ x, HasDerivAt v (q x) x) ∧ Continuous p ∧ Continuous q ∧
    (∀ x, x < -R → HasDerivAt p (c * p x) x ∧ HasDerivAt q (c * q x / Λ) x) ∧
    (∀ x, -R < x → x < 0 →
      HasDerivAt p (c * p x - v x ^ α) x ∧ HasDerivAt q ((c * q x + v x ^ α) / Λ) x) ∧
    (∀ x, x < 0 → 0 < v x) ∧ (∀ x, 0 ≤ x → u x = 1 ∧ v x = 0) ∧ u (-R) = θ ∧
    Tendsto u atBot (𝓝 0) ∧ Tendsto v atBot (𝓝 1)

/-- The speed decreases in θ, in Λ and in α. The width decreases in θ and increases in Λ and in
α. -/
theorem main :
    (∀ θ₁ θ₂ Λ α c₁ c₂ R₁ R₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 → 0 < Λ → 0 < α → α < 1 →
      IsFront θ₁ Λ α c₁ R₁ → IsFront θ₂ Λ α c₂ R₂ → c₂ < c₁ ∧ R₂ < R₁) ∧
    (∀ θ Λ₁ Λ₂ α c₁ c₂ R₁ R₂ : ℝ, 0 < θ → θ < 1 → 0 < Λ₁ → Λ₁ < Λ₂ → 0 < α → α < 1 →
      IsFront θ Λ₁ α c₁ R₁ → IsFront θ Λ₂ α c₂ R₂ → c₂ < c₁ ∧ R₁ < R₂) ∧
    (∀ θ Λ α₁ α₂ c₁ c₂ R₁ R₂ : ℝ, 0 < θ → θ < 1 → 0 < Λ → 0 < α₁ → α₁ < α₂ → α₂ < 1 →
      IsFront θ Λ α₁ c₁ R₁ → IsFront θ Λ α₂ c₂ R₂ → c₂ < c₁ ∧ R₁ < R₂) := by
  sorry

end OMA.S_arxiv_2305_03654_c2
