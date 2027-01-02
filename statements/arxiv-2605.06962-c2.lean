-- corrects: arxiv-2605.06962
import Mathlib

/-!
# Maximizing measures of trigonometric polynomials and flowers

Source: https://arxiv.org/abs/2605.06962 (version 1), Conjecture 5.2: "Let n ∈ ℤ_{>0} be
odd. For the dynamics E₂ : T → T and the family of observables f(x) = a₁ cos(2πx) + b₁ sin(2πx) +
a₃ cos(6πx) + b₃ sin(6πx) + ... + a_n cos(2nπx) + b_n sin(2nπx), all maximizing measures are
supported in a flower with at most n petals." Flowers are Definitions 2.1 and 2.2.

**What was wrong.** All coefficients were allowed to be 0. For f = 0 every invariant measure is
maximizing, Lebesgue measure as well, and its support is the whole circle, which lies in no flower.
So the statement was false for a reason that has nothing to do with the question.

**What changed.** One of the coefficients a₁, b₁, a₃, b₃, ..., a_n, b_n must be different from 0.
The source does not write this, but its experiment takes the coefficients on the unit sphere.
Everything else is as before.

Notes.
* This is the exact condition against degenerate cases. If f has only odd frequencies and all
  invariant measures give it the same integral, then f = 0: f would be a constant plus g - g ∘ E₂,
  and averaging over the two preimages, which kills f, makes g constant.
* A preimage selector is η with E₂(η(x)) = x for all x, with finitely many jumps and no other
  discontinuity. At a jump both one-sided limits exist, they differ, and one of them is η(x). The
  flower is the closure of the image, and the number of petals is the number of jumps.
* The observable is the sum over the odd k ≤ n of a_k cos(2πkx) + b_k sin(2πkx), written with the
  real and the imaginary part of exp(2πikx). Coefficients with other indices play no role.
* A lower degree is allowed (a_n = b_n = 0), as in the source: at most n petals.
* For n = 1 this is the theorem of Bousch quoted in the source: the support lies in a half circle.
-/

namespace OMA.S_arxiv_2605_06962_c2

open Filter MeasureTheory Set
open scoped Topology

/-- The doubling map E₂. -/
def doubling (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) := (2 : ℤ) • x

/-- η has a jump at x: the one-sided limits exist, they differ, and one of them is η(x). -/
def JumpAt (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (x : AddCircle (1 : ℝ)) : Prop :=
  ∃ left right : AddCircle (1 : ℝ), left ≠ right ∧
    Tendsto (fun t : ℝ => η (x + (t : AddCircle (1 : ℝ)))) (𝓝[<] (0 : ℝ)) (𝓝 left) ∧
    Tendsto (fun t : ℝ => η (x + (t : AddCircle (1 : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 right) ∧
    (η x = left ∨ η x = right)

/-- F is a flower with at most n petals. -/
def Flower (n : ℕ) (F : Set (AddCircle (1 : ℝ))) : Prop :=
  ∃ (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (jumps : Finset (AddCircle (1 : ℝ))), jumps.card ≤ n ∧
    (∀ x, doubling (η x) = x) ∧
    (∀ x ∈ jumps, JumpAt η x) ∧
    (∀ x ∉ jumps, ContinuousAt η x) ∧ F = closure (range η)

/-- The trigonometric polynomial with the odd frequencies k ≤ n and coefficients a k, b k. -/
noncomputable def observable (n : ℕ) (a b : ℕ → ℝ) (x : AddCircle (1 : ℝ)) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 n).filter Odd,
    let z : ℂ := AddCircle.toCircle (k • x)
    a k * z.re + b k * z.im

noncomputable local instance : MeasurableSpace (AddCircle (1 : ℝ)) :=
  (AddCircle.measureSpace (1 : ℝ)).toMeasurableSpace

/-- Probability measures invariant under the doubling map. -/
def InvariantProbability (μ : Measure (AddCircle (1 : ℝ))) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving doubling μ μ

/-- No invariant probability measure gives f a larger integral than μ. -/
def Maximizes (f : AddCircle (1 : ℝ) → ℝ) (μ : Measure (AddCircle (1 : ℝ))) : Prop :=
  ∀ ν : Measure (AddCircle (1 : ℝ)), InvariantProbability ν → (∫ x, f x ∂ν) ≤ ∫ x, f x ∂μ

/-- Maximizing measures of a nonzero trigonometric polynomial with odd frequencies at most n are
supported in a flower with at most n petals. -/
theorem main : ∀ (n : ℕ), 0 < n → Odd n →
    ∀ (a b : ℕ → ℝ), (∃ k : ℕ, Odd k ∧ k ≤ n ∧ (a k ≠ 0 ∨ b k ≠ 0)) →
    ∀ μ : Measure (AddCircle (1 : ℝ)),
    InvariantProbability μ → Maximizes (observable n a b) μ →
    ∃ F : Set (AddCircle (1 : ℝ)), Flower n F ∧ μ.support ⊆ F := by
  sorry

end OMA.S_arxiv_2605_06962_c2
