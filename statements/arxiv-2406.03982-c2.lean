-- corrects: arxiv-2406.03982
import Mathlib

/-!
# The space of Lipschitz functions is weak* separable up to density continuum

Source: https://arxiv.org/abs/2406.03982 (version 1), first page, Conjecture A: "If M is a metric
space and dens M ≤ 2^ω, then (Lip₀(M), w*) is separable."

**What was wrong.** The statement was Lemma 3 of the source, on the pullback of a short exact
sequence of Banach spaces, which is proved there. Lipschitz functions on a metric space and the
weak* topology did not appear.

**What changed.** Conjecture A is stated.

Notes.
* Lip₀(M) is the space of the real Lipschitz functions on M that vanish at a base point o. The
  weak* topology is the one given by the canonical predual, the Lipschitz-free space F(M)
  (Remark 1 of the source).
* The elements of F(M) are exactly the sums ∑ a_n (δ(x_n) - δ(y_n)) with ∑ |a_n| d(x_n, y_n) < ∞
  (a standard fact). Such a sum acts on f by ∑ a_n (f(x_n) - f(y_n)), which converges absolutely
  for each Lipschitz function f. So no Banach space has to be built.
* A sequence g is weak* dense if each basic neighbourhood of each f contains a member of the
  sequence. A basic neighbourhood is given by finitely many elements of F(M) and ε > 0. A countable
  dense set is not empty, so it can be written as a sequence.
* The density of M is at most the continuum: M has a dense subset with at most continuum many
  points. Such a space has at most continuum many points itself, so it is enough to take M in the
  lowest universe.
* The source proves the conjecture for complete locally separable spaces (Theorem 21), among others,
  and proves for all M of this density that Lip₀(M) is separable for the topology of pointwise
  convergence (Theorem 9). Pointwise convergence is the case of finite sums here.
-/

namespace OMA.S_arxiv_2406_03982_c2

/-- An element ∑ a_n (δ(x_n) - δ(y_n)) of the Lipschitz-free space of M. -/
structure FreeElement (M : Type) [MetricSpace M] where
  a : ℕ → ℝ
  x : ℕ → M
  y : ℕ → M
  summable : Summable fun n => |a n| * dist (x n) (y n)

/-- The value of an element of the Lipschitz-free space at a function. -/
noncomputable def FreeElement.pair {M : Type} [MetricSpace M] (μ : FreeElement M) (f : M → ℝ) : ℝ :=
  ∑' n, μ.a n * (f (μ.x n) - f (μ.y n))

/-- The Lipschitz functions that vanish at the base point. -/
def Lip₀ (M : Type) [MetricSpace M] (o : M) : Set (M → ℝ) :=
  {f | f o = 0 ∧ ∃ K : NNReal, LipschitzWith K f}

/-- If the density of M is at most the continuum, then Lip₀(M) has a weak* dense sequence. -/
theorem main : ∀ (M : Type) [MetricSpace M] (o : M),
    (∃ S : Set M, Dense S ∧ Cardinal.mk S ≤ Cardinal.continuum) →
    ∃ g : ℕ → M → ℝ, (∀ k, g k ∈ Lip₀ M o) ∧
      ∀ f ∈ Lip₀ M o, ∀ (m : ℕ) (μ : Fin m → FreeElement M) (ε : ℝ), 0 < ε →
        ∃ k, ∀ i, |(μ i).pair (g k) - (μ i).pair f| < ε := by
  sorry

end OMA.S_arxiv_2406_03982_c2
