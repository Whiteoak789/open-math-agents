-- corrects: arxiv-2306.01537-c2
import Mathlib

/-!
# Planar self-avoiding walk: the end-to-end distance has the exponent 3/4

Source: https://arxiv.org/abs/2306.01537 (Carl Mueller and Eyal Neuman, *The radius of a self-repelling star polymer*),
abstract: the "well-known conjecture that for a single self-avoiding random walk in two dimensions, the end-to-end
distance up to time T is roughly T^{3/4}".
Credit: `SAW` and `meanSq` are taken from the previous edition.

**What was wrong.** The previous edition stated two bounds, 2 √(T+1) - 2 ≤ E_T |ω(T)|² ≤ T², and their consequence
1/4 ≤ ν ≤ 1 for an exponent ν, if it exists. It says itself that neither the existence nor the value of ν is covered.
So its proof does not answer the question.

**What changed.** The conjecture is stated: E_T |ω(T)|² = T^{3/2 + o(1)}, that is, log E_T |ω(T)|² / log T tends to 3/2.

Notes.
* A T-step self-avoiding walk is an injective sequence ω(0) = 0, ω(1), ..., ω(T) of points of ℤ² with steps of length 1.
  All of them have the same probability.
* The end-to-end distance is measured by the mean square, as in the problem text. The word roughly is read as an
  equality up to a factor T^{o(1)}.
* The quotient has no meaning for T = 0 and T = 1, where log T is not positive. This does not matter for the limit.
* For T ≥ 1 the mean square is at least 1: the endpoint is a lattice point other than 0.
-/

namespace OMA.S_arxiv_2306_01537_c3

open Filter Topology

/-- `T`-step self-avoiding walks on `ℤ²` from the origin: unit steps, no site visited twice. -/
def SAW (T : ℕ) : Set (Fin (T + 1) → ℤ × ℤ) :=
  {ω | ω 0 = 0 ∧
    (∀ i : Fin T, |(ω i.castSucc).1 - (ω i.succ).1| + |(ω i.castSucc).2 - (ω i.succ).2| = 1) ∧
    Function.Injective ω}

/-- Mean-square end-to-end distance `E_T |ω(T)|²` under the uniform measure on `SAW T`. -/
noncomputable def meanSq (T : ℕ) : ℝ :=
  (∑ᶠ ω ∈ SAW T, (((ω (Fin.last T)).1 : ℝ) ^ 2 + ((ω (Fin.last T)).2 : ℝ) ^ 2)) / (SAW T).ncard

/-- The mean-square end-to-end distance of the planar self-avoiding walk is `T ^ (3/2 + o(1))`. -/
theorem main :
    Tendsto (fun T : ℕ => Real.log (meanSq T) / Real.log T) atTop (𝓝 (3 / 2)) := by
  sorry

end OMA.S_arxiv_2306_01537_c3
