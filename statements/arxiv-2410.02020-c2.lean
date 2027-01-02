-- corrects: arxiv-2410.02020
import Mathlib

/-!
# Asymptotically static chains of kinks and antikinks on a wormhole

Source: https://arxiv.org/abs/2410.02020 (version 2), abstract: "We conjecture that
there exist asymptotically static chains of N ≥ 2 alternating kinks and antikinks whose subsequent
rates of expansion increase in geometric progression as t → ∞." The model and the form of the chains
are in Section 2, (6) and (12); the rates are (18) and (28) in Section 3.

**What was wrong.** The statement checked that an explicit power of t solves the ordinary
differential equation of an approximate model. The wave map equation did not appear.

**What changed.** The existence of the chains is stated for the wave map equation (6).

Notes.
* The equation (6) is cosh²(x) u_tt = u_xx - (k²/2) sin(2u), for k-equivariant wave maps from the
  wormhole to the sphere, and the kink is Q(x) = 2 arctan(e^(k x)). The source assumes k ≥ 2.
* (12): for N = 2J the chain is ∑ (-1)^j (Q(x + c_j) - Q(x - c_j)), and for N = 2J + 1 it is
  Q(x) + ∑ (-1)^j (Q(x + c_j) + Q(x - c_j)), with the sums over 1 ≤ j ≤ J. Here c_1 → ∞ and
  c_j - c_(j-1) → ∞.
* With r_j = e^(c_j), the source finds r_j ∼ (A t)^(j / (J + 1)) for N = 2J + 1 and
  r_j ∼ (A t)^((2j - 1) / (2J + 1)) for N = 2J, if k = 2. So the r_j grow in geometric progression.
  This is stated for the exponents: c_j / c_1 tends to j, respectively 2j - 1, and, if k = 2,
  c_1 / log t tends to 1 / (J + 1), respectively 1 / (2J + 1). For k > 2 the source says only that
  the results are qualitatively the same, so for k > 2 no value is given for the limit of
  c_1 / log t.
* The source says that the solution is the chain up to an error which tends to zero, and it does not
  name a norm. The energy norm is used: the kinetic energy of u and the H¹ norm of the error tend to
  0. Then the energy of u tends to 2kN, as in the source.
* The solution is of class C² and exists for all large times.
* The source gives formal and numerical evidence, the latter for N = 2 and N = 3.
-/

namespace OMA.S_arxiv_2410_02020_c2

open Filter Topology MeasureTheory

/-- The kink. -/
noncomputable def kink (k : ℕ) (x : ℝ) : ℝ := 2 * Real.arctan (Real.exp ((k : ℝ) * x))

/-- The chain of N = 2J alternating kinks and antikinks. -/
noncomputable def evenChain (k J : ℕ) (c : ℕ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 J, (-1 : ℝ) ^ j * (kink k (x + c j t) - kink k (x - c j t))

/-- The chain of N = 2J + 1 alternating kinks and antikinks. -/
noncomputable def oddChain (k J : ℕ) (c : ℕ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  kink k x + ∑ j ∈ Finset.Icc 1 J, (-1 : ℝ) ^ j * (kink k (x + c j t) + kink k (x - c j t))

/-- u is a classical solution of the wave map equation for t > T. -/
def IsSolution (k : ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) (Set.Ioi T ×ˢ Set.univ) ∧
  ∀ t, T < t → ∀ x : ℝ,
    Real.cosh x ^ 2 * deriv (fun s => deriv (fun r => u r x) s) t =
      deriv (deriv (u t)) x - (k : ℝ) ^ 2 / 2 * Real.sin (2 * u t x)

/-- The density of the kinetic energy of u and of the square of the H¹ norm of u - v. -/
noncomputable def errorDensity (u v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.cosh x ^ 2 * deriv (fun s => u s x) t ^ 2 +
    (deriv (u t) x - deriv (v t) x) ^ 2 + (u t x - v t x) ^ 2

/-- u is asymptotically static and approaches v. -/
def Approaches (T : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, T < t → Integrable (errorDensity u v t)) ∧
  Tendsto (fun t => ∫ x, errorDensity u v t x) atTop (𝓝 0)

/-- The positions and their distances tend to infinity. -/
def Expands (J : ℕ) (c : ℕ → ℝ → ℝ) : Prop :=
  Tendsto (c 1) atTop atTop ∧
  ∀ j ∈ Finset.Icc 2 J, Tendsto (fun t => c j t - c (j - 1) t) atTop atTop

/-- For each N ≥ 2, even or odd, there is an asymptotically static chain of N kinks and antikinks,
and the rates of expansion form a geometric progression. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∀ J : ℕ, 1 ≤ J →
    (∃ (T : ℝ) (u : ℝ → ℝ → ℝ) (c : ℕ → ℝ → ℝ),
      IsSolution k T u ∧ Approaches T u (evenChain k J c) ∧ Expands J c ∧
      (∀ j ∈ Finset.Icc 1 J, Tendsto (fun t => c j t / c 1 t) atTop (𝓝 (2 * (j : ℝ) - 1))) ∧
      (k = 2 → Tendsto (fun t => c 1 t / Real.log t) atTop (𝓝 (1 / (2 * (J : ℝ) + 1))))) ∧
    (∃ (T : ℝ) (u : ℝ → ℝ → ℝ) (c : ℕ → ℝ → ℝ),
      IsSolution k T u ∧ Approaches T u (oddChain k J c) ∧ Expands J c ∧
      (∀ j ∈ Finset.Icc 1 J, Tendsto (fun t => c j t / c 1 t) atTop (𝓝 (j : ℝ))) ∧
      (k = 2 → Tendsto (fun t => c 1 t / Real.log t) atTop (𝓝 (1 / ((J : ℝ) + 1))))) := by
  sorry

end OMA.S_arxiv_2410_02020_c2
