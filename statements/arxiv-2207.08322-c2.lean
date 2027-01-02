-- corrects: arxiv-2207.08322
import Mathlib

/-!
# Primes for which the Frobenius trace of an elliptic curve is a prime

Source: A. C. Cojocaru and M. Meyer, Non-CM elliptic curves with infinitely many almost prime
Frobenius traces, https://arxiv.org/abs/2207.08322 (version 1, 18 July 2022), Introduction, the
Conjecture with formulas (8) and (9), a prediction of Cojocaru and Jones. For an elliptic curve E
over the rationals, of conductor N_E and without complex multiplication, the number of primes
p <= x, p not dividing N_E, such that |a_p(E)| is prime is asymptotic to C(E) x / (log x)^2, with
an explicit constant C(E).

**What was wrong.** The earlier statement was the count of the matrices of given trace in
GL_2(Z/l). It is a step in the computation of the constant and has no elliptic curve in it.

**What changed.** The statement is now the asymptotic formula with its constant.
* E is given by a Weierstrass equation with integer coefficients and nonzero discriminant D, and
  the primes dividing D are left out. This changes finitely many primes and not the asymptotic.
* a_p is p minus the number of affine points modulo p.
* `Without complex multiplication` is written with the thirteen rational j-invariants of curves
  with complex multiplication: c_4^3 = j D for none of them.
* The source writes C(E) with the image of Galois in GL_2(Z/m_E), m_E being the torsion conductor.
  By the density theorem of Chebotarev, C(E) is the limit for k → ∞ of
  2 ∏_{l ≤ k} (1 - 1/l)^(-1) times the density of the primes p such that a_p is divisible by no
  prime l ≤ k. Once k is at least the largest prime factor of m_E, a further prime l only brings
  the factor 1 - 1/(l^3 - l^2 - l + 1) of (9), which is l/(l-1) times the part of the matrices of
  GL_2(Z/l) with nonzero trace, and the first factors make up the fraction in (9). The
  constant is written in this form, so that no Galois representation is needed. That the densities
  and the limit exist is known, and is a part of the conclusion below.

Notes. If C(E) = 0, for instance when a_p is even for all odd p, the formula says that the count
is o(x / (log x)^2); in that example |a_p| = 2 is the only possibility.
-/

open Filter Topology

namespace OMA.S_arxiv_2207_08322_c2

noncomputable section

/-- The number of solutions modulo p of the Weierstrass equation of W. -/
def affinePoints (W : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  Set.ncard {P : ZMod p × ZMod p |
    P.2 ^ 2 + (W.a₁ : ZMod p) * P.1 * P.2 + (W.a₃ : ZMod p) * P.2 =
      P.1 ^ 3 + (W.a₂ : ZMod p) * P.1 ^ 2 + (W.a₄ : ZMod p) * P.1 + (W.a₆ : ZMod p)}

/-- The Frobenius trace a_p = p + 1 - #E_p(F_p); the point at infinity is the 1. -/
def trace (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  (p : ℤ) - (affinePoints W p : ℤ)

/-- The primes p ≤ x which do not divide the discriminant. -/
def goodPrimes (W : WeierstrassCurve ℤ) (x : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ p ≤ x ∧ ¬ (p : ℤ) ∣ W.Δ}

/-- The number of p ≤ x such that |a_p| is a prime. -/
def primeTraceCount (W : WeierstrassCurve ℤ) (x : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ∈ goodPrimes W x ∧ (trace W p).natAbs.Prime}

/-- The number of p ≤ x such that a_p is divisible by no prime l ≤ k. -/
def siftedCount (W : WeierstrassCurve ℤ) (k x : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ∈ goodPrimes W x ∧ ∀ l : ℕ, l.Prime → l ≤ k → ¬ (l : ℤ) ∣ trace W p}

/-- The product of (1 - 1/l)^(-1) over the primes l ≤ k. -/
def mertens (k : ℕ) : ℝ :=
  ∏ l ∈ (Finset.range (k + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ))⁻¹

/-- C is the constant C(E) of formula (9), written with densities of primes. -/
def IsConstant (W : WeierstrassCurve ℤ) (C : ℝ) : Prop :=
  ∃ d : ℕ → ℝ,
    (∀ k : ℕ, Tendsto
      (fun x : ℕ => (siftedCount W k x : ℝ) / (Set.ncard (goodPrimes W x) : ℝ)) atTop (𝓝 (d k))) ∧
    Tendsto (fun k : ℕ => 2 * mertens k * d k) atTop (𝓝 C)

/-- The j-invariants of the elliptic curves over the rationals with complex multiplication. -/
def cmInvariants : Set ℤ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375, -884736000,
    -147197952000, -262537412640768000}

/-- The conjecture of the source: for an elliptic curve over the rationals without complex
multiplication, the number of p ≤ x with |a_p| prime is asymptotic to C(E) x / (log x)^2. -/
theorem main :
    ∀ (W : WeierstrassCurve ℤ) (hW : W.Δ ≠ 0) (hCM : ∀ j ∈ cmInvariants, W.c₄ ^ 3 ≠ j * W.Δ),
    ∃ C : ℝ, IsConstant W C ∧
      Tendsto (fun x : ℕ => (primeTraceCount W x : ℝ) * Real.log (x : ℝ) ^ 2 / (x : ℝ))
        atTop (𝓝 C) := by sorry

end

end OMA.S_arxiv_2207_08322_c2
