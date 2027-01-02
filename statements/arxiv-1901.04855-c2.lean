-- corrects: arxiv-1901.04855
import Mathlib

/-!
# The pseudorandomness conjecture for linear inequalities in primes

Source: https://arxiv.org/abs/1901.04855 (v2, Linear inequalities in primes), Section 9,
Conjecture 9.6: "Let m, d be natural numbers, with d ≥ m + 2. Let L : R^d → R^m be a surjective
linear map, and suppose that L ∉ V*_degen(m, d). Then there is some value of γ and some function
w : N → R_{≥ 0}, satisfying w(N) → ∞ as N → ∞, for which ν^γ_{N,w} is (L, w)-pseudorandom."
The source proves it when the coefficients of L are algebraic (Theorem 9.5) and adds
"Unfortunately we have not been able to resolve Conjecture 9.6".

**What was wrong.** The statement was the first lemma of the section on smooth functions of the
source (smooth functions between the indicators of two intervals), a known fact.

**What changed.** Conjecture 9.6 is stated in full, with the definitions of the source.

Notes.
* Definition 1.5: L is in V*_degen(m, d) when a nonzero vector of the row space of L has at most two
  nonzero coordinates. The rows combine to the vector with the coordinates c · L(e_j).
* Definition 1.15: for W = product of the primes p ≤ w(N), the local von Mangoldt function is
  W / φ(W) at the integers coprime to W, and 0 elsewhere.
* Definitions 9.3 and 9.4: ν^γ_{N,w}(n) = Λ_{ρ,R,2}(n) / (2 c_{ρ,2}) + Λ_{Z/WZ}(n) / 2, where
  R = N^γ, c_{ρ,2} is the integral of (ρ')^2 on (0, ∞) and
  Λ_{ρ,R,2}(n) = (log R) (sum over d | n of μ(d) ρ(log d / log R))^2.
  As ρ vanishes outside [-1, 1], only the divisors d ≤ R count, also for n = 0.
* ρ : R → [0, 1] is smooth, with support in [-1, 1] and equal to 1 on [-1/2, 1/2]. The source fixes
  one such function; here the statement is for each of them.
* Definition 9.1: the o(1) term depends on C, on the set of parameters P, on L and on the functions
  w_1, ..., w_d, and it is uniform in F, G and v. A function in the class C(P) has a support and
  derivatives with bounds that depend on P only: here P is a radius r and a sequence B of bounds.
* Definition 1.14: T(f_1, ..., f_d) = N^(m - d) times the sum over n in Z^d of
  f_1(n_1) ... f_d(n_d) F(n / N) G(L n + v). The sum is finite because F has compact support.
* γ is positive, as in the source.
-/

open Filter MeasureTheory

namespace OMA.S_arxiv_1901_04855_c2

/-- L is in the dual degeneracy variety. -/
def Degenerate {m d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) : Prop :=
  ∃ c : Fin m → ℝ, (∃ j : Fin d, ∑ i, c i * L (Pi.single j 1) i ≠ 0) ∧
    {j : Fin d | ∑ i, c i * L (Pi.single j 1) i ≠ 0}.ncard ≤ 2

/-- Smooth functions with values in [0, 1], support in [-r, r]^k and derivatives bounded by B. -/
def SmoothClass {k : ℕ} (r : ℝ) (B : ℕ → ℝ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧ (∀ x, F x ≠ 0 → ∀ i, |x i| ≤ r) ∧
    ∀ j : ℕ, ContDiff ℝ j F ∧ ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ B j

/-- A smooth 1-supported function. -/
def OneSupported (ρ : ℝ → ℝ) : Prop :=
  (∀ j : ℕ, ContDiff ℝ j ρ) ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧
    (∀ x, 1 < |x| → ρ x = 0) ∧ ∀ x, |x| ≤ 1 / 2 → ρ x = 1

/-- The local von Mangoldt function of W, the product of the primes up to z. -/
noncomputable def localMangoldt (z : ℝ) (n : ℤ) : ℝ :=
  if Int.gcd n (primorial ⌊z⌋₊) = 1 then
    (primorial ⌊z⌋₊ : ℝ) / (Nat.totient (primorial ⌊z⌋₊) : ℝ) else 0

/-- The smooth sieve weight of Definition 9.3. -/
noncomputable def sieve (ρ : ℝ → ℝ) (R : ℝ) (n : ℤ) : ℝ :=
  Real.log R * (∑ e ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun e : ℕ => (e : ℤ) ∣ n),
    (ArithmeticFunction.moebius e : ℝ) * ρ (Real.log e / Real.log R)) ^ 2

/-- The weight of Definition 9.4, with z = w(N). -/
noncomputable def nu (ρ : ℝ → ℝ) (γ : ℝ) (z : ℝ) (N : ℕ) (n : ℤ) : ℝ :=
  sieve ρ ((N : ℝ) ^ γ) n / (2 * ∫ x in Set.Ioi (0 : ℝ), (deriv ρ x) ^ 2) +
    localMangoldt z n / 2

/-- The weighted number of solutions of Definition 1.14. -/
noncomputable def T {m d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (v : Fin m → ℝ)
    (F : (Fin d → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) (N : ℕ) (f : Fin d → ℤ → ℝ) : ℝ :=
  (N : ℝ) ^ m / (N : ℝ) ^ d * ∑' n : Fin d → ℤ,
    (∏ j, f j (n j)) * F (fun j => (n j : ℝ) / N) * G (L (fun j => (n j : ℝ)) + v)

/-- The family of weights is (L, w)-pseudorandom (Definition 9.1). -/
def Pseudorandom {m d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (w : ℕ → ℝ)
    (weight : ℕ → ℤ → ℝ) : Prop :=
  ∀ (C r : ℝ) (B : ℕ → ℝ) (u : Fin d → ℕ → ℝ) (s : Fin d → Bool), 0 < C →
    (∀ j, (∀ N, 0 ≤ u j N ∧ u j N ≤ w N) ∧ Tendsto (u j) atTop atTop) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (F : (Fin d → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) (v : Fin m → ℝ),
        SmoothClass r B F → SmoothClass r B G → (∀ i, |v i| ≤ C * N) →
        |T L v F G N (fun j => if s j then weight N else localMangoldt (u j N)) -
          T L v F G N (fun j => localMangoldt (u j N))| ≤ ε

/-- Conjecture 9.6. -/
theorem main : ∀ (ρ : ℝ → ℝ) (m d : ℕ) (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
    OneSupported ρ → 1 ≤ m → m + 2 ≤ d → Function.Surjective L → ¬ Degenerate L →
    ∃ (γ : ℝ) (w : ℕ → ℝ), 0 < γ ∧ (∀ N, 0 ≤ w N) ∧ Tendsto w atTop atTop ∧
      Pseudorandom L w (fun N => nu ρ γ (w N) N) := by
  sorry

end OMA.S_arxiv_1901_04855_c2
