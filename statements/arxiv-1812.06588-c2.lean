-- corrects: arxiv-1812.06588
import Mathlib

/-!
# Global small data solutions above the critical curve of a system of damped wave equations

Source: https://arxiv.org/abs/1812.06588, A. Palmieri, *A note on a conjecture for the critical curve
of a weakly coupled system of semilinear wave equations with scale-invariant lower order terms*,
Section 7. The system (1) is
u_tt - Δu + μ₁/(1+t) u_t + ν₁²/(1+t)² u = |v|^p,
v_tt - Δv + μ₂/(1+t) v_t + ν₂²/(1+t)² v = |u|^q,
with the data ε(u₀, u₁, v₀, v₁). Let δ_j = (μ_j - 1)² - 4ν_j². The source conjectures, for n ≥ 3 and
0 ≤ δ₁, δ₂ ≤ (n - 2)², that the critical curve is (13):
max {(p + 2 + 1/q)/(pq - 1) - μ₁/2, (q + 2 + 1/p)/(pq - 1) - μ₂/2} = (n - 1)/2.

**What was wrong.** The statement was an algebraic remark inside the proof of Theorem 1.4 (both parts
of (13) are equalities at the same time only for p = q equal to the Strauss exponent). It has no
differential equation.

**What changed.** The open half of the conjecture is stated: above the curve, small data give global
solutions. The other half, blow-up on and below the curve, is proved in the source.

Notes.
* The solutions are the energy solutions of Definition 1.1 on [0, ∞): u and v are in
  C([0, ∞), H¹) ∩ C¹([0, ∞), L²), and u and v are locally in L^q and L^p. The equation is tested with
  functions of x and integrated in time from 0 to t, which is equivalent to (6) and (7).
* The source does not fix a class of data for the global existence. Smooth data with compact support
  are taken here, and the bound on ε may depend on the data.
* The source states the range of δ₁, δ₂ as an example ("at least for"). It is the range used here.
* A numerical check found no conflict, in this range, with the other known blow-up region, the one
  with a shifted Fujita curve.
* For one equation without mass the global part is known in many cases (arXiv:2405.08407,
  arXiv:2505.05268 and the papers cited there). No proof for the system in this range was found.
-/

namespace OMA.S_arxiv_1812_06588_c2

open MeasureTheory

/-- The space `ℝ^n`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The space `L²(ℝ^n)`. -/
noncomputable abbrev L2 (n : ℕ) := Lp ℝ 2 (volume : Measure (Space n))

/-- Smooth functions with compact support. -/
def IsTest {n : ℕ} (φ : Space n → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- The partial derivative in the direction `i`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (φ : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))

/-- `u` is in `C([0, ∞), H¹) ∩ C¹([0, ∞), L²)`, with the time derivative `w` and the weak partial
derivatives `g i`. -/
def IsEnergyCurve {n : ℕ} (u w : ℝ → L2 n) (g : Fin n → ℝ → L2 n) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ ContinuousOn w (Set.Ici 0) ∧
    (∀ i, ContinuousOn (g i) (Set.Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (w t) (Set.Ici 0) t) ∧
    ∀ (i : Fin n) (t : ℝ), 0 ≤ t → ∀ φ : Space n → ℝ, IsTest φ →
      ∫ x, u t x * partialDeriv i φ x = -∫ x, g i t x * φ x

/-- `u` is in `L^q` on the bounded subsets of `[0, ∞) × ℝ^n`. -/
def IsLocallyIn {n : ℕ} (q : ℝ) (u : ℝ → L2 n) : Prop :=
  ∀ T R : ℝ, ∫⁻ t in Set.Icc 0 T, ∫⁻ x in Metric.closedBall (0 : Space n) R,
    ENNReal.ofReal (|u t x| ^ q) < ⊤

/-- The equation `u_tt - Δu + μ/(1+t) u_t + ν²/(1+t)² u = |v|^p` in the weak form, with the initial
velocity `u₁`. -/
def SolvesWave {n : ℕ} (μ ν p : ℝ) (u₁ : Space n → ℝ) (u w : ℝ → L2 n) (g : Fin n → ℝ → L2 n)
    (v : ℝ → L2 n) : Prop :=
  ∀ φ : Space n → ℝ, IsTest φ → ∀ t : ℝ, 0 ≤ t →
    (∫ x, w t x * φ x) - (∫ x, u₁ x * φ x) +
      (∫ s in (0 : ℝ)..t, ((∑ i, ∫ x, g i s x * partialDeriv i φ x) +
        μ / (1 + s) * (∫ x, w s x * φ x) + ν ^ 2 / (1 + s) ^ 2 * (∫ x, u s x * φ x))) =
      ∫ s in (0 : ℝ)..t, ∫ x, |v s x| ^ p * φ x

/-- Above the curve (13), each choice of data gives a global energy solution for all small `ε`. -/
theorem main : ∀ (n : ℕ) (μ₁ μ₂ ν₁ ν₂ p q : ℝ), 3 ≤ n →
    0 ≤ μ₁ → 0 ≤ μ₂ → 0 ≤ ν₁ → 0 ≤ ν₂ → 1 < p → 1 < q →
    0 ≤ (μ₁ - 1) ^ 2 - 4 * ν₁ ^ 2 → (μ₁ - 1) ^ 2 - 4 * ν₁ ^ 2 ≤ ((n : ℝ) - 2) ^ 2 →
    0 ≤ (μ₂ - 1) ^ 2 - 4 * ν₂ ^ 2 → (μ₂ - 1) ^ 2 - 4 * ν₂ ^ 2 ≤ ((n : ℝ) - 2) ^ 2 →
    max ((p + 2 + q⁻¹) / (p * q - 1) - μ₁ / 2) ((q + 2 + p⁻¹) / (p * q - 1) - μ₂ / 2) <
      ((n : ℝ) - 1) / 2 →
    ∀ u₀ u₁ v₀ v₁ : Space n → ℝ, IsTest u₀ → IsTest u₁ → IsTest v₀ → IsTest v₁ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ (u w v z : ℝ → L2 n) (g h : Fin n → ℝ → L2 n),
          IsEnergyCurve u w g ∧ IsEnergyCurve v z h ∧ IsLocallyIn q u ∧ IsLocallyIn p v ∧
          (u 0 : Space n → ℝ) =ᵐ[volume] (fun x => ε * u₀ x) ∧
          (v 0 : Space n → ℝ) =ᵐ[volume] (fun x => ε * v₀ x) ∧
          SolvesWave μ₁ ν₁ p (fun x => ε * u₁ x) u w g v ∧
          SolvesWave μ₂ ν₂ q (fun x => ε * v₁ x) v z h u := by sorry

end OMA.S_arxiv_1812_06588_c2
