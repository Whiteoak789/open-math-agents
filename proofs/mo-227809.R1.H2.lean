import OMAReductions.R_mo_227809_R1
import Mathlib

-- Step mo-227809.R1.H2
-- Credit: @Cube-Oakley


-- The Siegel-Walfisz theorem (C. L. Siegel, 1935; A. Walfisz, 1936) for the exponential sum
-- over the von Mangoldt function at a rational point a/q with q at most (log u)^B.
-- See H. Davenport, Multiplicative Number Theory, ch. 22 and 26.
-- https://en.wikipedia.org/wiki/Siegel%E2%80%93Walfisz_theorem
-- https://mathoverflow.net/questions/227809
-- The analytic inputs (Landau-Page, Siegel's theorem, the explicit formula, the prime number
-- theorem with error term) are reused from merged proofs by @bigdegenenergy, credited below.

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
open Filter Real Finset
open scoped BigOperators Classical
namespace MajorArc227809

/-- Landau-Page zero-free region for primitive Dirichlet L-functions of conductor up to `Q`,
with at most one exceptional real primitive conductor `d₀`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∃ d₀ : ℕ,
        (d₀ = 1 ∨ ∃ (_ : NeZero d₀) (χ₀ : DirichletCharacter ℂ d₀),
          χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
          ∃ β₀ : ℝ, 1 - c / Real.log (2 * Q) < β₀ ∧ β₀ < 1 ∧
            χ₀.LFunction (β₀ : ℂ) = 0) ∧
        ∀ (d : ℕ) (_ : NeZero d), 1 < d → (d : ℝ) ≤ Q → (d₀ = 1 ∨ ¬ d₀ ∣ d) →
          ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
            ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re →
              χ.LFunction s ≠ 0

/-- Siegel's theorem: no real primitive quadratic Dirichlet character mod `d > 1` has a real
zero above `1 - c_s / d ^ ε`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ c_s : ℝ, 0 < c_s ∧
      ∀ (d : ℕ) (_ : NeZero d), 1 < d →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
          ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            β ≤ 1 - c_s / (d : ℝ) ^ ε

/-- Explicit formula consequence: a zero-free region of width `c` up to `Q = exp(c₁ sqrt(log Y))`
yields exponential savings `Y * exp(-c₂ sqrt(log Y))` for primitive `psi(Y, chi)`. -/
def H3 : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ Y : ℝ in atTop,
        ∀ (q : ℕ) (_ : NeZero q), 1 < q → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log Y)) →
          ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
            (∀ s : ℂ, 1 - c / Real.log (Real.exp (c₁ * Real.sqrt (Real.log Y)) * (|s.im| + 2)) < s.re →
              χ.LFunction s ≠ 0) →
            ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
              Y * Real.exp (-c₂ * Real.sqrt (Real.log Y))

end MajorArc227809
end
-- Decidability instances for the parity of a Dirichlet character, after
-- FormalConjecturesForMathlib/NumberTheory/DirichletCharacter/Basic.lean (Apache 2.0).
namespace MajorArc227809
noncomputable instance decOdd {m : ℕ} (ψ : DirichletCharacter ℂ m) : Decidable ψ.Odd :=
  Classical.propDecidable _
noncomputable instance decEven {m : ℕ} (ψ : DirichletCharacter ℂ m) : Decidable ψ.Even :=
  Classical.propDecidable _
end MajorArc227809

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)

-- Credit: @bigdegenenergy
/-!
Self-contained proof of the Landau-Page zero-free region for primitive Dirichlet L-functions.
Uses the Jensen + Borel-Caratheodory Landau lemma, Abel-summation continuation of Dirichlet
L-functions and (s - 1) zeta(s) (adapted from OpenAI OAI.NumberTheory.PrimeGaps under Apache 2.0),
3-4-1 Mertens positivity, conjugate-zero repulsion for real characters, and Landau two-character
real-zero repulsion.
-/
section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
          C * Real.log ((d : ℝ) * (|t| + 2))

-- Landau bound with the term of one zero ρ = β + i γ, 7/8 < β < 1, at s = σ + i γ.
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)

-- Pole bound: -ζ'/ζ (σ) ≤ 1 / (σ - 1) + C for 1 < σ ≤ 2.
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C

-- 3-4-1 positivity: 3 + 4 cos θ + cos 2θ ≥ 0 applied to the von Mangoldt series.
def H4 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ), 1 < σ →
    0 ≤ -3 * (logDeriv riemannZeta (σ : ℂ)).re
      - 4 * (logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      - (logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re
end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA
end

section
-- Credit: @bigdegenenergy

/-
Landau bound for -Re L'/L without the Hadamard product.
H1: Landau's lemma (Jensen + Borel-Caratheodory), a statement about any
holomorphic function on a closed disc: if |f| ≤ M |f s₀| on the disc of radius
3/2 and every zero in the disc of radius 5/4 lies to the left of z, then
-Re f'/f (z) ≤ A log M + A for |z - s₀| ≤ 1.
H2: convexity-free growth bound |L(w, χ)| ≤ B d (|Im w| + 2) for 1/2 ≤ Re w ≤ 4
(Abel summation with the trivial character-sum bound).
H3: the lower bound |L(2 + i t, χ)| ≥ c (Möbius inverse series).
The main theorem applies H1 with s₀ = 2 + i t, z = σ + i t, using the Mathlib
nonvanishing of L on Re s ≥ 1 to place all zeros to the left of z.
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB

open Filter Real Complex
open scoped Topology BigOperators

-- Landau's lemma on a fixed configuration of discs.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M →
      DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
      (∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖) →
      ∀ z ∈ Metric.closedBall s₀ 1,
        (∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re) →
        -(logDeriv f z).re ≤ A * Real.log M + A

-- Polynomial growth of nonprincipal L-functions in 1/2 ≤ Re w ≤ 4.
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 →
        ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|w.im| + 2))

-- Uniform lower bound on the line Re s = 2.
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
      c ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

lemma re_im_of_mem {t r : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r) :
    |w.re - 2| ≤ r ∧ |w.im - t| ≤ r := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 := Complex.abs_re_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  have h2 := Complex.abs_im_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → H3 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H1 := by
  rintro ⟨A, hA, hL⟩ ⟨B, hB, hG⟩ ⟨c, hc, hlow⟩
  set K : ℝ := 2 * B / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * B / c := by positivity
    linarith
  refine ⟨A * (Real.log K + 2), by
    have := Real.log_nonneg hK1
    positivity, ?_⟩
  intro d _ hd χ hχ σ t hσ1 hσ2
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  set Lg : ℝ := Real.log ((d : ℝ) * (|t| + 2)) with hLg
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℝ := K * ((d : ℝ) * (|t| + 2)) with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hdiff : DifferentiableOn ℂ χ.LFunction (Metric.closedBall s₀ (3 / 2)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hc0 : c ≤ ‖χ.LFunction s₀‖ := hlow d χ t
  have hs₀ne : χ.LFunction s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    linarith
  have hbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖χ.LFunction w‖ ≤ M * ‖χ.LFunction s₀‖ := by
    intro w hw
    obtain ⟨hre, him⟩ := re_im_of_mem hw
    rw [abs_le] at hre him
    have hwre1 : 1 / 2 ≤ w.re := by linarith
    have hwre2 : w.re ≤ 4 := by linarith
    have hg := hG d hd χ hχ w hwre1 hwre2
    have hwim : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + 3 / 2 := by
        rw [abs_le]
        constructor <;> cases abs_cases t <;> linarith
      linarith [abs_nonneg t]
    have hstep : B * ((d : ℝ) * (|w.im| + 2)) ≤ 2 * B * ((d : ℝ) * (|t| + 2)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hwim (mul_nonneg hB.le hd0)
      linarith [h]
    have hKc : 2 * B ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hN0 : 0 ≤ (d : ℝ) * (|t| + 2) := by linarith
    have hM' : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ M * ‖χ.LFunction s₀‖ := by
      rw [hM]
      have h1 : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ K * c * ((d : ℝ) * (|t| + 2)) :=
        mul_le_mul_of_nonneg_right hKc hN0
      have h2 : K * c * ((d : ℝ) * (|t| + 2)) ≤ K * ((d : ℝ) * (|t| + 2)) * ‖χ.LFunction s₀‖ := by
        have hKN : 0 ≤ K * ((d : ℝ) * (|t| + 2)) := by positivity
        nlinarith
      linarith
    linarith
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzeros : ∀ ρ ∈ Metric.closedBall s₀ (5 / 4), χ.LFunction ρ = 0 → ρ.re < z.re := by
    intro ρ _ hρ
    have hzre : z.re = σ := by rw [hz]; simp
    rw [hzre]
    by_contra hge
    push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by linarith) hρ
  have key := hL χ.LFunction s₀ M hM1 hdiff hs₀ne hbound z hzmem hzeros
  have hlogM : Real.log M = Real.log K + Lg := by
    rw [hM, Real.log_mul (by linarith) (by linarith)]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  calc -(logDeriv χ.LFunction z).re ≤ A * Real.log M + A := key
    _ = A * (Real.log K + 1) + A * Lg := by rw [hlogM]; ring
    _ ≤ A * (Real.log K + 1) * Lg + A * Lg := by
        have : 0 ≤ A * (Real.log K + 1) := by positivity
        nlinarith
    _ = A * (Real.log K + 2) * Lg := by ring

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB
end

section
-- Credit: @bigdegenenergy

/-
Landau's lemma on the discs 3/2, 5/4, 1, proved directly (no Hadamard product).
1. Jensen (Mathlib `AnalyticOnNhd.sum_divisor_le`, radii 5/4 and 7/5) bounds the number n of
   zeros of f in the closed disc of radius 5/4 by log M / log (28/25).
2. Local factorization: the zeros in that disc are finite (identity theorem). Strong induction on
   the total analytic order divides them out with dslope. On the circle of radius 3/2 each linear
   factor has size at least 1/4, so each step costs a factor 5 in the growth bound.
3. Zero-free case: a primitive F of g'/g on the disc of radius 5/4 has Re F <= K. Borel-Caratheodory
   gives |F| <= 18 K on radius 9/8, and the Cauchy estimate on radius 1/8 gives |g'/g| <= 144 K.
4. f'/f = sum 1/(z - rho) + g'/g, and Re 1/(z - rho) >= 0 because rho.re < z.re.
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B1

open Complex Metric

lemma cb_sub {s₀ : ℂ} {a b : ℝ} (h : a < b) : closedBall s₀ a ⊆ ball s₀ b :=
  closedBall_subset_ball h

lemma mem_cb {s₀ z : ℂ} {r : ℝ} : z ∈ closedBall s₀ r ↔ ‖z - s₀‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm]

lemma an_of (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) :
    AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
  (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball

theorem landau_zero_free : ∀ (g : ℂ → ℂ) (s₀ : ℂ) (K : ℝ), 0 < K →
    DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) →
    (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) →
    (∀ z ∈ closedBall s₀ (5 / 4), ‖g z‖ ≤ Real.exp K * ‖g s₀‖) →
    ∀ s ∈ closedBall s₀ 1, (-(deriv g s / g s)).re ≤ 144 * K := by
  intro g s₀ M hM0 hgd hne hbd s hs
  rw [mem_cb] at hs
  have hmemU : ∀ z ∈ ball s₀ (5 / 4), ‖z - s₀‖ < 5 / 4 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have hgU : ∀ z ∈ ball s₀ (5 / 4), g z ≠ 0 := fun z hz => hne z (mem_cb.mpr (hmemU z hz).le)
  have han := an_of g s₀ hgd
  have hsub : ball s₀ (5 / 4) ⊆ ball s₀ (3 / 2) := ball_subset_ball (by norm_num)
  have hgdA : ∀ z ∈ ball s₀ (5 / 4), DifferentiableAt ℂ g z := fun z hz =>
    (han z (hsub hz)).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (5 / 4)) := fun z hz =>
    (((han z (hsub hz)).deriv).differentiableAt.div (hgdA z hz) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ (5 / 4), HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h1 := (hgdA z hz).hasDerivAt
    have h2 := ((hF z hz).neg).cexp
    have h3 := h1.mul h2
    have h4 : HasDerivAt (fun w => g w * Complex.exp (-F w))
        (deriv g z * Complex.exp (-F z) +
          g z * (Complex.exp (-F z) * -(deriv g z / g z))) z :=
      h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => rfl))
    have hv : deriv g z * Complex.exp (-F z) +
        g z * (Complex.exp (-F z) * -(deriv g z / g z)) = 0 := by
      field_simp
      ring
    rw [hv] at h4
    exact h4
  have hs0U : s₀ ∈ ball s₀ (5 / 4) := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ (5 / 4), g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (5 / 4)).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hre : ∀ z ∈ ball s₀ (5 / 4), (F z).re ≤ M := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (mem_cb.mpr (hmemU z hz).le)
    have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_closedBall_self (by norm_num)))
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    have hexp : Real.exp (F z).re ≤ Real.exp M := by nlinarith
    exact Real.exp_le_exp.mp hexp
  have hBC : ∀ z, ‖z - s₀‖ ≤ 9 / 8 → ‖F z‖ ≤ 18 * M := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) (5 / 4), s₀ + w ∈ ball s₀ (5 / 4) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw
      exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 (5 / 4)) := by
      intro w hw
      exact ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 (5 / 4)) {z | z.re ≤ M} := by
      intro w hw
      exact hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball, dist_zero_right]
      linarith
    have h0 : (fun w => F (s₀ + w)) 0 = 0 := by simp [hF0]
    have key := Complex.borelCaratheodory_zero hM0 hhd hmaps (by norm_num) hw h0
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    have ht := norm_nonneg (z - s₀)
    calc ‖F z‖ ≤ 2 * M * ‖z - s₀‖ / (5 / 4 - ‖z - s₀‖) := key
      _ ≤ 18 * M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hM0.le]
  have hsU : closedBall s (1 / 8) ⊆ ball s₀ (5 / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ (5 / 4)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1 / 8)
    (hFd.diffContOnCl_ball hsU) (C := 18 * M) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 9 / 8 := by linarith))
  have hsU' : s ∈ ball s₀ (5 / 4) := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 18 * M / (1 / 8) = 144 * M := by ring
  rw [e6] at hcauchy
  rw [Complex.neg_re]
  linarith [neg_abs_le ((deriv g s / g s).re), Complex.abs_re_le_norm (deriv g s / g s)]

lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma diff_dslope' (f : ℂ → ℂ) (s₀ ρ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hρ : ‖ρ - s₀‖ ≤ 5 / 4) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s₀ (3 / 2)) := by
  have hn : closedBall s₀ (3 / 2) ∈ nhds ρ :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)
  exact (Complex.differentiableOn_dslope hn).mpr hf

lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 5 / 4) :
    ∀ z ∈ closedBall s₀ (3 / 2), ‖dslope f ρ z‖ ≤ (E * 5) * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f s₀ ρ hf hρ2
  have hs₀f := hfg s₀
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hs₀f, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 5 / 4 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 5 / 4 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (3 / 2))
    Metric.isBounded_ball (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    have hw' : w ∈ closedBall s₀ (3 / 2) := sphere_subset_closedBall hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 1 / 4 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ E * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw'
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE, norm_nonneg (dslope f ρ s₀)]
  · rw [closure_ball s₀ (by norm_num)]
    exact hz

lemma ord_ne_top (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) (x : ℂ) (hx : ‖x - s₀‖ ≤ 5 / 4) :
    analyticOrderAt f x ≠ ⊤ := by
  have han := an_of f s₀ hf
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball s₀ (3 / 2)).isPreconnected
    (mem_ball_self (by norm_num)) (by rw [mem_ball, dist_eq_norm]; linarith) h0

lemma zeros_finite (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ (5 / 4)) := isCompact_closedBall s₀ _
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0} ⊆ Metric.closedBall s₀ (5 / 4) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz.1
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han := an_of f s₀ hf
  have hxU : x ∈ ball s₀ (3 / 2) := cb_sub (by norm_num) hxK
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ (3 / 2)).isPreconnected
    hxU hfr
  exact hf0 (this (mem_ball_self (by norm_num)))

lemma main_ind (s₀ : ℂ) (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) : ∀ n : ℕ, ∀ f : ℂ → ℂ,
    ∀ E : ℝ, 0 ≤ E →
    DifferentiableOn ℂ f (closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 5 / 4 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 5 / 4) ∧
      (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall s₀ (3 / 2), ‖g z‖ ≤ (E * 5 ^ n) * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f E hE hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 5 / 4 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f s₀ ρ hf hρ2
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ E hE hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 5 / 4 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := by
      intro x
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hanG := an_of (dslope f ρ) s₀ hgd
    have hord : ∀ x ∈ Z, analyticOrderNatAt f x =
        analyticOrderNatAt (fun z => z - ρ) x + analyticOrderNatAt (dslope f ρ) x := by
      intro x hx
      have hxs := hZs x hx
      have h := analyticOrderNatAt_mul (by fun_prop)
        (hanG x (by rw [mem_ball, dist_eq_norm]; linarith)) (hlin_top x)
        (ord_ne_top _ s₀ hgd hg0 x hxs)
      rw [← hfun] at h
      exact h
    have hlin : ∀ x, analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
      intro x
      split_ifs with h
      · subst h; simp [analyticOrderNatAt]
      · simp [analyticOrderNatAt, h]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl hord, Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun x _ => hlin x), Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hL, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) (E * 5) (by positivity) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, hne', ?_⟩
    · intro z
      rw [hfg z, hfg' z]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; exact hρ2
      · exact hL r h
    · have hn' : n = 1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by rw [← hn, hsum]
      intro z hz
      have := hb' z hz
      calc ‖g' z‖ ≤ E * 5 * 5 ^ (∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x) * ‖g' s₀‖ := this
        _ = E * 5 ^ n * ‖g' s₀‖ := by rw [hn', pow_add]; ring
  · simp only [not_exists, not_and] at hex
    refine ⟨[], f, hf, fun z => by simp, fun r hr => by simp at hr,
      fun z hz => hex z (mem_cb.mp hz), ?_⟩
    have : n = 0 := by
      rw [← hn]
      apply Finset.sum_eq_zero
      intro x hx
      have hxs := hZs x hx
      have hfx : f x ≠ 0 := hex x hxs
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hfx)]
    subst this
    simpa using hbd

lemma jensen (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hfs : f s₀ ≠ 0)
    (hb : ∀ w ∈ closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖)
    (Z : Finset ℂ) (hZ : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ Real.log M / Real.log ((7 / 5 : ℝ) / (5 / 4)) := by
  set a : ℂ := (f s₀)⁻¹ with ha
  set g : ℂ → ℂ := fun z => a * f z with hg
  have hfa := an_of f s₀ hf
  have hab : |(7 / 5 : ℝ)| = 7 / 5 := abs_of_pos (by norm_num)
  have hrb : |(5 / 4 : ℝ)| = 5 / 4 := abs_of_pos (by norm_num)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall s₀ |(7 / 5 : ℝ)|) := by
    intro z hz
    rw [hab, Metric.mem_closedBall] at hz
    exact analyticAt_const.mul (hfa z (by rw [Metric.mem_ball]; linarith))
  have hg1 : g s₀ = 1 := inv_mul_cancel₀ hfs
  have hgc : g s₀ ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hgb : ∀ z ∈ Metric.sphere s₀ |(7 / 5 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [hab, mem_sphere_iff_norm] at hz
    have hz3 : z ∈ Metric.closedBall s₀ (3 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]; norm_num
    have h := hb z hz3
    have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs
    simp only [hg, ha, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hpos]
    linarith [mul_comm M ‖f s₀‖]
  have J := hga.sum_divisor_le (r := 5 / 4) (by rw [hrb]; norm_num) (by rw [hrb, hab]; norm_num)
    hM hgc hgb
  rw [hg1, norm_one, div_one, hrb] at J
  set D := MeromorphicOn.divisor g (Metric.closedBall s₀ (5 / 4)) with hD
  have hgaU : AnalyticOnNhd ℂ g (Metric.closedBall s₀ (5 / 4)) :=
    hga.mono (Metric.closedBall_subset_closedBall (by rw [hab]; norm_num))
  have hcount : ∀ u ∈ Z, ((analyticOrderNatAt f u : ℕ) : ℤ) ≤ D u := by
    intro u hu
    have huU : u ∈ Metric.closedBall s₀ (5 / 4) := mem_cb.mpr (hZ u hu)
    have hfu : AnalyticAt ℂ f u := hfa u (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at huU; linarith)
    have hord : analyticOrderAt g u = analyticOrderAt f u := by
      change analyticOrderAt ((fun _ : ℂ => a) • f) u = _
      rw [analyticOrderAt_smul analyticAt_const hfu]
      rw [(analyticAt_const (v := a)).analyticOrderAt_eq_zero.mpr (by simp [ha, hfs]), zero_add]
    have hne : analyticOrderAt g u ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hgaU (convex_closedBall _ _).isPreconnected
        (Metric.mem_closedBall_self (by norm_num)) huU
        (by rw [(hgaU s₀ (Metric.mem_closedBall_self (by norm_num))).analyticOrderAt_eq_zero.mpr hgc];
            exact ENat.zero_ne_top)
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hgaU huU]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hnat : analyticOrderNatAt f u = n := by
      simp only [analyticOrderNatAt]
      rw [← hord, ← hn, ENat.toNat_natCast]
    rw [hnat, ← hn]
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact le_rfl
  have hfin := D.finiteSupport (isCompact_closedBall s₀ (5 / 4))
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgaU u
  have hsum : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℤ) ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum_of_support_subset (s := Z ∪ hfin.toFinset)]
    · push_cast
      refine le_trans (Finset.sum_le_sum hcount) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hnn u)
    · intro u hu
      simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
      exact Or.inr hu
  have hR : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    exact_mod_cast hsum
  exact le_trans hR J

lemma one_div_re_pos {s ρ : ℂ} (h : ρ.re < s.re) : 0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg
  · rw [Complex.sub_re]; linarith
  · exact Complex.normSq_nonneg _

lemma key (g : ℂ → ℂ) (s : ℂ) (hg : DifferentiableAt ℂ g s) (hgs : g s ≠ 0) :
    ∀ L : List ℂ, (∀ ρ ∈ L, ρ.re < s.re) →
      DifferentiableAt ℂ (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s ∧
      (L.map (fun ρ => s - ρ)).prod * g s ≠ 0 ∧
      (-(deriv (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s /
          ((L.map (fun ρ => s - ρ)).prod * g s))).re ≤ (-(deriv g s / g s)).re := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact ⟨hg, hgs, le_rfl⟩
  | cons ρ L ih =>
    intro h
    have hρ : ρ.re < s.re := h ρ List.mem_cons_self
    obtain ⟨hd, hne, hle⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    set F : ℂ → ℂ := fun z => (L.map (fun ρ => z - ρ)).prod * g z with hF
    have hfun : (fun z => ((ρ :: L).map (fun ρ => z - ρ)).prod * g z) =
        fun z => (z - ρ) * F z := by
      funext z
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    have hval : ((ρ :: L).map (fun ρ => s - ρ)).prod * g s = (s - ρ) * F s := by
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    rw [hfun, hval]
    have hsρ : s - ρ ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.zero_re] at this
      linarith
    have hFs : F s ≠ 0 := hne
    have hD : HasDerivAt (fun z => (z - ρ) * F z) (1 * F s + (s - ρ) * deriv F s) s := by
      have := ((hasDerivAt_id s).sub_const ρ).mul hd.hasDerivAt
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by
        simp only [Pi.mul_apply, id]))
    refine ⟨hD.differentiableAt, mul_ne_zero hsρ hFs, ?_⟩
    rw [hD.deriv]
    have hsplit : (1 * F s + (s - ρ) * deriv F s) / ((s - ρ) * F s) =
        1 / (s - ρ) + deriv F s / F s := by
      field_simp
    rw [hsplit]
    have h1 := one_div_re_pos hρ
    have hle' : (-(deriv F s / F s)).re ≤ (-(deriv g s / g s)).re := hle
    simp only [neg_add, Complex.add_re, Complex.neg_re] at hle' ⊢
    linarith

theorem landau : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.H1 := by
  have hc0 : 0 < Real.log ((7 / 5 : ℝ) / (5 / 4)) := Real.log_pos (by norm_num)
  set c0 := Real.log ((7 / 5 : ℝ) / (5 / 4)) with hc0def
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨144 * (1 + Real.log 5 / c0) + 144, by positivity, ?_⟩
  intro f s₀ M hM hf hf0 hbd z hz hleft
  have hlM := Real.log_nonneg hM
  have hz54 : ‖z - s₀‖ ≤ 5 / 4 := by have := mem_cb.mp hz; linarith
  have hfz : f z ≠ 0 := by
    intro h0
    have := hleft z (mem_cb.mpr hz54) h0
    exact lt_irrefl _ this
  have hfin := zeros_finite f s₀ hf hf0
  have hZs : ∀ x ∈ hfin.toFinset, ‖x - s₀‖ ≤ 5 / 4 := fun x hx =>
    (hfin.mem_toFinset.mp hx).1
  obtain ⟨L, g, hg, hfg, hL2, hgne, hgb⟩ := main_ind s₀ hfin.toFinset hZs _ f M (by linarith) hf hf0
    hbd (fun z hz h0 => hfin.mem_toFinset.mpr ⟨hz, h0⟩) rfl
  set n := ∑ x ∈ hfin.toFinset, analyticOrderNatAt f x with hn
  have hJ := jensen f s₀ M hM hf hf0 hbd hfin.toFinset hZs
  rw [← hn] at hJ
  have hfeq : f = fun z => (L.map (fun ρ => z - ρ)).prod * g z := funext hfg
  have hzero : ∀ ρ ∈ L, f ρ = 0 := by
    intro ρ hρ
    rw [hfg]
    apply mul_eq_zero_of_left
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨ρ, hρ, sub_self ρ⟩
  have hre : ∀ ρ ∈ L, ρ.re < z.re := fun ρ hρ => hleft ρ (mem_cb.mpr (hL2 ρ hρ)) (hzero ρ hρ)
  have hgs : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg, h, mul_zero]
  have hgz : DifferentiableAt ℂ g z :=
    hg.differentiableAt (closedBall_mem_nhds_of_mem (cb_sub (by norm_num) (mem_cb.mpr hz54)))
  obtain ⟨-, -, hle⟩ := key g z hgz hgs L hre
  set K := Real.log M + n * Real.log 5 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hEK : M * 5 ^ n ≤ Real.exp K := by
    rw [hK, Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
    have h5 : Real.exp (n * Real.log 5) = 5 ^ n := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [h5]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hp : 0 ≤ M * 5 ^ n := by positivity
    nlinarith
  have hgb' : ∀ w ∈ closedBall s₀ (5 / 4), ‖g w‖ ≤ Real.exp K * ‖g s₀‖ := by
    intro w hw
    have := hgb w (closedBall_subset_closedBall (by norm_num) hw)
    exact le_trans this (mul_le_mul_of_nonneg_right hEK (norm_nonneg _))
  have hg' := landau_zero_free g s₀ K hK0 hg hgne hgb' z hz
  have hfin2 : -(logDeriv f z).re ≤ 144 * K := by
    rw [logDeriv_apply, ← Complex.neg_re]
    rw [hfeq]
    exact le_trans hle hg'
  have hn' : (n : ℝ) * Real.log 5 ≤ Real.log M / c0 * Real.log 5 :=
    mul_le_mul_of_nonneg_right hJ hl5.le
  have hdiv : Real.log M / c0 * Real.log 5 = Real.log M * (Real.log 5 / c0) := by ring
  calc -(logDeriv f z).re ≤ 144 * K := hfin2
    _ = 144 * (Real.log M + n * Real.log 5) + 144 := by rw [hK]; ring
    _ ≤ 144 * (Real.log M + Real.log M * (Real.log 5 / c0)) + 144 := by nlinarith
    _ = (144 * (1 + Real.log 5 / c0) + 144) * Real.log M + 144 -
          144 * Real.log M := by ring
    _ ≤ (144 * (1 + Real.log 5 / c0) + 144) * Real.log M + (144 * (1 + Real.log 5 / c0) + 144) := by
        have : 0 ≤ Real.log 5 / c0 := by positivity
        nlinarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B1

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.H1 :=
  OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B1.landau
end

section
-- Credit: @bigdegenenergy
-- The Abel-summation continuation of Dirichlet L-functions below is reused from
-- the merged proof proofs/Erdos997.erdos_997.variants.irrational.lean (@Kay0k1),
-- adapted from OpenAI OAI.NumberTheory.PrimeGaps under Apache 2.0.

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev DCh (q : ℕ) := DirichletCharacter ℂ q
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped ComplexConjugate
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma discrTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma discrTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
   (_hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖discrTail A u s‖ ≤ D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u, D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _ = _:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma discrTail_eq_mellin {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
   discrTail A u s = mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:= Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold discrTail
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma discrTail_diffAt {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (discrTail A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t, ‖B t‖ ≤ D:= by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re < 0) hbot (by simp:-s.re-1 < (-s).re)
 have he:discrTail A u = fun z => mellin B (-z):= funext (discrTail_eq_mellin hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n, f (q+n) = f n) (hz:∑ n ∈ range q, f n = 0)
   (hb:∀ n, ‖f n‖ ≤ 1) (N:ℕ):‖∑ n ∈ range N, f n‖ ≤ q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _ ≤ ∑ n ∈ range N, ‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n ∈ range N, (1:ℝ):= sum_le_sum (fun n _ => hb n)
       _ = N:= by simp
       _ ≤ q:= by exact_mod_cast hN.le
   · have he:q+(N-q) = N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he, sum_range_add, hz, zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1):∑ n ∈ range q, χ (n:ZMod q) = 0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1), χ i) = 0 at hz
   calc
     _ = ∑ i:Fin (q+1), χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:= hz
lemma char_sum_Icc_norm_le {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
 have hr:= periodic_sum_norm_le (NeZero.pos q)
   (f:= fun n => χ (n:ZMod q)) (by intro n; simp)
   (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n ∈ range (N+1), χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _ ≤ q+1:= add_le_add hr (χ.norm_le_one _)
noncomputable def discr (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n ∈ Icc 1 ⌊t⌋₊, f n)-c*t
lemma measurable_seriesDiscr (f:ℕ → ℂ) (c:ℂ) :
   Measurable (discr f c):= by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N, f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
noncomputable def regSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*discrTail (discr f c) 1 s
lemma regularSeries_diffAt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (regSeries f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (discrTail_diffAt zero_lt_one hD (measurable_seriesDiscr f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   regSeries f c s = LSeries f s-c/(s-1):= by
 have hO:(fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     discr f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [discr]
   rw [sub_mul, mul_assoc c, ht1]
   ring
 have hs0:s-1 ≠ 0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one, one_cpow]
   have he:-s+1 = -(s-1):= by ring
   rw [he, neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c), integral_const_mul, hv]
 dsimp [regSeries,discrTail]
 field_simp [hs0]
 ring
noncomputable def posCoeffs (f:ℕ → ℂ) (n:ℕ):ℂ:= if n = 0 then 0 else f n
lemma positiveCoeffs_zero (f:ℕ → ℂ):posCoeffs f 0 = 0:= by simp [posCoeffs]
lemma positiveCoeffs_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) (n:ℕ) :
   ‖posCoeffs f n‖ ≤ 1:= by
 by_cases hn:n=0 <;> simp [posCoeffs,hn,hf]
lemma sum_positiveCoeffs (f:ℕ → ℂ) (N:ℕ) :
   ∑ n ∈ Icc 1 N, posCoeffs f n = ∑ n ∈ Icc 1 N, f n:= by
 apply sum_congr rfl
 intro n hn
 simp [posCoeffs,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoeffs (f:ℕ → ℂ) (s:ℂ) :
   LSeries (posCoeffs f) s = LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [posCoeffs,hn]
lemma discr_char_bound {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (t:ℝ) :
   ‖discr (posCoeffs (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [discr,sum_positiveCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discr_const_bound {t:ℝ} (ht:1 ≤ t) :
   ‖discr (posCoeffs (fun _ => 1)) 1 t‖ ≤ 1:= by
 simp only [discr,sum_positiveCoeffs,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith
lemma regularSeries_char_eq {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   regSeries (posCoeffs (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= posCoeffs (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (regSeries f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_diffAt (by positivity:(0:ℝ) ≤ q+1)
     (fun t _ => discr_char_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:regSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (fun t _ => discr_char_bound hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [LSeries_positiveCoeffs,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= discrTail_norm_le zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _ ≤ ‖c‖+‖s*discrTail (discr f c) 1 s‖:= norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2

open OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2 in
theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b2sol : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.H2 := by
  refine ⟨8, by norm_num, ?_⟩
  intro d _ hd χ hχ w hw1 hw2
  have hp : 0 < w.re := by linarith
  have hb := regularSeries_norm_simple (f := posCoeffs (fun n => χ (n : ZMod d))) (c := 0)
    (D := (d : ℝ) + 1) (by positivity) (fun t _ => discr_char_bound hχ t) hp
  rw [regularSeries_char_eq hχ hp] at hb
  simp only [norm_zero, zero_add] at hb
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos hp] at hn
  have hi : 0 ≤ |w.im| := abs_nonneg _
  refine hb.trans ?_
  rw [div_le_iff₀ hp]
  have h1 : ‖w‖ * ((d : ℝ) + 1) ≤ (4 + |w.im|) * ((d : ℝ) + 1) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have h2 : (4 + |w.im|) * ((d : ℝ) + 1) ≤ 4 * ((d : ℝ) * (|w.im| + 2)) := by
    nlinarith
  have h3 : 4 * ((d : ℝ) * (|w.im| + 2)) ≤ 8 * ((d : ℝ) * (|w.im| + 2)) * w.re := by
    have : 0 ≤ (d : ℝ) * (|w.im| + 2) := by positivity
    nlinarith
  linarith
end

section
-- Credit: @bigdegenenergy

-- Lower bound |L(2 + i t, χ)| ≥ 1/2 from L(s, χ) · L(s, χ μ) = 1 and
-- |L(s, χ μ)| ≤ ζ(2) = π² / 6 < 2.

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B3

open Complex LSeries

lemma norm_LSeries_le_zeta_two (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (s : ℂ) (hs : s.re = 2) :
    ‖LSeries f s‖ ≤ Real.pi ^ 2 / 6 := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have hsum : Summable (fun n => ‖LSeries.term f s n‖) :=
    (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hf n) hs1).norm
  have hterm : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq, hs]
    split_ifs with hn
    · subst hn; simp
    · have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
        have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        positivity
      rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by exact_mod_cast Real.rpow_natCast (n : ℝ) 2] at hpos ⊢
      exact div_le_div_of_nonneg_right (hf n) hpos.le
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := hsum.tsum_le_tsum hterm hasSum_zeta_two.summable
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

lemma half_le_of_mul_eq_one {a b : ℂ} (h : a * b = 1) (hb : ‖b‖ ≤ Real.pi ^ 2 / 6) :
    1 / 2 ≤ ‖a‖ := by
  have hn := congrArg norm h
  rw [norm_mul, norm_one] at hn
  have hpi : Real.pi ^ 2 / 6 < 2 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  by_contra hlt
  push Not at hlt
  have : ‖a‖ * ‖b‖ < 1 := by
    calc ‖a‖ * ‖b‖ ≤ ‖a‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < 1 := by linarith
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B3

open Complex LSeries

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.H3 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro d _ χ t
  have hre : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
  have hs : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by rw [hre]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  refine OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B3.half_le_of_mul_eq_one
    (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)
    (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B3.norm_LSeries_le_zeta_two _ (fun n => ?_) _ hre)
  simp only [Pi.mul_apply, norm_mul]
  refine mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
end

section
-- Credit: @bigdegenenergy

/-
Landau bound with the term of one zero, from the zero-free Landau lemma.
H1, H2, H3 are the same three statements as in the sibling reduction of the
zero-free bound: H1 is Landau's lemma (Jensen + Borel-Caratheodory) for any
holomorphic function on a closed disc, H2 is the growth bound
|L(w, χ)| ≤ B d (|Im w| + 2) for 1/2 ≤ Re w ≤ 4, and H3 is the lower bound
|L(2 + i t, χ)| ≥ c. The main theorem divides out the zero: it applies H1 to
g = dslope L ρ = L(w) / (w - ρ), with the maximum modulus principle on the
disc of radius 1/4 around ρ. Then -Re L'/L = -Re 1/(z - ρ) - Re g'/g.
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC

open Filter Real Complex
open scoped Topology BigOperators

-- Landau's lemma on a fixed configuration of discs.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M →
      DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
      (∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖) →
      ∀ z ∈ Metric.closedBall s₀ 1,
        (∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re) →
        -(logDeriv f z).re ≤ A * Real.log M + A

-- Polynomial growth of nonprincipal L-functions in 1/2 ≤ Re w ≤ 4.
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 →
        ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|w.im| + 2))

-- Uniform lower bound on the line Re s = 2.
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
      c ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

lemma re_im_of_mem {t r : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r) :
    |w.re - 2| ≤ r ∧ |w.im - t| ≤ r := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 := Complex.abs_re_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  have h2 := Complex.abs_im_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → H3 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H2 := by
  rintro ⟨A, hA, hL⟩ ⟨B, hB, hG⟩ ⟨c, hc, hlow⟩
  set K : ℝ := 2 * B / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * B / c := by positivity
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨A * (Real.log 5 + Real.log K + 2), by positivity, ?_⟩
  intro d _ hd χ hχ ρ hβ1 hβ2 hρ σ hσ1 hσ2
  have hρeq : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
  set t : ℝ := ρ.im with ht
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  set Lg : ℝ := Real.log ((d : ℝ) * (|t| + 2)) with hLg
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℝ := K * ((d : ℝ) * (|t| + 2)) with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hfdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hc0 : c ≤ ‖χ.LFunction s₀‖ := hlow d χ t
  have hs₀ne : χ.LFunction s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    linarith
  -- growth of L on the disc of radius 3/2 (as in the zero-free case)
  have hbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖χ.LFunction w‖ ≤ M * ‖χ.LFunction s₀‖ := by
    intro w hw
    obtain ⟨hre, him⟩ := re_im_of_mem hw
    rw [abs_le] at hre him
    have hwre1 : 1 / 2 ≤ w.re := by linarith
    have hwre2 : w.re ≤ 4 := by linarith
    have hg := hG d hd χ hχ w hwre1 hwre2
    have hwim : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + 3 / 2 := by
        rw [abs_le]
        constructor <;> cases abs_cases t <;> linarith
      linarith [abs_nonneg t]
    have hstep : B * ((d : ℝ) * (|w.im| + 2)) ≤ 2 * B * ((d : ℝ) * (|t| + 2)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hwim (mul_nonneg hB.le hd0)
      linarith [h]
    have hKc : 2 * B ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hN0 : 0 ≤ (d : ℝ) * (|t| + 2) := by linarith
    have hM' : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ M * ‖χ.LFunction s₀‖ := by
      rw [hM]
      have h1 : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ K * c * ((d : ℝ) * (|t| + 2)) :=
        mul_le_mul_of_nonneg_right hKc hN0
      have h2 : K * c * ((d : ℝ) * (|t| + 2)) ≤ K * ((d : ℝ) * (|t| + 2)) * ‖χ.LFunction s₀‖ := by
        have hKN : 0 ≤ K * ((d : ℝ) * (|t| + 2)) := by positivity
        nlinarith
      linarith
    linarith
  -- divide out the zero ρ
  set g : ℂ → ℂ := dslope χ.LFunction ρ with hgdef
  have hgdiff : Differentiable ℂ g := by
    have h := (differentiableOn_dslope (c := ρ) (f := χ.LFunction) Filter.univ_mem).2
      hfdiff.differentiableOn
    exact differentiableOn_univ.1 h
  have hfg : ∀ w, χ.LFunction w = (w - ρ) * g w := by
    intro w
    have h := sub_smul_dslope χ.LFunction ρ w
    rw [smul_eq_mul, hρ, sub_zero] at h
    exact h.symm
  have hs0r : s₀ - ρ = ((2 - ρ.re : ℝ) : ℂ) := by
    rw [hs₀]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hzr : z - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hz]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hzre : z.re = σ := by rw [hz]; simp
  have hns0 : ‖s₀ - ρ‖ = 2 - ρ.re := by
    rw [hs0r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hfs0 : ‖χ.LFunction s₀‖ = (2 - ρ.re) * ‖g s₀‖ := by
    rw [hfg s₀, norm_mul, hns0]
  have hgs0ne : g s₀ ≠ 0 := by
    intro h
    apply hs₀ne
    rw [hfg s₀, h, mul_zero]
  have hgs0pos : 0 < ‖g s₀‖ := norm_pos_iff.2 hgs0ne
  have hfar : ∀ w ∈ Metric.closedBall s₀ (3 / 2), 1 / 4 ≤ ‖w - ρ‖ →
      ‖g w‖ ≤ (5 * M) * ‖g s₀‖ := by
    intro w hw hwρ
    have h1 := hbound w hw
    rw [hfg w, norm_mul, hfs0] at h1
    have hgw0 : 0 ≤ ‖g w‖ := norm_nonneg _
    have h2 : (1 / 4) * ‖g w‖ ≤ M * ((2 - ρ.re) * ‖g s₀‖) := by
      have := mul_le_mul_of_nonneg_right hwρ hgw0
      linarith
    have h3 : M * ((2 - ρ.re) * ‖g s₀‖) ≤ M * ((9 / 8) * ‖g s₀‖) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_right _ hgs0pos.le
      linarith
    nlinarith
  have hgbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖g w‖ ≤ (5 * M) * ‖g s₀‖ := by
    intro w hw
    by_cases hwρ : 1 / 4 ≤ ‖w - ρ‖
    · exact hfar w hw hwρ
    · push Not at hwρ
      have hwb : w ∈ closure (Metric.ball ρ (1 / 4)) := by
        apply subset_closure
        rw [Metric.mem_ball, dist_eq_norm]
        exact hwρ
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hgdiff.diffContOnCl ?_ hwb
      intro x hx
      rw [frontier_ball ρ (by norm_num : (1 / 4 : ℝ) ≠ 0), mem_sphere_iff_norm] at hx
      apply hfar x _ hx.ge
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖x - s₀‖ = ‖(x - ρ) - (s₀ - ρ)‖ := by ring_nf
        _ ≤ ‖x - ρ‖ + ‖s₀ - ρ‖ := norm_sub_le _ _
        _ ≤ 3 / 2 := by rw [hx, hns0]; linarith
  have h5M1 : 1 ≤ 5 * M := by linarith
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzeros : ∀ w ∈ Metric.closedBall s₀ (5 / 4), g w = 0 → w.re < z.re := by
    intro w _ hw
    rw [hzre]
    by_cases hwρ : w = ρ
    · rw [hwρ]; linarith
    · have hfw : χ.LFunction w = 0 := by rw [hfg w, hw, mul_zero]
      by_contra hge
      push Not at hge
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
        (by linarith) hfw
  have key := hL g s₀ (5 * M) h5M1 hgdiff.differentiableOn hgs0ne hgbound z hzmem hzeros
  -- logarithmic derivative of L = (w - ρ) * g
  have hzρ : z - ρ ≠ 0 := by
    rw [hzr]
    exact_mod_cast (by linarith : σ - ρ.re ≠ 0)
  have hfz : χ.LFunction z ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hzre]; linarith)
  have hgz : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg z, h, mul_zero]
  have hfeq : χ.LFunction = fun w => (w - ρ) * g w := funext hfg
  have hld : logDeriv χ.LFunction z = 1 / (z - ρ) + logDeriv g z := by
    rw [hfeq, logDeriv_mul (f := fun w => w - ρ) z hzρ hgz
      ((differentiableAt_id).sub_const ρ) (hgdiff z)]
    congr 1
    rw [logDeriv_apply]
    simp
  have hre1 : (1 / (z - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hzr, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hlogM : Real.log (5 * M) = Real.log 5 + Real.log K + Lg := by
    rw [hM, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by linarith) (by linarith)]
    ring
  rw [hld, Complex.add_re, hre1]
  have hfin : A * Real.log (5 * M) + A ≤ A * (Real.log 5 + Real.log K + 2) * Lg := by
    rw [hlogM]
    have : 0 ≤ A * (Real.log 5 + Real.log K + 1) := by positivity
    nlinarith
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC
end
section
-- Credit: @bigdegenenergy

-- Pole bound for the log derivative of zeta via the entire function (s - 1) zeta (s).

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z

open Complex Filter Set
open scoped Topology

lemma zetaReg_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp [DirichletCharacter.LFunctionTrivChar₁, hs, DirichletCharacter.LFunction_modOne_eq]

lemma logDeriv_zetaReg {s : ℂ} (hs : 1 < s.re) :
    logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  have he : (DirichletCharacter.LFunctionTrivChar₁ 1) =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z :=
    (eventually_ne_nhds hne).mono fun _ hz => zetaReg_eq hz
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply, logDeriv_mul]
  · simp [logDeriv_apply, one_div]
  · exact sub_ne_zero.mpr hne
  · exact riemannZeta_ne_zero_of_one_lt_re hs
  · fun_prop
  · exact differentiableAt_riemannZeta hne

lemma zetaReg_ne_zero (x : ℝ) (hx : 1 ≤ x) :
    DirichletCharacter.LFunctionTrivChar₁ 1 (x : ℂ) ≠ 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp
  · have hne : (x : ℂ) ≠ 1 := by
      intro h'; have := congrArg Complex.re h'; simp at this; linarith
    rw [zetaReg_eq hne]
    refine mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_lt_re ?_)
    simpa using h

theorem h3_proof : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H3 := by
  set g := DirichletCharacter.LFunctionTrivChar₁ 1 with hg
  have hgd : Differentiable ℂ g := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hga : AnalyticOnNhd ℂ g univ := hgd.differentiableOn.analyticOnNhd isOpen_univ
  have hgd' : Continuous (deriv g) := by
    have := hga.deriv
    exact continuous_iff_continuousAt.mpr fun z => (this z (mem_univ z)).continuousAt
  have hcont : ContinuousOn (fun x : ℝ => (logDeriv g (x : ℂ)).re) (Icc 1 2) := by
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuous_re.continuousAt.comp
    simp only [logDeriv_apply]
    apply ContinuousAt.div
    · exact (hgd'.comp Complex.continuous_ofReal).continuousAt
    · exact (hgd.continuous.comp Complex.continuous_ofReal).continuousAt
    · exact zetaReg_ne_zero x hx1
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro σ hσ1 hσ2
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ1
  have hL := logDeriv_zetaReg hs
  have hb := hC σ ⟨hσ1.le, hσ2⟩
  rw [Real.norm_eq_abs] at hb
  have hz : logDeriv riemannZeta (σ : ℂ) = logDeriv g (σ : ℂ) - ((σ : ℂ) - 1)⁻¹ := by
    rw [hL]; ring
  rw [hz, Complex.sub_re]
  have hinv : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  rw [hinv]
  have := neg_abs_le ((logDeriv g (σ : ℂ)).re)
  have := le_max_left C 0
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.zsol : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H3 :=
  OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.h3_proof
end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Mertens

open Complex LSeries

lemma neg_logDeriv_L {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv χ.LFunction s) = LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have heq : χ.LFunction =ᶠ[nhds s] LSeries (fun n => χ n) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← neg_div, ← h]
  rfl

lemma neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s) = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

lemma quad_nonneg (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    have : ‖z‖ ^ 2 ≤ 1 := by
      have := norm_nonneg z
      nlinarith
    nlinarith
  have h2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [pow_two, Complex.mul_re]; ring
  rw [h2]
  nlinarith [sq_nonneg (1 + z.re)]

lemma term_nonneg {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + 4 * (term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re
      + (term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term_zero]
  have hn0 : n ≠ 0 := hn.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [term_of_ne_zero hn0, term_of_ne_zero hn0, term_of_ne_zero hn0]
  set lam : ℝ := ArithmeticFunction.vonMangoldt n with hlam
  have hlam0 : 0 ≤ lam := ArithmeticFunction.vonMangoldt_nonneg
  set E : ℂ := (n : ℂ) ^ ((t : ℂ) * Complex.I) with hE
  have hEn : ‖E‖ = 1 := by
    rw [hE, norm_natCast_cpow_of_pos hn]; simp
  have hE0 : E ≠ 0 := by intro h; rw [h] at hEn; simp at hEn
  set p : ℝ := (n : ℝ) ^ σ with hp
  have hppos : 0 < p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) σ
  have hP : (n : ℂ) ^ (σ : ℂ) = (p : ℂ) := by
    rw [hp, Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
  have h1 : (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) = (p : ℂ) * E := by
    rw [Complex.cpow_add _ _ hnc, hP]
  have h2 : (n : ℂ) ^ ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) = (p : ℂ) * E ^ 2 := by
    rw [Complex.cpow_add _ _ hnc, hP, hE, ← Complex.cpow_nat_mul]
    congr 2
    push_cast; ring
  rw [h1, h2, hP, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)]
  set z : ℂ := χ n * E⁻¹ with hz
  have hzn : ‖z‖ ≤ 1 := by
    rw [hz, norm_mul, norm_inv, hEn, inv_one, mul_one]
    exact DirichletCharacter.norm_le_one χ _
  have hq := quad_nonneg z hzn
  have hk : (lam : ℂ) / (p : ℂ) = ((lam / p : ℝ) : ℂ) := by push_cast; ring
  have e1 : χ n * (lam : ℂ) / ((p : ℂ) * E) = ((lam / p : ℝ) : ℂ) * z := by
    rw [hz, ← hk]; field_simp
  have e2 : χ n ^ 2 * (lam : ℂ) / ((p : ℂ) * E ^ 2) = ((lam / p : ℝ) : ℂ) * z ^ 2 := by
    rw [hz, ← hk]; field_simp
  rw [e1, e2, ← hk.symm.trans rfl]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hlp : 0 ≤ lam / p := div_nonneg hlam0 hppos.le
  nlinarith

theorem h4_proof : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H4 := by
  intro d _ χ σ t hσ
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I).re := by simpa using hσ
  have eZ := neg_logDeriv_zeta hs0
  have e1 := neg_logDeriv_L χ hs1
  have e2 := neg_logDeriv_L (χ ^ 2) hs2
  have sZ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs0
  have s1 : LSeriesSummable (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
      ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have s2 : LSeriesSummable (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
      ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hs2
  have rZ : -(logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n, (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, eZ, LSeries, Complex.re_tsum sZ]
  have r1 : -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      ∑' n, (term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) n).re := by
    rw [← Complex.neg_re, e1, LSeries, Complex.re_tsum s1]
  have r2 : -(logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
      ∑' n, (term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
    rw [← Complex.neg_re, e2, LSeries, Complex.re_tsum s2]
  have sZr := (Complex.reCLM.summable sZ)
  have s1r := (Complex.reCLM.summable s1)
  have s2r := (Complex.reCLM.summable s2)
  simp only [Complex.reCLM_apply] at sZr s1r s2r
  have hsum : 0 ≤ ∑' n, (3 * (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + 4 * (term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re
      + (term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) :=
    tsum_nonneg (fun n => term_nonneg χ σ t n)
  rw [Summable.tsum_add ((sZr.mul_left 3).add (s1r.mul_left 4)) s2r,
    Summable.tsum_add (sZr.mul_left 3) (s1r.mul_left 4), tsum_mul_left, tsum_mul_left,
    ← rZ, ← r1, ← r2] at hsum
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Mertens

end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.PrincipalPole

open Filter Real Complex LSeries Set
open scoped Topology BigOperators

lemma zetaReg_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.zetaReg_eq h1]
    refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
    have hmod : (1 : DirichletCharacter ℂ 1).LFunction s = riemannZeta s := by
      simp [DirichletCharacter.LFunction_modOne_eq]
    rw [← hmod]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1)
      (Or.inr h1) hs

lemma zetaReg_eq_one_add_regSeries {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s =
      1 + (s - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 s := by
  let f := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => (1 : ℂ))
  have hdiff1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {z : ℂ | 0 < z.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hdiff2 : AnalyticOnNhd ℂ (fun z => 1 + (z - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries f 1 z) {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    have hr := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regularSeries_diffAt (f := f) (c := 1) (D := 1) (by norm_num)
      (fun t ht => OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.discr_const_bound ht.le) hz
    exact ((differentiableAt_const 1).add
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul hr)).differentiableWithinAt
  have heq : (DirichletCharacter.LFunctionTrivChar₁ 1) =ᶠ[𝓝 (2 : ℂ)]
      (fun z => 1 + (z - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries f 1 z) := by
    filter_upwards [(Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.zetaReg_eq hz1, OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regularSeries_eq_LSeries_sub
      (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.positiveCoeffs_norm_le (fun _ => by simp)) (by norm_num)
      (fun t ht => OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.discr_const_bound ht.le) hz,
      OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.LSeries_positiveCoeffs]
    have hL : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have hmod : (1 : DirichletCharacter ℂ 1).LFunction z = riemannZeta z := by
        simp [DirichletCharacter.LFunction_modOne_eq]
      rw [← hmod, DirichletCharacter.LFunction_eq_LSeries _ hz]
      apply LSeries_congr
      intro n _
      exact (MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1))).symm
    rw [hL]
    field_simp [hzm1]
    ring
  exact hdiff1.eqOn_of_preconnected_of_eventuallyEq hdiff2 (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) heq hs

lemma zeta_pole_bound :
    ∃ Cζ : ℝ, 0 < Cζ ∧ ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + Cζ * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hL⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol
  obtain ⟨c, hc, hlow⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol
  set K : ℝ := 32 / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 32 / c := by positivity
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨A * (2 * Real.log K + 4), by positivity, ?_⟩
  intro σ t hσ1 hσ2
  set f := DirichletCharacter.LFunctionTrivChar₁ 1 with hfdef
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  have hs₀ne1 : s₀ ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hs₀] at this
    simp at this
  have hmod : (1 : DirichletCharacter ℂ 1).LFunction s₀ = riemannZeta s₀ := by
    simp [DirichletCharacter.LFunction_modOne_eq]
  have hlow0 : c ≤ ‖riemannZeta s₀‖ := by
    rw [← hmod]
    exact hlow 1 1 t
  have hs₀sub : 1 ≤ ‖s₀ - 1‖ := by
    have h1 := Complex.abs_re_le_norm (s₀ - 1)
    have hre : (s₀ - 1).re = 1 := by rw [hs₀]; simp; norm_num
    rw [hre, abs_one] at h1
    exact h1
  have hfs₀_lb : c ≤ ‖f s₀‖ := by
    rw [hfdef, OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.zetaReg_eq hs₀ne1, norm_mul]
    calc c = 1 * c := (one_mul c).symm
      _ ≤ ‖s₀ - 1‖ * ‖riemannZeta s₀‖ := mul_le_mul hs₀sub hlow0 hc.le (norm_nonneg _)
  have hfs₀_ne : f s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hfs₀_lb
    linarith
  set M : ℝ := K * (|t| + 2) ^ 2 with hMdef
  have ht2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    nlinarith
  have hbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖ := by
    intro w hw
    obtain ⟨hre, him⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.re_im_of_mem hw
    rw [abs_le] at hre him
    have hwre_lo : 1 / 2 ≤ w.re := by linarith
    have hwre_hi : w.re ≤ 7 / 2 := by linarith
    have hwpos : 0 < w.re := by linarith
    have hwim : |w.im| ≤ |t| + 3 / 2 := by
      rw [abs_le]
      constructor <;> cases abs_cases t <;> linarith
    have hwnorm : ‖w‖ ≤ 3 * (|t| + 2) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hwpos] at h1
      linarith
    have hreg := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regularSeries_norm_simple
      (f := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) (c := 1) (D := 1) (by norm_num)
      (fun u hu => OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.discr_const_bound hu.le) hwpos
    simp only [norm_one, mul_one] at hreg
    have hdiv : ‖w‖ / w.re ≤ 2 * ‖w‖ := by
      rw [div_le_iff₀ hwpos]
      nlinarith [norm_nonneg w]
    have hreg2 : ‖OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 w‖ ≤ 1 + 2 * ‖w‖ := by
      linarith
    have hw1 : ‖w - 1‖ ≤ ‖w‖ + 1 := by
      calc ‖w - 1‖ = ‖w + (-1)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ + 1 := by simp
    have hfw : ‖f w‖ ≤ 32 * (|t| + 2) ^ 2 := by
      rw [hfdef, zetaReg_eq_one_add_regSeries hwpos]
      calc ‖1 + (w - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 w‖
          ≤ ‖(1 : ℂ)‖ + ‖(w - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 w‖ :=
            norm_add_le _ _
        _ = 1 + ‖w - 1‖ * ‖OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 w‖ := by
            rw [norm_one, norm_mul]
        _ ≤ 1 + (‖w‖ + 1) * (1 + 2 * ‖w‖) := by
            gcongr
        _ ≤ 32 * (|t| + 2) ^ 2 := by
            nlinarith [norm_nonneg w]
    have hKc : 32 ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    calc ‖f w‖ ≤ 32 * (|t| + 2) ^ 2 := hfw
      _ ≤ (K * c) * (|t| + 2) ^ 2 := mul_le_mul_of_nonneg_right hKc (by positivity)
      _ = M * c := by rw [hMdef]; ring
      _ ≤ M * ‖f s₀‖ := mul_le_mul_of_nonneg_left hfs₀_lb (by linarith)
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzre : z.re = σ := by rw [hz]; simp
  have hzeros : ∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re := by
    intro ρ _ hρ
    rw [hzre]
    by_contra hge
    push Not at hge
    exact zetaReg_ne_zero_of_one_le_re (by linarith) hρ
  have key := hL f s₀ M hM1 hdiff hfs₀_ne hbound z hzmem hzeros
  have hzre1 : 1 < z.re := by rw [hzre]; exact hσ1
  have hld := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.logDeriv_zetaReg hzre1
  have hzeta_ld : logDeriv riemannZeta z = logDeriv f z - (z - 1)⁻¹ := by
    rw [hfdef, hld]; ring
  have hinv_re : ((z - 1)⁻¹).re = (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
    have hz1 : z - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      rw [hz]; push_cast; ring
    rw [hz1, Complex.inv_re, Complex.normSq_apply]
    simp
    ring
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) := by
    have h1 : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) ht2
    have h2 := Real.log_two_gt_d9
    linarith
  have hlogM : Real.log M = Real.log K + 2 * Real.log (|t| + 2) := by
    rw [hMdef, Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast; ring
  have hfin : A * Real.log M + A ≤ A * (2 * Real.log K + 4) * Real.log (|t| + 2) := by
    rw [hlogM]
    have h1 : Real.log K + 1 ≤ (2 * Real.log K + 2) * Real.log (|t| + 2) := by nlinarith
    have h2 : A * (Real.log K + 1) ≤ A * ((2 * Real.log K + 2) * Real.log (|t| + 2)) :=
      mul_le_mul_of_nonneg_left h1 hA.le
    linarith
  rw [hzeta_ld, Complex.sub_re, hinv_re]
  linarith

lemma sum_half_pow (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma neg_logDeriv_L_one {d : ℕ} [NeZero d] {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (1 : DirichletCharacter ℂ d).LFunction s) =
      LSeries (fun n => (1 : DirichletCharacter ℂ d) n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have heq : (1 : DirichletCharacter ℂ d).LFunction =ᶠ[nhds s]
      LSeries (fun n => (1 : DirichletCharacter ℂ d) n) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries _ hz
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ d) hs
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← neg_div, ← h]
  rfl

lemma principal_sub_zeta_le (d : ℕ) [NeZero d] (σ t : ℝ) (hσ : 1 < σ) :
    -(logDeriv (1 : DirichletCharacter ℂ d).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re + Real.log (d : ℝ) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hs : 1 < s.re := by simp [hsdef, hσ]
  have sZ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have s1 : LSeriesSummable
      (fun n => (1 : DirichletCharacter ℂ d) n * (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hs
  have sZr := Complex.reCLM.summable sZ
  have s1r := Complex.reCLM.summable s1
  simp only [Complex.reCLM_apply] at sZr s1r
  have rZ : -(logDeriv riemannZeta s).re =
      ∑' n, (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re := by
    rw [← Complex.neg_re, logDeriv_apply, ← neg_div,
      ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      LSeries, Complex.re_tsum sZ]
  have r1 : -(logDeriv (1 : DirichletCharacter ℂ d).LFunction s).re =
      ∑' n, (term (fun n => (1 : DirichletCharacter ℂ d) n * (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L_one hs, LSeries, Complex.re_tsum s1]
  let a : ℕ → ℝ := fun n =>
    (term (fun n => (1 : DirichletCharacter ℂ d) n * (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re -
    (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re
  have ha_sum : Summable a := s1r.sub sZr
  have hdiff : -(logDeriv (1 : DirichletCharacter ℂ d).LFunction s).re -
      (-(logDeriv riemannZeta s).re) = ∑' n, a n := by
    rw [r1, rZ, ← Summable.tsum_sub s1r sZr]
  suffices htsum : ∑' n, a n ≤ Real.log (d : ℝ) by linarith
  refine le_of_tendsto ha_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
  let S := (Finset.range N).filter (fun n => 0 < n ∧ ¬ Nat.Coprime n d ∧ IsPrimePow n)
  have ha_zero : ∀ n, ¬ (0 < n ∧ ¬ Nat.Coprime n d ∧ IsPrimePow n) → a n = 0 := by
    intro n hn
    dsimp only [a]
    by_cases hn0 : n = 0
    · subst hn0; simp [term_zero]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      by_cases hcop : Nat.Coprime n d
      · have hu : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hcop
        rw [term_of_ne_zero hn0, term_of_ne_zero hn0, MulChar.one_apply hu, one_mul, sub_self]
      · have hnp : ¬ IsPrimePow n := fun hpp => hn ⟨hpos, hcop, hpp⟩
        have hvm : ArithmeticFunction.vonMangoldt n = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
        simp [term_of_ne_zero hn0, hvm]
  have ha_le : ∀ n ∈ S, a n ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
    intro n hn
    obtain ⟨_, hpos, hncop, _⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := hpos.ne'
    have hnu : ¬ IsUnit (n : ZMod d) := by rwa [ZMod.isUnit_iff_coprime]
    dsimp only [a]
    rw [term_of_ne_zero hn0, MulChar.map_nonunit _ hnu, zero_mul, zero_div, Complex.zero_re, zero_sub]
    have h1 : -(term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n).re ≤
        ‖term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ := by
      have := Complex.abs_re_le_norm (term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n)
      linarith [neg_abs_le (term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n).re]
    rw [LSeries.norm_term_eq, if_neg hn0] at h1
    have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hvm_n : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvm_nn]
    rw [hvm_n, show s.re = σ by simp [hsdef]] at h1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ σ := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hn1 hσ.le
    exact h1.trans (div_le_div_of_nonneg_left hvm_nn (by linarith) hpow)
  have hS_sub : S ⊆ (d.primeFactors ×ˢ Finset.range N).image (fun x => x.1 ^ (x.2 + 1)) := by
    intro n hn
    obtain ⟨hnN, _, hncop, hpp⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_range] at hnN
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' : p.Prime := hp.nat_prime
    have hpd : p ∣ d := by
      by_contra hndvd
      exact hncop ((hp'.coprime_iff_not_dvd.mpr hndvd).pow_left k)
    have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp', hpd, NeZero.ne d⟩
    have hk_lt : k < N := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp'.two_le k
      omega
    refine Finset.mem_image.mpr ⟨(p, k - 1), Finset.mem_product.mpr ⟨hpmem, Finset.mem_range.mpr (by omega)⟩, ?_⟩
    simp only
    rw [Nat.sub_add_cancel hk]
  have hsum_eq : ∑ n ∈ Finset.range N, a n = ∑ n ∈ S, a n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hns => ?_)
    apply ha_zero n
    intro h
    exact hns (Finset.mem_filter.mpr ⟨hn, h⟩)
  have h1 : ∑ n ∈ Finset.range N, a n ≤
      ∑ x ∈ d.primeFactors ×ˢ Finset.range N,
        ArithmeticFunction.vonMangoldt (x.1 ^ (x.2 + 1)) / ((x.1 ^ (x.2 + 1) : ℕ) : ℝ) := by
    rw [hsum_eq]
    calc ∑ n ∈ S, a n
        ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / (n : ℝ) := Finset.sum_le_sum ha_le
      _ ≤ ∑ n ∈ (d.primeFactors ×ˢ Finset.range N).image (fun x => x.1 ^ (x.2 + 1)),
            ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      _ ≤ ∑ x ∈ d.primeFactors ×ˢ Finset.range N,
            ArithmeticFunction.vonMangoldt (x.1 ^ (x.2 + 1)) / ((x.1 ^ (x.2 + 1) : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
  have h2 : ∑ x ∈ d.primeFactors ×ˢ Finset.range N,
      ArithmeticFunction.vonMangoldt (x.1 ^ (x.2 + 1)) / ((x.1 ^ (x.2 + 1) : ℕ) : ℝ) ≤
      ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
    calc ∑ k ∈ Finset.range N, ArithmeticFunction.vonMangoldt (p ^ (k + 1)) / ((p ^ (k + 1) : ℕ) : ℝ)
        = ∑ k ∈ Finset.range N, Real.log (p : ℝ) * (1 / (p : ℝ)) ^ (k + 1) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
            ArithmeticFunction.vonMangoldt_apply_prime hp', Nat.cast_pow, one_div, inv_pow, div_eq_mul_inv]
      _ ≤ ∑ k ∈ Finset.range N, Real.log (p : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ hlogp_nn
          exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) _
      _ = Real.log (p : ℝ) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := (Finset.mul_sum _ _ _).symm
      _ = Real.log (p : ℝ) * (1 - (1 / 2 : ℝ) ^ N) := by rw [sum_half_pow]
      _ ≤ Real.log (p : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hlogp_nn
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
          linarith
      _ = Real.log (p : ℝ) := mul_one _
  have h3 : ∑ p ∈ d.primeFactors, Real.log (p : ℝ) ≤ Real.log (d : ℝ) := by
    have hprod_ne : ∀ p ∈ d.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Real.log_prod hprod_ne]
    have hdvd : ∏ p ∈ d.primeFactors, p ∣ d := Nat.prod_primeFactors_dvd d
    have hpos : 0 < ∏ p ∈ d.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have hle : (∏ p ∈ d.primeFactors, p) ≤ d := Nat.le_of_dvd (NeZero.pos d) hdvd
    have hcast : ∏ p ∈ d.primeFactors, (p : ℝ) = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
  exact h1.trans (h2.trans h3)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) [NeZero d], ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        -(logDeriv (1 : DirichletCharacter ℂ d).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C * Real.log ((d : ℝ) * (|t| + 2)) := by
  obtain ⟨Cζ, hCζ, hζ⟩ := zeta_pole_bound
  refine ⟨Cζ + 1, by linarith, ?_⟩
  intro d _ σ t hσ1 hσ2
  have h1 := principal_sub_zeta_le d σ t hσ1
  have h2 := hζ σ t hσ1 hσ2
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast NeZero.one_le
  have ht2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hlogt : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith)
  have hlogmul : Real.log ((d : ℝ) * (|t| + 2)) = Real.log (d : ℝ) + Real.log (|t| + 2) :=
    Real.log_mul (by linarith) (by linarith)
  rw [hlogmul]
  nlinarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.PrincipalPole
end

section SE
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero

open Complex

-- Real characters have L-functions symmetric under complex conjugation.
lemma LFunction_conj {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (hreal : χ⁻¹ = χ) (s : ℂ) :
    χ.LFunction ((starRingEnd ℂ) s) = (starRingEnd ℂ) (χ.LFunction s) := by
  have hdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  set g : ℂ → ℂ := (starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ) with hgdef
  have hg : Differentiable ℂ g := by
    intro z
    have h := (hdiff ((starRingEnd ℂ) z)).conj_conj
    simpa only [Complex.conj_conj] using h
  have hcχ : ∀ a : ZMod d, (starRingEnd ℂ) (χ a) = χ a := by
    intro a
    rw [starRingEnd_apply, MulChar.star_apply', hreal]
  have key : g = χ.LFunction := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hg.analyticAt z)
      (fun z _ => hdiff.analyticAt z) (z₀ := 2) ?_
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)]
      with z hz
    have hz' : 1 < z.re := hz
    have hzc : 1 < ((starRingEnd ℂ) z).re := by rw [Complex.conj_re]; exact hz'
    simp only [hgdef, Function.comp_apply]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hzc, DirichletCharacter.LFunction_eq_LSeries χ hz',
      LSeries, LSeries, Complex.conj_tsum]
    congr 1
    funext n
    rw [LSeries.term_def, LSeries.term_def]
    split_ifs with hn
    · simp
    · have harg : (n : ℂ).arg ≠ Real.pi := by
        rw [Complex.natCast_arg]
        exact Real.pi_pos.ne
      rw [map_div₀, hcχ, Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_natCast]
  have := congrFun key ((starRingEnd ℂ) s)
  simp only [hgdef, Function.comp_apply, Complex.conj_conj] at this
  exact this.symm

-- The two-zero Landau step for |γ| < 1/8: divide out ρ and conj ρ.
theorem twoZero : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.H1 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.H2 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.H3 →
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ ^ 2 = 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 → |ρ.im| < 1 / 8 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)
              - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (2 * ρ.im) ^ 2) := by
  rintro ⟨A, hA, hL⟩ ⟨B, hB, hG⟩ ⟨c, hc, hlow⟩
  set K : ℝ := 2 * B / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * B / c := by positivity
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
  refine ⟨A * (Real.log 32 + Real.log K + 2), by positivity, ?_⟩
  intro d _ hd χ hχ hsq ρ hβ1 hβ2 hγ0 hγ8 hρ σ hσ1 hσ2
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hsq)
  have hρeq : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
  set β : ℝ := ρ.re with hβ
  set t : ℝ := ρ.im with ht
  set ρ' : ℂ := (starRingEnd ℂ) ρ with hρ'def
  have hρ'eq : ρ' = (β : ℂ) - (t : ℂ) * Complex.I := by
    rw [hρ'def]
    apply Complex.ext <;> simp [hβ, ht]
  have hρ' : χ.LFunction ρ' = 0 := by
    rw [hρ'def, LFunction_conj χ hχ hinv, hρ, map_zero]
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  set Lg : ℝ := Real.log ((d : ℝ) * (|t| + 2)) with hLg
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℝ := K * ((d : ℝ) * (|t| + 2)) with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hfdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hc0 : c ≤ ‖χ.LFunction s₀‖ := hlow d χ t
  have hs₀ne : χ.LFunction s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    linarith
  have hMpos : 0 < M := by linarith
  -- growth of L on the rectangle 1/2 ≤ Re w ≤ 4, |Im w - t| ≤ 3/2
  have hboundR : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 → |w.im - t| ≤ 3 / 2 →
      ‖χ.LFunction w‖ ≤ M * ‖χ.LFunction s₀‖ := by
    intro w hwre1 hwre2 him
    rw [abs_le] at him
    have hg := hG d hd χ hχ w hwre1 hwre2
    have hwim : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + 3 / 2 := by
        rw [abs_le]
        constructor <;> cases abs_cases t <;> linarith
      linarith [abs_nonneg t]
    have hstep : B * ((d : ℝ) * (|w.im| + 2)) ≤ 2 * B * ((d : ℝ) * (|t| + 2)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hwim (mul_nonneg hB.le hd0)
      linarith [h]
    have hKc : 2 * B ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hN0 : 0 ≤ (d : ℝ) * (|t| + 2) := by linarith
    have hM' : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ M * ‖χ.LFunction s₀‖ := by
      rw [hM]
      have h1 : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ K * c * ((d : ℝ) * (|t| + 2)) :=
        mul_le_mul_of_nonneg_right hKc hN0
      have h2 : K * c * ((d : ℝ) * (|t| + 2)) ≤ K * ((d : ℝ) * (|t| + 2)) * ‖χ.LFunction s₀‖ := by
        have hKN : 0 ≤ K * ((d : ℝ) * (|t| + 2)) := by positivity
        nlinarith
      linarith
    linarith
  -- divide out the zeros ρ and ρ'
  have hρρ' : ρ' - ρ ≠ 0 := by
    rw [hρ'eq]
    conv_lhs => rw [hρeq]
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    apply hγ0
    linarith
  set g1 : ℂ → ℂ := dslope χ.LFunction ρ with hg1def
  have hg1diff : Differentiable ℂ g1 := by
    have h := (differentiableOn_dslope (c := ρ) (f := χ.LFunction) Filter.univ_mem).2
      hfdiff.differentiableOn
    exact differentiableOn_univ.1 h
  have hfg1 : ∀ w, χ.LFunction w = (w - ρ) * g1 w := by
    intro w
    have h := sub_smul_dslope χ.LFunction ρ w
    rw [smul_eq_mul, hρ, sub_zero] at h
    exact h.symm
  have hg1ρ' : g1 ρ' = 0 := by
    have h := hfg1 ρ'
    rw [hρ'] at h
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · exact absurd h1 hρρ'
    · exact h1
  set g : ℂ → ℂ := dslope g1 ρ' with hgdef
  have hgdiff : Differentiable ℂ g := by
    have h := (differentiableOn_dslope (c := ρ') (f := g1) Filter.univ_mem).2
      hg1diff.differentiableOn
    exact differentiableOn_univ.1 h
  have hg1g : ∀ w, g1 w = (w - ρ') * g w := by
    intro w
    have h := sub_smul_dslope g1 ρ' w
    rw [smul_eq_mul, hg1ρ', sub_zero] at h
    exact h.symm
  have hfg : ∀ w, χ.LFunction w = (w - ρ) * ((w - ρ') * g w) := by
    intro w
    rw [hfg1 w, hg1g w]
  have hs0r : s₀ - ρ = ((2 - β : ℝ) : ℂ) := by
    rw [hs₀]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hs0r' : s₀ - ρ' = ((2 - β : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
    rw [hs₀, hρ'eq]
    push_cast
    ring
  have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by
    rw [hz]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hzr' : z - ρ' = ((σ - β : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
    rw [hz, hρ'eq]
    push_cast
    ring
  have hzre : z.re = σ := by rw [hz]; simp
  have hns0 : ‖s₀ - ρ‖ = 2 - β := by
    rw [hs0r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hns0' : ‖s₀ - ρ'‖ ≤ 3 / 2 := by
    rw [hs0r']
    have h1 := norm_add_le ((2 - β : ℝ) : ℂ) (((2 * t : ℝ) : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < 2 - β), abs_mul,
      abs_two] at h1
    linarith
  have hfs0 : ‖χ.LFunction s₀‖ = (2 - β) * (‖s₀ - ρ'‖ * ‖g s₀‖) := by
    rw [hfg s₀, norm_mul, norm_mul, hns0]
  have hgs0ne : g s₀ ≠ 0 := by
    intro h
    apply hs₀ne
    rw [hfg s₀, h, mul_zero, mul_zero]
  have hgs0pos : 0 < ‖g s₀‖ := norm_pos_iff.2 hgs0ne
  have hfs0le : ‖χ.LFunction s₀‖ ≤ 2 * ‖g s₀‖ := by
    rw [hfs0]
    have h1 : ‖s₀ - ρ'‖ * ‖g s₀‖ ≤ 3 / 2 * ‖g s₀‖ :=
      mul_le_mul_of_nonneg_right hns0' hgs0pos.le
    have h2 : 0 ≤ ‖s₀ - ρ'‖ * ‖g s₀‖ := by positivity
    nlinarith
  have hfar : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 → |w.im - t| ≤ 3 / 2 →
      1 / 4 ≤ ‖w - ρ‖ → 1 / 4 ≤ ‖w - ρ'‖ → ‖g w‖ ≤ (32 * M) * ‖g s₀‖ := by
    intro w h1 h2 h3 hwρ hwρ'
    have hb := hboundR w h1 h2 h3
    rw [hfg w, norm_mul, norm_mul] at hb
    have hgw0 : 0 ≤ ‖g w‖ := norm_nonneg _
    have hp : (1 / 4) * ((1 / 4) * ‖g w‖) ≤ ‖w - ρ‖ * (‖w - ρ'‖ * ‖g w‖) := by
      apply mul_le_mul hwρ (mul_le_mul_of_nonneg_right hwρ' hgw0) (by positivity) (norm_nonneg _)
    have hMb : M * ‖χ.LFunction s₀‖ ≤ M * (2 * ‖g s₀‖) :=
      mul_le_mul_of_nonneg_left hfs0le hMpos.le
    nlinarith
  have hβc : ∀ x : ℂ, ‖x - (β : ℂ)‖ ≤ 3 / 8 → 1 / 2 ≤ x.re ∧ x.re ≤ 4 ∧ |x.im - t| ≤ 3 / 2 := by
    intro x hx
    have h1 := Complex.abs_re_le_norm (x - (β : ℂ))
    have h2 := Complex.abs_im_le_norm (x - (β : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at h1 h2
    rw [abs_le] at h1 h2
    have h8 := abs_lt.1 hγ8
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  have hρβ : ‖ρ - (β : ℂ)‖ = |t| := by
    have : ρ - (β : ℂ) = (t : ℂ) * Complex.I := by
      conv_lhs => rw [hρeq]
      ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hρ'β : ‖ρ' - (β : ℂ)‖ = |t| := by
    have : ρ' - (β : ℂ) = -((t : ℂ) * Complex.I) := by
      rw [hρ'eq]
      ring
    rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hgbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖g w‖ ≤ (32 * M) * ‖g s₀‖ := by
    intro w hw
    by_cases hnear : 1 / 4 ≤ ‖w - ρ‖ ∧ 1 / 4 ≤ ‖w - ρ'‖
    · obtain ⟨hre, him⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.re_im_of_mem hw
      rw [abs_le] at hre
      exact hfar w (by linarith) (by linarith) him hnear.1 hnear.2
    · have hwb : w ∈ closure (Metric.ball (β : ℂ) (3 / 8)) := by
        apply subset_closure
        rw [Metric.mem_ball, dist_eq_norm]
        have ht8 : |t| < 1 / 8 := hγ8
        rcases not_and_or.1 hnear with h | h
        · push Not at h
          calc ‖w - (β : ℂ)‖ = ‖(w - ρ) + (ρ - (β : ℂ))‖ := by ring_nf
            _ ≤ ‖w - ρ‖ + ‖ρ - (β : ℂ)‖ := norm_add_le _ _
            _ < 3 / 8 := by rw [hρβ]; linarith
        · push Not at h
          calc ‖w - (β : ℂ)‖ = ‖(w - ρ') + (ρ' - (β : ℂ))‖ := by ring_nf
            _ ≤ ‖w - ρ'‖ + ‖ρ' - (β : ℂ)‖ := norm_add_le _ _
            _ < 3 / 8 := by rw [hρ'β]; linarith
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hgdiff.diffContOnCl ?_ hwb
      intro x hx
      rw [frontier_ball (β : ℂ) (by norm_num : (3 / 8 : ℝ) ≠ 0), mem_sphere_iff_norm] at hx
      obtain ⟨h1, h2, h3⟩ := hβc x hx.le
      have ht8 : |t| < 1 / 8 := hγ8
      apply hfar x h1 h2 h3
      · have := norm_sub_norm_le (x - (β : ℂ)) (ρ - (β : ℂ))
        have e : x - (β : ℂ) - (ρ - (β : ℂ)) = x - ρ := by ring
        rw [e, hx, hρβ] at this
        linarith
      · have := norm_sub_norm_le (x - (β : ℂ)) (ρ' - (β : ℂ))
        have e : x - (β : ℂ) - (ρ' - (β : ℂ)) = x - ρ' := by ring
        rw [e, hx, hρ'β] at this
        linarith
  have h32M1 : 1 ≤ 32 * M := by linarith
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hρ're : ρ'.re = β := by rw [hρ'eq]; simp
  have hρre : ρ.re = β := rfl
  have hzeros : ∀ w ∈ Metric.closedBall s₀ (5 / 4), g w = 0 → w.re < z.re := by
    intro w _ hw
    rw [hzre]
    by_cases hwρ : w = ρ
    · rw [hwρ, hρre]; linarith
    · by_cases hwρ' : w = ρ'
      · rw [hwρ', hρ're]; linarith
      · have hfw : χ.LFunction w = 0 := by rw [hfg w, hw, mul_zero, mul_zero]
        by_contra hge
        push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
          (by linarith) hfw
  have key := hL g s₀ (32 * M) h32M1 hgdiff.differentiableOn hgs0ne hgbound z hzmem hzeros
  have hzρ : z - ρ ≠ 0 := by
    rw [hzr]
    exact_mod_cast (by linarith : σ - β ≠ 0)
  have hzρ' : z - ρ' ≠ 0 := by
    intro h
    have h2 := congrArg Complex.re h
    rw [hzr'] at h2
    simp at h2
    linarith
  have hfz : χ.LFunction z ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hzre]; linarith)
  have hgz : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg z, h, mul_zero, mul_zero]
  have hfeq : χ.LFunction = fun w => (w - ρ) * ((w - ρ') * g w) := funext hfg
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => w - ρ') z := (differentiableAt_id).sub_const ρ'
  have hld : logDeriv χ.LFunction z = 1 / (z - ρ) + (1 / (z - ρ') + logDeriv g z) := by
    rw [hfeq, logDeriv_mul (f := fun w => w - ρ) (g := fun w => (w - ρ') * g w) z hzρ
      (mul_ne_zero hzρ' hgz)
      ((differentiableAt_id).sub_const ρ) (hd1.mul (hgdiff z))]
    rw [logDeriv_mul (f := fun w => w - ρ') (g := g) z hzρ' hgz hd1 (hgdiff z)]
    congr 1
    · rw [logDeriv_apply]
      simp
    · congr 1
      rw [logDeriv_apply]
      simp
  have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
    rw [hzr, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hre2 : (1 / (z - ρ')).re = (σ - β) / ((σ - β) ^ 2 + (2 * t) ^ 2) := by
    rw [hzr', one_div, Complex.inv_re, Complex.normSq_apply]
    simp
    ring
  have hlogM : Real.log (32 * M) = Real.log 32 + Real.log K + Lg := by
    rw [hM, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by linarith) (by linarith)]
    ring
  rw [hld, Complex.add_re, Complex.add_re, hre1, hre2]
  have hfin : A * Real.log (32 * M) + A ≤ A * (Real.log 32 + Real.log K + 2) * Lg := by
    rw [hlogM]
    have h0 : 0 ≤ A * (Real.log 32 + Real.log K + 1) := by positivity
    have h := mul_nonneg h0 (sub_nonneg.2 hLg1)
    have e : A * (Real.log 32 + Real.log K + 2) * Lg - (A * (Real.log 32 + Real.log K + Lg) + A) =
        A * (Real.log 32 + Real.log K + 1) * (Lg - 1) := by ring
    linarith only [h, e]
  linarith only [key, hfin]

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero.conjTerm
    {u g : ℝ} (hu : 0 < u) (hu2 : u ≤ 9 / 8) (hg : 1 / 8 ≤ |g|) :
    u / (u ^ 2 + (2 * g) ^ 2) ≤ 18 := by
  have hg2 : 1 / 64 ≤ g ^ 2 := by
    have h0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
    have := mul_le_mul hg hg h0 (abs_nonneg g)
    rw [← abs_mul, abs_mul_self] at this
    nlinarith
  have hden : 0 < u ^ 2 + (2 * g) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

end SE

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.twoZeroSol : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ ^ 2 = 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)
              - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (2 * ρ.im) ^ 2) := by
  have hA1 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol
  have hA2 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b2sol
  have hA3 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol
  obtain ⟨C1, hC1, h1⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.main hA1 hA2 hA3
  obtain ⟨C2, hC2, h2⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero.twoZero hA1 hA2 hA3
  refine ⟨C1 + C2 + 18, by positivity, ?_⟩
  intro d _ hd χ hχ hsq ρ hβ1 hβ2 hγ hρ σ hσ1 hσ2
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|ρ.im| + 2) := by nlinarith [abs_nonneg ρ.im]
  have hLg1 : 1 ≤ Real.log ((d : ℝ) * (|ρ.im| + 2)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hu : 0 < σ - ρ.re := by linarith
  have hconj0 : 0 ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (2 * ρ.im) ^ 2) := by positivity
  by_cases hsmall : |ρ.im| < 1 / 8
  · have h := h2 d hd χ hχ hsq ρ hβ1 hβ2 hγ hsmall hρ σ hσ1 hσ2
    have : C2 * Real.log ((d : ℝ) * (|ρ.im| + 2)) ≤
        (C1 + C2 + 18) * Real.log ((d : ℝ) * (|ρ.im| + 2)) := by
      have : 0 ≤ (C1 + 18) * Real.log ((d : ℝ) * (|ρ.im| + 2)) := by positivity
      nlinarith
    linarith
  · push Not at hsmall
    have h := h1 d hd χ hχ ρ hβ1 hβ2 hρ σ hσ1 hσ2
    have hct := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero.conjTerm hu (by linarith) hsmall
    have : C1 * Real.log ((d : ℝ) * (|ρ.im| + 2)) + 18 ≤
        (C1 + C2 + 18) * Real.log ((d : ℝ) * (|ρ.im| + 2)) := by
      have : 0 ≤ C2 * Real.log ((d : ℝ) * (|ρ.im| + 2)) := by positivity
      nlinarith
    linarith


section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar

open Filter Real Finset
open scoped Topology BigOperators

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d], 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s ≠ 0

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d], 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s = 0 → s.im = 0

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar
end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.ComplexZF

open Filter Real Finset
open scoped Topology BigOperators

-- Landau bound: -Re L'/L (s, χ) ≤ C log (d (|t| + 2)) for 1 < σ ≤ 2.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
          C * Real.log ((d : ℝ) * (|t| + 2))

-- Landau bound with the term of one zero ρ = β + i γ, 7/8 < β < 1, at s = σ + i γ.
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)

-- Pole bound: -ζ'/ζ (σ) ≤ 1 / (σ - 1) + C for 1 < σ ≤ 2.
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C

-- 3-4-1 positivity: 3 + 4 cos θ + cos 2θ ≥ 0 applied to the von Mangoldt series.
def H4 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ), 1 < σ →
    0 ≤ -3 * (logDeriv riemannZeta (σ : ℂ)).re
      - 4 * (logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      - (logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re


lemma key341 {C1 C2 C3 L β Z A B : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 ≤ C3)
    (hL1 : 1 ≤ L) (hβ1 : 0 < 1 - β)
    (hgap : (1 - β) * L < (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8)
    (hP : 0 ≤ -3 * Z - 4 * A - B)
    (hZ : -Z ≤ 1 / ((1 + (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / L) - 1) + C3)
    (hA : -A ≤ C2 * L - 1 / ((1 + (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / L) - β))
    (hB : -B ≤ 2 * C1 * L) : False := by
  generalize hK : 3 * C3 + 4 * C2 + 2 * C1 + 1 = K at hgap hZ hA
  have hKpos : 1 ≤ K := by rw [← hK]; linarith
  have hLpos : 0 < L := by linarith
  generalize hδ : 1 / (2 * K) = δ at hgap hZ hA
  have hδpos : 0 < δ := by rw [← hδ]; positivity
  have hδK : δ * K = 1 / 2 := by rw [← hδ]; field_simp
  have hσm1 : 1 + δ / L - 1 = δ / L := by ring
  rw [hσm1, one_div_div] at hZ
  have hx : 0 < 1 + δ / L - β := by
    have : 0 < δ / L := by positivity
    linarith
  have hxL : (1 + δ / L - β) * L = δ + (1 - β) * L := by field_simp; ring
  generalize hxd : 1 + δ / L - β = x at hA hx hxL
  have h1x : 1 / x * x = 1 := by field_simp
  have hLδ : L / δ = 2 * K * L := by
    rw [← hδ]; field_simp
  rw [hLδ] at hZ
  -- 4 / x ≤ 6 K L + 3 C3 + 4 C2 L + 2 C1 L ≤ 7 K L
  have hC3L : C3 ≤ C3 * L := by nlinarith
  have hcomb : 4 * (1 / x) ≤ 7 * K * L := by
    rw [← hK] at hZ ⊢
    nlinarith
  have hfin : 4 ≤ 7 * K * L * x := by
    have := mul_le_mul_of_nonneg_right hcomb hx.le
    rw [mul_assoc, h1x] at this
    linarith
  have hxL' : x * L < 9 * δ / 8 := by linarith
  have : K * (x * L) < K * (9 * δ / 8) := mul_lt_mul_of_pos_left hxL' (by linarith)
  nlinarith

lemma log_two_gamma {d : ℕ} (hd : 1 < d) (γ : ℝ) :
    Real.log ((d : ℝ) * (|2 * γ| + 2)) ≤ 2 * Real.log ((d : ℝ) * (|γ| + 2)) ∧
      1 ≤ Real.log ((d : ℝ) * (|γ| + 2)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγ0 : 0 ≤ |γ| := abs_nonneg γ
  have hprod : (4 : ℝ) ≤ (d : ℝ) * (|γ| + 2) := by nlinarith
  have hL1 : 1 ≤ Real.log ((d : ℝ) * (|γ| + 2)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨?_, hL1⟩
  have hpos : 0 < (d : ℝ) * (|γ| + 2) := by linarith
  have hle : (d : ℝ) * (|2 * γ| + 2) ≤ 2 * ((d : ℝ) * (|γ| + 2)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hpos2 : 0 < (d : ℝ) * (|2 * γ| + 2) := by positivity
  have h := Real.log_le_log hpos2 hle
  rw [Real.log_mul (by norm_num) hpos.ne'] at h
  have h2 := Real.log_two_lt_d9
  linarith

theorem main : H1 → H2 → H3 → H4 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar.H1 := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩ ⟨C3, hC3, h3⟩ h4
  refine ⟨(1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8, by positivity, ?_⟩
  intro d _ hd χ _ hsq s hlo hhi hL0
  obtain ⟨hlog2, hL1⟩ := log_two_gamma hd s.im
  have hLpos : 0 < Real.log ((d : ℝ) * (|s.im| + 2)) := by linarith
  have hδpos : 0 < 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) := by positivity
  have hδle : 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hgap : (1 - s.re) * Real.log ((d : ℝ) * (|s.im| + 2)) <
      (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8 := by
    have h' : 1 - s.re < (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8 /
        Real.log ((d : ℝ) * (|s.im| + 2)) := by linarith
    rwa [lt_div_iff₀ hLpos] at h'
  have hβ1 : 0 < 1 - s.re := by linarith
  have hβ78 : 7 / 8 < s.re := by
    have : (1 - s.re) * 1 ≤ (1 - s.re) * Real.log ((d : ℝ) * (|s.im| + 2)) :=
      mul_le_mul_of_nonneg_left hL1 hβ1.le
    have : (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8 ≤ 1 / 8 := by linarith
    linarith
  have hδL : 0 < 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) / Real.log ((d : ℝ) * (|s.im| + 2)) :=
    by positivity
  have hδL' : 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) / Real.log ((d : ℝ) * (|s.im| + 2)) ≤ 1 := by
    rw [div_le_one hLpos]; linarith
  have hσ1 : 1 < 1 + 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) /
      Real.log ((d : ℝ) * (|s.im| + 2)) := by linarith
  have hσ2 : 1 + 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) /
      Real.log ((d : ℝ) * (|s.im| + 2)) ≤ 2 := by linarith
  have hχ1 : χ ≠ 1 := by
    intro h; apply hsq; rw [h]; exact one_pow 2
  have hA := h2 d hd χ hχ1 s hβ78 hhi hL0 _ hσ1 hσ2
  have hB := h1 d hd (χ ^ 2) hsq _ (2 * s.im) hσ1 hσ2
  have hZ := h3 _ hσ1 hσ2
  have hP := h4 d χ _ s.im hσ1
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hlog2 hC1.le)
  rw [← mul_assoc, mul_comm C1 2] at hB'
  exact key341 hC1 hC2 hC3 hL1 hβ1 hgap hP hZ hA hB'

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.ComplexZF

end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RealZF

open Filter Real Finset
open scoped Topology BigOperators

-- Landau bound with the two conjugate zeros ρ and conj ρ of a real character.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ ^ 2 = 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)
              - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (2 * ρ.im) ^ 2)

-- Pole bound for the principal character: -Re L'/L ≤ Re 1/(s-1) + C log (d (|t|+2)).
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv (1 : DirichletCharacter ℂ d).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C * Real.log ((d : ℝ) * (|t| + 2))

-- Pole bound: -ζ'/ζ (σ) ≤ 1 / (σ - 1) + C for 1 < σ ≤ 2.
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C

-- 3-4-1 positivity: 3 + 4 cos θ + cos 2θ ≥ 0 applied to the von Mangoldt series.
def H4 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ), 1 < σ →
    0 ≤ -3 * (logDeriv riemannZeta (σ : ℂ)).re
      - 4 * (logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      - (logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re

lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

-- The elementary 3-4-1 combination with the conjugate-zero term.
lemma key {C1 C2 C3 K L u v g Z A B : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 ≤ C3)
    (hK : K = 3 * C3 + 4 * C1 + 2 * C2 + 1) (hL : 1 ≤ L) (hu : u = 1 / (2 * K * L))
    (hv1 : u ≤ v) (hv2 : v ≤ 9 / 8 * u) (hg : 0 ≤ g)
    (hP : 0 ≤ -3 * Z - 4 * A - B)
    (hZ : -Z ≤ 1 / u + C3)
    (hA : -A ≤ C1 * L - 1 / v - v / (v ^ 2 + g))
    (hB : -B ≤ u / (u ^ 2 + g) + 2 * C2 * L) : False := by
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hKL : 0 < 2 * K * L := by positivity
  have hupos : 0 < u := by rw [hu]; positivity
  have hvpos : 0 < v := lt_of_lt_of_le hupos hv1
  have hu0 : u ≠ 0 := hupos.ne'
  have h1u : 1 / u = 2 * K * L := by rw [hu, one_div_one_div]
  have hden1 : 0 < u ^ 2 + g := by positivity
  have hden2 : 0 < v ^ 2 + g := by positivity
  have f1 : u / (u ^ 2 + g) ≤ 4 * v / (v ^ 2 + g) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have h4 : v ≤ 4 * u := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (le_of_lt (mul_pos hupos hvpos)),
      mul_le_mul_of_nonneg_left hv1 hg, mul_nonneg hvpos.le hg]
  have f1' : 4 * v / (v ^ 2 + g) = 4 * (v / (v ^ 2 + g)) := by ring
  have f2 : 1 / (9 / 8 * u) ≤ 1 / v :=
    one_div_le_one_div_of_le hvpos hv2
  have f2' : 1 / (9 / 8 * u) = 8 / 9 * (1 / u) := by field_simp
  have hKLe : K * L = 3 * C3 * L + 4 * C1 * L + 2 * C2 * L + L := by rw [hK]; ring
  have hC3L : C3 ≤ C3 * L := by nlinarith
  have p1 : 0 ≤ C1 * L := by positivity
  have p2 : 0 ≤ C2 * L := by positivity
  linarith

theorem main : H1 → H2 → H3 → H4 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar.H2 := by
  rintro ⟨C1, hC1, hz1⟩ ⟨C2, hC2, hz2⟩ ⟨C3, hC3, hz3⟩ h4
  set K : ℝ := 3 * C3 + 4 * C1 + 2 * C2 + 1 with hKdef
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith
  have hK0 : 0 < K := by linarith
  refine ⟨1 / (16 * K), by positivity, ?_⟩
  intro d _ hd χ hχ hsq s hs hre1 hL0
  by_contra hγ
  set L : ℝ := Real.log ((d : ℝ) * (|s.im| + 2)) with hLdef
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := hLpos.ne'
  have hKne : K ≠ 0 := hK0.ne'
  set u : ℝ := 1 / (2 * K * L) with hudef
  have hupos : 0 < u := by rw [hudef]; positivity
  have hule : u ≤ 1 / 2 := by
    rw [hudef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul hK1 hL1 zero_le_one hK0.le]
  set σ : ℝ := 1 + u with hσdef
  have hσ1 : 1 < σ := by rw [hσdef]; linarith
  have hσ2 : σ ≤ 2 := by rw [hσdef]; linarith
  have hσu : σ - 1 = u := by rw [hσdef]; ring
  -- the zero is close to 1
  have hc : 1 / (16 * K) / L = u / 8 := by
    rw [hudef]; field_simp; ring
  have hβ : 1 - u / 8 < s.re := by rw [← hc]; exact hs
  have hβ78 : 7 / 8 < s.re := by linarith
  set v : ℝ := σ - s.re with hvdef
  have hv1 : u ≤ v := by rw [hvdef, hσdef]; linarith
  have hv2 : v ≤ 9 / 8 * u := by rw [hvdef, hσdef]; linarith
  -- the four bounds
  have hZ := hz3 σ hσ1 hσ2
  rw [hσu] at hZ
  have hχ1 : χ ≠ 1 := prim_ne_one hd χ hχ
  have hA := hz1 d hd χ hχ1 hsq s hβ78 hre1 hγ hL0 σ hσ1 hσ2
  have hB := hz2 d σ (2 * s.im) hσ1 hσ2
  rw [hσu] at hB
  have hP := h4 d χ σ s.im hσ1
  rw [hsq] at hP
  -- log (d (|2γ| + 2)) ≤ 2 L
  have hlog2 : Real.log ((d : ℝ) * (|2 * s.im| + 2)) ≤ 2 * L := by
    have hle : (d : ℝ) * (|2 * s.im| + 2) ≤ 2 * ((d : ℝ) * (|s.im| + 2)) := by
      rw [abs_mul, abs_two]
      nlinarith [abs_nonneg s.im]
    have hpos : 0 < (d : ℝ) * (|2 * s.im| + 2) := by positivity
    have h1 := Real.log_le_log hpos hle
    have hN0 : (d : ℝ) * (|s.im| + 2) ≠ 0 := by positivity
    have e : Real.log (2 * ((d : ℝ) * (|s.im| + 2))) = Real.log 2 + L := by
      rw [Real.log_mul (by norm_num) hN0]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [e] at h1
    linarith
  have hB' : -(logDeriv (1 : DirichletCharacter ℂ d).LFunction
      ((σ : ℂ) + ((2 * s.im : ℝ) : ℂ) * Complex.I)).re ≤
      u / (u ^ 2 + (2 * s.im) ^ 2) + 2 * C2 * L := by
    have := mul_le_mul_of_nonneg_left hlog2 hC2.le
    linarith
  exact key hC1 hC2 hC3 hKdef hL1 hudef hv1 hv2 (by positivity) hP hZ hA hB'

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RealZF

end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final

open Filter Real Finset
open scoped Topology BigOperators

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∀ (d : ℕ) [NeZero d], 1 < d → (d : ℝ) ≤ Q →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
          ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re →
            χ.LFunction s = 0 → χ ^ 2 = 1 ∧ s.im = 0 ∧ s.re < 1

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∀ (d₁ : ℕ) [NeZero d₁] (d₂ : ℕ) [NeZero d₂],
        1 < d₁ → 1 < d₂ → (d₁ : ℝ) ≤ Q → (d₂ : ℝ) ≤ Q →
        ∀ (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂),
          χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
          ∀ β₁ β₂ : ℝ, 1 - c / Real.log (2 * Q) < β₁ → β₁ < 1 →
            1 - c / Real.log (2 * Q) < β₂ → β₂ < 1 →
            χ₁.LFunction (β₁ : ℂ) = 0 → χ₂.LFunction (β₂ : ℂ) = 0 → d₁ = d₂

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final
end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar
open Filter Real Finset
open scoped Topology BigOperators
lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

-- Shrinking the strip: Q ≥ d and c ≤ c₁ give the d-strip with constant c₁.
lemma strip {c c₁ Q : ℝ} (hc₁ : 0 < c₁) (hcc : c ≤ c₁) {d : ℕ} (hd : 1 < d)
    (hdQ : (d : ℝ) ≤ Q) (s : ℂ) (hs : 1 - c / Real.log (Q * (|s.im| + 2)) < s.re) :
    1 - c₁ / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re := by
  have hdpos : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ht : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hA : 1 < (d : ℝ) * (|s.im| + 2) := by nlinarith
  have hAB : (d : ℝ) * (|s.im| + 2) ≤ Q * (|s.im| + 2) :=
    mul_le_mul_of_nonneg_right hdQ (by linarith)
  have hlA : 0 < Real.log ((d : ℝ) * (|s.im| + 2)) := Real.log_pos hA
  have hlAB : Real.log ((d : ℝ) * (|s.im| + 2)) ≤ Real.log (Q * (|s.im| + 2)) :=
    Real.log_le_log (by linarith) hAB
  have hlQ : 0 < Real.log (Q * (|s.im| + 2)) := lt_of_lt_of_le hlA hlAB
  have hstep : c₁ / Real.log (Q * (|s.im| + 2)) ≤ c₁ / Real.log ((d : ℝ) * (|s.im| + 2)) :=
    div_le_div_of_nonneg_left hc₁.le hlA hlAB
  have hstep2 : c / Real.log (Q * (|s.im| + 2)) ≤ c₁ / Real.log (Q * (|s.im| + 2)) :=
    div_le_div_of_nonneg_right hcc hlQ.le
  linarith

theorem main : H1 → H2 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final.H1 := by
  rintro ⟨c₁, hc₁, hz1⟩ ⟨c₂, hc₂, hz2⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro Q _ d _ hd hdQ χ hχ s hs hL
  have hre1 : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (prim_ne_one hd χ hχ)) hge hL
  by_cases hsq : χ ^ 2 = 1
  · exact ⟨hsq, hz2 d hd χ hχ hsq s (strip hc₂ (min_le_right _ _) hd hdQ s hs) hre1 hL, hre1⟩
  · exact absurd hL (hz1 d hd χ hχ hsq s (strip hc₁ (min_le_left _ _) hd hdQ s hs) hre1)

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar

end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.G

open Complex LSeries

lemma neg_logDeriv_L {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv χ.LFunction s) = LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have heq : χ.LFunction =ᶠ[nhds s] LSeries (fun n => χ n) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← neg_div, ← h]
  rfl

lemma neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s) = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

-- values of a quadratic character at a unit
lemma sq_val {d : ℕ} (χ : DirichletCharacter ℂ d) (hsq : χ ^ 2 = 1) {a : ZMod d} (ha : IsUnit a) :
    χ a = 1 ∨ χ a = -1 := by
  have h1 : χ a ^ 2 = 1 := by
    rw [← MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0), hsq, MulChar.one_apply ha]
  have h2 : (χ a - 1) * (χ a + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · left; linear_combination h
  · right; linear_combination h

lemma re_le_one_abs {d : ℕ} (χ : DirichletCharacter ℂ d) (a : ZMod d) : -1 ≤ (χ a).re := by
  have h1 := DirichletCharacter.norm_le_one χ a
  have h2 := Complex.abs_re_le_norm (χ a)
  have := neg_abs_le (χ a).re
  linarith

lemma coef_nonneg {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ₁ : DirichletCharacter ℂ d₁)
    (χ₂ : DirichletCharacter ℂ d₂) (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (n : ℕ) :
    0 ≤ (1 + χ₁ n + χ₂ n +
      (χ₁.changeLevel (dvd_mul_right d₁ d₂) * χ₂.changeLevel (dvd_mul_left d₂ d₁)) n).re := by
  rw [MulChar.mul_apply]
  by_cases hc : n.Coprime (d₁ * d₂)
  · have hc1 : n.Coprime d₁ := Nat.Coprime.coprime_dvd_right (dvd_mul_right d₁ d₂) hc
    have hc2 : n.Coprime d₂ := Nat.Coprime.coprime_dvd_right (dvd_mul_left d₂ d₁) hc
    have hi : IsCoprime (n : ℤ) ((d₁ * d₂ : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (dvd_mul_right d₁ d₂) hi
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ (dvd_mul_left d₂ d₁) hi
    simp only [Int.cast_natCast] at e1 e2
    rw [e1, e2]
    rcases sq_val χ₁ h₁ ((ZMod.isUnit_iff_coprime n d₁).mpr hc1) with a | a <;>
    rcases sq_val χ₂ h₂ ((ZMod.isUnit_iff_coprime n d₂).mpr hc2) with b | b <;>
    · rw [a, b]; norm_num
  · have hz : (χ₁.changeLevel (dvd_mul_right d₁ d₂)) n = 0 := by
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]; exact hc
    rw [hz, zero_mul, add_zero]
    have : ¬ n.Coprime d₁ ∨ ¬ n.Coprime d₂ := by
      by_contra hh
      push Not at hh
      exact hc (Nat.Coprime.mul_right hh.1 hh.2)
    rcases this with h | h
    · have : χ₁ n = 0 := MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; exact h)
      rw [this]
      have := re_le_one_abs χ₂ n
      simp; linarith
    · have : χ₂ n = 0 := MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; exact h)
      rw [this]
      have := re_le_one_abs χ₁ n
      simp; linarith

lemma four_pos {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ₁ : DirichletCharacter ℂ d₁)
    (χ₂ : DirichletCharacter ℂ d₂) (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (σ : ℝ) (hσ : 1 < σ) :
    0 ≤ -(logDeriv riemannZeta (σ : ℂ)).re - (logDeriv χ₁.LFunction (σ : ℂ)).re
      - (logDeriv χ₂.LFunction (σ : ℂ)).re
      - (logDeriv (χ₁.changeLevel (dvd_mul_right d₁ d₂) *
          χ₂.changeLevel (dvd_mul_left d₂ d₁)).LFunction (σ : ℂ)).re := by
  set ψ := χ₁.changeLevel (dvd_mul_right d₁ d₂) * χ₂.changeLevel (dvd_mul_left d₂ d₁) with hψ
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have sZ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have s1 : LSeriesSummable (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hs
  have s2 : LSeriesSummable (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hs
  have s3 : LSeriesSummable (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs
  have rZ : -(logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n, (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_zeta hs, LSeries, Complex.re_tsum sZ]
  have r1 : -(logDeriv χ₁.LFunction (σ : ℂ)).re =
      ∑' n, (term (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L χ₁ hs, LSeries, Complex.re_tsum s1]
  have r2 : -(logDeriv χ₂.LFunction (σ : ℂ)).re =
      ∑' n, (term (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L χ₂ hs, LSeries, Complex.re_tsum s2]
  have r3 : -(logDeriv ψ.LFunction (σ : ℂ)).re =
      ∑' n, (term (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L ψ hs, LSeries, Complex.re_tsum s3]
  have sZr := (Complex.reCLM.summable sZ)
  have s1r := (Complex.reCLM.summable s1)
  have s2r := (Complex.reCLM.summable s2)
  have s3r := (Complex.reCLM.summable s3)
  simp only [Complex.reCLM_apply] at sZr s1r s2r s3r
  have hterm : ∀ n : ℕ, 0 ≤ (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [term_zero]
    have hn0 : n ≠ 0 := hn.ne'
    rw [term_of_ne_zero hn0, term_of_ne_zero hn0, term_of_ne_zero hn0, term_of_ne_zero hn0]
    set lam : ℝ := ArithmeticFunction.vonMangoldt n with hlam
    have hlam0 : 0 ≤ lam := ArithmeticFunction.vonMangoldt_nonneg
    set p : ℝ := (n : ℝ) ^ σ with hp
    have hppos : 0 < p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) σ
    have hP : (n : ℂ) ^ (σ : ℂ) = (p : ℂ) := by
      rw [hp, Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
    rw [hP]
    have hk : ∀ z : ℂ, z * (lam : ℂ) / (p : ℂ) = ((lam / p : ℝ) : ℂ) * z := by
      intro z; push_cast; ring
    have hk1 : (lam : ℂ) / (p : ℂ) = ((lam / p : ℝ) : ℂ) * 1 := by push_cast; ring
    rw [hk1, hk, hk, hk, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    have hc := coef_nonneg χ₁ χ₂ h₁ h₂ n
    simp only [Complex.add_re] at hc
    have hlp : 0 ≤ lam / p := div_nonneg hlam0 hppos.le
    have : 0 ≤ lam / p * ((1 : ℂ).re + (χ₁ n).re + (χ₂ n).re + (ψ n).re) := mul_nonneg hlp hc
    linarith
  have hsum : 0 ≤ ∑' n, ((term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re) :=
    tsum_nonneg hterm
  rw [Summable.tsum_add ((sZr.add s1r).add s2r) s3r, Summable.tsum_add (sZr.add s1r) s2r,
    Summable.tsum_add sZr s1r, ← rZ, ← r1, ← r2, ← r3] at hsum
  linarith

lemma psi_ne_one {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ₁ : DirichletCharacter ℂ d₁)
    (χ₂ : DirichletCharacter ℂ d₂) (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive)
    (h₂ : χ₂ ^ 2 = 1) (hne : d₁ ≠ d₂) :
    χ₁.changeLevel (dvd_mul_right d₁ d₂) * χ₂.changeLevel (dvd_mul_left d₂ d₁) ≠ 1 := by
  intro h
  have hsq : (χ₂.changeLevel (dvd_mul_left d₂ d₁)) ^ 2 = 1 := by
    rw [← map_pow, h₂, map_one]
  have heq : χ₁.changeLevel (dvd_mul_right d₁ d₂) = χ₂.changeLevel (dvd_mul_left d₂ d₁) := by
    have h' := congrArg (· * χ₂.changeLevel (dvd_mul_left d₂ d₁)) h
    simp only [one_mul] at h'
    rw [mul_assoc, ← pow_two, hsq, mul_one] at h'
    exact h'
  have c := congrArg DirichletCharacter.conductor heq
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at c
  exact hne ((DirichletCharacter.isPrimitive_def χ₁).mp hp₁ ▸
    (DirichletCharacter.isPrimitive_def χ₂).mp hp₂ ▸ c)

lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

-- the final inequality
lemma key {K L u v₁ v₂ : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L) (hu : u = 1 / (2 * (K + 1)) / L)
    (hv₁ : u < v₁) (hv₁' : v₁ < 5 / 4 * u) (hv₂ : u < v₂) (hv₂' : v₂ < 5 / 4 * u)
    (h : 0 ≤ 1 / u + K * L - 1 / v₁ - 1 / v₂) : False := by
  have hLp : 0 < L := by linarith
  have hup : 0 < u := by rw [hu]; positivity
  have hv1p : 0 < v₁ := by linarith
  have hv2p : 0 < v₂ := by linarith
  have f1 : 4 / 5 * (1 / u) < 1 / v₁ := by
    rw [show 4 / 5 * (1 / u) = 1 / (5 / 4 * u) by field_simp]
    exact one_div_lt_one_div_of_lt hv1p hv₁'
  have f2 : 4 / 5 * (1 / u) < 1 / v₂ := by
    rw [show 4 / 5 * (1 / u) = 1 / (5 / 4 * u) by field_simp]
    exact one_div_lt_one_div_of_lt hv2p hv₂'
  have h1u : 1 / u = 2 * (K + 1) * L := by rw [hu]; field_simp
  nlinarith

theorem glue : RA.H1 → RA.H2 → RA.H3 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final.H2 := by
  rintro ⟨C1, hC1, hNZ⟩ ⟨C2, hC2, hOZ⟩ ⟨C3, hC3, hZP⟩
  set K : ℝ := C3 + 2 * C2 + 2 * C1 with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  set δ : ℝ := 1 / (2 * (K + 1)) with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨δ / 4, by positivity, ?_⟩
  intro Q hQ d₁ _ d₂ _ hd₁ hd₂ hdQ₁ hdQ₂ χ₁ χ₂ hp₁ hp₂ hs₁ hs₂ β₁ β₂ hb₁ hb₁' hb₂ hb₂' hz₁ hz₂
  by_contra hne
  set L : ℝ := Real.log (2 * Q) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLp : 0 < L := by linarith
  set u : ℝ := δ / L with hudef
  have hup : 0 < u := by positivity
  have hule : u ≤ 1 / 2 := by
    rw [hudef, div_le_iff₀ hLp]; nlinarith
  set σ : ℝ := 1 + u with hσdef
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hcL : δ / 4 / L = u / 4 := by rw [hudef]; ring
  rw [hcL] at hb₁ hb₂
  have hb78₁ : 7 / 8 < β₁ := by linarith
  have hb78₂ : 7 / 8 < β₂ := by linarith
  have hd1R : (1 : ℝ) < d₁ := by exact_mod_cast hd₁
  have hd2R : (1 : ℝ) < d₂ := by exact_mod_cast hd₂
  have hZ := hZP σ hσ1 hσ2
  have hA₁ := hOZ d₁ hd₁ χ₁ (prim_ne_one hd₁ χ₁ hp₁) (β₁ : ℂ) (by simpa using hb78₁)
    (by simpa using hb₁') hz₁ σ hσ1 hσ2
  have hA₂ := hOZ d₂ hd₂ χ₂ (prim_ne_one hd₂ χ₂ hp₂) (β₂ : ℂ) (by simpa using hb78₂)
    (by simpa using hb₂') hz₂ σ hσ1 hσ2
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_zero, zero_mul, add_zero,
    abs_zero, zero_add] at hA₁ hA₂
  have hm : 1 < d₁ * d₂ := by nlinarith
  have hB := hNZ (d₁ * d₂) hm _ (psi_ne_one χ₁ χ₂ hp₁ hp₂ hs₂ hne) σ 0 hσ1 hσ2
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hB
  have hP := four_pos χ₁ χ₂ hs₁ hs₂ σ hσ1
  have hl₁ : Real.log ((d₁ : ℝ) * 2) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hl₂ : Real.log ((d₂ : ℝ) * 2) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hl₃ : Real.log (((d₁ * d₂ : ℕ) : ℝ) * 2) ≤ 2 * L := by
    have h4 : ((d₁ * d₂ : ℕ) : ℝ) * 2 ≤ (2 * Q) ^ 2 := by
      push_cast
      have := mul_le_mul hdQ₁ hdQ₂ (by linarith) (by linarith)
      nlinarith
    calc Real.log (((d₁ * d₂ : ℕ) : ℝ) * 2) ≤ Real.log ((2 * Q) ^ 2) :=
          Real.log_le_log (by positivity) h4
      _ = 2 * L := by rw [Real.log_pow, hLdef]; push_cast; ring
  have hσu : σ - 1 = u := by rw [hσdef]; ring
  rw [hσu] at hZ
  have e1 : 0 ≤ 1 / u + K * L - 1 / (σ - β₁) - 1 / (σ - β₂) := by
    have t1 := mul_le_mul_of_nonneg_left hl₁ hC2.le
    have t2 := mul_le_mul_of_nonneg_left hl₂ hC2.le
    have t3 := mul_le_mul_of_nonneg_left hl₃ hC1.le
    have t4 : C3 ≤ C3 * L := by nlinarith
    have hKL : K * L = C3 * L + 2 * C2 * L + 2 * C1 * L := by rw [hKdef]; ring
    linarith
  exact key hK0 hL1 (by rw [hudef, hδdef]) (by rw [hσdef]; linarith) (by rw [hσdef]; linarith)
    (by rw [hσdef]; linarith) (by rw [hσdef]; linarith) e1

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.G
end



section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final
open Filter Real Finset
open scoped Topology BigOperators
lemma ne_one_of_primitive {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at h1
  omega

theorem main : H1 → H2 →
    MajorArc227809.H1 := by
  intro h1 h2
  obtain ⟨c1, hc1, Z⟩ := h1
  obtain ⟨c2, hc2, L⟩ := h2
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro Q hQ
  classical
  set c := min c1 c2 with hcdef
  have hcpos : 0 < c := lt_min hc1 hc2
  have hc1le : c ≤ c1 := min_le_left _ _
  have hc2le : c ≤ c2 := min_le_right _ _
  have hlog2 : 0 < Real.log (2 * Q) := Real.log_pos (by linarith)
  -- E d : d carries an exceptional real primitive character
  let E : ℕ → Prop := fun d => (1 < d ∧ (d : ℝ) ≤ Q) ∧
    ∃ (_ : NeZero d) (χ₀ : DirichletCharacter ℂ d),
      χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
      ∃ β₀ : ℝ, 1 - c / Real.log (2 * Q) < β₀ ∧ β₀ < 1 ∧
        χ₀.LFunction (β₀ : ℂ) = 0
  have key : ∀ (d : ℕ) [NeZero d], 1 < d → (d : ℝ) ≤ Q →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re →
          χ.LFunction s ≠ 0 ∨ E d := by
    intro d _ hd hdQ χ hχ s hs
    by_cases hL : χ.LFunction s = 0
    · right
      have hlogs : 0 < Real.log (Q * (|s.im| + 2)) :=
        Real.log_pos (by nlinarith [abs_nonneg s.im])
      have hs1 : 1 - c1 / Real.log (Q * (|s.im| + 2)) < s.re := by
        have : c / Real.log (Q * (|s.im| + 2)) ≤ c1 / Real.log (Q * (|s.im| + 2)) :=
          div_le_div_of_nonneg_right hc1le hlogs.le
        linarith
      obtain ⟨hsq, him, hre⟩ := Z Q hQ d hd hdQ χ hχ s hs1 hL
      have hseq : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      refine ⟨⟨hd, hdQ⟩, inferInstance, χ, hχ, ne_one_of_primitive hd χ hχ, hsq, s.re, ?_, hre, ?_⟩
      · have hQ2 : Q * (|s.im| + 2) = 2 * Q := by rw [him]; simp; ring
        rw [hQ2] at hs
        exact hs
      · rw [← hseq]; exact hL
    · left; exact hL
  have hEL : ∀ d₁ d₂ : ℕ, E d₁ → E d₂ → d₁ = d₂ := by
    rintro d₁ d₂ ⟨⟨hd₁, hdQ₁⟩, hn₁, χ₁, hp₁, -, hs₁, β₁, hb₁, hb₁', hz₁⟩
      ⟨⟨hd₂, hdQ₂⟩, hn₂, χ₂, hp₂, -, hs₂, β₂, hb₂, hb₂', hz₂⟩
    have hle : c / Real.log (2 * Q) ≤ c2 / Real.log (2 * Q) :=
      div_le_div_of_nonneg_right hc2le hlog2.le
    exact @L Q hQ d₁ hn₁ d₂ hn₂ hd₁ hd₂ hdQ₁ hdQ₂ χ₁ χ₂ hp₁ hp₂ hs₁ hs₂ β₁ β₂
      (by linarith) hb₁' (by linarith) hb₂' hz₁ hz₂
  by_cases hE : ∃ d, E d
  · obtain ⟨d₀, hd₀⟩ := hE
    obtain ⟨⟨hd₀1, _⟩, hex⟩ := id hd₀
    refine ⟨d₀, Or.inr hex, ?_⟩
    intro d hNZ hd hdQ hdiv χ hχ s hs
    have : NeZero d := hNZ
    rcases key d hd hdQ χ hχ s hs with h | h
    · exact h
    · exfalso
      have heq := hEL d₀ d hd₀ h
      rcases hdiv with h' | h'
      · omega
      · exact h' (heq ▸ dvd_refl d₀)
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro d hNZ hd hdQ _ χ hχ s hs
    have : NeZero d := hNZ
    rcases key d hd hdQ χ hχ s hs with h | h
    · exact h
    · exact absurd ⟨d, h⟩ hE

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final

end

theorem MajorArc227809.landau_page : MajorArc227809.H1 := by
  have h1 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.main OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b2sol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol
  have h2 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.main OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b2sol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol
  have h3 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.zsol
  have h4 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Mertens.h4_proof
  have hczf := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.ComplexZF.main h1 h2 h3 h4
  have hrzf := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RealZF.main OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.twoZeroSol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.PrincipalPole.main h3 h4
  have hsc := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar.main hczf hrzf
  have hrep := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.G.glue h1 h2 h3
  exact OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final.main hsc hrep

end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.H2.lean (via LTS Wiki)

/-!
Proof of Siegel's theorem on real zeros of primitive real quadratic Dirichlet L-functions:
for every `ε > 0`, there exists `c_s > 0` such that no real primitive quadratic Dirichlet
character mod `d > 1` has a real zero `β ∈ (0, 1)` with `β > 1 - c_s / d^ε`.

The Estermann-Siegel lower bound core is adapted from `E940.Siegel` (via LTS Wiki), extended
to all primitive real quadratic characters via conductor invariance under `changeLevel`, and
combined with a sharp Abel-summation bound and Cauchy derivative estimate to exclude real zeros.
-/

-- Credit: @bigdegenenergy
-- Source: Estermann-Siegel core adapted from E940.Siegel
-- (proofs/Erdos940.erdos_940.variants.three_powerful.R1.H2.R1.H1.lean and proofs/mo-501319.R1.H2.lean via LTS Wiki).

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2

open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder

/-
Part 1: Abel summation and analytic continuation bounds for `LFunction χ`
-/

/-- Partial sums of a nontrivial Dirichlet character are bounded by its modulus. -/
lemma norm_char_partialSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, χ k‖ ≤ (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  have hzero : ∑ j : ZMod q, χ j = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hblock : ∀ m : ℕ, ∑ k ∈ Finset.Ico (m * q + 1) ((m + 1) * q + 1), χ k = 0 := by
    intro m
    have hmq : (m + 1) * q = m * q + q := by ring
    have hbij : ∑ k ∈ Finset.Ico (m * q + 1) ((m + 1) * q + 1), χ k =
        ∑ r ∈ Finset.range q, χ ((m * q + 1 + r : ℕ) : ZMod q) := by
      refine Finset.sum_bij (fun k _ => k - (m * q + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨m * q + 1 + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        congr 1; congr 1; omega
    rw [hbij]
    have hshift : ∑ r ∈ Finset.range q, χ ((m * q + 1 + r : ℕ) : ZMod q) =
        ∑ j : ZMod q, χ j := by
      have heq : (fun r : ℕ => χ ((m * q + 1 + r : ℕ) : ZMod q)) =
          (fun r : ℕ => χ ((r + 1 : ℕ) : ZMod q)) := by
        ext r; congr 1; push_cast; simp [add_comm]
      rw [heq, ← Finset.sum_coe_sort (Finset.range q)]
      refine Fintype.sum_equiv
        (Equiv.ofBijective (fun r : Finset.range q => ((r.1 + 1 : ℕ) : ZMod q)) ?_)
        _ _ (fun _ => rfl)
      constructor
      · intro a b hab
        have ha := Finset.mem_range.mp a.2
        have hb := Finset.mem_range.mp b.2
        have hmod : (a.1 + 1) % q = (b.1 + 1) % q :=
          (ZMod.natCast_eq_natCast_iff' (a.1 + 1) (b.1 + 1) q).mp hab
        apply Subtype.ext
        by_cases ha1 : a.1 + 1 = q
        · by_cases hb1 : b.1 + 1 = q
          · omega
          · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases hb1 : b.1 + 1 = q
          · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro z
        by_cases hz : z.val = 0
        · refine ⟨⟨q - 1, Finset.mem_range.mpr (by omega)⟩, ?_⟩
          dsimp only
          rw [show q - 1 + 1 = q by omega, ZMod.natCast_self]
          exact ((ZMod.val_eq_zero z).mp hz).symm
        · refine ⟨⟨z.val - 1, Finset.mem_range.mpr (by have := z.val_lt; omega)⟩, ?_⟩
          dsimp only
          rw [show z.val - 1 + 1 = z.val by omega, ZMod.natCast_zmod_val]
    rw [hshift, hzero]
  have hfull : ∀ M : ℕ, ∑ k ∈ Finset.Ico 1 (M * q + 1), χ k = 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hmq : (M + 1) * q = M * q + q := by ring
      have hsplit : Finset.Ico 1 ((M + 1) * q + 1) =
          Finset.Ico 1 (M * q + 1) ∪ Finset.Ico (M * q + 1) ((M + 1) * q + 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M * q + 1) ((M + 1) * q + 1)),
        ih, hblock M, add_zero]
  set M := N / q with hMdef
  have hdiv : N = M * q + N % q := by
    rw [hMdef, mul_comm]
    exact (Nat.div_add_mod N q).symm
  have hmodlt : N % q < q := Nat.mod_lt N hqpos
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
  have hsplit : Finset.Ico 1 (N + 1) = Finset.Ico 1 (M * q + 1) ∪ Finset.Ico (M * q + 1) (N + 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hIcc, hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M * q + 1) (N + 1)),
    hfull M, zero_add]
  calc ‖∑ k ∈ Finset.Ico (M * q + 1) (N + 1), χ k‖
      ≤ ∑ k ∈ Finset.Ico (M * q + 1) (N + 1), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico (M * q + 1) (N + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = ((Finset.Ico (M * q + 1) (N + 1)).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast (show N + 1 - (M * q + 1) ≤ q by omega)

/-- Mean value bound on `((n+1):ℂ)^(-s) - ((n+2):ℂ)^(-s)`. -/
lemma norm_cpow_neg_sub_le (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hsne : -s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdiff : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      HasDerivAt f ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    have h1 := hasDerivAt_ofReal_cpow_const (x := t) htpos.ne' (r := -s) hsne
    simpa [f, mul_comm] using h1
  have hbound : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    simp only [sub_re, neg_re, one_re]
    have hexp : -s.re - 1 = -(s.re + 1) := by ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
    (Set.left_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
  have h1 : f (n + 1 : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by simp [f]
  have h2 : f (n + 2 : ℝ) = ((n + 2 : ℕ) : ℂ) ^ (-s) := by simp [f]
  rw [h1, h2] at hmvt
  have hdist : ‖(n + 1 : ℝ) - (n + 2 : ℝ)‖ = 1 := by
    rw [show (n + 1 : ℝ) - (n + 2 : ℝ) = -1 by ring, norm_neg, norm_one]
  rw [hdist, mul_one] at hmvt
  exact hmvt

/-- Partial sums of `S(n+1) * ((n+1)^(-s) - (n+2)^(-s))` telescope to `∑ χ(k)/k^s`. -/
lemma abel_partial_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
      (∑ k ∈ Finset.Icc 1 N, χ k * ((k : ℂ) ^ (-s))) -
        (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    ring

/-- Helper: `∑ (n + 1 : ℝ)^(-p)` is summable for `p > 1`. -/
lemma summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-p))) := by
    rw [Real.summable_nat_rpow]; linarith
  have h2 := (summable_nat_add_iff 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one] using h2

/-- Helper: telescoping sum `∑ (n + 1 + c)⁻¹ - (n + 2 + c)⁻¹ = (c + 1)⁻¹`. -/
lemma hasSum_inv_sub_inv_shift (c : ℕ) :
    HasSum (fun n : ℕ => (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹))) (((c + 1 : ℝ)⁻¹)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹)) := fun n =>
    sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹)) =
      ((c + 1 : ℝ)⁻¹) - ((N + c + 1 : ℝ)⁻¹) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  simp_rw [hpart]
  have hlim : Tendsto (fun N : ℕ => ((N + c + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) + ((c : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    convert h1 using 1; ext N; ring
  simpa using tendsto_const_nhds.sub hlim

/-- The Abel-summed series equals `DirichletCharacter.LFunction χ s` for all `0 < s.re`. -/
lemma LFunction_eq_abel_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      ∑' n : ℕ, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 (n + 1), χ k
  let term : ℕ → ℂ → ℂ := fun n z => S n * (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))
  let g : ℂ → ℂ := fun z => ∑' n : ℕ, term n z
  have hterm_bound : ∀ (n : ℕ) (z : ℂ), 0 < z.re →
      ‖term n z‖ ≤ (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) := by
    intro n z hz
    dsimp only [term, S]
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n z hz
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), χ k‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)‖
        ≤ (q : ℝ) * (‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) := by ring
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, term n z) g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen]
    intro K hKU hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [tendstoUniformlyOn_empty]
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
    obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    set δ := z₀.re
    have hδ : 0 < δ := hKU hz₀K
    set R := ‖z₁‖
    have hMsum : Summable (fun n : ℕ => (q : ℝ) * R * ((n + 1 : ℝ) ^ (-(δ + 1)))) :=
      (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
    refine tendstoUniformlyOn_tsum_nat hMsum fun n z hzK => ?_
    have hzδ : δ ≤ z.re := hz₀min hzK
    have hzR : ‖z‖ ≤ R := hz₁max hzK
    calc ‖term n z‖ ≤ (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) :=
          hterm_bound n z (lt_of_lt_of_le hδ hzδ)
      _ ≤ (q : ℝ) * R * ((n + 1 : ℝ) ^ (-(δ + 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hzR (by positivity))
            (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))
            (by positivity) (by positivity)
  have hdiffN : ∀ N : ℕ, DifferentiableOn ℂ (fun z => ∑ n ∈ Finset.range N, term n z) U := by
    intro N
    refine DifferentiableOn.fun_sum fun n _ => ?_
    refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
    · intro z _
      have h1 : 0 < (((n + 1 : ℕ) : ℂ)).re := by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).differentiableWithinAt
    · intro z _
      have h2 : 0 < (((n + 2 : ℕ) : ℂ)).re := by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2)).differentiableWithinAt
  have hdiffg : DifferentiableOn ℂ g U :=
    hUnif.differentiableOn (Eventually.of_forall hdiffN) hUopen
  have heq_gt : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = g z := by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hsumL : Summable (LSeries.term (fun n : ℕ => χ n) z) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
    have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), LSeries.term (fun n : ℕ => χ n) z k)
        atTop (𝓝 (LSeries (fun n : ℕ => χ n) z)) :=
      (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hsumG : Summable (fun n : ℕ => term n z) :=
      Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ((q : ℝ) * ‖z‖))
        (fun n => hterm_bound n z (by linarith))
    have hrewrite : ∀ N : ℕ, ∑ n ∈ Finset.range N, term n z =
        (∑ k ∈ Finset.range (N + 1), LSeries.term (fun n : ℕ => χ n) z k) -
          (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-z)) := by
      intro N
      rw [abel_partial_sum χ z N]
      congr 1
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
      rw [LSeries.term_of_ne_zero hk0, cpow_neg, div_eq_mul_inv]
    have hrem : Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-z)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ => (q : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-z.re)))
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), neg_re]
        exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ N) (by positivity)
      · have hpow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < z.re)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using hpow.const_mul (q : ℝ)
    have hlimG' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term n z)
        atTop (𝓝 (LSeries (fun n : ℕ => χ n) z - 0)) := by
      simpa only [← hrewrite] using hlimL.sub hrem
    rw [sub_zero] at hlimG'
    exact tendsto_nhds_unique hlimG' hsumG.hasSum.tendsto_sum_nat
  have hUconn : IsPreconnected U := Convex.isPreconnected fun x hx y hy a b ha hb hab => by
    simp only [U, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases lt_or_eq_of_le ha with ha' | rfl <;> nlinarith
  have hAnL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUopen
  have hAng : AnalyticOnNhd ℂ g U := hdiffg.analyticOnNhd hUopen
  have hEqOn : Set.EqOn (DirichletCharacter.LFunction χ) g U := by
    refine hAnL.eqOn_of_preconnected_of_eventuallyEq hAng hUconn (show (2 : ℂ) ∈ U by simp [U]) ?_
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    exact heq_gt z hz
  exact hEqOn hs

/-- Elementary upper bound `∑' n : ℕ, (n + 1 : ℝ) ^ (-(3/2 : ℝ)) ≤ 3`. -/
lemma tsum_rpow_neg_three_halves_le :
    ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_nat_add_one_rpow_neg (by norm_num)
  have hstep : ∀ n : ℕ, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n
    have ha : (0 : ℝ) < n + 1 := by positivity
    have hb : (0 : ℝ) < n + 2 := by positivity
    have hsq1 : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr ha
    have hsq2 : 0 < Real.sqrt (n + 2) := Real.sqrt_pos.mpr hb
    have hr1 : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n + 1))⁻¹ := by
      rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
    have hr2 : (n + 2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n + 2))⁻¹ := by
      rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
    have hr3 : (n + 2 : ℝ) ^ (-(3 / 2 : ℝ)) = ((n + 2) * Real.sqrt (n + 2))⁻¹ := by
      rw [Real.rpow_neg hb.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hb, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hr1, hr2, hr3]
    have hdiff : (Real.sqrt (n + 1))⁻¹ - (Real.sqrt (n + 2))⁻¹ =
        1 / (Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2))) := by
      have hsqdiff : Real.sqrt (n + 2) ^ 2 - Real.sqrt (n + 1) ^ 2 = 1 := by
        rw [Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]; ring
      field_simp
      nlinarith [hsqdiff]
    rw [hdiff]
    have hle_sq : Real.sqrt (n + 1) ≤ Real.sqrt (n + 2) := Real.sqrt_le_sqrt (by linarith)
    have hden : Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) ≤
        2 * ((n + 2) * Real.sqrt (n + 2)) := by
      have hs2 : Real.sqrt (n + 2) * Real.sqrt (n + 2) = n + 2 := Real.mul_self_sqrt hb.le
      have hprod : Real.sqrt (n + 1) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) ≤ 2 * (n + 2) := by
        have hs1 : Real.sqrt (n + 1) * Real.sqrt (n + 1) = n + 1 := Real.mul_self_sqrt ha.le
        nlinarith [hle_sq, hs1, hs2]
      calc Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2))
          = Real.sqrt (n + 1) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) * Real.sqrt (n + 2) := by ring
        _ ≤ 2 * (n + 2) * Real.sqrt (n + 2) := mul_le_mul_of_nonneg_right hprod hsq2.le
        _ = 2 * ((n + 2) * Real.sqrt (n + 2)) := by ring
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    intro N
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have htele : ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        2 * (1 - ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      calc ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ)))
          ≤ ∑ n ∈ Finset.range N, 2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun n _ => hstep n
        _ = 2 * ∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [Finset.mul_sum]
        _ = 2 * (1 - ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
            congr 1
            induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hnonneg : (0 : ℝ) ≤ (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hrew : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
        ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
    rw [hrew]; linarith
  exact le_of_tendsto ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

/-- Explicit bound on `‖LFunction χ s‖` for `1/2 ≤ s.re`. -/
lemma norm_LFunction_le_of_re_ge_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3 * (q : ℝ) * ‖s‖ := by
  rw [LFunction_eq_abel_tsum χ hχ (by linarith)]
  have hsum : Summable (fun n : ℕ => (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    (summable_nat_add_one_rpow_neg (by norm_num)).mul_left _
  have hbound : ∀ n : ℕ, ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro n
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n s (by linarith)
    have h3 : ((n + 1 : ℝ) ^ (-(s.re + 1))) ≤ ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), χ k‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
        ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) := by gcongr
      _ = (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
  have hnorm_sum : Summable (fun n : ℕ => ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum
  calc ‖∑' n : ℕ, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
        hnorm_sum.tsum_le_tsum hbound hsum
    _ = (q : ℝ) * ‖s‖ * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := tsum_mul_left
    _ ≤ (q : ℝ) * ‖s‖ * 3 := mul_le_mul_of_nonneg_left tsum_rpow_neg_three_halves_le (by positivity)
    _ = 3 * (q : ℝ) * ‖s‖ := by ring

/-- Harmonic sum upper bound `∑_{k=1}^N 1/k ≤ 1 + log N`. -/
lemma harmonic_le_one_add_log (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm : 0 < m + 1 := Nat.succ_pos m
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 := ih hm
      have hlog : ((m + 2 : ℝ)⁻¹) ≤ Real.log (m + 2 : ℝ) - Real.log (m + 1 : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hsub := Real.one_sub_inv_le_log_of_pos
          (div_pos (by positivity : (0 : ℝ) < m + 2) (by positivity : (0 : ℝ) < m + 1))
        have heq : 1 - ((m + 2 : ℝ) / (m + 1 : ℝ))⁻¹ = (m + 2 : ℝ)⁻¹ := by field_simp; ring
        linarith
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      rw [hcast1] at h1
      linarith

/-- Logarithmic upper bound `‖LFunction χ 1‖ ≤ 3 + log q`. -/
lemma norm_LFunction_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 3 + Real.log (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  rw [LFunction_eq_abel_tsum χ hχ (by simp)]
  let f : ℕ → ℂ := fun n => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
    (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))
  have hf_bound : ∀ n : ℕ, ‖f n‖ ≤ (q : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
    intro n
    dsimp only [f]
    rw [norm_mul]
    have hdiff : ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)) =
        ((((n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ : ℝ)) : ℂ) := by
      simp only [cpow_neg_one, ofReal_sub, ofReal_inv, ofReal_add, ofReal_natCast, ofReal_one,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    have hnn : 0 ≤ (n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ (n + 1)) hnn
  have htele0 : HasSum (fun n : ℕ => (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹))) 1 := by
    simpa using hasSum_inv_sub_inv_shift 0
  have hf_sum : Summable f := Summable.of_norm_bounded (htele0.summable.mul_left _) hf_bound
  rw [← hf_sum.sum_add_tsum_nat_add q]
  have hhead : ∑ n ∈ Finset.range q, f n =
      (∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-(1 : ℂ)))) -
        (∑ k ∈ Finset.Icc 1 q, χ k) * (((q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) :=
    abel_partial_sum χ 1 q
  have hhead_norm : ‖∑ n ∈ Finset.range q, f n‖ ≤ (1 + Real.log (q : ℝ)) + 1 := by
    rw [hhead]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-(1 : ℂ)))‖
          ≤ ∑ k ∈ Finset.Icc 1 q, ‖χ k * ((k : ℂ) ^ (-(1 : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 q, ((k : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast]
            exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
        _ ≤ 1 + Real.log (q : ℝ) := harmonic_le_one_add_log q hqpos
    · rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      calc ‖∑ k ∈ Finset.Icc 1 q, χ k‖ * ((q : ℝ) + 1)⁻¹
          ≤ (q : ℝ) * ((q : ℝ) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ q) (by positivity)
        _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have htail_norm : ‖∑' n : ℕ, f (n + q)‖ ≤ 1 := by
    have hsum_shift : Summable (fun n : ℕ => f (n + q)) := (summable_nat_add_iff q).mpr hf_sum
    have htele_q := hasSum_inv_sub_inv_shift q
    have hbound_q : ∀ n : ℕ, ‖f (n + q)‖ ≤ (q : ℝ) * (((n + q + 1 : ℝ)⁻¹) - ((n + q + 2 : ℝ)⁻¹)) := by
      intro n
      have h := hf_bound (n + q)
      have he1 : ((n + q : ℕ) : ℝ) + 1 = (n : ℝ) + (q : ℝ) + 1 := by push_cast; ring
      have he2 : ((n + q : ℕ) : ℝ) + 2 = (n : ℝ) + (q : ℝ) + 2 := by push_cast; ring
      rwa [he1, he2] at h
    calc ‖∑' n : ℕ, f (n + q)‖
        ≤ ∑' n : ℕ, ‖f (n + q)‖ := norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' n : ℕ, (q : ℝ) * (((n + q + 1 : ℝ)⁻¹) - ((n + q + 2 : ℝ)⁻¹)) :=
          hsum_shift.norm.tsum_le_tsum hbound_q (htele_q.summable.mul_left _)
      _ = (q : ℝ) * ((q + 1 : ℝ)⁻¹) := by rw [tsum_mul_left, htele_q.tsum_eq]
      _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  calc ‖(∑ n ∈ Finset.range q, f n) + ∑' n : ℕ, f (n + q)‖
      ≤ ‖∑ n ∈ Finset.range q, f n‖ + ‖∑' n : ℕ, f (n + q)‖ := norm_add_le _ _
    _ ≤ ((1 + Real.log (q : ℝ)) + 1) + 1 := add_le_add hhead_norm htail_norm
    _ = 3 + Real.log (q : ℝ) := by ring

/-- Real characters take values in `{-1, 0, 1}` (in particular real values). -/
lemma real_char_im_eq_zero {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (k : ZMod q) :
    (χ k).im = 0 ∧ ((χ k).re = 0 ∨ (χ k).re = 1 ∨ (χ k).re = -1) := by
  have hsq : χ k ^ 2 = 0 ∨ χ k ^ 2 = 1 := by
    by_cases hu : IsUnit k
    · right
      have h1 : (χ ^ 2) k = (1 : DirichletCharacter ℂ q) k := congrFun (congrArg DFunLike.coe hχ2) k
      rw [MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0), MulChar.one_apply hu] at h1
      exact h1
    · left
      rw [MulChar.map_nonunit χ hu]; simp
  rcases hsq with h0 | h1
  · have hz : χ k = 0 := sq_eq_zero_iff.mp h0
    simp [hz]
  · rcases sq_eq_one_iff.mp h1 with h | h <;> simp [h]

/-- For a real nontrivial character `χ`, `LFunction χ x` is real for real `x > 0`. -/
lemma LFunction_im_eq_zero_of_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
  rw [LFunction_eq_abel_tsum χ hχ (by simpa using hx)]
  have hterm : ∀ n : ℕ, (((∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ))))).im = 0 := by
    intro n
    have hS : (∑ k ∈ Finset.Icc 1 (n + 1), χ k).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun k _ => (real_char_im_eq_zero hχ2 _).1
    have hc1 : (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ))).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity), ofReal_im]
    have hc2 : (((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ))).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity), ofReal_im]
    rw [Complex.mul_im, Complex.sub_im, hS, hc1, hc2]; ring
  have hsum : Summable (fun n : ℕ => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))) := by
    refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ((q : ℝ) * ‖(x : ℂ)‖)) ?_
    intro n
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n (x : ℂ) (by simpa using hx)
    simp only [ofReal_re] at h2
    calc _ ≤ (q : ℝ) * (‖(x : ℂ)‖ * ((n + 1 : ℝ) ^ (-(x + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Complex.im_tsum hsum]
  simp_rw [hterm]
  simp

/-- `LFunction χ x` is strictly positive for real `x ≥ 1` when `χ` is real and nontrivial. -/
lemma LFunction_re_pos_of_one_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 ≤ x) :
    0 < (DirichletCharacter.LFunction χ (x : ℂ)).re := by
  have hpos3 : 0 < (DirichletCharacter.LFunction χ (3 : ℂ)).re := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
    have hsum : Summable (LSeries.term (fun n : ℕ => χ n) 3) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by norm_num)
    rw [LSeries, ← hsum.sum_add_tsum_nat_add 2]
    have hhead : ∑ n ∈ Finset.range 2, LSeries.term (fun n : ℕ => χ n) 3 n = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, LSeries.term_zero, zero_add,
        LSeries.term_of_ne_zero one_ne_zero]
      simp
    rw [hhead, add_re, one_re]
    have htail : ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ ≤ 1 / 2 := by
      have hshift : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n) 3 (n + 2)) :=
        (summable_nat_add_iff 2).mpr hsum
      have htele0 : HasSum (fun n : ℕ => (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹))) 1 := by
        simpa using hasSum_inv_sub_inv_shift 0
      have hb : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ ≤
          (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
        intro n
        rw [LSeries.term_of_ne_zero (by omega), norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
        have h3 : ((3 : ℂ).re) = 3 := by norm_num
        rw [h3]
        have h1 : ‖χ (n + 2 : ℕ)‖ ≤ 1 := χ.norm_le_one _
        have h2 : ((n + 2 : ℕ) : ℝ) ^ (3 : ℝ) = ((n + 2 : ℝ) ^ 3) := by
          push_cast; exact Real.rpow_natCast _ 3
        rw [h2]
        have hstep : (1 : ℝ) / ((n + 2 : ℝ) ^ 3) ≤ (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
          have hsub : ((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹) = 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
            field_simp; ring
          rw [hsub, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hcub : 2 * ((n + 1 : ℝ) * (n + 2)) ≤ (n + 2 : ℝ) ^ 3 := by
            have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
            have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith
          linarith
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hstep
      calc ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖
          ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ := norm_tsum_le_tsum_norm hshift.norm
        _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) :=
            hshift.norm.tsum_le_tsum hb (htele0.summable.mul_left _)
        _ = (1 / 2 : ℝ) * ∑' n : ℕ, (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := tsum_mul_left
        _ = 1 / 2 := by rw [htele0.tsum_eq, mul_one]
    have hre_le : |(∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)).re| ≤ 1 / 2 :=
      (Complex.abs_re_le_norm _).trans htail
    linarith [(abs_le.mp hre_le).1]
  have hne : ∀ t : ℝ, 1 ≤ t → (DirichletCharacter.LFunction χ (t : ℂ)).re ≠ 0 := by
    intro t ht hzero
    have him : (DirichletCharacter.LFunction χ (t : ℂ)).im = 0 :=
      LFunction_im_eq_zero_of_real hχ hχ2 (by linarith)
    have h0 : DirichletCharacter.LFunction χ (t : ℂ) = 0 := Complex.ext hzero him
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) (Or.inl hχ) (by simpa using ht) h0
  by_contra hle
  push Not at hle
  have hlt : (DirichletCharacter.LFunction χ (x : ℂ)).re < 0 := lt_of_le_of_ne hle (hne x hx)
  let g : ℝ → ℝ := fun t => (DirichletCharacter.LFunction χ (t : ℂ)).re
  have hcont : Continuous g :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  rcases le_total x 3 with hx3 | h3x
  · have h0mem : (0 : ℝ) ∈ Set.Icc (g x) (g 3) := ⟨hlt.le, hpos3.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hx3 hcont.continuousOn h0mem
    exact hne t (le_trans hx ht.1) hgt
  · have h0mem : (0 : ℝ) ∈ Set.Icc (g x) (g 3) := ⟨hlt.le, hpos3.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' h3x hcont.continuousOn h0mem
    exact hne t (by linarith [ht.1]) hgt

/-- `riemannZeta x` is real and negative for `0 < x < 1`. -/
lemma riemannZeta_neg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (riemannZeta (x : ℂ)).im = 0 ∧ (riemannZeta (x : ℂ)).re < 0 := by
  let Φ : ZMod 2 → ℂ := fun j => if j = 0 then -1 else 1
  have hsumΦ : ∑ j : ZMod 2, Φ j = 0 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp [Φ]
  have hdiffΦ : Differentiable ℂ (ZMod.LFunction Φ) := fun s =>
    ZMod.differentiableAt_LFunction Φ s (Or.inr hsumΦ)
  have hrel : ∀ s : ℂ, 1 < s.re → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    intro s hs
    rw [ZMod.LFunction_eq_LSeries Φ hs, ← LSeries_one_eq_riemannZeta hs]
    have hsum1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
    have hterm_eq : ∀ n : ℕ, LSeries.term (fun k : ℕ => Φ k) s n =
        LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term_zero]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, Φ]
        by_cases h2 : 2 ∣ n
        · have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr h2
          simp [h2, hz]; ring
        · have hz : (n : ZMod 2) ≠ 0 := fun h => h2 ((ZMod.natCast_eq_zero_iff n 2).mp h)
          simp [h2, hz]
    have heven_sum : ∑' n : ℕ, (if 2 ∣ n then LSeries.term 1 s n else 0) =
        (2 : ℂ) ^ (-s) * LSeries 1 s := by
      have heq : (∑' n : ℕ, if 2 ∣ n then LSeries.term 1 s n else 0) =
          ∑' m : ℕ, LSeries.term 1 s (2 * m) := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun m => 2 * m.1) ?_ ?_ ?_
        · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
        · intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          by_cases h2 : 2 ∣ n
          · obtain ⟨m, rfl⟩ := h2
            have hm : LSeries.term 1 s (2 * m) ≠ 0 := by
              simpa [dvd_mul_right] using hn
            exact ⟨⟨m, hm⟩, rfl⟩
          · simp [h2] at hn
        · intro m; simp [dvd_mul_right]
      rw [heq, LSeries, ← tsum_mul_left]
      congr 1; ext m
      by_cases hm : m = 0
      · subst hm; simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hm]
        simp only [Pi.one_apply, Nat.cast_mul, Nat.cast_ofNat]
        have hcpow : ((2 : ℂ) * (m : ℂ)) ^ s = (2 : ℂ) ^ s * (m : ℂ) ^ s := by
          have := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (m : ℝ)) (by norm_num) (by positivity) (r := s)
          simpa using this
        rw [hcpow, cpow_neg]
        ring
    have hsum_if : Summable (fun n : ℕ => if 2 ∣ n then LSeries.term 1 s n else 0) :=
      Summable.of_norm_bounded hsum1.norm (fun n => by split_ifs <;> simp)
    rw [LSeries, show (fun n => LSeries.term (fun k : ℕ => Φ k) s n) =
        (fun n => LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0)) from funext hterm_eq,
      hsum1.tsum_sub (hsum_if.mul_left 2), tsum_mul_left, heven_sum]
    have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), cpow_one]
    rw [h2pow, LSeries]; ring
  have hrel_all : ∀ s : ℂ, s ≠ 1 → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    let U : Set ℂ := {s : ℂ | s ≠ 1}
    have hUopen : IsOpen U := isOpen_ne
    have hUconn : IsPreconnected U :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hAn1 : AnalyticOnNhd ℂ (ZMod.LFunction Φ) U := hdiffΦ.differentiableOn.analyticOnNhd hUopen
    have hAn2 : AnalyticOnNhd ℂ (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s :=
        (differentiableAt_const 1).sub ((differentiableAt_const (2 : ℂ)).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by norm_num)))
      exact (h1.mul (differentiableAt_riemannZeta hs)).differentiableWithinAt
    have hEqOn : Set.EqOn (ZMod.LFunction Φ) (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2 hUconn (show (2 : ℂ) ≠ 1 by norm_num) ?_
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with z hz
      exact hrel z hz
    exact fun s hs => hEqOn hs
  have heta_pos : (ZMod.LFunction Φ (x : ℂ)).im = 0 ∧ 0 < (ZMod.LFunction Φ (x : ℂ)).re := by
    let g : ℂ → ℂ := fun z => ∑' m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))
    let V : Set ℂ := {z : ℂ | 0 < z.re}
    have hVopen : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hterm_b : ∀ (m : ℕ) (z : ℂ), 0 < z.re →
        ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖ ≤
          ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := fun m z hz => by
      simpa [Nat.cast_add, Nat.cast_mul] using norm_cpow_neg_sub_le (2 * m) z hz
    have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ m ∈ Finset.range N,
        (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))) g atTop V := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hVopen]
      intro K hKV hKcomp
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
      set δ := z₀.re
      have hδ : 0 < δ := hKV hz₀K
      have hMsum : Summable (fun m : ℕ => ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1)))) :=
        (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
      refine tendstoUniformlyOn_tsum_nat hMsum fun m z hzK => ?_
      calc ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖
          ≤ ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := hterm_b m z (lt_of_lt_of_le hδ (hz₀min hzK))
        _ ≤ ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1))) := by
            refine mul_le_mul (hz₁max hzK) ?_ (by positivity) (norm_nonneg _)
            calc ((2 * m + 1 : ℝ) ^ (-(z.re + 1)))
                ≤ ((2 * m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
                    (by have hle : z₀.re ≤ z.re := hz₀min hzK; dsimp only [δ]; linarith)
              _ ≤ ((m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hdiffg : DifferentiableOn ℂ g V := by
      refine hUnif.differentiableOn (Eventually.of_forall fun N => ?_) hVopen
      refine DifferentiableOn.fun_sum fun m _ => DifferentiableOn.sub ?_ ?_
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 1 : ℕ) : ℂ)).re))).differentiableWithinAt
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 2 : ℕ) : ℂ)).re))).differentiableWithinAt
    have heq_gt : ∀ z : ℂ, 1 < z.re → ZMod.LFunction Φ z = g z := by
      intro z hz
      rw [ZMod.LFunction_eq_LSeries Φ hz]
      have hsumL := ZMod.LSeriesSummable_of_one_lt_re Φ hz
      have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k)
          atTop (𝓝 (LSeries (fun n : ℕ => Φ n) z)) :=
        (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id)
      have hsumG : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ‖z‖) ?_
        intro m
        refine (hterm_b m z (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hpair : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k =
          ∑ m ∈ Finset.range N, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        intro N
        induction N with
        | zero => simp [LSeries.term_zero]
        | succ N ih =>
          rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have h1 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1) = ((2 * N + 1 : ℕ) : ℂ) ^ (-z) := by
            rw [LSeries.term_of_ne_zero (by omega)]
            have hz1 : ((2 * N + 1 : ℕ) : ZMod 2) ≠ 0 := by
              rw [ne_eq, ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_neg hz1, cpow_neg, one_div]
          have h2 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1 + 1) = -((2 * N + 2 : ℕ) : ℂ) ^ (-z) := by
            rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega, LSeries.term_of_ne_zero (by omega)]
            have hz2 : ((2 * N + 2 : ℕ) : ZMod 2) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_pos hz2, cpow_neg, neg_div, one_div]
          rw [h1, h2]; ring
      simp_rw [hpair] at hlimL
      exact tendsto_nhds_unique hlimL hsumG.hasSum.tendsto_sum_nat
    have hVconn : IsPreconnected V := Convex.isPreconnected fun a ha b hb u v hu hv huv => by
      simp only [V, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      rcases lt_or_eq_of_le hu with hu' | rfl <;> nlinarith
    have hEqV : ZMod.LFunction Φ (x : ℂ) = g (x : ℂ) := by
      have hEqOn := (hdiffΦ.differentiableOn.analyticOnNhd hVopen).eqOn_of_preconnected_of_eventuallyEq
        (hdiffg.analyticOnNhd hVopen) hVconn (show (2 : ℂ) ∈ V by simp [V])
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
          fun z hz => heq_gt z hz)
      exact hEqOn (show (x : ℂ) ∈ V by simpa [V] using hx0)
    rw [hEqV]
    have hsumx : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) := by
      refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ‖(x : ℂ)‖) ?_
      intro m
      refine (hterm_b m (x : ℂ) (by simpa using hx0)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [ofReal_re]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hreal_m : ∀ m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) =
        ((((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x) : ℝ)) : ℂ) := by
      intro m
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity),
        ← ofReal_cpow (by positivity), ← ofReal_sub]
      push_cast; rfl
    have hre_pos_m : ∀ m : ℕ, 0 < ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
      intro m
      rw [sub_pos]
      exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    constructor
    · rw [Complex.im_tsum hsumx]
      simp_rw [hreal_m, ofReal_im]
      simp
    · rw [Complex.re_tsum hsumx]
      have hsum_re : Summable (fun m : ℕ => ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x))) := by
        have := Complex.reCLM.summable hsumx
        simp_rw [Complex.reCLM_apply, hreal_m, ofReal_re] at this
        exact this
      have htsum : (∑' m : ℕ, ((((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))).re) =
          ∑' m : ℕ, ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
        congr 1; ext m; rw [hreal_m, ofReal_re]
      rw [htsum]
      exact hsum_re.tsum_pos (fun m => (hre_pos_m m).le) 0 (hre_pos_m 0)
  have hxne : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have heq := hrel_all (x : ℂ) hxne
  have hfac : (1 - (2 : ℂ) ^ (1 - (x : ℂ))) = ((1 - (2 : ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ofReal_sub, ofReal_one]
  have hfac_neg : 1 - (2 : ℝ) ^ (1 - x) < 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [hfac] at heq
  have him_eq := congrArg Complex.im heq
  have hre_eq := congrArg Complex.re heq
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_re, sub_zero] at him_eq hre_eq
  rw [heta_pos.1] at him_eq
  have hzim : (riemannZeta (x : ℂ)).im = 0 := by
    rcases mul_eq_zero.mp him_eq.symm with h | h
    · linarith
    · exact h
  have hzre : (riemannZeta (x : ℂ)).re < 0 := by nlinarith [heta_pos.2]
  exact ⟨hzim, hzre⟩

/-
Part 2: Estermann's Lemma and Siegel's Theorem
-/

/-- The entire function `z ↦ (z - 1) * riemannZeta z` updated to `1` at `z = 1`. -/
noncomputable def zetaTimesSubOne (z : ℂ) : ℂ :=
  Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1 z

lemma differentiable_zetaTimesSubOne : Differentiable ℂ zetaTimesSubOne := by
  have hcont : ContinuousAt zetaTimesSubOne 1 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hev : zetaTimesSubOne =ᶠ[𝓝[≠] (1 : ℂ)] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact Function.update_of_ne hw _ _
    have htend : Tendsto zetaTimesSubOne (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      riemannZeta_residue_one.congr' hev.symm
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ, hball⟩ := htend ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rw [show zetaTimesSubOne 1 = 1 from Function.update_self 1 1 _]
    by_cases h1 : w = 1
    · subst h1; simp [zetaTimesSubOne, hε]
    · exact hball h1 hw
  have hdiff_ne : DifferentiableOn ℂ zetaTimesSubOne (Set.univ \ {1}) := by
    intro z hz
    have hne : z ≠ 1 := by simpa using hz.2
    have hev : zetaTimesSubOne =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      exact Function.update_of_ne hw _ _
    have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) z :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hne)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hdiffOn : DifferentiableOn ℂ zetaTimesSubOne Set.univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp ⟨hdiff_ne, hcont⟩
  exact differentiableOn_univ.mp hdiffOn

lemma zetaTimesSubOne_one : zetaTimesSubOne 1 = 1 := Function.update_self 1 1 _

lemma zetaTimesSubOne_ne_one {z : ℂ} (hz : z ≠ 1) :
    zetaTimesSubOne z = (z - 1) * riemannZeta z := Function.update_of_ne hz _ _

/-- Bound on `‖riemannZeta z‖` on the circle `‖z - 2‖ = 3/2`. -/
lemma exists_zeta_sphere_bound :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ), ‖riemannZeta z‖ ≤ C₀ := by
  have hcomp : IsCompact (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)) := isCompact_sphere _ _
  have hne : (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  have hcont : ContinuousOn (fun z => ‖riemannZeta z‖) (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)) := by
    refine ContinuousOn.norm fun z hz => ?_
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, Metric.mem_sphere, dist_eq_norm] at hz
      norm_num at hz
    exact (differentiableAt_riemannZeta hz1).continuousAt.continuousWithinAt
  obtain ⟨z₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨max 1 ‖riemannZeta z₀‖, le_max_left _ _, fun z hz => (hmax hz).trans (le_max_right _ _)⟩

/-- Convolution of four multiplicative functions with prime values `1, x, y, x*y` in `{-1, 0, 1}` is nonnegative. -/
lemma conv4_prime_pow_nonneg (x y : ℝ) (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1)
    (k : ℕ) :
    0 ≤ ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
      ∑ c ∈ Finset.range (k + 1 - a - b), x ^ a * y ^ b * (x * y) ^ c := by
  -- Helper: convolution of 1 and (-1) at m is 1 if even, 0 if odd, always ≥ 0
  have h1m1 : ∀ m : ℕ, 0 ≤ ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have : ∑ j ∈ Finset.range (r + r + 1 + 1), (-1 : ℝ) ^ j = 0 := by
          clear ih
          induction r with
          | zero => simp [Finset.sum_range_succ]
          | succ r ih' =>
            rw [show (r + 1) + (r + 1) + 1 + 1 = (r + r + 1 + 1) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih']
            have h1 : (-1 : ℝ) ^ (r + r + 1 + 1) = 1 := by
              rw [show r + r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
            have h2 : (-1 : ℝ) ^ (r + r + 1 + 1 + 1) = -1 := by
              rw [pow_succ, h1]; norm_num
            linarith
        linarith
      · rw [Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
        linarith
  -- Helper: alternating triangular sum T(m) = ∑_{b=0}^m ∑_{c=0}^{m-b} (-1)^(b+c)
  have htri_val : ∀ m : ℕ,
      (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) =
        if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (∑ b ∈ Finset.range (m + 2), ∑ c ∈ Finset.range (m + 2 - b), (-1 : ℝ) ^ (b + c)) =
          (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) +
          ((m + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ (m + 1) := by
        rw [Finset.sum_range_succ]
        have hlast : ∑ c ∈ Finset.range (m + 2 - (m + 1)), (-1 : ℝ) ^ ((m + 1) + c) = (-1 : ℝ) ^ (m + 1) := by
          rw [show m + 2 - (m + 1) = 1 by omega]; simp
        rw [hlast]
        have hinner : ∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 2 - b), (-1 : ℝ) ^ (b + c) =
            (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) +
            ∑ _b ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.mem_range] at hb
          rw [show m + 2 - b = (m + 1 - b) + 1 by omega, Finset.sum_range_succ]
          congr 1; congr 1; omega
        rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      rw [hsplit, ih]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hev : Even (r + r) := ⟨r, rfl⟩
        have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
        rw [if_pos hev, if_neg hnev]
        have hp : (-1 : ℝ) ^ (r + r + 1) = -1 := by
          rw [pow_succ, show r + r = 2 * r by omega, pow_mul]; norm_num
        rw [hp, show (r + r) / 2 = r by omega, show (r + r + 1) / 2 = r by omega]
        push_cast; ring
      · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
        have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
        rw [if_neg hnev, if_pos hev]
        have hp : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
        rw [hp, show (2 * r + 1) / 2 = r by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega]
        push_cast; ring
  have hsum_tri_nn : ∀ n : ℕ,
      0 ≤ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        ∑ c ∈ Finset.range (n + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
    intro n
    have hrew : (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        ∑ c ∈ Finset.range (n + 1 - a - b), (-1 : ℝ) ^ (b + c)) =
        ∑ m ∈ Finset.range (n + 1),
          (if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_range_reflect (fun m =>
        if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ)) (n + 1)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      have hm : n + 1 - 1 - a = n - a := by omega
      rw [hm, ← htri_val (n - a)]
      have hlen : n - a + 1 = n + 1 - a := by omega
      rw [hlen]
    rw [hrew]
    have hval : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1),
        (if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ))) =
        if Even n then ((n / 2 + 1 : ℕ) : ℝ) else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have hev : Even (r + r) := ⟨r, rfl⟩
          have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
          simp only [hev, hnev, ↓reduceIte, show (r + r) / 2 = r by omega, show (r + r + 1) / 2 = r by omega]
          ring
        · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
          have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
          simp only [hev, hnev, ↓reduceIte]
          ring
    rw [hval n]
    split_ifs <;> positivity
  have hcube_tri : ∀ f : ℕ → ℕ → ℕ → ℝ,
      (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), f a b c) =
      ∑ p ∈ ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun p => p.1.1 + p.1.2 + p.2 ≤ k), f p.1.1 p.1.2 p.2 := by
    intro f
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [← Finset.sum_subset (show Finset.range (k + 1 - a) ⊆ Finset.range (k + 1) by
      intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_range] at hb
      rw [← Finset.sum_subset (show Finset.range (k + 1 - a - b) ⊆ Finset.range (k + 1) by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_range] at hc
        dsimp only; rw [if_pos (by omega)]
      · intro c hc hnc
        rw [Finset.mem_range] at hc hnc
        dsimp only; rw [if_neg (by omega)]
    · intro b hb hnb
      rw [Finset.mem_range] at hb hnb
      refine Finset.sum_eq_zero fun c _ => by dsimp only; rw [if_neg (by omega)]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · have hrew : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (0 : ℝ) ^ a * (-1 : ℝ) ^ b * (0 * -1 : ℝ) ^ c) =
        ∑ b ∈ Finset.range (k + 1), (-1 : ℝ) ^ b := by
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, Nat.sub_zero, zero_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at hb ⊢; omega
      · intro a _ ha0
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [zero_pow ha0]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
    rw [hrew]; exact h1m1 k
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · -- (1, -1)
    convert hsum_tri_nn k using 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [one_pow, one_mul, one_mul, pow_add]
  · -- (-1, 0)
    have hrew : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (0 : ℝ) ^ b * (-1 * 0 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), (-1 : ℝ) ^ a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, Nat.sub_zero, mul_zero]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
      · intro b _ hb0
        refine Finset.sum_eq_zero fun c _ => by simp [zero_pow hb0]
      · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
    rw [hrew]; exact h1m1 k
  · -- (-1, 1): swap (a, b, c) -> (b, a, c) on the cube filter
    have hswap : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (1 : ℝ) ^ b * (-1 * 1 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
      rw [hcube_tri, hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.1.2, p.1.1), p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨((q.1.2, q.1.1), q.2), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
      · intro p _; simp [pow_add]
    rw [hswap]; exact hsum_tri_nn k
  · -- (-1, -1): rotate (a, b, c) -> (c, a, b) on the cube filter
    have hrot : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * (-1 * -1 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
      rw [hcube_tri, hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.2, p.1.1), p.1.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨((q.1.2, q.2), q.1.1), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
      · intro p _; simp [show (-1 : ℝ) * -1 = 1 by norm_num, pow_add]
    rw [hrot]; exact hsum_tri_nn k

private noncomputable def charToAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else χ n, by simp⟩

private lemma charToAF_isMultiplicative {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (charToAF χ).IsMultiplicative := by
  refine ⟨by simp [charToAF], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [charToAF]
  · by_cases hn : n = 0
    · subst hn; simp [charToAF]
    · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
      simp [charToAF, hm, hn, hmn, map_mul]

private lemma charToAF_LSeries_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ) :
    LSeries (charToAF χ ·) z = LSeries (fun n : ℕ => χ n) z := by
  refine LSeries_congr ?_ z
  intro n hn
  simp [charToAF, hn]

private lemma charToAF_LSeriesSummable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : 1 < z.re) : LSeriesSummable (charToAF χ ·) z := by
  refine (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · simp [charToAF, hn]

private noncomputable def estChi3 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁ * q₂) :=
  DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
  DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂

private noncomputable def estConv {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
    charToAF χ₁ * charToAF χ₂ * charToAF (estChi3 χ₁ χ₂)

private lemma zetaAF_LSeriesSummable {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z := by
  refine (LSeriesSummable_one_iff.mpr hz).congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · simp [ArithmeticFunction.zeta_apply, hn, one_div]

private lemma zetaAF_LSeries_eq {z : ℂ} (hz : 1 < z.re) :
    LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z = riemannZeta z := by
  rw [← LSeries_one_eq_riemannZeta hz]
  refine LSeries_congr ?_ z
  intro n hn
  simp [ArithmeticFunction.zeta_apply, hn]

private lemma estChi3_prime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    {p : ℕ} (hp : p.Prime) :
    estChi3 χ₁ χ₂ p = χ₁ p * χ₂ p := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  dsimp only [estChi3]
  rw [MulChar.mul_apply]
  by_cases h1 : p ∣ q₁
  · have hc1 : χ₁ p = 0 := χ₁.map_nonunit (by
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      have := Nat.dvd_gcd (dvd_refl p) h1
      rw [hcop] at this
      exact hp.not_dvd_one this)
    have hc3 : DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ p = 0 :=
      (DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁).map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_left h1 q₂)
        rw [hcop] at this
        exact hp.not_dvd_one this)
    rw [hc1, hc3, zero_mul, zero_mul]
  · by_cases h2 : p ∣ q₂
    · have hc2 : χ₂ p = 0 := χ₂.map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd (dvd_refl p) h2
        rw [hcop] at this
        exact hp.not_dvd_one this)
      have hc3 : DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂ p = 0 :=
        (DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂).map_nonunit (by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_right h2 q₁)
          rw [hcop] at this
          exact hp.not_dvd_one this)
      rw [hc2, hc3, mul_zero, mul_zero]
    · have hcop : Nat.Coprime p (q₁ * q₂) :=
        (hp.coprime_iff_not_dvd.mpr h1).mul_right (hp.coprime_iff_not_dvd.mpr h2)
      have hu : IsUnit ((p : ℕ) : ZMod (q₁ * q₂)) := (ZMod.isUnit_iff_coprime p (q₁ * q₂)).mpr hcop
      have hpeq : ((p : ℕ) : ZMod (q₁ * q₂)) = (hu.unit : ZMod (q₁ * q₂)) := hu.unit_spec.symm
      rw [hpeq, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q₂) hu.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left q₂ q₁) hu.unit,
        ← hpeq, ZMod.cast_natCast (dvd_mul_right q₁ q₂) p, ZMod.cast_natCast (dvd_mul_left q₂ q₁) p]

private lemma estConv_isMultiplicative {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    (estConv χ₁ χ₂).IsMultiplicative := by
  have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ)).IsMultiplicative := by
    refine ⟨by simp [ArithmeticFunction.zeta_apply], fun {m n} _ => ?_⟩
    by_cases hm : m = 0
    · subst hm; simp [ArithmeticFunction.zeta_apply]
    · by_cases hn : n = 0
      · subst hn; simp [ArithmeticFunction.zeta_apply]
      · simp [ArithmeticFunction.zeta_apply, hm, hn]
  exact ((hz.mul (charToAF_isMultiplicative χ₁)).mul
    (charToAF_isMultiplicative χ₂)).mul (charToAF_isMultiplicative (estChi3 χ₁ χ₂))

private lemma estConv_prime_pow_nonneg {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hχ₁₂ : χ₁ ^ 2 = 1) (hχ₂₂ : χ₂ ^ 2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ estConv χ₁ χ₂ (p ^ k) := by
  let χ₃ := estChi3 χ₁ χ₂
  have h1 : ∀ (f g : ArithmeticFunction ℂ) (m : ℕ),
      (f * g) (p ^ m) = ∑ i ∈ Finset.range (m + 1), f (p ^ i) * g (p ^ (m - i)) := by
    intro f g m
    rw [ArithmeticFunction.mul_apply]
    symm
    refine Finset.sum_bij (fun i _ => (p ^ i, p ^ (m - i))) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨by rw [← pow_add, show i + (m - i) = m by omega], pow_ne_zero m hp.ne_zero⟩
    · intro i₁ _ i₂ _ heq
      have hfst : p ^ i₁ = p ^ i₂ := congrArg Prod.fst heq
      exact Nat.pow_right_injective hp.two_le hfst
    · intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨i, him, hx1⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hx.1.symm⟩
      have hx2 : x.2 = p ^ (m - i) := by
        apply mul_left_cancel₀ (pow_ne_zero i hp.ne_zero)
        rw [← hx1, hx.1, hx1, ← pow_add, show i + (m - i) = m by omega]
      exact ⟨i, Finset.mem_range.mpr (by omega), Prod.ext hx1.symm hx2.symm⟩
    · intro _ _; rfl
  have hval : ∀ {N : ℕ} (χ : DirichletCharacter ℂ N) (m : ℕ),
      charToAF χ (p ^ m) = (χ p) ^ m := fun {N} χ m => by
    simp [charToAF, hp.ne_zero, map_pow]
  have hstep1 : ∀ m : ℕ, ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ m) =
      ∑ i ∈ Finset.range (m + 1), (χ₁ p) ^ i := fun m => by
    rw [h1]
    have hrev : ∑ i ∈ Finset.range (m + 1), (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ i) *
        charToAF χ₁ (p ^ (m - i)) = ∑ i ∈ Finset.range (m + 1), (χ₁ p) ^ (m - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hval]; simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
    rw [hrev]; exact Finset.sum_range_reflect (fun i => (χ₁ p) ^ i) (m + 1)
  have hstep2 : ∀ m : ℕ, (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
      charToAF χ₂) (p ^ m) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j := fun m => by
    rw [h1]
    have hrev : ∑ j ∈ Finset.range (m + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ j) *
          charToAF χ₂ (p ^ (m - j)) =
        ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - j + 1), (χ₁ p) ^ i * (χ₂ p) ^ j := by
      have hr := Finset.sum_range_reflect (fun j =>
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - j)) *
          charToAF χ₂ (p ^ j)) (m + 1)
      calc ∑ j ∈ Finset.range (m + 1),
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ j) *
              charToAF χ₂ (p ^ (m - j))
          = ∑ j ∈ Finset.range (m + 1),
              ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - (m + 1 - 1 - j))) *
                charToAF χ₂ (p ^ (m + 1 - 1 - j)) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
        _ = ∑ j ∈ Finset.range (m + 1),
              ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - j)) *
                charToAF χ₂ (p ^ j) := hr
        _ = ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - j + 1), (χ₁ p) ^ i * (χ₂ p) ^ j :=
              Finset.sum_congr rfl fun j _ => by rw [hstep1, hval, Finset.sum_mul]
    rw [hrev, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; obtain ⟨rfl, rfl⟩ := heq; rfl
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
    · intro _ _; rfl
  have hconv_val : estConv χ₁ χ₂ (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
        ∑ l ∈ Finset.range (k + 1 - i - j), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
    dsimp only [estConv]; rw [h1]
    have h3 : ∑ l ∈ Finset.range (k + 1),
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
          charToAF χ₂) (p ^ l) * charToAF χ₃ (p ^ (k - l)) =
        ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
          ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
      have hr := Finset.sum_range_reflect (fun l =>
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
          charToAF χ₂) (p ^ (k - l)) * charToAF χ₃ (p ^ l)) (k + 1)
      calc ∑ l ∈ Finset.range (k + 1),
            (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
              charToAF χ₂) (p ^ l) * charToAF χ₃ (p ^ (k - l))
          = ∑ l ∈ Finset.range (k + 1),
              (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
                charToAF χ₂) (p ^ (k - (k + 1 - 1 - l))) * charToAF χ₃ (p ^ (k + 1 - 1 - l)) := by
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [Finset.mem_range] at hl
              rw [show k + 1 - 1 - l = k - l by omega, show k - (k - l) = l by omega]
        _ = ∑ l ∈ Finset.range (k + 1),
              (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
                charToAF χ₂) (p ^ (k - l)) * charToAF χ₃ (p ^ l) := hr
        _ = ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
              ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l :=
              Finset.sum_congr rfl fun l _ => by
                rw [hstep2, hval, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    rw [h3]
    have hcube : ∀ f : ℕ → ℕ → ℕ → ℂ,
        (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1 - x),
          ∑ z ∈ Finset.range (k + 1 - x - y), f x y z) =
        ∑ q ∈ ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
          (fun q => q.1.1 + q.1.2 + q.2 ≤ k), f q.1.1 q.1.2 q.2 := by
      intro f
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      rw [← Finset.sum_subset (show Finset.range (k + 1 - x) ⊆ Finset.range (k + 1) by
        intro y hy; rw [Finset.mem_range] at hy ⊢; omega)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mem_range] at hy
        rw [← Finset.sum_subset (show Finset.range (k + 1 - x - y) ⊆ Finset.range (k + 1) by
          intro z hz; rw [Finset.mem_range] at hz ⊢; omega)]
        · refine Finset.sum_congr rfl fun z hz => by rw [Finset.mem_range] at hz; dsimp only; rw [if_pos (by omega)]
        · intro z hz hnz; rw [Finset.mem_range] at hz hnz; dsimp only; rw [if_neg (by omega)]
      · intro y hy hny; rw [Finset.mem_range] at hy hny
        exact Finset.sum_eq_zero fun z _ => by dsimp only; rw [if_neg (by omega)]
    have hlhs_eq : (∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
        ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l) =
        ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1 - l),
          ∑ j ∈ Finset.range (k + 1 - l - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [show k - l + 1 = k + 1 - l by omega]
    rw [hlhs_eq, hcube, hcube]
    refine Finset.sum_bij (fun q _ => ((q.1.2, q.2), q.1.1)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨⟨l₁, i₁⟩, j₁⟩; rcases q₂ with ⟨⟨l₂, i₂⟩, j₂⟩
      simp only [Prod.mk.injEq] at heq; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      exact ⟨((q.2, q.1.1), q.1.2), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
    · intro _ _; rfl
  rw [hconv_val, estChi3_prime χ₁ χ₂ hp]
  obtain ⟨hi1, hr1⟩ := real_char_im_eq_zero hχ₁₂ p
  obtain ⟨hi2, hr2⟩ := real_char_im_eq_zero hχ₂₂ p
  have hc1 : χ₁ p = ((χ₁ p).re : ℂ) := Complex.ext rfl (by simpa using hi1)
  have hc2 : χ₂ p = ((χ₂ p).re : ℂ) := Complex.ext rfl (by simpa using hi2)
  rw [hc1, hc2]
  have hcast : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
      ∑ l ∈ Finset.range (k + 1 - i - j),
        (((χ₁ p).re : ℂ) ^ i * ((χ₂ p).re : ℂ) ^ j * (((χ₁ p).re : ℂ) * ((χ₂ p).re : ℂ)) ^ l)) =
      (((∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
        ∑ l ∈ Finset.range (k + 1 - i - j),
          ((χ₁ p).re) ^ i * ((χ₂ p).re) ^ j * (((χ₁ p).re) * ((χ₂ p).re)) ^ l : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.zero_le_real]
  exact conv4_prime_pow_nonneg _ _ hr1 hr2 k

/-- Helper 1 for Estermann: the 4-fold Dirichlet convolution `a = ζ * χ₁ * χ₂ * χ₃` is nonnegative,
has `a 1 = 1`, `LSeries a z = ζ(z) L₁(z) L₂(z) L₃(z)` for `Re z > 1`, and abscissa `≤ 1`. -/
private lemma estermann_conv_props {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hχ₁₂ : χ₁ ^ 2 = 1) (hχ₂₂ : χ₂ ^ 2 = 1) :
    estConv χ₁ χ₂ 1 = 1 ∧ (∀ n : ℕ, 0 ≤ estConv χ₁ χ₂ n) ∧
      (∀ z : ℂ, 1 < z.re →
        LSeries (estConv χ₁ χ₂ ·) z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
          DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction (estChi3 χ₁ χ₂) z) ∧
      LSeries.abscissaOfAbsConv (estConv χ₁ χ₂ ·) ≤ 1 := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let χ₃ := estChi3 χ₁ χ₂
  let a := estConv χ₁ χ₂
  have ha_mult : a.IsMultiplicative := estConv_isMultiplicative χ₁ χ₂
  have ha1 : a 1 = 1 := ha_mult.1
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a]
    · rw [ha_mult.multiplicative_factorization a hn0]
      exact Finset.prod_nonneg fun p hp =>
        estConv_prime_pow_nonneg χ₁ χ₂ hχ₁₂ hχ₂₂
          (Nat.prime_of_mem_primeFactors (by simpa using hp)) (n.factorization p)
  have hLa_eq : ∀ z : ℂ, 1 < z.re →
      LSeries (a ·) z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z := by
    intro z hz
    have hsζ := zetaAF_LSeriesSummable hz
    have hs1 := charToAF_LSeriesSummable χ₁ hz
    have hs2 := charToAF_LSeriesSummable χ₂ hz
    have hs3 := charToAF_LSeriesSummable χ₃ hz
    have hmul1 := ArithmeticFunction.LSeriesSummable_mul hsζ hs1
    have hmul2 := ArithmeticFunction.LSeriesSummable_mul hmul1 hs2
    have h1 : LSeries (a ·) z =
        LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z *
        LSeries (fun n => charToAF χ₁ n) z *
        LSeries (fun n => charToAF χ₂ n) z *
        LSeries (fun n => charToAF χ₃ n) z := by
      dsimp only [a, estConv]
      rw [ArithmeticFunction.LSeries_mul' hmul2 hs3, ArithmeticFunction.LSeries_mul' hmul1 hs2,
        ArithmeticFunction.LSeries_mul' hsζ hs1]
    rw [h1, zetaAF_LSeries_eq hz, charToAF_LSeries_eq, charToAF_LSeries_eq, charToAF_LSeries_eq,
      DirichletCharacter.LFunction_eq_LSeries χ₁ hz, DirichletCharacter.LFunction_eq_LSeries χ₂ hz,
      DirichletCharacter.LFunction_eq_LSeries χ₃ hz]
  have habs_le : LSeries.abscissaOfAbsConv (a ·) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    have hz : 1 < (x : ℂ).re := by simpa using hx
    exact ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz) (charToAF_LSeriesSummable χ₁ hz))
        (charToAF_LSeriesSummable χ₂ hz))
      (charToAF_LSeriesSummable χ₃ hz)
  exact ⟨ha1, ha_nonneg, hLa_eq, habs_le⟩

set_option maxHeartbeats 600000 in
/-- Core Estermann inequality for two real characters `χ₁` (mod `q₁`), `χ₂` (mod `q₂`) whose product `χ₃` (mod `q₁*q₂`) is nontrivial. -/
theorem estermann_ineq :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
        (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
        (_hχ₁ : χ₁ ≠ 1) (_hχ₂ : χ₂ ≠ 1) (_hχ₁₂ : χ₁ ^ 2 = 1) (_hχ₂₂ : χ₂ ^ 2 = 1),
        letI : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
        let χ₃ : DirichletCharacter ℂ (q₁ * q₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
        χ₃ ≠ 1 →
        ∀ β : ℝ, (7 / 8 : ℝ) ≤ β → β < 1 →
          let lam : ℝ := (DirichletCharacter.LFunction χ₁ 1 *
            DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction χ₃ 1).re
          let Fβ : ℝ := (riemannZeta (β : ℂ) * DirichletCharacter.LFunction χ₁ (β : ℂ) *
            DirichletCharacter.LFunction χ₂ (β : ℂ) * DirichletCharacter.LFunction χ₃ (β : ℂ)).re
          ∀ M : ℕ, 1 ≤ M →
            1 - lam * ((2 - β) ^ M) / (1 - β) -
              4 * C₁ * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) ≤ Fβ := by
  obtain ⟨C₀, hC₀ge, hC₀⟩ := exists_zeta_sphere_bound
  refine ⟨1331 * C₀ + 54, by linarith, ?_⟩
  intro q₁ q₂ _ _ χ₁ χ₂ hχ₁ hχ₂ hχ₁₂ hχ₂₂ χ₃ hχ₃ β hβl hβu lam Fβ M hM1
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hχ₃₂ : χ₃ ^ 2 = 1 := by
    dsimp only [χ₃]
    rw [mul_pow, ← map_pow, ← map_pow, hχ₁₂, hχ₂₂, map_one, map_one, one_mul]
  let a : ArithmeticFunction ℂ := estConv χ₁ χ₂
  obtain ⟨ha1, ha_nonneg, hLa_eq, habs_le⟩ := estermann_conv_props χ₁ χ₂ hχ₁₂ hχ₂₂
  -- Entire function H(z) = zetaTimesSubOne z * L₁ z * L₂ z * L₃ z, and G = dslope H 1
  let H : ℂ → ℂ := fun z => zetaTimesSubOne z * DirichletCharacter.LFunction χ₁ z *
    DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z
  have hHdiff : Differentiable ℂ H :=
    ((differentiable_zetaTimesSubOne.mul (DirichletCharacter.differentiable_LFunction hχ₁)).mul
      (DirichletCharacter.differentiable_LFunction hχ₂)).mul
      (DirichletCharacter.differentiable_LFunction hχ₃)
  let lamC : ℂ := DirichletCharacter.LFunction χ₁ 1 *
    DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction χ₃ 1
  have hH1 : H 1 = lamC := by simp [H, lamC, zetaTimesSubOne_one]
  let G : ℂ → ℂ := dslope H 1
  have hGdiff : Differentiable ℂ G := by
    have hOn := (Complex.differentiableOn_dslope (c := (1 : ℂ)) (s := Set.univ) Filter.univ_mem).mpr
      hHdiff.differentiableOn
    exact differentiableOn_univ.mp hOn
  have hG_ne : ∀ z : ℂ, z ≠ 1 →
      G z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z - lamC / (z - 1) := by
    intro z hz
    dsimp only [G]
    rw [dslope_of_ne _ hz, slope_def_field, hH1]
    dsimp only [H]
    rw [zetaTimesSubOne_ne_one hz]
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp
  -- lamC is real
  have hlam_im : lamC.im = 0 := by
    have h1 := LFunction_im_eq_zero_of_real hχ₁ hχ₁₂ one_pos
    have h2 := LFunction_im_eq_zero_of_real hχ₂ hχ₂₂ one_pos
    have h3 := LFunction_im_eq_zero_of_real hχ₃ hχ₃₂ one_pos
    simp only [lamC, ofReal_one] at h1 h2 h3 ⊢
    simp [Complex.mul_im, h1, h2, h3]
  have hlam_eq : lamC = (lam : ℂ) := Complex.ext rfl (by simpa using hlam_im)
  -- Sphere bound on G on |z - 2| = 3/2
  have hG_sphere : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ),
      ‖G z‖ ≤ (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) := by
    intro z hz
    have hdist : ‖z - 2‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzre : (1 / 2 : ℝ) ≤ z.re := by
      have : |z.re - 2| ≤ 3 / 2 := by
        have := Complex.abs_re_le_norm (z - 2)
        simpa [hdist] using this
      linarith [(abs_le.mp this).1]
    have hznorm : ‖z‖ ≤ 7 / 2 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 3 / 2 + 2 := by rw [hdist]; norm_num
        _ = 7 / 2 := by norm_num
    have hz1norm : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have htri : ‖z - 2‖ ≤ ‖z - 1‖ + ‖(-1 : ℂ)‖ := by
        have : z - 2 = (z - 1) + (-1) := by ring
        rw [this]; exact norm_add_le _ _
      rw [hdist, norm_neg, norm_one] at htri
      linarith
    have hz1 : z ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hz1norm; linarith
    rw [hG_ne z hz1]
    have hbζ : ‖riemannZeta z‖ ≤ C₀ := hC₀ z hz
    have hb1 : ‖DirichletCharacter.LFunction χ₁ z‖ ≤ 11 * (q₁ : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₁ hχ₁ hzre).trans (by nlinarith [show (0 : ℝ) ≤ q₁ by positivity])
    have hb2 : ‖DirichletCharacter.LFunction χ₂ z‖ ≤ 11 * (q₂ : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₂ hχ₂ hzre).trans (by nlinarith [show (0 : ℝ) ≤ q₂ by positivity])
    have hb3 : ‖DirichletCharacter.LFunction χ₃ z‖ ≤ 11 * ((q₁ * q₂ : ℕ) : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₃ hχ₃ hzre).trans (by nlinarith [show (0 : ℝ) ≤ (q₁ * q₂ : ℕ) by positivity])
    have hbl1 : ‖DirichletCharacter.LFunction χ₁ 1‖ ≤ 3 * (q₁ : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₁ hχ₁ (s := 1) (by norm_num)
    have hbl2 : ‖DirichletCharacter.LFunction χ₂ 1‖ ≤ 3 * (q₂ : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₂ hχ₂ (s := 1) (by norm_num)
    have hbl3 : ‖DirichletCharacter.LFunction χ₃ 1‖ ≤ 3 * ((q₁ * q₂ : ℕ) : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₃ hχ₃ (s := 1) (by norm_num)
    have hF : ‖riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z‖ ≤
        1331 * C₀ * ((q₁ * q₂ : ℝ) ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul]
      push_cast at hb3
      have h12 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ ≤ C₀ * (11 * q₁) :=
        mul_le_mul hbζ hb1 (norm_nonneg _) (by positivity)
      have h123 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ ≤ C₀ * (11 * q₁) * (11 * q₂) :=
        mul_le_mul h12 hb2 (norm_nonneg _) (by positivity)
      have h1234 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ * ‖DirichletCharacter.LFunction χ₃ z‖ ≤
          C₀ * (11 * q₁) * (11 * q₂) * (11 * (q₁ * q₂)) :=
        mul_le_mul h123 hb3 (norm_nonneg _) (by positivity)
      linarith
    have hL : ‖lamC / (z - 1)‖ ≤ 54 * ((q₁ * q₂ : ℝ) ^ 2) := by
      rw [norm_div]
      have hlam_b : ‖lamC‖ ≤ 27 * ((q₁ * q₂ : ℝ) ^ 2) := by
        dsimp only [lamC]; rw [norm_mul, norm_mul]; push_cast at hbl3
        have h12 := mul_le_mul hbl1 hbl2 (norm_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hbl3 (norm_nonneg _) (by positivity)
        linarith
      calc ‖lamC‖ / ‖z - 1‖ ≤ (27 * ((q₁ * q₂ : ℝ) ^ 2)) / (1 / 2) :=
            div_le_div₀ (by positivity) hlam_b (by norm_num) hz1norm
        _ = 54 * ((q₁ * q₂ : ℝ) ^ 2) := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  -- Taylor series of G centered at 2 evaluated at β
  have hTaylor := Complex.hasSum_taylorSeries_of_entire hGdiff 2 (β : ℂ)
  -- Identify iteratedDeriv m G 2 using equality on {z | 1 < z.re}
  have hEqGt1 : Set.EqOn G (fun z => LSeries (a ·) z - lamC * (z - 1)⁻¹) {z : ℂ | 1 < z.re} := by
    intro z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    rw [hG_ne z hz1]
    exact congrArg (· - lamC * (z - 1)⁻¹) (hLa_eq z hz).symm |>.trans (by ring) |> fun h => by
      rw [div_eq_mul_inv]; exact h
  have hOpenGt1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2mem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
  have hinv_deriv : ∀ m : ℕ, iteratedDeriv m (fun z : ℂ => lamC * (z - 1)⁻¹) (2 : ℂ) =
      lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
    have hgen : ∀ m : ℕ, ∀ z : ℂ, z ≠ 1 →
        iteratedDeriv m (fun w : ℂ => lamC * (w - 1)⁻¹) z =
          lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (z - 1) ^ (-(m + 1 : ℤ))) := by
      intro m
      induction m with
      | zero => intro z _; simp
      | succ m ih =>
        intro z hz
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv m (fun w : ℂ => lamC * (w - 1)⁻¹) =ᶠ[𝓝 z]
            fun w => lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - 1) ^ (-(m + 1 : ℤ))) := by
          filter_upwards [isOpen_ne.mem_nhds hz] with w hw
          exact ih w hw
        rw [hev.deriv_eq]
        have hd : HasDerivAt (fun w : ℂ => lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - 1) ^ (-(m + 1 : ℤ))))
            (lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (((-(m + 1 : ℤ) : ℤ) : ℂ) * (z - 1) ^ (-(m + 1 : ℤ) - 1)))) z := by
          refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
          have hsub : HasDerivAt (fun w : ℂ => w - 1) 1 z :=
            (hasDerivAt_id z).sub_const 1
          have hzpow := hasDerivAt_zpow (-(m + 1 : ℤ)) (z - 1) (Or.inl (sub_ne_zero.mpr hz))
          have hcomp := hzpow.comp z hsub
          simpa only [Function.comp_def, mul_one] using hcomp
        rw [hd.deriv]
        have hexp : (-(m + 1 : ℤ) - 1 : ℤ) = -((m + 1 : ℕ) + 1 : ℤ) := by omega
        rw [hexp, Nat.factorial_succ]
        push_cast
        ring
    intro m
    have h := hgen m 2 (by norm_num)
    rw [show (2 : ℂ) - 1 = 1 by norm_num, one_zpow, mul_one] at h
    exact h
  have hderivG : ∀ m : ℕ,
      iteratedDeriv m G 2 =
        iteratedDeriv m (LSeries (a ·)) 2 - lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
    intro m
    rw [hEqGt1.iteratedDeriv_of_isOpen hOpenGt1 m h2mem]
    have hAn1 : AnalyticAt ℂ (LSeries (a ·)) 2 := by
      have hdiff : DifferentiableOn ℂ (LSeries (a ·)) {z : ℂ | 1 < z.re} := by
        have hEqRhs : Set.EqOn (LSeries (a ·))
            (fun z => riemannZeta z * DirichletCharacter.LFunction χ₁ z *
              DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z)
            {z : ℂ | 1 < z.re} := fun z hz => hLa_eq z hz
        refine DifferentiableOn.congr ?_ hEqRhs
        intro z hz
        have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
        exact ((((differentiableAt_riemannZeta hz1).mul
          (DirichletCharacter.differentiable_LFunction hχ₁ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₂ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₃ z)).differentiableWithinAt
      exact hdiff.analyticAt (hOpenGt1.mem_nhds h2mem)
    have hinvAn : AnalyticAt ℂ (fun z : ℂ => (z - 1)⁻¹) 2 :=
      (analyticAt_id.sub analyticAt_const).inv (by norm_num)
    have hAn2 : AnalyticAt ℂ (fun z : ℂ => lamC * (z - 1)⁻¹) 2 :=
      analyticAt_const.mul hinvAn
    change iteratedDeriv m ((LSeries (a ·)) - (fun z => lamC * (z - 1)⁻¹)) 2 = _
    rw [iteratedDeriv_sub (hAn1.contDiffAt.of_le le_top) (hAn2.contDiffAt.of_le le_top),
      hinv_deriv m]
  -- Each term in the Taylor series at β:
  let c : ℕ → ℂ := fun m => (m.factorial : ℂ)⁻¹ * ((β : ℂ) - 2) ^ m * iteratedDeriv m G 2
  have hTaylor' : HasSum c (G (β : ℂ)) :=
    hTaylor.congr_fun fun m => by simp [c, smul_eq_mul, mul_assoc]
  -- Split Taylor series at M: G β = (∑_{m < M} c m) + (∑'_{m} c (m + M))
  have hsplit : G (β : ℂ) = (∑ m ∈ Finset.range M, c m) + ∑' m : ℕ, c (m + M) :=
    hTaylor'.tsum_eq.symm.trans (hTaylor'.summable.sum_add_tsum_nat_add M).symm
  -- Real part of head sum:
  have hhead_re : ∀ m : ℕ, (c m).re =
      (((m.factorial : ℝ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re) - lam) *
        (2 - β) ^ m := by
    intro m
    dsimp only [c]
    rw [hderivG m]
    have hneg : ((β : ℂ) - 2) ^ m = (-1 : ℂ) ^ m * ((2 - β : ℝ) : ℂ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast; ring
    have hfact_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrew : (m.factorial : ℂ)⁻¹ * ((β : ℂ) - 2) ^ m *
        (iteratedDeriv m (LSeries (a ·)) 2 - lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ))) =
        ((m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2) - lamC) *
          ((2 - β : ℝ) : ℂ) ^ m := by
      rw [hneg]
      have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linear_combination -lamC * (m.factorial : ℂ) * ((2 - β : ℝ) : ℂ) ^ m * hsq
    rw [hrew, ← ofReal_pow, mul_re, ofReal_im, mul_zero, sub_zero, sub_re, ← ofReal_natCast,
      ← ofReal_inv, mul_re, ofReal_im, zero_mul, sub_zero, hlam_eq, ofReal_re, ofReal_re, ofReal_re]
  have hb_nonneg : ∀ m : ℕ, 0 ≤ ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re := by
    intro m
    have hlt2 : (1 : EReal) < ((2 : ℝ) : EReal) := by
      change ((1 : ℝ) : EReal) < ((2 : ℝ) : EReal)
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    have h := LSeries.iteratedDeriv_alternating ha_nonneg (x := (2 : ℝ))
      (lt_of_le_of_lt habs_le hlt2) m
    have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [h2c] at h
    exact (Complex.le_def.mp h).1
  have hb0_ge_one : 1 ≤ (LSeries (a ·) 2).re := by
    have hsum : Summable (LSeries.term (a ·) 2) := by
      have hz2 : 1 < (2 : ℂ).re := by norm_num
      exact ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul
          (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz2) (charToAF_LSeriesSummable χ₁ hz2))
          (charToAF_LSeriesSummable χ₂ hz2))
        (charToAF_LSeriesSummable χ₃ hz2)
    have hsum_re : Summable (fun n : ℕ => (LSeries.term (a ·) 2 n).re) :=
      Complex.reCLM.summable hsum
    rw [LSeries, Complex.re_tsum hsum]
    have h1 : (LSeries.term (a ·) 2 1).re = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero, ha1]; simp
    have hnn : ∀ n : ℕ, 0 ≤ (LSeries.term (a ·) 2 n).re := fun n =>
      (Complex.le_def.mp (LSeries.term_nonneg (ha_nonneg n) 2)).1
    have := hsum_re.le_tsum 1 (fun n _ => hnn n)
    linarith
  have hhead_ge : 1 - lam * ((2 - β) ^ M - 1) / (1 - β) ≤ (∑ m ∈ Finset.range M, c m).re := by
    rw [Complex.re_sum]
    simp_rw [hhead_re]
    -- Split sum of (b_m - lam) * (2 - β)^m
    have hsplit_sum : ∑ m ∈ Finset.range M,
        ((m.factorial : ℝ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re - lam) *
          (2 - β) ^ m =
        (∑ m ∈ Finset.range M, (m.factorial : ℝ)⁻¹ *
          ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re * (2 - β) ^ m) -
        lam * (∑ m ∈ Finset.range M, (2 - β) ^ m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit_sum]
    have hgeom : ∑ m ∈ Finset.range M, (2 - β) ^ m = ((2 - β) ^ M - 1) / (1 - β) := by
      have hne : (2 - β : ℝ) ≠ 1 := by linarith
      rw [geom_sum_eq hne]
      congr 1; ring
    rw [hgeom]
    have hfirst_ge : (if M = 0 then 0 else 1) ≤ ∑ m ∈ Finset.range M, (m.factorial : ℝ)⁻¹ *
        ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re * (2 - β) ^ m := by
      cases M with
      | zero => simp
      | succ M =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [Finset.sum_range_succ']
        have hrest : 0 ≤ ∑ k ∈ Finset.range M, ((k + 1).factorial : ℝ)⁻¹ *
            ((-1 : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) (LSeries (a ·)) 2).re * (2 - β) ^ (k + 1) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (hb_nonneg _))
            (pow_nonneg (by linarith) _)
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one,
          iteratedDeriv_zero]
        linarith
    cases M with
    | zero => omega
    | succ M =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hfirst_ge
      rw [← mul_div_assoc]; linarith
  -- Tail bound using Cauchy estimate on sphere 2 (3/2)
  have htail_le : ‖∑' m : ℕ, c (m + M)‖ ≤ 4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) := by
    have hcoeff : ∀ m : ℕ, ‖c m‖ ≤ (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
      intro m
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
        (by norm_num : (0 : ℝ) < 3 / 2) hGdiff.diffContOnCl hG_sphere
      have hβ2 : ‖(β : ℂ) - 2‖ ≤ 9 / 8 := by
        rw [show (β : ℂ) - 2 = ((β - 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      calc (m.factorial : ℝ)⁻¹ * ‖(β : ℂ) - 2‖ ^ m * ‖iteratedDeriv m G 2‖
          ≤ (m.factorial : ℝ)⁻¹ * (9 / 8 : ℝ) ^ m *
            ((m.factorial : ℝ) * ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) / (3 / 2 : ℝ) ^ m) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβ2 m) (by positivity))
                hcauchy (norm_nonneg _) (by positivity)
        _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
              have hdiv : (9 / 8 : ℝ) ^ m / (3 / 2 : ℝ) ^ m = (3 / 4 : ℝ) ^ m := by
                rw [← div_pow]; norm_num
              have hne : (m.factorial : ℝ) ≠ 0 := hfac_pos.ne'
              calc (m.factorial : ℝ)⁻¹ * (9 / 8 : ℝ) ^ m *
                    ((m.factorial : ℝ) * ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) / (3 / 2 : ℝ) ^ m)
                  = ((m.factorial : ℝ)⁻¹ * (m.factorial : ℝ)) *
                    ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) *
                    ((9 / 8 : ℝ) ^ m / (3 / 2 : ℝ) ^ m) := by ring
                _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
                    rw [inv_mul_cancel₀ hne, one_mul, hdiv]
    have hshift : Summable (fun m : ℕ => c (m + M)) := (summable_nat_add_iff M).mpr hTaylor'.summable
    have hgeom_sum : Summable (fun m : ℕ => (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ (m + M))) := by
      have h1 : Summable (fun m : ℕ => (3 / 4 : ℝ) ^ m) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 := (summable_nat_add_iff M).mpr h1
      exact h2.mul_left _
    calc ‖∑' m : ℕ, c (m + M)‖
        ≤ ∑' m : ℕ, ‖c (m + M)‖ := norm_tsum_le_tsum_norm hshift.norm
      _ ≤ ∑' m : ℕ, (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ (m + M)) :=
          hshift.norm.tsum_le_tsum (fun m => hcoeff (m + M)) hgeom_sum
      _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M * ∑' m : ℕ, (3 / 4 : ℝ) ^ m) := by
          simp_rw [pow_add, mul_comm ((3 / 4 : ℝ) ^ _ : ℝ) ((3 / 4 : ℝ) ^ M), ← mul_assoc, tsum_mul_left]
      _ = 4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  -- Combine head and tail with G β = Fβ - lam / (β - 1) = Fβ + lam / (1 - β)
  have hGβ_re : (G (β : ℂ)).re = Fβ + lam / (1 - β) := by
    have hβne : (β : ℂ) ≠ 1 := by exact_mod_cast hβu.ne
    rw [hG_ne (β : ℂ) hβne, sub_re, hlam_eq]
    have hdiv : ((lam : ℂ) / ((β : ℂ) - 1)).re = -(lam / (1 - β)) := by
      rw [show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_div, ofReal_re]
      have : β - 1 = -(1 - β) := by ring
      rw [this, div_neg]
    dsimp only [Fβ]; linarith
  have hre_split : (G (β : ℂ)).re = (∑ m ∈ Finset.range M, c m).re + (∑' m : ℕ, c (m + M)).re := by
    rw [hsplit, add_re]
  have htail_re : -(4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M)) ≤
      (∑' m : ℕ, c (m + M)).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_le)).1
    linarith
  have hcancel : lam * ((2 - β) ^ M - 1) / (1 - β) + lam / (1 - β) = lam * (2 - β) ^ M / (1 - β) := by
    have h1β : (1 - β : ℝ) ≠ 0 := by linarith
    field_simp; ring
  linarith

/-
Part 3: Jacobi Dirichlet Characters, Siegel's Theorem, and Dirichlet Hyperbola Limit
-/

/-- Existence of a quadratic nonresidue modulo an odd prime `p`. -/
lemma exists_legendreSym_eq_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ r : ℕ, legendreSym p (r : ℤ) = -1 ∧ Nat.Coprime r p := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hu0 : u ≠ 0 := by
    intro h; subst h; exact hu ⟨0, by simp⟩
  have hleg : legendreSym p (u.val : ℤ) = -1 := by
    have h1 : (legendreSym p (u.val : ℤ)) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa [ZMod.natCast_zmod_val] using hu
    exact h1
  have hcop : Nat.Coprime u.val p := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hu0
  exact ⟨u.val, hleg, hcop⟩

/-- The quadratic Dirichlet character `n ↦ (n | d)` modulo any odd `d ≥ 3`. -/
def jacobiChar (d : ℕ) (hd : 1 < d) : DirichletCharacter ℂ d where
  toFun x := (jacobiSym (x.val : ℤ) d : ℂ)
  map_one' := by
    have : Fact (1 < d) := ⟨hd⟩
    simp [ZMod.val_one, jacobiSym.one_left]
  map_mul' x y := by
    have : NeZero d := ⟨by omega⟩
    have hmod : (((x * y).val : ℤ)) % (d : ℤ) = ((x.val : ℤ) * (y.val : ℤ)) % (d : ℤ) := by
      rw [ZMod.val_mul]
      push_cast
      rw [Int.emod_emod]
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
    push_cast; rfl
  map_nonunit' x hx := by
    have : NeZero d := ⟨by omega⟩
    have hnc : Nat.gcd x.val d ≠ 1 := by
      intro h; exact hx ((ZMod.isUnit_iff_coprime x.val d).mpr h |> fun h' => by simpa [ZMod.natCast_zmod_val] using h')
    have hgcd : ((x.val : ℤ)).gcd d ≠ 1 := by
      rwa [Int.gcd_natCast_natCast]
    have h0 : jacobiSym (x.val : ℤ) d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr hgcd
    rw [h0, Int.cast_zero]

lemma jacobiChar_apply_nat (d : ℕ) (hd : 1 < d) (n : ℕ) :
    jacobiChar d hd (n : ZMod d) = (jacobiSym (n : ℤ) d : ℂ) := by
  have : NeZero d := ⟨by omega⟩
  change (jacobiSym ((n : ZMod d).val : ℤ) d : ℂ) = _
  have hmod : ((n % d : ℕ) : ℤ) = (n : ℤ) % (d : ℤ) := by omega
  rw [ZMod.val_natCast, hmod, ← jacobiSym.mod_left]

lemma jacobiChar_sq_eq_one (d : ℕ) (hd : 1 < d) : jacobiChar d hd ^ 2 = 1 := by
  have : NeZero d := ⟨by omega⟩
  ext x
  rw [MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0), MulChar.one_apply x.isUnit]
  have hcop : Nat.Coprime (x : ZMod d).val d := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact x.isUnit
  have hsq : jacobiSym ((x : ZMod d).val : ℤ) d ^ 2 = 1 :=
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop)
  change ((jacobiSym ((x : ZMod d).val : ℤ) d : ℂ) ^ 2) = 1
  exact_mod_cast hsq

/-- If `d₂` is odd squarefree with `q₁ < d₂`, then for any character `χ₁` mod `q₁`,
the product `changeLevel χ₁ * changeLevel (jacobiChar d₂)` mod `q₁ * d₂` is nontrivial. -/
lemma jacobiChar_prod_ne_one {q₁ d₂ : ℕ} [NeZero q₁] (hd₂_sf : Squarefree d₂)
    (hd₂_odd : Odd d₂) (hd₂_gt : q₁ < d₂) (χ₁ : DirichletCharacter ℂ q₁) :
    let hd₂ : 1 < d₂ := by have := NeZero.pos q₁; omega
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) (jacobiChar d₂ hd₂) ≠ 1 := by
  intro hd₂ hEq
  have hq₁pos : 0 < q₁ := NeZero.pos q₁
  have hd₂pos : 0 < d₂ := by omega
  have hndvd : ¬ d₂ ∣ q₁ := fun h => by have := Nat.le_of_dvd hq₁pos h; omega
  -- Find a prime p ∣ d₂ with p ∤ q₁
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ d₂ ∧ ¬ p ∣ q₁ := by
    by_contra hall
    push Not at hall
    have hprod : d₂ = ∏ p ∈ d₂.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd₂_sf).symm
    have hdvd : d₂ ∣ q₁ := by
      rw [hprod]
      refine Finset.prod_primes_dvd q₁ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)) ?_
      intro p hp
      exact hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact hndvd hdvd
  obtain ⟨p, hp, hpd₂, hnpq₁⟩ := hex_p
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; obtain ⟨k, hk⟩ := hpd₂; obtain ⟨m, hm⟩ := hd₂_odd; omega
  obtain ⟨d', hd'⟩ := hpd₂
  have hnpd' : ¬ p ∣ d' := by
    intro h
    have hsq : p * p ∣ d₂ := by rw [hd']; exact mul_dvd_mul_left p h
    exact hp.not_isUnit (hd₂_sf p hsq)
  have hcop_rest : Nat.Coprime p (q₁ * d') :=
    (hp.coprime_iff_not_dvd.mpr hnpq₁).mul_right (hp.coprime_iff_not_dvd.mpr hnpd')
  obtain ⟨r, hleg, hrcop⟩ := exists_legendreSym_eq_neg_one p hp2
  let crt := Nat.chineseRemainder hcop_rest r 1
  set m : ℕ := crt.1
  have hm_p : m ≡ r [MOD p] := crt.2.1
  have hm_rest : m ≡ 1 [MOD q₁ * d'] := crt.2.2
  have hm_q1 : m ≡ 1 [MOD q₁] := hm_rest.of_dvd (dvd_mul_right q₁ d')
  have hm_d' : m ≡ 1 [MOD d'] := hm_rest.of_dvd (dvd_mul_left d' q₁)
  have hm_cop_p : Nat.Coprime m p := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq hm_p]; exact hrcop
  have hm_cop_rest : Nat.Coprime m (q₁ * d') := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq hm_rest]; simp
  have hm_cop_all : Nat.Coprime m (q₁ * d₂) := by
    rw [hd', show q₁ * (p * d') = p * (q₁ * d') by ring]
    exact hm_cop_p.mul_right hm_cop_rest
  have hunit : IsUnit ((m : ℕ) : ZMod (q₁ * d₂)) :=
    (ZMod.isUnit_iff_coprime m (q₁ * d₂)).mpr hm_cop_all
  have heval := congrFun (congrArg DFunLike.coe hEq) ((m : ℕ) : ZMod (q₁ * d₂))
  have hmeq : ((m : ℕ) : ZMod (q₁ * d₂)) = (hunit.unit : ZMod (q₁ * d₂)) := hunit.unit_spec.symm
  rw [MulChar.mul_apply, MulChar.one_apply hunit, hmeq,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ d₂) hunit.unit,
    DirichletCharacter.changeLevel_eq_cast_of_dvd (jacobiChar d₂ hd₂) (dvd_mul_left d₂ q₁) hunit.unit,
    ← hmeq] at heval
  have hcast1 : (ZMod.cast (m : ZMod (q₁ * d₂)) : ZMod q₁) = (1 : ZMod q₁) := by
    rw [ZMod.cast_natCast (dvd_mul_right q₁ d₂), ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hm_q1
  have hcast2 : (ZMod.cast (m : ZMod (q₁ * d₂)) : ZMod d₂) = (m : ZMod d₂) :=
    ZMod.cast_natCast (dvd_mul_left d₂ q₁) m
  rw [hcast1, hcast2, map_one, one_mul, jacobiChar_apply_nat] at heval
  have hjac : jacobiSym (m : ℤ) d₂ = -1 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hd'ne : d' ≠ 0 := by intro h; rw [h, mul_zero] at hd'; omega
    have : NeZero d' := ⟨hd'ne⟩
    rw [hd', jacobiSym.mul_right]
    have hjp : jacobiSym (m : ℤ) p = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      have hmod : ((m : ℤ) % (p : ℤ)) = ((r : ℤ) % (p : ℤ)) := by
        exact_mod_cast hm_p
      rw [legendreSym.mod, hmod, ← legendreSym.mod, hleg]
    have hjd' : jacobiSym (m : ℤ) d' = 1 := by
      have hmod : ((m : ℤ) % (d' : ℤ)) = ((1 : ℤ) % (d' : ℤ)) := by
        exact_mod_cast hm_d'
      rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
    rw [hjp, hjd']; ring
  rw [hjac] at heval
  norm_num at heval

lemma jacobiChar_ne_one {d : ℕ} (hd_sf : Squarefree d) (hd_odd : Odd d) (hd_gt : 1 < d) :
    jacobiChar d hd_gt ≠ 1 := by
  have h := jacobiChar_prod_ne_one (q₁ := 1) hd_sf hd_odd hd_gt (1 : DirichletCharacter ℂ 1)
  intro heq
  apply h
  simp [heq]


/-
Part 4: Siegel Lower Bound for All Primitive Real Quadratic Characters and Real Zero Exclusion
-/

/-- If `χ₁` is real quadratic mod `q₁` and `χ₂` is primitive mod `d₂` with `q₁ < d₂`,
then the lifted product mod `q₁ * d₂` is nontrivial. -/
lemma primitive_prod_ne_one {q₁ d₂ : ℕ} [NeZero q₁] [NeZero d₂]
    (χ₁ : DirichletCharacter ℂ q₁) (hχ₁₂ : χ₁ ^ 2 = 1)
    (χ₂ : DirichletCharacter ℂ d₂) (hprim₂ : χ₂.IsPrimitive)
    (hlt : q₁ < d₂) :
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂ ≠ 1 := by
  have : NeZero (q₁ * d₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
  intro heq
  set L₁ : DirichletCharacter ℂ (q₁ * d₂) :=
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁
  set L₂ : DirichletCharacter ℂ (q₁ * d₂) :=
    DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
  have hL1_sq : L₁ * L₁ = 1 := by
    dsimp only [L₁]
    rw [← sq, ← map_pow, hχ₁₂, map_one]
  have hL2_eq : L₂ = L₁ := by
    calc L₂ = 1 * L₂ := (one_mul _).symm
      _ = (L₁ * L₁) * L₂ := by rw [hL1_sq]
      _ = L₁ * (L₁ * L₂) := mul_assoc _ _ _
      _ = L₁ * 1 := by rw [heq]
      _ = L₁ := mul_one _
  have hc₂ : L₂.conductor = d₂ := by
    rw [DirichletCharacter.conductor_changeLevel χ₂ (dvd_mul_left d₂ q₁),
      (DirichletCharacter.isPrimitive_def χ₂).mp hprim₂]
  have hc₁ : L₁.conductor = χ₁.conductor :=
    DirichletCharacter.conductor_changeLevel χ₁ (dvd_mul_right q₁ d₂)
  have hdvd : d₂ ∣ q₁ := by
    rw [← hc₂, hL2_eq, hc₁]
    exact χ₁.conductor_dvd_level
  have hle : d₂ ≤ q₁ := Nat.le_of_dvd (NeZero.pos q₁) hdvd
  omega

/-- There are finitely many real quadratic Dirichlet characters at any positive modulus `d`. -/
lemma finite_quad_chars (d : ℕ) [NeZero d] :
    Finite {χ : DirichletCharacter ℂ d // χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1} := by
  classical
  let f : {χ : DirichletCharacter ℂ d // χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1} →
      (ZMod d → Fin 3) :=
    fun χ k => if χ.1 k = 0 then 0 else if χ.1 k = 1 then 1 else 2
  refine Finite.of_injective f ?_
  intro a b hab
  apply Subtype.ext
  ext x
  have hfk := congrFun hab (x : ZMod d)
  dsimp only [f] at hfk
  have ha := real_char_im_eq_zero a.2.2.2 (x : ZMod d)
  have hb := real_char_im_eq_zero b.2.2.2 (x : ZMod d)
  have ha' : a.1 (x : ZMod d) = 0 ∨ a.1 (x : ZMod d) = 1 ∨ a.1 (x : ZMod d) = -1 := by
    rcases ha.2 with h | h | h
    · left; exact Complex.ext h ha.1
    · right; left; exact Complex.ext h ha.1
    · right; right; exact Complex.ext (by simpa using h) (by simpa using ha.1)
  have hb' : b.1 (x : ZMod d) = 0 ∨ b.1 (x : ZMod d) = 1 ∨ b.1 (x : ZMod d) = -1 := by
    rcases hb.2 with h | h | h
    · left; exact Complex.ext h hb.1
    · right; left; exact Complex.ext h hb.1
    · right; right; exact Complex.ext (by simpa using h) (by simpa using hb.1)
  have hneg0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hneg1 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;>
    simp [ha', hb', hneg0, hneg1] at hfk ⊢

set_option maxHeartbeats 600000 in
/-- Siegel lower bound `C * d^(-ε) ≤ L(1, χ)` for all primitive real quadratic characters mod `d > 1`. -/
theorem siegel_all_primitive (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) [NeZero d], 1 < d →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
          C * (d : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction χ 1).re := by
  classical
  obtain ⟨C₁, hC₁ge, hEst⟩ := estermann_ineq
  set η : ℝ := min (1 / 8) (ε / 16)
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  have hηle8 : η ≤ 1 / 8 := min_le_left _ _
  have hηle16 : η ≤ ε / 16 := min_le_right _ _
  have hAnchor : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
      χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ 1 - η ≤ β ∧ β < 1 ∧
      ∀ (d₂ : ℕ) [NeZero d₂], q₁ < d₂ →
        ∀ χ₂ : DirichletCharacter ℂ d₂, χ₂.IsPrimitive → χ₂ ≠ 1 → χ₂ ^ 2 = 1 →
          letI : NeZero (q₁ * d₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
          let χ₃ : DirichletCharacter ℂ (q₁ * d₂) :=
            DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
            DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
          (riemannZeta (β : ℂ) * DirichletCharacter.LFunction χ₁ (β : ℂ) *
            DirichletCharacter.LFunction χ₂ (β : ℂ) *
            DirichletCharacter.LFunction χ₃ (β : ℂ)).re ≤ 0 := by
    by_cases hex : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
        χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ 1 - η ≤ β ∧ β < 1 ∧
        DirichletCharacter.LFunction χ₁ (β : ℂ) = 0
    · obtain ⟨q₁, hnz, χ₁, β, hχ₁, hχ₁₂, hβl, hβu, hzero⟩ := hex
      refine ⟨q₁, hnz, χ₁, β, hχ₁, hχ₁₂, hβl, hβu, fun d₂ _ _ χ₂ _ _ _ => ?_⟩
      simp [hzero]
    · push Not at hex
      set t₀ : ℝ := 1 - η
      have hall_pos : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
          χ ≠ 1 → χ ^ 2 = 1 → 0 < (DirichletCharacter.LFunction χ (t₀ : ℂ)).re := by
        intro q _ χ hχ hχ2
        have hpos1 : 0 < (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).re :=
          LFunction_re_pos_of_one_le hχ hχ2 le_rfl
        have hne : ∀ t ∈ Set.Icc t₀ 1, (DirichletCharacter.LFunction χ (t : ℂ)).re ≠ 0 := by
          intro t ht hzero
          have him : (DirichletCharacter.LFunction χ (t : ℂ)).im = 0 :=
            LFunction_im_eq_zero_of_real hχ hχ2 (by dsimp only [t₀] at ht; linarith [ht.1])
          have h0 : DirichletCharacter.LFunction χ (t : ℂ) = 0 := Complex.ext hzero him
          rcases lt_or_eq_of_le ht.2 with hlt | rfl
          · exact hex q inferInstance χ t hχ hχ2 ht.1 hlt h0
          · exact absurd hzero hpos1.ne'
        by_contra hle
        push Not at hle
        have hlt : (DirichletCharacter.LFunction χ (t₀ : ℂ)).re < 0 :=
          lt_of_le_of_ne hle (hne t₀ ⟨le_rfl, by dsimp only [t₀]; linarith⟩)
        let g : ℝ → ℝ := fun t => (DirichletCharacter.LFunction χ (t : ℂ)).re
        have hcont : Continuous g :=
          Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
        obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by dsimp only [t₀]; linarith : t₀ ≤ 1)
          hcont.continuousOn ⟨hlt.le, hpos1.le⟩
        exact hne t ht hgt
      have h3sf : Squarefree 3 := (Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree
      have h3odd : Odd 3 := ⟨1, rfl⟩
      have h3gt : 1 < 3 := by omega
      have hχ1 : jacobiChar 3 h3gt ≠ 1 := jacobiChar_ne_one h3sf h3odd h3gt
      have hχ12 : jacobiChar 3 h3gt ^ 2 = 1 := jacobiChar_sq_eq_one 3 h3gt
      refine ⟨3, inferInstance, jacobiChar 3 h3gt, t₀, hχ1, hχ12, le_rfl, by dsimp only [t₀]; linarith, ?_⟩
      intro d₂ _ hgt χ₂ hprim₂ hχ2 hχ22
      have : NeZero (3 * d₂) := ⟨by omega⟩
      dsimp only
      let χ₃ : DirichletCharacter ℂ (3 * d₂) :=
        DirichletCharacter.changeLevel (dvd_mul_right 3 d₂) (jacobiChar 3 h3gt) *
        DirichletCharacter.changeLevel (dvd_mul_left d₂ 3) χ₂
      have hχ3 : χ₃ ≠ 1 := primitive_prod_ne_one (jacobiChar 3 h3gt) hχ12 χ₂ hprim₂ hgt
      have hχ32 : χ₃ ^ 2 = 1 := by
        dsimp only [χ₃]
        rw [mul_pow, ← map_pow, ← map_pow, hχ12, hχ22, map_one, map_one, one_mul]
      have ⟨hzim, hzre⟩ := riemannZeta_neg_of_Ioo (x := t₀) (by dsimp only [t₀]; linarith) (by dsimp only [t₀]; linarith)
      have hi1 := LFunction_im_eq_zero_of_real hχ1 hχ12 (x := t₀) (by dsimp only [t₀]; linarith)
      have hi2 := LFunction_im_eq_zero_of_real hχ2 hχ22 (x := t₀) (by dsimp only [t₀]; linarith)
      have hi3 := LFunction_im_eq_zero_of_real hχ3 hχ32 (x := t₀) (by dsimp only [t₀]; linarith)
      have hr1 := hall_pos (jacobiChar 3 h3gt) hχ1 hχ12
      have hr2 := hall_pos χ₂ hχ2 hχ22
      have hr3 := hall_pos χ₃ hχ3 hχ32
      have hre_prod : (riemannZeta (t₀ : ℂ) *
          DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ) *
          DirichletCharacter.LFunction χ₂ (t₀ : ℂ) *
          DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re =
          (riemannZeta (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₂ (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re := by
        simp [Complex.mul_re, Complex.mul_im, hzim, hi1, hi2, hi3]
      change (riemannZeta (t₀ : ℂ) * DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ) *
        DirichletCharacter.LFunction χ₂ (t₀ : ℂ) *
        DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re ≤ 0
      rw [hre_prod]
      have hpos123 : 0 < (DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₂ (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re := by positivity
      nlinarith
  obtain ⟨q₁, hnz₁, χ₁, β, hχ₁, hχ₁₂, hβl, hβu, hFneg⟩ := hAnchor
  have hL1pos : 0 < (DirichletCharacter.LFunction χ₁ 1).re := by
    simpa using LFunction_re_pos_of_one_le hχ₁ hχ₁₂ (x := 1) le_rfl
  let K_exp : ℝ := Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * (3 + 2 / ε) * (q₁ : ℝ) ^ ε *
    (DirichletCharacter.LFunction χ₁ 1).re
  have hKpos : 0 < K_exp := by
    have hq1pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₁)
    positivity
  let c_big : ℝ := (1 - β) / (2 * K_exp)
  have hcbig_pos : 0 < c_big := div_pos (by linarith) (by positivity)
  have hbig : ∀ (d₂ : ℕ) [NeZero d₂], q₁ < d₂ →
      ∀ χ₂ : DirichletCharacter ℂ d₂, χ₂.IsPrimitive → χ₂ ≠ 1 → χ₂ ^ 2 = 1 →
        c_big * (d₂ : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction χ₂ 1).re := by
    intro d₂ _ hgt χ₂ hprim₂ hχ₂ hχ₂₂
    have : NeZero (q₁ * d₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
    let χ₃ : DirichletCharacter ℂ (q₁ * d₂) :=
      DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
    have hχ₃ : χ₃ ≠ 1 := primitive_prod_ne_one χ₁ hχ₁₂ χ₂ hprim₂ hgt
    have hχ₃₂ : χ₃ ^ 2 = 1 := by
      dsimp only [χ₃]
      rw [mul_pow, ← map_pow, ← map_pow, hχ₁₂, hχ₂₂, map_one, map_one, one_mul]
    set Q : ℝ := (q₁ * d₂ : ℝ)
    have hQge1 : 1 ≤ Q := by
      have h1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast NeZero.pos q₁
      have h2 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast NeZero.pos d₂
      dsimp only [Q]; nlinarith
    have hA_ge : (1 : ℝ) ≤ 8 * C₁ * Q ^ 2 := by nlinarith
    have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      linarith
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith
    set R : ℝ := Real.log (8 * C₁ * Q ^ 2) / Real.log (4 / 3 : ℝ)
    have hRnn : 0 ≤ R := div_nonneg (Real.log_nonneg hA_ge) hlog43_pos.le
    set M : ℕ := Nat.ceil R + 1
    have hM1 : 1 ≤ M := by omega
    have hMge : R ≤ (M : ℝ) := by
      have := Nat.le_ceil R
      dsimp only [M]; push_cast; linarith
    have hMle : (M : ℝ) ≤ R + 2 := by
      have hlt : (Nat.ceil R : ℝ) < R + 1 := Nat.ceil_lt_add_one hRnn
      dsimp only [M]; push_cast; linarith
    have htail : 4 * C₁ * Q ^ 2 * ((3 / 4 : ℝ) ^ M) ≤ 1 / 2 := by
      have hpow : (8 * C₁ * Q ^ 2) ≤ (4 / 3 : ℝ) ^ M := by
        rw [← Real.rpow_natCast (4 / 3 : ℝ) M]
        have h1 : Real.log (8 * C₁ * Q ^ 2) ≤ (M : ℝ) * Real.log (4 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_right hMge hlog43_pos.le
          rwa [div_mul_cancel₀ _ hlog43_pos.ne'] at this
        have h2 : Real.exp (Real.log (8 * C₁ * Q ^ 2)) ≤ Real.exp ((M : ℝ) * Real.log (4 / 3 : ℝ)) :=
          Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by linarith)] at h2
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
        simpa [mul_comm] using h2
      have hinv : (3 / 4 : ℝ) ^ M = ((4 / 3 : ℝ) ^ M)⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv, mul_inv_le_iff₀ (by positivity)]
      linarith
    have hEstM := hEst χ₁ χ₂ hχ₁ hχ₂ hχ₁₂ hχ₂₂ hχ₃ β (by linarith) hβu M hM1
    have hF0 := hFneg d₂ hgt χ₂ hprim₂ hχ₂ hχ₂₂
    have hhalf : (1 / 2 : ℝ) ≤
        (DirichletCharacter.LFunction χ₁ 1 * DirichletCharacter.LFunction χ₂ 1 *
          DirichletCharacter.LFunction χ₃ 1).re * ((2 - β) ^ M) / (1 - β) := by
      dsimp only [Q] at htail
      linarith
    have hi1 : (DirichletCharacter.LFunction χ₁ 1).im = 0 := by
      simpa using LFunction_im_eq_zero_of_real hχ₁ hχ₁₂ one_pos
    have hi2 : (DirichletCharacter.LFunction χ₂ 1).im = 0 := by
      simpa using LFunction_im_eq_zero_of_real hχ₂ hχ₂₂ one_pos
    have hi3 : (DirichletCharacter.LFunction χ₃ 1).im = 0 := by
      simpa using LFunction_im_eq_zero_of_real hχ₃ hχ₃₂ one_pos
    have hlam_re : (DirichletCharacter.LFunction χ₁ 1 * DirichletCharacter.LFunction χ₂ 1 *
        DirichletCharacter.LFunction χ₃ 1).re =
        (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
        (DirichletCharacter.LFunction χ₃ 1).re := by
      simp [Complex.mul_re, Complex.mul_im, hi1, hi2, hi3]
    rw [hlam_re] at hhalf
    have hL3le : (DirichletCharacter.LFunction χ₃ 1).re ≤ (3 + 2 / ε) * Q ^ (ε / 2) := by
      have h1 : (DirichletCharacter.LFunction χ₃ 1).re ≤ 3 + Real.log Q := by
        have hnorm := norm_LFunction_one_le χ₃ hχ₃
        push_cast at hnorm
        exact (Complex.re_le_norm _).trans hnorm
      have hlogQ : Real.log Q ≤ (2 / ε) * Q ^ (ε / 2) := by
        have hQpos : 0 < Q := by linarith
        have hstep := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hQpos (ε / 2))
        rw [Real.log_rpow hQpos] at hstep
        have h2 : (ε / 2) * Real.log Q ≤ Q ^ (ε / 2) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / ε)
        have hcancel : (2 / ε) * ((ε / 2) * Real.log Q) = Real.log Q := by field_simp
        linarith
      have hQpow_ge1 : 1 ≤ Q ^ (ε / 2) := Real.one_le_rpow hQge1 (by positivity)
      nlinarith
    have hpowM : (2 - β) ^ M ≤ Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * Q ^ (ε / 2) := by
      have h2β : 2 - β ≤ Real.exp η := by
        have := Real.add_one_le_exp η
        linarith
      have h1 : (2 - β) ^ M ≤ Real.exp (η * (M : ℝ)) := by
        calc (2 - β) ^ M ≤ (Real.exp η) ^ M := pow_le_pow_left₀ (by linarith) h2β M
          _ = Real.exp ((M : ℝ) * η) := (Real.exp_nat_mul η M).symm
          _ = Real.exp (η * (M : ℝ)) := by ring_nf
      have h2 : η * (M : ℝ) ≤ 2 * η + 4 * η * Real.log (8 * C₁ * Q ^ 2) := by
        have hRle : R ≤ 4 * Real.log (8 * C₁ * Q ^ 2) := by
          dsimp only [R]
          rw [div_le_iff₀ hlog43_pos]
          have hln : 0 ≤ Real.log (8 * C₁ * Q ^ 2) := Real.log_nonneg hA_ge
          nlinarith
        nlinarith
      have h3 : Real.exp (η * (M : ℝ)) ≤ Real.exp (2 * η) * (8 * C₁ * Q ^ 2) ^ (4 * η) := by
        calc Real.exp (η * (M : ℝ))
            ≤ Real.exp (2 * η + 4 * η * Real.log (8 * C₁ * Q ^ 2)) := Real.exp_le_exp.mpr h2
          _ = Real.exp (2 * η) * Real.exp (Real.log (8 * C₁ * Q ^ 2) * (4 * η)) := by
              rw [Real.exp_add]; ring_nf
          _ = Real.exp (2 * η) * (8 * C₁ * Q ^ 2) ^ (4 * η) := by
              rw [Real.rpow_def_of_pos (by linarith)]
      have h4 : (8 * C₁ * Q ^ 2) ^ (4 * η) ≤ (8 * C₁) ^ (4 * η) * Q ^ (ε / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show Q ^ 2 = Q ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hQge1 (by linarith)
      calc (2 - β) ^ M ≤ Real.exp (η * (M : ℝ)) := h1
        _ ≤ Real.exp (2 * η) * (8 * C₁ * Q ^ 2) ^ (4 * η) := h3
        _ ≤ Real.exp (2 * η) * ((8 * C₁) ^ (4 * η) * Q ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * Q ^ (ε / 2) := by ring
    have hL2pos : 0 < (DirichletCharacter.LFunction χ₂ 1).re := by
      simpa using LFunction_re_pos_of_one_le hχ₂ hχ₂₂ (x := 1) le_rfl
    have hL3pos : 0 < (DirichletCharacter.LFunction χ₃ 1).re := by
      simpa using LFunction_re_pos_of_one_le hχ₃ hχ₃₂ (x := 1) le_rfl
    have hQpow : Q ^ (ε / 2) * Q ^ (ε / 2) = (q₁ : ℝ) ^ ε * (d₂ : ℝ) ^ ε := by
      rw [← Real.rpow_add (by linarith), show ε / 2 + ε / 2 = ε by ring]
      dsimp only [Q]
      exact Real.mul_rpow (by positivity) (by positivity)
    have hprod_le : (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
        (DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M ≤
        (DirichletCharacter.LFunction χ₂ 1).re * K_exp * (d₂ : ℝ) ^ ε := by
      have hmul := mul_le_mul hL3le hpowM (pow_nonneg (by linarith) M) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (mul_pos hL1pos hL2pos).le
      calc (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
            (DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M
          = ((DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re) *
            ((DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M) := by ring
        _ ≤ ((DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re) *
            (((3 + 2 / ε) * Q ^ (ε / 2)) * (Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * Q ^ (ε / 2))) := hmul2
        _ = (DirichletCharacter.LFunction χ₂ 1).re *
            (Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * (3 + 2 / ε) *
              (DirichletCharacter.LFunction χ₁ 1).re) * (Q ^ (ε / 2) * Q ^ (ε / 2)) := by ring
        _ = (DirichletCharacter.LFunction χ₂ 1).re * K_exp * (d₂ : ℝ) ^ ε := by
            rw [hQpow]; dsimp only [K_exp]; ring
    have h1β : 0 < 1 - β := by linarith
    have hhalf' : (1 - β) / 2 ≤ (DirichletCharacter.LFunction χ₂ 1).re * K_exp * (d₂ : ℝ) ^ ε := by
      have hstep : (1 - β) / 2 ≤ (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
          (DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M := by
        rw [le_div_iff₀ h1β] at hhalf; linarith
      exact hstep.trans hprod_le
    rw [Real.rpow_neg (by positivity)]
    have hd2pow := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos d₂) : (0 : ℝ) < d₂) ε
    dsimp only [c_big]
    rw [mul_inv_le_iff₀ hd2pow, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K_exp)]
    linarith
  let SmallDom := Σ d : {n : ℕ // 2 ≤ n ∧ n ≤ q₁},
    {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1}
  have : Finite {n : ℕ // 2 ≤ n ∧ n ≤ q₁} := (Set.finite_Icc 2 q₁).to_subtype
  have : ∀ d : {n : ℕ // 2 ≤ n ∧ n ≤ q₁},
      Finite {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1} := fun d => by
    have : NeZero d.1 := ⟨by have := d.2.1; omega⟩
    exact finite_quad_chars d.1
  have : Finite SmallDom := inferInstance
  let valFn : SmallDom → ℝ := fun p =>
    letI : NeZero p.1.1 := ⟨by have := p.1.2.1; omega⟩
    (DirichletCharacter.LFunction p.2.1 1).re * (p.1.1 : ℝ) ^ ε
  let vals : Finset ℝ := insert c_big (Set.finite_range valFn).toFinset
  have hvals_ne : vals.Nonempty := Finset.insert_nonempty _ _
  let C : ℝ := vals.min' hvals_ne
  have hCpos : 0 < C := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact hcbig_pos
    · rw [Set.Finite.mem_toFinset, Set.mem_range] at hv
      obtain ⟨p, rfl⟩ := hv
      have : NeZero p.1.1 := ⟨by have := p.1.2.1; omega⟩
      have hpos : 0 < (DirichletCharacter.LFunction p.2.1 1).re := by
        simpa using LFunction_re_pos_of_one_le p.2.2.2.1 p.2.2.2.2 (x := 1) le_rfl
      have hdpos : (0 : ℝ) < (p.1.1 : ℝ) ^ ε := by
        have : (0 : ℝ) < (p.1.1 : ℝ) := Nat.cast_pos.mpr (NeZero.pos p.1.1)
        positivity
      exact mul_pos hpos hdpos
  refine ⟨C, hCpos, fun d _ hd1 χ hprim hne hsq => ?_⟩
  by_cases hle : d ≤ q₁
  · let p : SmallDom := ⟨⟨d, by omega, hle⟩, ⟨χ, hprim, hne, hsq⟩⟩
    have hmem_vals : valFn p ∈ vals := by
      apply Finset.mem_insert_of_mem
      rw [Set.Finite.mem_toFinset]
      exact ⟨p, rfl⟩
    have hCle : C ≤ (DirichletCharacter.LFunction χ 1).re * (d : ℝ) ^ ε := by
      simpa [valFn, p] using Finset.min'_le vals (valFn p) hmem_vals
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    rw [Real.rpow_neg hdpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hdpos _)]
    exact hCle
  · have hCle : C ≤ c_big := Finset.min'_le vals c_big (Finset.mem_insert_self _ _)
    exact (mul_le_mul_of_nonneg_right hCle (by positivity)).trans
      (hbig d (by omega) χ hprim hne hsq)

/-- Telescoping bound `(t + 1)^(-(σ + 1)) ≤ 2 * (t^(-σ) - (t + 1)^(-σ))` for `σ ≥ 1/2`, `t > 0`. -/
lemma rpow_neg_succ_le_two_mul_sub {σ t : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ) (ht : 0 < t) :
    (t + 1) ^ (-(σ + 1)) ≤ 2 * (t ^ (-σ) - (t + 1) ^ (-σ)) := by
  have hg_deriv : ∀ u ∈ Set.Icc t (t + 1),
      HasDerivAt (fun x : ℝ => x ^ (-σ)) ((-σ) * u ^ (-σ - 1)) u := fun u hu =>
    Real.hasDerivAt_rpow_const (p := -σ) (x := u) (Or.inl (by linarith [hu.1]))
  have hg_cont : ContinuousOn (fun u : ℝ => u ^ (-σ)) (Set.Icc t (t + 1)) :=
    fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (-σ))
    (fun u => (-σ) * u ^ (-σ - 1)) (by linarith : t < t + 1) hg_cont
    (fun u hu => hg_deriv u (Set.Ioo_subset_Icc_self hu))
  have hdiv : ((t + 1) ^ (-σ) - t ^ (-σ)) / ((t + 1) - t) = (t + 1) ^ (-σ) - t ^ (-σ) := by ring
  rw [hdiv] at hslope
  have heq : t ^ (-σ) - (t + 1) ^ (-σ) = σ * c ^ (-(σ + 1)) := by
    have hexp : (-σ - 1 : ℝ) = -(σ + 1) := by ring
    rw [hexp] at hslope
    linarith
  have hcle : (t + 1) ^ (-(σ + 1)) ≤ c ^ (-(σ + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [hc.1]) hc.2.le (by linarith)
  rw [heq]
  have hpos : 0 ≤ (t + 1) ^ (-(σ + 1)) := Real.rpow_nonneg (by linarith) _
  have h1 : (t + 1) ^ (-(σ + 1)) ≤ 2 * σ * (t + 1) ^ (-(σ + 1)) := by nlinarith
  have h2 : 2 * σ * (t + 1) ^ (-(σ + 1)) ≤ 2 * σ * c ^ (-(σ + 1)) :=
    mul_le_mul_of_nonneg_left hcle (by linarith)
  linarith

/-- Telescoping series `∑' n, ((n + q)^(-σ) - (n + q + 1)^(-σ)) = q^(-σ)`. -/
lemma hasSum_rpow_neg_sub {σ : ℝ} (hσ : 0 < σ) (q : ℕ) [NeZero q] :
    HasSum (fun n : ℕ => ((n + q : ℝ) ^ (-σ)) - ((n + q + 1 : ℝ) ^ (-σ))) ((q : ℝ) ^ (-σ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (((n + q : ℝ) ^ (-σ)) - ((n + q + 1 : ℝ) ^ (-σ))) =
        (q : ℝ) ^ (-σ) - ((N + q : ℝ) ^ (-σ)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hpart]
    have hlim : Tendsto (fun N : ℕ => ((N + q : ℝ) ^ (-σ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) + (q : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop hσ).comp h1
    simpa using tendsto_const_nhds.sub hlim
  · intro n
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith) (by linarith))

/-- Sharp Abel-summation bound on `‖LFunction χ s‖` for `1/2 ≤ s.re`. -/
lemma norm_LFunction_le_of_re_ge_half_sharp {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤
      (q : ℝ) ^ (max (1 - s.re) 0) * (2 + Real.log (q : ℝ) + 2 * ‖s‖) := by
  have hqpos : 0 < q := NeZero.pos q
  have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
  have hqpos_r : (0 : ℝ) < (q : ℝ) := by linarith
  set α : ℝ := max (1 - s.re) 0
  have hα_nn : 0 ≤ α := le_max_right _ _
  have hα_ge : 1 - s.re ≤ α := le_max_left _ _
  rw [LFunction_eq_abel_tsum χ hχ (by linarith)]
  let f : ℕ → ℂ := fun n => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
    (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))
  have hf_bound : ∀ n : ℕ, ‖f n‖ ≤ (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
    intro n
    dsimp only [f]
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n s (by linarith)
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), χ k‖ *
          ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
        ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by ring
  have hf_sum : Summable f :=
    Summable.of_norm_bounded
      ((summable_nat_add_one_rpow_neg (by linarith : 1 < s.re + 1)).mul_left ((q : ℝ) * ‖s‖))
      hf_bound
  rw [← hf_sum.sum_add_tsum_nat_add q]
  have hhead : ∑ n ∈ Finset.range q, f n =
      (∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-s))) -
        (∑ k ∈ Finset.Icc 1 q, χ k) * (((q + 1 : ℕ) : ℂ) ^ (-s)) :=
    abel_partial_sum χ s q
  have hhead_norm : ‖∑ n ∈ Finset.range q, f n‖ ≤ (q : ℝ) ^ α * (1 + Real.log (q : ℝ)) + (q : ℝ) ^ α := by
    rw [hhead]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-s))‖
          ≤ ∑ k ∈ Finset.Icc 1 q, ‖χ k * ((k : ℂ) ^ (-s))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 q, (q : ℝ) ^ α * ((k : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkq : k ≤ q := (Finset.mem_Icc.mp hk).2
            have hkpos : 0 < k := by omega
            have hkpos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
            have hkge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hkq_r : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
            rw [norm_mul, Complex.norm_natCast_cpow_of_pos hkpos, neg_re]
            have hstep1 : ‖χ k‖ * (k : ℝ) ^ (-s.re) ≤ (k : ℝ) ^ (-s.re) :=
              mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
            have hsplit : (k : ℝ) ^ (-s.re) = (k : ℝ) ^ (1 - s.re) * ((k : ℝ)⁻¹) := by
              rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hkpos_r]
              congr 1; ring
            have hle1 : (k : ℝ) ^ (1 - s.re) ≤ (k : ℝ) ^ α :=
              Real.rpow_le_rpow_of_exponent_le hkge1 hα_ge
            have hle2 : (k : ℝ) ^ α ≤ (q : ℝ) ^ α :=
              Real.rpow_le_rpow hkpos_r.le hkq_r hα_nn
            calc ‖χ k‖ * (k : ℝ) ^ (-s.re)
                ≤ (k : ℝ) ^ (-s.re) := hstep1
              _ = (k : ℝ) ^ (1 - s.re) * ((k : ℝ)⁻¹) := hsplit
              _ ≤ (q : ℝ) ^ α * ((k : ℝ)⁻¹) :=
                  mul_le_mul_of_nonneg_right (hle1.trans hle2) (by positivity)
        _ = (q : ℝ) ^ α * ∑ k ∈ Finset.Icc 1 q, ((k : ℝ)⁻¹) := (Finset.mul_sum _ _ _).symm
        _ ≤ (q : ℝ) ^ α * (1 + Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q hqpos) (by positivity)
    · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos q), neg_re]
      have h1 : ‖∑ k ∈ Finset.Icc 1 q, χ k‖ ≤ (q : ℝ) := norm_char_partialSum_le χ hχ q
      have h2 : ((q + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (q : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos hqpos_r (by push_cast; linarith) (by linarith)
      have h3 : (q : ℝ) * (q : ℝ) ^ (-s.re) = (q : ℝ) ^ (1 - s.re) := by
        rw [show (1 - s.re : ℝ) = 1 + (-s.re) by ring, Real.rpow_add hqpos_r, Real.rpow_one]
      calc ‖∑ k ∈ Finset.Icc 1 q, χ k‖ * ((q + 1 : ℕ) : ℝ) ^ (-s.re)
          ≤ (q : ℝ) * (q : ℝ) ^ (-s.re) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (q : ℝ) ^ (1 - s.re) := h3
        _ ≤ (q : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hqge1 hα_ge
  have htail_norm : ‖∑' n : ℕ, f (n + q)‖ ≤ (q : ℝ) ^ α * (2 * ‖s‖) := by
    have hsum_shift : Summable (fun n : ℕ => f (n + q)) := (summable_nat_add_iff q).mpr hf_sum
    have htele := hasSum_rpow_neg_sub (σ := s.re) (by linarith) q
    have hbound_q : ∀ n : ℕ, ‖f (n + q)‖ ≤
        (q : ℝ) * ‖s‖ * (2 * (((n + q : ℝ) ^ (-s.re)) - ((n + q + 1 : ℝ) ^ (-s.re)))) := by
      intro n
      have h1 := hf_bound (n + q)
      have hcast : ((n + q : ℕ) : ℝ) + 1 = (n : ℝ) + (q : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h1
      have h2 := rpow_neg_succ_le_two_mul_sub hs (t := (n : ℝ) + (q : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hmaj : Summable (fun n : ℕ =>
        (q : ℝ) * ‖s‖ * (2 * (((n + q : ℝ) ^ (-s.re)) - ((n + q + 1 : ℝ) ^ (-s.re))))) :=
      (htele.summable.mul_left 2).mul_left ((q : ℝ) * ‖s‖)
    have h3 : (q : ℝ) * (q : ℝ) ^ (-s.re) = (q : ℝ) ^ (1 - s.re) := by
      rw [show (1 - s.re : ℝ) = 1 + (-s.re) by ring, Real.rpow_add hqpos_r, Real.rpow_one]
    calc ‖∑' n : ℕ, f (n + q)‖
        ≤ ∑' n : ℕ, ‖f (n + q)‖ := norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' n : ℕ, (q : ℝ) * ‖s‖ * (2 * (((n + q : ℝ) ^ (-s.re)) - ((n + q + 1 : ℝ) ^ (-s.re)))) :=
          hsum_shift.norm.tsum_le_tsum hbound_q hmaj
      _ = (q : ℝ) * ‖s‖ * (2 * ∑' n : ℕ, (((n + q : ℝ) ^ (-s.re)) - ((n + q + 1 : ℝ) ^ (-s.re)))) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = (q : ℝ) * ‖s‖ * (2 * (q : ℝ) ^ (-s.re)) := by rw [htele.tsum_eq]
      _ = ((q : ℝ) * (q : ℝ) ^ (-s.re)) * (2 * ‖s‖) := by ring
      _ = (q : ℝ) ^ (1 - s.re) * (2 * ‖s‖) := by rw [h3]
      _ ≤ (q : ℝ) ^ α * (2 * ‖s‖) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hqge1 hα_ge) (by positivity)
  calc ‖(∑ n ∈ Finset.range q, f n) + ∑' n : ℕ, f (n + q)‖
      ≤ ‖∑ n ∈ Finset.range q, f n‖ + ‖∑' n : ℕ, f (n + q)‖ := norm_add_le _ _
    _ ≤ ((q : ℝ) ^ α * (1 + Real.log (q : ℝ)) + (q : ℝ) ^ α) + (q : ℝ) ^ α * (2 * ‖s‖) :=
        add_le_add hhead_norm htail_norm
    _ = (q : ℝ) ^ α * (2 + Real.log (q : ℝ) + 2 * ‖s‖) := by ring

/-- Cauchy derivative estimate on `‖deriv (LFunction χ) ξ‖` for `ξ ∈ [1 - δ, 1]`. -/
lemma norm_deriv_LFunction_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {δ ξ : ℝ}
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hξl : 1 - δ ≤ ξ) (hξu : ξ ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) (ξ : ℂ)‖ ≤
      ((q : ℝ) ^ (2 * δ) * (6 + Real.log (q : ℝ))) / δ := by
  have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ0
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl ?_
  intro z hz
  have hdist : ‖z - (ξ : ℂ)‖ = δ := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hre_diff : |(z - (ξ : ℂ)).re| ≤ δ := (Complex.abs_re_le_norm _).trans hdist.le
  have hzre : 1 - 2 * δ ≤ z.re := by
    have h1 := (abs_le.mp hre_diff).1
    simp only [sub_re, ofReal_re] at h1
    linarith
  have hzre_half : (1 / 2 : ℝ) ≤ z.re := by linarith
  have hznorm : ‖z‖ ≤ 2 := by
    have h1 : ‖z‖ ≤ ‖z - (ξ : ℂ)‖ + ‖(ξ : ℂ)‖ := by
      simpa using norm_add_le (z - (ξ : ℂ)) (ξ : ℂ)
    have h2 : ‖(ξ : ℂ)‖ = |ξ| := Complex.norm_real ξ
    have h3 : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith, hξu⟩
    linarith
  have hα : max (1 - z.re) 0 ≤ 2 * δ := max_le (by linarith) (by linarith)
  have hpow : (q : ℝ) ^ (max (1 - z.re) 0) ≤ (q : ℝ) ^ (2 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hqge1 hα
  have hlin : 2 + Real.log (q : ℝ) + 2 * ‖z‖ ≤ 6 + Real.log (q : ℝ) := by linarith
  have hlognn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqge1
  calc ‖DirichletCharacter.LFunction χ z‖
      ≤ (q : ℝ) ^ (max (1 - z.re) 0) * (2 + Real.log (q : ℝ) + 2 * ‖z‖) :=
        norm_LFunction_le_of_re_ge_half_sharp χ hχ hzre_half
    _ ≤ (q : ℝ) ^ (2 * δ) * (6 + Real.log (q : ℝ)) :=
        mul_le_mul hpow hlin (by positivity) (by positivity)

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2

theorem MajorArc227809.siegel_thm :
    MajorArc227809.H2 := by
  intro ε hε
  obtain ⟨C_L, hCL_pos, hSiegel⟩ :=
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2.siegel_all_primitive
      (ε / 2) (by positivity)
  set δ : ℝ := min (1 / 8 : ℝ) (ε / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  have h2δ : 2 * δ ≤ ε / 4 := by
    have : δ ≤ ε / 8 := min_le_right _ _
    linarith
  set K_d : ℝ := (6 + 4 / ε) / δ
  have hKd_pos : 0 < K_d := by positivity
  set c_s : ℝ := min δ (C_L / K_d)
  have hcs_pos : 0 < c_s := lt_min hδ0 (div_pos hCL_pos hKd_pos)
  refine ⟨c_s, hcs_pos, ?_⟩
  intro d _ hd1 χ hprim hne hsq β hβ0 hβ1 hzero
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  by_cases hfar : β ≤ 1 - δ
  · have hdpow_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ε := Real.one_le_rpow hdge1 hε.le
    have hcs_le_δ : c_s ≤ δ := min_le_left _ _
    have hdiv : c_s / (d : ℝ) ^ ε ≤ δ := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hdpos ε)]
      nlinarith
    linarith
  · push Not at hfar
    let g : ℝ → ℝ := fun t => (DirichletCharacter.LFunction χ (t : ℂ)).re
    have hg_deriv : ∀ t : ℝ,
        HasDerivAt g (deriv (DirichletCharacter.LFunction χ) (t : ℂ)).re t := fun t =>
      ((DirichletCharacter.differentiable_LFunction hne (t : ℂ)).hasDerivAt).real_of_complex
    have hg_cont : ContinuousOn g (Set.Icc β 1) :=
      fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t => (deriv (DirichletCharacter.LFunction χ) (t : ℂ)).re)
      hβ1 hg_cont (fun t _ => hg_deriv t)
    have hgβ : g β = 0 := by simp [g, hzero]
    have hg1 : g 1 = (DirichletCharacter.LFunction χ 1).re := by simp [g]
    have h1β : 0 < 1 - β := by linarith
    have hmvt : (DirichletCharacter.LFunction χ 1).re =
        (deriv (DirichletCharacter.LFunction χ) (ξ : ℂ)).re * (1 - β) := by
      rw [hg1, hgβ, sub_zero] at hslope
      have := (eq_div_iff h1β.ne').mp hslope
      linarith
    have hξl : 1 - δ ≤ ξ := by linarith [hξ.1]
    have hξu : ξ ≤ 1 := hξ.2.le
    have hderiv_le : ‖deriv (DirichletCharacter.LFunction χ) (ξ : ℂ)‖ ≤
        K_d * (d : ℝ) ^ (ε / 2) := by
      have h1 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2.norm_deriv_LFunction_le
        χ hne hδ0 hδ8 hξl hξu
      have hlog : Real.log (d : ℝ) ≤ (4 / ε) * (d : ℝ) ^ (ε / 4) := by
        have hstep := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hdpos (ε / 4))
        rw [Real.log_rpow hdpos] at hstep
        have h2 : (ε / 4) * Real.log (d : ℝ) ≤ (d : ℝ) ^ (ε / 4) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 / ε)
        have hcancel : (4 / ε) * ((ε / 4) * Real.log (d : ℝ)) = Real.log (d : ℝ) := by field_simp
        linarith
      have hdpow1 : 1 ≤ (d : ℝ) ^ (ε / 4) := Real.one_le_rpow hdge1 (by positivity)
      have h6log : 6 + Real.log (d : ℝ) ≤ (6 + 4 / ε) * (d : ℝ) ^ (ε / 4) := by nlinarith
      have hpow2δ : (d : ℝ) ^ (2 * δ) ≤ (d : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le hdge1 h2δ
      have hmerge : (d : ℝ) ^ (ε / 4) * (d : ℝ) ^ (ε / 4) = (d : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hdpos]; ring_nf
      have hnum : (d : ℝ) ^ (2 * δ) * (6 + Real.log (d : ℝ)) ≤
          (6 + 4 / ε) * (d : ℝ) ^ (ε / 2) := by
        calc (d : ℝ) ^ (2 * δ) * (6 + Real.log (d : ℝ))
            ≤ (d : ℝ) ^ (ε / 4) * ((6 + 4 / ε) * (d : ℝ) ^ (ε / 4)) :=
              mul_le_mul hpow2δ h6log (by linarith [Real.log_nonneg hdge1]) (by positivity)
          _ = (6 + 4 / ε) * ((d : ℝ) ^ (ε / 4) * (d : ℝ) ^ (ε / 4)) := by ring
          _ = (6 + 4 / ε) * (d : ℝ) ^ (ε / 2) := by rw [hmerge]
      calc ‖deriv (DirichletCharacter.LFunction χ) (ξ : ℂ)‖
          ≤ ((d : ℝ) ^ (2 * δ) * (6 + Real.log (d : ℝ))) / δ := h1
        _ ≤ ((6 + 4 / ε) * (d : ℝ) ^ (ε / 2)) / δ :=
            div_le_div_of_nonneg_right hnum hδ0.le
        _ = K_d * (d : ℝ) ^ (ε / 2) := by dsimp only [K_d]; ring
    have hL_lb : C_L * (d : ℝ) ^ (-(ε / 2)) ≤ (DirichletCharacter.LFunction χ 1).re :=
      hSiegel d hd1 χ hprim hne hsq
    have hL_ub : (DirichletCharacter.LFunction χ 1).re ≤ K_d * (d : ℝ) ^ (ε / 2) * (1 - β) := by
      have hre_le : (deriv (DirichletCharacter.LFunction χ) (ξ : ℂ)).re ≤
          K_d * (d : ℝ) ^ (ε / 2) :=
        (Complex.re_le_norm _).trans hderiv_le
      rw [hmvt]
      exact mul_le_mul_of_nonneg_right hre_le h1β.le
    have hcomb : C_L * (d : ℝ) ^ (-(ε / 2)) ≤ K_d * (d : ℝ) ^ (ε / 2) * (1 - β) :=
      hL_lb.trans hL_ub
    have hcs_le : c_s ≤ C_L / K_d := min_le_right _ _
    have hpow_mul : (d : ℝ) ^ (ε / 2) * (d : ℝ) ^ (ε / 2) = (d : ℝ) ^ ε := by
      rw [← Real.rpow_add hdpos]; ring_nf
    have h1β_lb : (C_L / K_d) / (d : ℝ) ^ ε ≤ 1 - β := by
      rw [Real.rpow_neg hdpos.le] at hcomb
      have hpos_half : 0 < (d : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hdpos (ε / 2)
      have hpos_eps : 0 < (d : ℝ) ^ ε := Real.rpow_pos_of_pos hdpos ε
      have hmul : C_L ≤ K_d * ((d : ℝ) ^ (ε / 2) * (d : ℝ) ^ (ε / 2)) * (1 - β) := by
        have hstep := mul_le_mul_of_nonneg_right hcomb hpos_half.le
        have hinv : C_L * ((d : ℝ) ^ (ε / 2))⁻¹ * (d : ℝ) ^ (ε / 2) = C_L := by
          field_simp
        linarith
      rw [hpow_mul] at hmul
      rw [div_le_iff₀ hpos_eps, div_le_iff₀ hKd_pos]
      linarith
    have hfinal : c_s / (d : ℝ) ^ ε ≤ (C_L / K_d) / (d : ℝ) ^ ε :=
      div_le_div_of_nonneg_right hcs_le (Real.rpow_pos_of_pos hdpos ε).le
    linarith

end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.H3.lean (via LTS Wiki)

-- Credit: @bigdegenenergy
-- Explicit formula for nonprincipal primitive Dirichlet character von Mangoldt sums (Davenport Ch. 17 & 19).
-- Combines truncated Perron formula, digamma / Stirling gamma-factor growth, functional equation on Re s = -1/2,
-- Landau Borel-Caratheodory factorization + contour shift with low-zero pole cancellation (y^rho - 1)/rho,
-- and zero-counting harmonic sums. Adapted from merged proofs in open-math-agents (originally by
-- @bigdegenenergy, @carterleffen, @wholien, and Zeta23 under Apache License 2.0).

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3

namespace PerronSection

namespace PortE
open Filter MeasureTheory Finset Classical
open scoped BigOperators Topology
lemma tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    exact h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl])
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ^ (-σ) ≤ (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro k hk
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k = (k - 1) + 1 by omega)
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - σ)) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      fun x hx => (Real.continuousAt_rpow_const x (1 - σ) (Or.inl (lt_of_lt_of_le hk1_pos hx.1).ne')).continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * x ^ (-σ)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hk1_pos hx.1.le
      have h := Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hxpos.ne')
      convert h using 1; ring
    obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - σ))
      (fun x => (1 - σ) * x ^ (-σ)) hlt hcont hdiff
    have hden : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
    rw [hden, div_one] at hslope
    have hge : (k : ℝ) ^ (-σ) ≤ c ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk1_pos hc1.le) hc2.le (by linarith)
    rw [le_div_iff₀ (by linarith : 0 < σ - 1)]
    nlinarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤
      1 + 1 / (σ - 1) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; positivity
    have hsplit : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
        1 + ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ) := by
      have h1 : Finset.range (N + 1) = insert 0 (insert 1 (Icc 2 N)) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [h1, sum_insert (by simp), sum_insert (by simp)]
      simp only [↓reduceIte, one_ne_zero, Nat.cast_one, Real.one_rpow, zero_add]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
      simp [hk0]
    rw [hsplit]
    have htele_sum : ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
      by_cases hN2 : N < 2
      · have hemp : Icc 2 N = ∅ := Icc_eq_empty (by omega)
        rw [hemp, sum_empty]; positivity
      push Not at hN2
      calc ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ)
          ≤ ∑ k ∈ Icc 2 N, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (σ - 1) :=
            sum_le_sum fun k hk => hstep k (mem_Icc.mp hk).1
        _ = (∑ k ∈ Icc 2 N, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ))) / (σ - 1) := by
            rw [sum_div]
        _ = (1 - (N : ℝ) ^ (1 - σ)) / (σ - 1) := by
            congr 1
            have htel : ∀ M : ℕ, 2 ≤ M →
                ∑ k ∈ Icc 2 M, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) =
                  1 - (M : ℝ) ^ (1 - σ) := by
              intro M hM
              induction M, hM using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
                  ext j; simp only [mem_Icc, mem_insert]; omega
                rw [hIcc, sum_insert (by simp), ih]
                simp only [Nat.add_sub_cancel]; ring
            exact htel N hN2
        _ ≤ 1 / (σ - 1) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (1 - σ)]
    linarith
  have ht := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto ht (Eventually.of_forall hpart)
end PortE

namespace PortP
open Complex Real Set Filter Topology MeasureTheory LSeries ArithmeticFunction
open scoped Real ComplexConjugate Interval
noncomputable section

/-- Counterclockwise boundary integral of `f` around `[a, b] × [-T, T]`, matching
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with `z = a - T * I` and
`w = b + T * I`. -/
def rectIntegral (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (-T : ℝ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℝ) * I)) +
  I * (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b T : ℝ}
    (H : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[-T, T]])) :
    rectIntegral f a b T = 0 := by
  have hz : ((a : ℂ) + (-T : ℝ) * I).re = a := by simp
  have hzi : ((a : ℂ) + (-T : ℝ) * I).im = -T := by simp
  have hw : ((b : ℂ) + (T : ℝ) * I).re = b := by simp
  have hwi : ((b : ℂ) + (T : ℝ) * I).im = T := by simp
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℝ) * I) (by simpa [hz, hzi, hw, hwi] using H)
  simpa [rectIntegral, hz, hzi, hw, hwi, smul_eq_mul] using h0

lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectIntegral (fun s => c * f s) a b T = c * rectIntegral f a b T := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_sub {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s - g s) a b T =
      rectIntegral f a b T - rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_sub hf1 hg1,
      intervalIntegral.integral_sub hf2 hg2,
      intervalIntegral.integral_sub hf3 hg3,
      intervalIntegral.integral_sub hf4 hg4]
  ring

lemma rectIntegral_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s + g s) a b T =
      rectIntegral f a b T + rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_add hf1 hg1,
      intervalIntegral.integral_add hf2 hg2,
      intervalIntegral.integral_add hf3 hg3,
      intervalIntegral.integral_add hf4 hg4]
  ring

lemma integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ x in u..v, c / (x ^ 2 + c ^ 2) = Real.arctan (v / c) - Real.arctan (u / c) := by
  have hderiv : ∀ x ∈ uIcc u v,
      HasDerivAt (fun t => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
    have h2 := (Real.hasDerivAt_arctan (x / c)).comp x h1
    refine h2.congr_deriv ?_
    have hpos1 : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hpos2 : 1 + (x / c) ^ 2 ≠ 0 := by positivity
    field_simp [hc.ne', hpos1, hpos2]
    ring
  have hcont : Continuous (fun x : ℝ => c / (x ^ 2 + c ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)

lemma integral_vertical_inv_sub {d T : ℝ} (hd : d ≠ 0) :
    ∫ y : ℝ in (-T)..T, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      ((Real.arctan (T / d) - Real.arctan ((-T) / d) : ℝ) : ℂ) := by
  have hrew : ∀ y : ℝ, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      (((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) := by
    intro y
    have hpos : (y ^ 2 + d ^ 2 : ℝ) ≠ 0 := by positivity
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_re]
      field_simp [hpos]
      ring
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_im]
      field_simp [hpos]
      ring
  simp_rw [hrew]
  have hcont1 : Continuous (fun y : ℝ => ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) (fun y => by positivity))
  have hcont2 : Continuous (fun y : ℝ => ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp
      (continuous_neg.div (by fun_prop) (fun y => by positivity))).mul continuous_const
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hodd : ∫ y : ℝ in (-T)..T, ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    suffices ∫ y : ℝ in (-T)..T, -y / (y ^ 2 + d ^ 2) = 0 by simp [this]
    have hneg := intervalIntegral.integral_comp_neg (f := fun y : ℝ => -y / (y ^ 2 + d ^ 2))
      (a := -T) (b := T)
    simp only [neg_neg] at hneg
    have heq : (fun y : ℝ => y / ((-y) ^ 2 + d ^ 2)) = fun y => -(-y / (y ^ 2 + d ^ 2)) := by
      ext y; ring
    rw [heq, intervalIntegral.integral_neg] at hneg
    linarith
  rw [hodd, add_zero, intervalIntegral.integral_ofReal]
  congr 1
  rcases lt_or_gt_of_ne hd with hdlt | hdgt
  · have hpos : 0 < -d := by linarith
    have h := integral_div_sq_add_sq hpos (-T) T
    have h1 : ∀ y : ℝ, d / (y ^ 2 + d ^ 2) = -((-d) / (y ^ 2 + (-d) ^ 2)) := by
      intro y; ring
    simp_rw [h1, intervalIntegral.integral_neg, h]
    simp only [div_neg, Real.arctan_neg]
    ring
  · exact integral_div_sq_add_sq hdgt (-T) T
/-- Boundary integral of `(s - p)⁻¹` around `[a, b] × [-T, T]` for `a < p < b` and `0 < T`. -/
lemma rectIntegral_inv_sub {a b p T : ℝ} (hap : a < p) (hpb : p < b) (hT : 0 < T) :
    rectIntegral (fun s => (s - (p : ℂ))⁻¹) a b T = 2 * (π : ℂ) * I := by
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) =
      2 * I * ((Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T) : ℝ) : ℂ) := by
    have hc1 : Continuous (fun x : ℝ => ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hdiff : ∀ x : ℝ,
        ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹ - ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹ =
        2 * I * ((T / ((x - p) ^ 2 + T ^ 2) : ℝ) : ℂ) := by
      intro x
      have h1 : (x : ℂ) + (-T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hprod : ((x : ℂ) + (-T : ℝ) * I - (p : ℂ)) * ((x : ℂ) + (T : ℝ) * I - (p : ℂ)) =
          (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]
      rw [inv_sub_inv h1 h2, hprod]
      push_cast
      have hden : (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (x - p) ^ 2 + T ^ 2 ≠ 0 by positivity)
      have hden' : ((x : ℂ) - (p : ℂ)) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by
        simpa using hden
      rw [div_eq_iff hden']
      field_simp [hden']
      ring
    simp_rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => T / (u ^ 2 + T ^ 2)) p (a := a) (b := b)
    rw [hcomp, integral_div_sq_add_sq hT]
  have hright : ∫ y : ℝ in (-T)..T, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((2 * Real.arctan (T / (b - p)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((b - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hpb.ne')]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, two_mul]
  have hleft : ∫ y : ℝ in (-T)..T, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((-2 * Real.arctan (T / (p - a)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((a - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hap.ne)]
    have hneg : T / (a - p) = -(T / (p - a)) := by
      rw [← div_neg]; congr 1; ring
    have hneg2 : (-T) / (a - p) = T / (p - a) := by
      rw [show a - p = -(p - a) by ring, neg_div_neg_eq]
    rw [hneg, hneg2, Real.arctan_neg]
    congr 1; ring
  have h1 : Real.arctan ((b - p) / T) + Real.arctan (T / (b - p)) = π / 2 := by
    have hbp : 0 < (b - p) / T := div_pos (sub_pos.mpr hpb) hT
    have hinv := Real.arctan_inv_of_pos hbp
    rw [inv_div] at hinv
    linarith
  have h2 : Real.arctan ((p - a) / T) + Real.arctan (T / (p - a)) = π / 2 := by
    have hpa : 0 < (p - a) / T := div_pos (sub_pos.mpr hap) hT
    have hinv := Real.arctan_inv_of_pos hpa
    rw [inv_div] at hinv
    linarith
  have ha_neg : Real.arctan ((a - p) / T) = -Real.arctan ((p - a) / T) := by
    rw [show (a - p) / T = -((p - a) / T) by ring, Real.arctan_neg]
  have hreal :
      2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
      2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a))) = 2 * π := by
    linarith [h1, h2, ha_neg]
  unfold rectIntegral
  rw [hhoriz, hright, hleft]
  calc 2 * I * ↑(Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
        I * ↑(2 * Real.arctan (T / (b - p))) - I * ↑(-2 * Real.arctan (T / (p - a)))
      = I * ↑(2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
          2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a)))) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        ring
    _ = I * ↑(2 * π) := by rw [hreal]
    _ = 2 * (π : ℂ) * I := by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring


def perronInt (y c T : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)

lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ u ∈ [[(0 : ℝ), θ]],
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) (I * Complex.exp ((u : ℂ) * I)) u := by
    intro u _
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (z * I))
        (Complex.exp ((u : ℂ) * I) * I) (u : ℂ) := by
      have := (Complex.hasDerivAt_exp ((u : ℂ) * I)).comp (u : ℂ)
        ((hasDerivAt_id (u : ℂ)).mul_const I)
      exact this.congr_deriv (by ring)
    exact (h1.congr_deriv (mul_comm _ _)).comp_ofReal
  have hcont : Continuous (fun u : ℝ => I * Complex.exp ((u : ℂ) * I)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) θ, ‖I * Complex.exp ((u : ℂ) * I)‖ ≤ 1 := by
    intro u _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

lemma perronInt_one {c T : ℝ} (hc : 0 < c) :
    perronInt 1 c T = ((Real.arctan (T / c) / π : ℝ) : ℂ) := by
  unfold perronInt
  simp only [Complex.ofReal_one, Complex.one_cpow, one_div]
  rw [integral_vertical_inv_sub hc.ne']
  have hneg : Real.arctan ((-T) / c) = -Real.arctan (T / c) := by
    rw [neg_div, Real.arctan_neg]
  rw [hneg, sub_neg_eq_add, ← two_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp [hπ]

lemma norm_perronInt_sub_rpow_mul_one {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤
      y ^ c * T * |Real.log y| / π := by
  have hcont1 : Continuous (fun t : ℝ =>
      ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div ?_ (by fun_prop) (fun t h => ?_)
    · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simpa using hy))
    · have := congrArg Complex.re h; simp at this; linarith
  have hcont2 : Continuous (fun t : ℝ =>
      ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun t h => ?_)
    have := congrArg Complex.re h; simp at this; linarith
  have hdiff : perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T =
      (1 / (2 * (π : ℂ))) * ((y ^ c : ℝ) : ℂ) *
        ∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I) := by
    unfold perronInt
    have hstep1 :
        (1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
        ((y ^ c : ℝ) : ℂ) * ((1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) =
        (1 / (2 * (π : ℂ))) *
          ((∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
           ((y ^ c : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) := by
      ring
    simp only [Complex.ofReal_one]
    rw [hstep1, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ),
        ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
          ((hcont2.intervalIntegrable _ _).const_mul _),
        mul_assoc, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.one_cpow]
    have hpow : (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        ((y ^ c : ℝ) : ℂ) * Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_cpow hy.le,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_log hy.le]
      congr 2
      push_cast
      ring
    rw [hpow]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg (Real.rpow_nonneg hy.le c)]
  have hbound : ∀ t ∈ Set.uIoc (-T) T,
      ‖(Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        |Real.log y| := by
    intro t _
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [norm_div]
      have hnum : ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ ≤ |t| * |Real.log y| := by
        simpa [abs_mul] using norm_cexp_I_mul_sub_one_le (t * Real.log y)
      have hden : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
      have htpos : 0 < |t| := abs_pos.mpr ht
      calc ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ / ‖(c : ℂ) + (t : ℂ) * I‖
          ≤ (|t| * |Real.log y|) / |t| := by gcongr
        _ = |Real.log y| := mul_div_cancel_left₀ _ htpos.ne'
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hlen] at hint
  calc 1 / (2 * π) * y ^ c *
        ‖∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖
      ≤ 1 / (2 * π) * y ^ c * (|Real.log y| * (2 * T)) := by gcongr
    _ = y ^ c * T * |Real.log y| / π := by field_simp [Real.pi_pos.ne']

lemma integral_rpow_const {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (u v : ℝ) :
    ∫ σ : ℝ in u..v, y ^ σ = (y ^ v - y ^ u) / Real.log y := by
  have hlog : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hderiv : ∀ σ ∈ [[u, v]],
      HasDerivAt (fun t : ℝ => y ^ t / Real.log y) (y ^ σ) σ := by
    intro σ _
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log y) / Real.log y) (y ^ σ) σ := by
      have ha : HasDerivAt (fun t : ℝ => t * Real.log y) (Real.log y) σ := by
        simpa using (hasDerivAt_id σ).mul_const (Real.log y)
      have hb := (Real.hasDerivAt_exp (σ * Real.log y)).comp σ ha
      have hc := hb.div_const (Real.log y)
      refine hc.congr_deriv ?_
      rw [Real.rpow_def_of_pos hy, mul_comm (Real.log y) σ]
      field_simp [hlog]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hcont : Continuous (fun σ : ℝ => y ^ σ) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hy.ne')
  simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable u v)

/-- Perron bound for `y > 1`: `‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * log y)`. -/
lemma norm_perronInt_gt_one_sub_one {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hstep : ∀ R : ℝ, 0 < R →
      ‖perronInt y c T - 1‖ ≤ T / (π * R) + y ^ c / (π * T * Real.log y) := by
    intro R hR
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hfd : Differentiable ℂ (dslope g 0) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hgd.differentiableOn
    have hrect0 : rectIntegral (dslope g 0) (-R) c T = 0 :=
      rectIntegral_eq_zero_of_differentiableOn hfd.differentiableOn
    have hinv : rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T = 2 * (π : ℂ) * I :=
      rectIntegral_inv_sub (by linarith) hc hT
    have hrel : ∀ s : ℂ, s ≠ 0 → dslope g 0 s = g s / s - (s - (0 : ℂ))⁻¹ := by
      intro s hs
      rw [dslope_of_ne _ hs, slope_def_field]
      simp only [g, sub_zero, Complex.cpow_zero, sub_div, one_div]
    have hrect_eq : rectIntegral (dslope g 0) (-R) c T =
        rectIntegral (fun s => g s / s) (-R) c T - rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T := by
      have hne_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_r : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hne_l : ∀ t : ℝ, (((-R : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hcongr : rectIntegral (dslope g 0) (-R) c T =
          rectIntegral (fun s => g s / s - (s - (0 : ℂ))⁻¹) (-R) c T := by
        unfold rectIntegral
        congr 1; congr 1; congr 1
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_bot σ)
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_top σ)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_r t)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_l t)
      rw [hcongr]
      refine rectIntegral_sub ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_bot).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_bot σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_top).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_top σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_r).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_r t)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_l).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_l t)).intervalIntegrable _ _
    have hrectG : rectIntegral (fun s => g s / s) (-R) c T = 2 * (π : ℂ) * I := by
      linear_combination hrect_eq.symm + hrect0 + hinv
    set Ibot := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 2 * (π : ℂ) * I := hrectG
    have hsplit : perronInt y c T - 1 =
        (1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot + (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Ir - 1 = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination hrectG'
    rw [hsplit]
    have hnorm_l : ‖(1 / (2 * (π : ℂ))) * Il‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ (-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)
        have hden : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Il‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * Real.log y) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc (-R) c,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume (-R) c :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -R ≤ c)
        (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy.ne'] at hi
      have hsub : (y ^ c - y ^ (-R)) / Real.log y / T ≤ y ^ c / (T * Real.log y) := by
        have hpos : 0 ≤ y ^ (-R) := Real.rpow_nonneg hy0.le (-R)
        rw [div_div, mul_comm (Real.log y) T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in (-R)..c,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * Real.log y)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * Real.log y) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_add_le ((1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_sub_le ((1 / (2 * (π : ℂ))) * Il) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * Real.log y) + y ^ c / (2 * π * T * Real.log y) =
        y ^ c / (π * T * Real.log y) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * Real.log y)) atTop
      (𝓝 (0 + y ^ c / (π * T * Real.log y))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun R hR => hstep R (by linarith)⟩)

/-- Perron bound for `0 < y < 1`: `‖perronInt y c T‖ ≤ y ^ c / (π * T * |log y|)`. -/
lemma norm_perronInt_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  have hstep : ∀ R : ℝ, c < R →
      ‖perronInt y c T‖ ≤ T / (π * R) + y ^ c / (π * T * |Real.log y|) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hrectG : rectIntegral (fun s => g s / s) c R T = 0 := by
      refine rectIntegral_eq_zero_of_differentiableOn ?_
      refine hgd.differentiableOn.div differentiableOn_id (fun s hs h0 => ?_)
      have hre : s.re ∈ [[c, R]] := hs.1
      rw [uIcc_of_le hR.le] at hre
      rw [h0, zero_re] at hre
      linarith [hre.1]
    set Ibot := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 0 := hrectG
    have hsplit : perronInt y c T =
        (1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot - (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Il = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination -hrectG'
    rw [hsplit]
    have hnorm_r : ‖(1 / (2 * (π : ℂ))) * Ir‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ R ≤ 1 := Real.rpow_le_one hy0.le hy1.le hR0.le
        have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Ir‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR0.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in c..R, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * |Real.log y|) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc c R,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume c R :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le hR.le (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy1.ne] at hi
      have hsub : (y ^ R - y ^ c) / Real.log y / T ≤ y ^ c / (T * |Real.log y|) := by
        have hpos : 0 ≤ y ^ R := Real.rpow_nonneg hy0.le R
        have heq : (y ^ R - y ^ c) / Real.log y = (y ^ c - y ^ R) / |Real.log y| := by
          rw [habs_log, div_neg, ← neg_div, neg_sub]
        rw [heq, div_div, mul_comm |Real.log y| T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in c..R,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * |Real.log y|)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * |Real.log y|) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_sub_le ((1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_add_le ((1 / (2 * (π : ℂ))) * Ir) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * |Real.log y|) + y ^ c / (2 * π * T * |Real.log y|) =
        y ^ c / (π * T * |Real.log y|) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * |Real.log y|)) atTop
      (𝓝 (0 + y ^ c / (π * T * |Real.log y|))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨c + 1, fun R hR => hstep R (by linarith)⟩)

/-- Uniform bound on `perronInt y c T` when `1 / 2 ≤ y ≤ 2`, `0 < c ≤ 2`, `1 ≤ T`. -/
lemma norm_perronInt_near_one {y c T : ℝ}
    (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 2) (hc0 : 0 < c) (hc2 : c ≤ 3) (hT : 1 ≤ T) :
    ‖perronInt y c T‖ ≤ 8 := by
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hyc : y ^ c ≤ 8 := by
    calc y ^ c ≤ 2 ^ c := Real.rpow_le_rpow hy0.le hy2 hc0.le
      _ ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
      _ = 8 := by norm_num
  have hπ3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hsmall : T * |Real.log y| ≤ 1
  · have h1 := norm_perronInt_sub_rpow_mul_one hy0 hc0 hT0
    have h2 : ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤ y ^ c / 2 := by
      rw [perronInt_one hc0, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hy0.le c),
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
      have harc : |Real.arctan (T / c)| ≤ π / 2 := by
        rw [abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have hdiv : |Real.arctan (T / c)| / π ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith
      calc y ^ c * (|Real.arctan (T / c)| / π) ≤ y ^ c * (1 / 2) := by gcongr
        _ = y ^ c / 2 := by ring
    have h3 : y ^ c * T * |Real.log y| / π ≤ y ^ c / 3 := by
      have : y ^ c * T * |Real.log y| ≤ y ^ c := by
        calc y ^ c * T * |Real.log y| = y ^ c * (T * |Real.log y|) := by ring
          _ ≤ y ^ c * 1 := by gcongr
          _ = y ^ c := mul_one _
      calc y ^ c * T * |Real.log y| / π ≤ y ^ c / π := by gcongr
        _ ≤ y ^ c / 3 := by gcongr
    have htri : ‖perronInt y c T‖ ≤
        ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ +
          ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ := by
      simpa using norm_add_le (perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
        (((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
    linarith
  · push Not at hsmall
    have hne1 : y ≠ 1 := by
      intro h; rw [h, Real.log_one, abs_zero, mul_zero] at hsmall; linarith
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have h1 := norm_perronInt_lt_one hy0 hlt hc0 hT0
      have hden : 3 ≤ π * T * |Real.log y| := by
        nlinarith [Real.pi_gt_three]
      calc ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := h1
        _ ≤ 8 / 3 := by gcongr
        _ ≤ 8 := by norm_num
    · have h1 := norm_perronInt_gt_one_sub_one hgt hc0 hT0
      have hlog : Real.log y = |Real.log y| := (abs_of_pos (Real.log_pos hgt)).symm
      have hden : 3 ≤ π * T * Real.log y := by
        rw [hlog]; nlinarith [Real.pi_gt_three]
      have htri : ‖perronInt y c T‖ ≤ ‖perronInt y c T - 1‖ + 1 := by
        simpa using norm_add_le (perronInt y c T - 1) 1
      have hq : y ^ c / (π * T * Real.log y) ≤ 8 / 3 := by gcongr
      linarith

/-- Helper: harmonic sum bound `∑ k ∈ Icc 1 N, 1 / k ≤ 1 + log N` for `1 ≤ N`. -/
lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hharm : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [hharm]
  have hanti := Real.strictAnti_eulerMascheroniSeq'.antitone hN
  unfold Real.eulerMascheroniSeq' at hanti
  rw [if_neg (by omega), if_neg (by omega)] at hanti
  have hh1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ, harmonic_zero]
  simp only [hh1, Nat.cast_one, Real.log_one, sub_zero] at hanti
  linarith


lemma perron_swap_gen {a : ℕ → ℂ} {F : ℂ → ℂ} {x c T : ℝ} (hx : 0 < x) (hc0 : 0 < c) (hT : 0 < T)
    (ha0 : a 0 = 0)
    (hF : ∀ t : ℝ, F ((c : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, a n / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I))
    (hsum_d : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c)) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T,
        F ((c : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
    ∑' n : ℕ, a n * perronInt (x / (n : ℝ)) c T := by
  let f : ℕ → ℝ → ℂ := fun n t =>
    a n * ((((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))
  have hpoint : ∀ t : ℝ,
      F ((c : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, f n t := by
    intro t
    rw [hF t, ← tsum_mul_right, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [f, ha0]
    | succ k =>
      simp only [f]
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdiv : ((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx hkpos).ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
            ← Complex.ofReal_natCast,
            ← Complex.ofReal_log (div_pos hx hkpos).le,
            ← Complex.ofReal_log hx.le,
            ← Complex.ofReal_log hkpos.le,
            Real.log_div hx.ne' hkpos.ne',
            Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      rw [hdiv]
      ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioc (-T) T)) := by
    intro n
    cases n with
    | zero =>
      have : f 0 = 0 := by ext t; simp [f, ha0]
      rw [this]; exact aestronglyMeasurable_const
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      have hcont : Continuous (f (k + 1)) := by
        refine continuous_const.mul (Continuous.div ?_ (by fun_prop) (fun t h => ?_))
        · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by rw [Complex.ofReal_re]; exact hdivpos))
        · have := congrArg Complex.re h; simp at this; linarith
      exact hcont.aestronglyMeasurable
  have hnorm_le : ∀ n : ℕ, ∀ t : ℝ,
      ‖f n t‖ ≤ (x ^ c / c) * (‖a n‖ / (n : ℝ) ^ c) := by
    intro n t
    cases n with
    | zero => simp [f, ha0]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      simp only [f]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hdivpos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      rw [Real.div_rpow hx.le hkpos.le]
      have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
        simpa [abs_of_pos hc0] using this
      calc ‖a (k + 1)‖ * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / ‖(c : ℂ) + (t : ℂ) * I‖)
          ≤ ‖a (k + 1)‖ * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c) := by gcongr
        _ = (x ^ c / c) * (‖a (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
  have hfin : ∑' n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≠ ⊤ := by
    have hle_enn : ∀ n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
        ENNReal.ofReal ((2 * T * (x ^ c / c)) * (‖a n‖ / (n : ℝ) ^ c)) := by
      intro n
      have h1 : ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
          ∫⁻ _ in Ioc (-T) T, ENNReal.ofReal ((x ^ c / c) * (‖a n‖ / (n : ℝ) ^ c)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hnorm_le n t)
      refine h1.trans ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have hsum_real : Summable (fun n : ℕ =>
        (2 * T * (x ^ c / c)) * (‖a n‖ / (n : ℝ) ^ c)) :=
      hsum_d.mul_left _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle_enn)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hfin, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold perronInt
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  simp only [f, integral_const_mul]
  ring

/-- Middle Perron error terms with a general bounded weight. -/
lemma perron_mid_sum_gen {w : ℕ → ℝ} {W c x T : ℝ}
    (hw0 : ∀ n, 0 ≤ w n) (hW : ∀ n : ℕ, 1 ≤ n → (n : ℝ) < 2 * x → w n ≤ W) (hW0 : 0 ≤ W)
    (hc0 : 0 < c) (hc2 : c ≤ 3) (hx : 2 ≤ x) (hT0 : 0 < T) :
    let N : ℕ := ⌊x⌋₊
    let Bmid : ℕ → ℝ := fun n =>
      if (n ≠ N ∧ n ≠ N + 1) ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x then
        w n * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
      else 0
    ∑ n ∈ Finset.Icc 1 (2 * N + 2), Bmid n ≤
      (16 * W * x / (π * T)) * (2 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ))) := by
  intro N Bmid
  have hx0 : 0 < x := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmid_term : ∀ n ∈ Finset.Icc 1 (2 * N + 2),
      Bmid n ≤
        (16 * W * x / (π * T)) *
          (if n < N then 1 / ((N - n : ℕ) : ℝ)
           else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hwn := hw0 n
    dsimp only [Bmid]
    split_ifs with h hltN hgtN1
    · rcases h with ⟨⟨_, _⟩, hlt1, hlt2⟩
      have hy_gt : 1 < x / (n : ℝ) :=
        (one_lt_div hn0).mpr (lt_of_lt_of_le (by exact_mod_cast hltN) hNx)
      have hlog_ge : ((N - n : ℕ) : ℝ) / (2 * x) ≤ |Real.log (x / (n : ℝ))| := by
        rw [abs_of_pos (Real.log_pos hy_gt)]
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hn0)
        rw [inv_div] at h1
        have h2 : 1 - (n : ℝ) / x = (x - (n : ℝ)) / x := by field_simp [hx0.ne']
        rw [h2] at h1
        have h3 : ((N - n : ℕ) : ℝ) ≤ x - (n : ℝ) := by rw [Nat.cast_sub hltN.le]; linarith
        calc ((N - n : ℕ) : ℝ) / (2 * x) ≤ (x - (n : ℝ)) / (2 * x) := by gcongr
          _ ≤ (x - (n : ℝ)) / x := by
              have hxn : 0 ≤ x - (n : ℝ) := by linarith
              gcongr
              linarith
          _ ≤ Real.log (x / (n : ℝ)) := h1
      have hpow_le : (x / (n : ℝ)) ^ c ≤ 8 := by
        have hy2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
        calc (x / (n : ℝ)) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by positivity) hy2 hc0.le
          _ ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
          _ = 8 := by norm_num
      have hdn := hW n hn1 hlt2
      have hNsub_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hltN
      calc w n * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
          ≤ W * (8 / (π * T * (((N - n : ℕ) : ℝ) / (2 * x)))) := by gcongr
        _ = (16 * W * x / (π * T)) * (1 / ((N - n : ℕ) : ℝ)) := by
            field_simp [Real.pi_pos.ne', hT0.ne', hx0.ne', hNsub_pos.ne']; ring
    · rcases h with ⟨⟨_, _⟩, hlt1, hlt2⟩
      have hx_lt_n : x < (n : ℝ) := lt_of_lt_of_le hxN1 (by exact_mod_cast hgtN1.le)
      have hlog_ge : ((n - (N + 1) : ℕ) : ℝ) / (2 * x) ≤ |Real.log (x / (n : ℝ))| := by
        have hinv : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
          rw [Real.log_div hx0.ne' hn0.ne', Real.log_div hn0.ne' hx0.ne']; ring
        rw [hinv, abs_neg, abs_of_pos (Real.log_pos ((one_lt_div hx0).mpr hx_lt_n))]
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hx0)
        rw [inv_div] at h1
        have h2 : 1 - x / (n : ℝ) = ((n : ℝ) - x) / (n : ℝ) := by field_simp [hn0.ne']
        rw [h2] at h1
        have h3 : ((n - (N + 1) : ℕ) : ℝ) ≤ (n : ℝ) - x := by
          rw [Nat.cast_sub hgtN1.le]; push_cast; linarith
        calc ((n - (N + 1) : ℕ) : ℝ) / (2 * x) ≤ ((n : ℝ) - x) / (2 * x) := by gcongr
          _ ≤ ((n : ℝ) - x) / (n : ℝ) := by gcongr
          _ ≤ Real.log ((n : ℝ) / x) := h1
      have hpow_le : (x / (n : ℝ)) ^ c ≤ 8 := by
        have hy2 : x / (n : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hn0]; linarith
        calc (x / (n : ℝ)) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by positivity) hy2 hc0.le
          _ ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
          _ = 8 := by norm_num
      have hdn := hW n hn1 hlt2
      have hnsub_pos : (0 : ℝ) < ((n - (N + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hgtN1
      calc w n * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
          ≤ W * (8 / (π * T * (((n - (N + 1) : ℕ) : ℝ) / (2 * x)))) := by gcongr
        _ = (16 * W * x / (π * T)) * (1 / ((n - (N + 1) : ℕ) : ℝ)) := by
            field_simp [Real.pi_pos.ne', hT0.ne', hx0.ne', hnsub_pos.ne']; ring
    · exfalso; omega
    · positivity
    · positivity
    · positivity
  have hsum1 := Finset.sum_le_sum hmid_term
  rw [← Finset.mul_sum] at hsum1
  have hharm_sum :
      ∑ n ∈ Finset.Icc 1 (2 * N + 2),
        (if n < N then 1 / ((N - n : ℕ) : ℝ)
         else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) ≤
      2 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ)) := by
    have hsplit_sum :
        ∑ n ∈ Finset.Icc 1 (2 * N + 2),
          (if n < N then 1 / ((N - n : ℕ) : ℝ)
           else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) ≤
        (∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (· < N), (1 : ℝ) / ((N - n : ℕ) : ℝ)) +
        (∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (N + 1 < ·), (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ)) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases h1 : n < N
      · have h2 : ¬ N + 1 < n := by omega
        simp [h1, h2]
      · by_cases h2 : N + 1 < n
        · simp [h1, h2]
        · simp [h1, h2]
    have hleft_le :
        ∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (· < N), (1 : ℝ) / ((N - n : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) := by
      let S := (Finset.Icc 1 (2 * N + 2)).filter (· < N)
      have hinj : Set.InjOn (fun n : ℕ => N - n) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      have himg : S.image (fun n => N - n) ⊆ Finset.Icc 1 (2 * N + 2) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        omega
      calc ∑ n ∈ S, (1 : ℝ) / ((N - n : ℕ) : ℝ)
          = ∑ k ∈ S.image (fun n => N - n), (1 : ℝ) / (k : ℝ) :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have hright_le :
        ∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (N + 1 < ·), (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) := by
      let S := (Finset.Icc 1 (2 * N + 2)).filter (N + 1 < ·)
      have hinj : Set.InjOn (fun n : ℕ => n - (N + 1)) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      have himg : S.image (fun n => n - (N + 1)) ⊆ Finset.Icc 1 (2 * N + 2) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        omega
      calc ∑ n ∈ S, (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ)
          = ∑ k ∈ S.image (fun n => n - (N + 1)), (1 : ℝ) / (k : ℝ) :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have hharm := sum_inv_Icc_le (2 * N + 2) (by omega)
    linarith
  exact hsum1.trans (mul_le_mul_of_nonneg_left hharm_sum (by positivity))

lemma tsum_weight_le {a : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hlog : ∀ n : ℕ, ‖a n‖ ≤ Real.log n) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (1 + δ)) ∧
    ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ (1 + δ) ≤ (2 / δ) * (1 + 1 / (δ / 2)) := by
  let g : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ / 2))
  have hg : Summable g := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ / 2))) := by
      have := Real.summable_nat_rpow_inv.mpr (show 1 < 1 + δ / 2 by linarith)
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using this
    exact h1.of_nonneg_of_le (fun n => by dsimp [g]; split_ifs <;> positivity)
      (fun n => by dsimp [g]; split_ifs <;> [positivity; exact le_rfl])
  have hle : ∀ n : ℕ, ‖a n‖ / (n : ℝ) ^ (1 + δ) ≤ (2 / δ) * g n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [g, Real.zero_rpow (show (1 + δ) ≠ 0 by linarith)]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hgn : g n = (n : ℝ) ^ (-(1 + δ / 2)) := by simp [g, hn.ne']
      rw [hgn]
      have hlogn : Real.log n ≤ (2 / δ) * (n : ℝ) ^ (δ / 2) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) ^ (δ / 2) by positivity)
        rw [Real.log_rpow hn0] at h1
        calc Real.log n = (2 / δ) * (δ / 2 * Real.log n) := by field_simp
          _ ≤ (2 / δ) * ((n : ℝ) ^ (δ / 2) - 1) := by gcongr
          _ ≤ (2 / δ) * (n : ℝ) ^ (δ / 2) := by gcongr; linarith
      have hpow : (n : ℝ) ^ (δ / 2) / (n : ℝ) ^ (1 + δ) = (n : ℝ) ^ (-(1 + δ / 2)) := by
        rw [← Real.rpow_sub hn0]; congr 1; ring
      calc ‖a n‖ / (n : ℝ) ^ (1 + δ) ≤ ((2 / δ) * (n : ℝ) ^ (δ / 2)) / (n : ℝ) ^ (1 + δ) := by
            gcongr; exact (hlog n).trans hlogn
        _ = (2 / δ) * ((n : ℝ) ^ (δ / 2) / (n : ℝ) ^ (1 + δ)) := by ring
        _ = (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2)) := by rw [hpow]
  have hs : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (1 + δ)) :=
    (hg.mul_left (2 / δ)).of_nonneg_of_le (fun n => by positivity) hle
  refine ⟨hs, ?_⟩
  have h1 := hs.tsum_le_tsum hle (hg.mul_left (2 / δ))
  rw [tsum_mul_left] at h1
  have h2 := PortE.tsum_nat_rpow_neg_le (show 1 < 1 + δ / 2 by linarith)
  have h3 : (1 + δ / 2) - 1 = δ / 2 := by ring
  rw [h3] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Truncated Perron formula for a weight bounded by `log n`. -/
lemma perron_error_gen {a : ℕ → ℂ} {F : ℂ → ℂ} {x T : ℝ} (hx : 2 ≤ x) (hT1 : 1 ≤ T)
    (ha0 : a 0 = 0) (hlog : ∀ n : ℕ, ‖a n‖ ≤ Real.log n)
    (hF : ∀ t : ℝ, F (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, a n / (n : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I)) :
    ‖∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n -
      (1 / (2 * (π : ℂ))) *
        (∫ t : ℝ in (-T)..T,
          F (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) *
            (x : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) /
            (((1 + 1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      100 * (x * (Real.log (2 * x)) ^ 2 / T + Real.log (2 * x)) := by
  set c : ℝ := 1 + 1 / Real.log x with hc_def
  have hx0 : 0 < x := by linarith
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlxpos : 0 < Real.log x := by linarith
  have hc1 : 1 < c := by have : 0 < 1 / Real.log x := by positivity
                         linarith
  have hc0 : 0 < c := by linarith
  have hc2 : c ≤ 3 := by
    have : 1 / Real.log x ≤ 2 := by
      rw [div_le_iff₀ hlxpos]; linarith
    linarith
  have hT0 : 0 < T := by linarith
  set W : ℝ := Real.log (2 * x) with hW_def
  have hW1 : 1 ≤ W := by
    have h4 : Real.log 4 ≤ W := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlxW : Real.log x ≤ W := Real.log_le_log hx0 (by linarith)
  obtain ⟨hsum_d, hS⟩ := tsum_weight_le (a := a) (δ := 1 / Real.log x) (by positivity) hlog
  rw [← hc_def] at hsum_d hS
  set Z2 : ℝ := ∑' n : ℕ, ‖a n‖ / (n : ℝ) ^ c
  have hZ2 : Z2 ≤ 6 * W ^ 2 := by
    have h1 : (2 / (1 / Real.log x)) * (1 + 1 / ((1 / Real.log x) / 2)) =
        2 * Real.log x * (1 + 2 * Real.log x) := by field_simp
    rw [h1] at hS
    nlinarith
  have hxc : x ^ c ≤ 3 * x := by
    rw [hc_def, Real.rpow_add hx0, Real.rpow_one]
    have : x ^ (1 / Real.log x) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; field_simp
    rw [this]
    have := Real.exp_one_lt_d9
    nlinarith
  rw [perron_swap_gen hx0 hc0 hT0 ha0 hF hsum_d]
  let N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  let ind : ℕ → ℂ := fun n => if 1 ≤ n ∧ n ≤ N then a n else 0
  have hsum_ind : Summable ind := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    simp [ind, hn]
  have hD_tsum : ∑ n ∈ Finset.range (N + 1), a n = ∑' n : ℕ, ind n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_range] at hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [ind, ha0]
      · simp [ind, show 1 ≤ n by omega, show n ≤ N by omega]
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp [ind]; intro _; omega
  have hsum_per : Summable (fun n : ℕ => a n * perronInt (x / (n : ℝ)) c T) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ =>
        (2 * T * x ^ c / c) * (‖a n‖ / (n : ℝ) ^ c)) (hsum_d.mul_left _) fun n => ?_
    cases n with
    | zero => simp [ha0]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx0 hkpos
      rw [norm_mul]
      unfold perronInt
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖(((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
          (x / ((k + 1 : ℕ) : ℝ)) ^ c / c := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hdivpos]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hc0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen, Real.div_rpow hx0.le hkpos.le] at hi
      have h1 : 1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T)) ≤
          2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c := by
        have hπ1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
        have h1' : 1 / (2 * π) * (2 * T) ≤ 2 * T := by
          have : 1 / (2 * π) * (2 * T) = T / π := by field_simp [Real.pi_pos.ne']
          rw [this]
          have : T / π ≤ T := div_le_self hT0.le hπ1
          linarith
        calc 1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T))
            = (1 / (2 * π) * (2 * T)) * (x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
          _ ≤ (2 * T) * (x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by gcongr
          _ = 2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c := by ring
      calc ‖a (k + 1)‖ * (1 / (2 * π) *
              ‖∫ t : ℝ in (-T)..T,
                (((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)‖)
          ≤ ‖a (k + 1)‖ * (1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T))) := by
            gcongr
        _ ≤ ‖a (k + 1)‖ * (2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by gcongr
        _ = 2 * T * x ^ c / c * (‖a (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
  rw [hD_tsum, ← hsum_ind.tsum_sub hsum_per]
  let Bnear : ℕ → ℝ := fun n =>
    if n = N ∨ n = N + 1 then 9 * ‖a n‖ else 0
  let Bmid : ℕ → ℝ := fun n =>
    if (n ≠ N ∧ n ≠ N + 1) ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x then
      ‖a n‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
    else 0
  let Bfar : ℕ → ℝ := fun n =>
    (2 * x ^ c / (π * T)) * (‖a n‖ / (n : ℝ) ^ c)
  have hterm_le : ∀ n : ℕ,
      ‖ind n - a n * perronInt (x / (n : ℝ)) c T‖ ≤
        Bnear n + Bmid n + Bfar n := by
    intro n
    have hBnear_nn : 0 ≤ Bnear n := by dsimp [Bnear]; split_ifs <;> positivity
    have hBmid_nn : 0 ≤ Bmid n := by dsimp [Bmid]; split_ifs <;> positivity
    have hBfar_nn : 0 ≤ Bfar n := by dsimp [Bfar]; positivity
    cases n with
    | zero =>
      have hz : ‖ind 0 - a 0 * perronInt (x / ((0 : ℕ) : ℝ)) c T‖ = 0 := by
        simp [ind, ha0]
      linarith
    | succ k =>
      set m : ℕ := k + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hypos : 0 < x / (m : ℝ) := div_pos hx0 hmpos
      by_cases hnear : m = N ∨ m = N + 1
      · have hy1 : 1 / 2 ≤ x / (m : ℝ) := by
          rw [le_div_iff₀ hmpos]
          rcases hnear with hmN | hmN1
          · rw [hmN]; linarith
          · rw [hmN1]; push_cast; linarith
        have hy2 : x / (m : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hmpos]
          rcases hnear with hmN | hmN1
          · rw [hmN]; have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
            linarith
          · rw [hmN1]; push_cast; linarith
        have hp := norm_perronInt_near_one hy1 hy2 hc0 hc2 hT1
        have hle9 : ‖ind m - a m * perronInt (x / (m : ℝ)) c T‖ ≤ 9 * ‖a m‖ := by
          by_cases hleN : m ≤ N
          · have hind : ind m = a m := by
              dsimp [ind]; rw [if_pos ⟨hm1, hleN⟩]
            rw [hind]
            have htri := norm_sub_le (a m) (a m * perronInt (x / (m : ℝ)) c T)
            rw [norm_mul] at htri
            have hmul := mul_le_mul_of_nonneg_left hp (norm_nonneg (a m))
            linarith
          · have hind : ind m = 0 := by
              dsimp [ind]; rw [if_neg (fun h => hleN h.2)]
            rw [hind, zero_sub, norm_neg, norm_mul]
            have hmul := mul_le_mul_of_nonneg_left hp (norm_nonneg (a m))
            have := norm_nonneg (a m)
            linarith
        have hBn : Bnear m = 9 * ‖a m‖ := by simp [Bnear, hnear]
        linarith
      · push Not at hnear
        have hbase : ‖ind m - a m * perronInt (x / (m : ℝ)) c T‖ ≤
            ‖a m‖ * ((x / (m : ℝ)) ^ c / (π * T * |Real.log (x / (m : ℝ))|)) := by
          by_cases hleN : m ≤ N
          · have hlt : m < N := lt_of_le_of_ne hleN hnear.1
            have hm_lt_x : (m : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hlt) hNx
            have hy_gt : 1 < x / (m : ℝ) := (one_lt_div hmpos).mpr hm_lt_x
            have hind : ind m = a m := by
              dsimp [ind]; rw [if_pos ⟨hm1, hleN⟩]
            rw [hind]
            have hfac : a m - a m * perronInt (x / (m : ℝ)) c T =
                -(a m * (perronInt (x / (m : ℝ)) c T - 1)) := by ring
            rw [hfac, norm_neg, norm_mul, abs_of_pos (Real.log_pos hy_gt)]
            exact mul_le_mul_of_nonneg_left (norm_perronInt_gt_one_sub_one hy_gt hc0 hT0) (norm_nonneg _)
          · have hgt : N + 1 < m := by omega
            have hx_lt_m : x < (m : ℝ) := lt_of_lt_of_le hxN1 (by exact_mod_cast hgt.le)
            have hy_lt : x / (m : ℝ) < 1 := (div_lt_one hmpos).mpr hx_lt_m
            have hind : ind m = 0 := by
              dsimp [ind]; rw [if_neg (fun h => hleN h.2)]
            rw [hind, zero_sub, norm_neg, norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_perronInt_lt_one hypos hy_lt hc0 hT0) (norm_nonneg _)
        by_cases hmid : x / 2 < (m : ℝ) ∧ (m : ℝ) < 2 * x
        · have hBm : Bmid m = ‖a m‖ *
              ((x / (m : ℝ)) ^ c / (π * T * |Real.log (x / (m : ℝ))|)) := by
            simp [Bmid, hnear, hmid]
          linarith
        · have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hlog_ge : (1 : ℝ) / 2 ≤ |Real.log (x / (m : ℝ))| := by
            rcases not_and_or.mp hmid with hle | hge
            · push Not at hle
              have hy2 : 2 ≤ x / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by linarith)
              have hl : Real.log 2 ≤ Real.log (x / (m : ℝ)) := Real.log_le_log (by norm_num) hy2
              rw [abs_of_pos (by linarith)]
              linarith
            · push Not at hge
              have hy2 : 2 ≤ (m : ℝ) / x := (le_div_iff₀ hx0).mpr (by linarith)
              have hl : Real.log 2 ≤ Real.log ((m : ℝ) / x) := Real.log_le_log (by norm_num) hy2
              have hinv : Real.log (x / (m : ℝ)) = -Real.log ((m : ℝ) / x) := by
                rw [Real.log_div hx0.ne' hmpos.ne', Real.log_div hmpos.ne' hx0.ne']; ring
              rw [hinv, abs_neg, abs_of_pos (by linarith)]
              linarith
          have hfar_le :
              ‖a m‖ * ((x / (m : ℝ)) ^ c / (π * T * |Real.log (x / (m : ℝ))|)) ≤
              Bfar m := by
            dsimp only [Bfar]
            rw [Real.div_rpow hx0.le hmpos.le]
            calc ‖a m‖ * (x ^ c / (m : ℝ) ^ c / (π * T * |Real.log (x / (m : ℝ))|))
                ≤ ‖a m‖ * (x ^ c / (m : ℝ) ^ c / (π * T * (1 / 2))) := by gcongr
              _ = 2 * x ^ c / (π * T) * (‖a m‖ / (m : ℝ) ^ c) := by ring
          linarith
  have hsum_Bnear : Summable Bnear := by
    refine summable_of_ne_finset_zero (s := {N, N + 1}) fun n hn => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    simp [Bnear, hn]
  have hBmid_zero : ∀ n ∉ Finset.Icc 1 (2 * N + 2), Bmid n = 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    dsimp only [Bmid]
    split_ifs with h
    · exfalso
      rcases h with ⟨_, hlt1, hlt2⟩
      have h1 : 1 ≤ n := Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.cast_zero] at hlt1; linarith)
      have h2 : n ≤ 2 * N + 2 := by
        have : (n : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact (Nat.cast_lt.mp this).le
      exact hn ⟨h1, h2⟩
    · rfl
  have hsum_Bmid : Summable Bmid := summable_of_ne_finset_zero hBmid_zero
  have hsum_Bfar : Summable Bfar := hsum_d.mul_left _
  have hsum_B : Summable (fun n => Bnear n + Bmid n + Bfar n) :=
    (hsum_Bnear.add hsum_Bmid).add hsum_Bfar
  have hsum_norm : Summable (fun n => ‖ind n - a n * perronInt (x / (n : ℝ)) c T‖) :=
    hsum_B.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  have hmain : ‖∑' n : ℕ, (ind n - a n * perronInt (x / (n : ℝ)) c T)‖ ≤
      (∑' n, Bnear n) + (∑' n, Bmid n) + (∑' n, Bfar n) := by
    have h1 := (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hsum_B)
    rwa [(hsum_Bnear.add hsum_Bmid).tsum_add hsum_Bfar, hsum_Bnear.tsum_add hsum_Bmid] at h1
  have haW : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * x → ‖a n‖ ≤ W := by
    intro n hn hn2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact (hlog n).trans (Real.log_le_log hn0 hn2)
  have hbound_near : ∑' n, Bnear n ≤ 18 * W := by
    rw [tsum_eq_sum (s := {N, N + 1})]
    · rw [Finset.sum_pair (by omega : N ≠ N + 1)]
      simp only [Bnear, true_or, or_true, ↓reduceIte]
      have h1 := haW N hN1 (by linarith)
      have h2 := haW (N + 1) (by omega) (by push_cast; linarith)
      linarith
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      simp [Bnear, hn]
  have hbound_far : ∑' n, Bfar n ≤ (36 / π) * (x * W ^ 2 / T) := by
    dsimp only [Bfar]
    rw [tsum_mul_left]
    have hZ0 : 0 ≤ Z2 := tsum_nonneg (fun n => by positivity)
    calc 2 * x ^ c / (π * T) * Z2 ≤ 2 * (3 * x) / (π * T) * (6 * W ^ 2) := by gcongr
      _ = (36 / π) * (x * W ^ 2 / T) := by field_simp; ring
  have hbound_mid : ∑' n, Bmid n ≤ (128 / π) * (x * W ^ 2 / T) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (2 * N + 2)) (fun n hn => hBmid_zero n hn)]
    have h := perron_mid_sum_gen (w := fun n => ‖a n‖) (W := W) (c := c) (x := x) (T := T)
      (fun n => norm_nonneg _) (fun n hn hn2 => haW n hn hn2.le) (by linarith) hc0 hc2 hx hT0
    have hlogN : 1 + Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ 4 * W := by
      have h2N : ((2 * N + 2 : ℕ) : ℝ) ≤ 2 * (2 * x) := by push_cast; linarith
      have hl : Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ Real.log 2 + W := by
        rw [hW_def, ← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) h2N
      linarith
    refine h.trans ?_
    calc 16 * W * x / (π * T) * (2 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ)))
        ≤ 16 * W * x / (π * T) * (2 * (4 * W)) := by gcongr
      _ = (128 / π) * (x * W ^ 2 / T) := by field_simp; ring
  have hπ : (164 : ℝ) / π ≤ 100 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have hq : 0 ≤ x * W ^ 2 / T := by positivity
  calc ‖∑' n : ℕ, (ind n - a n * perronInt (x / (n : ℝ)) c T)‖
      ≤ (∑' n, Bnear n) + (∑' n, Bmid n) + (∑' n, Bfar n) := hmain
    _ ≤ 18 * W + (128 / π) * (x * W ^ 2 / T) + (36 / π) * (x * W ^ 2 / T) := by
        linarith [hbound_near, hbound_mid, hbound_far]
    _ = 18 * W + (164 / π) * (x * W ^ 2 / T) := by ring
    _ ≤ 100 * (x * W ^ 2 / T + W) := by nlinarith

lemma final_bound (d : ℕ) [NeZero d] (hd : 2 < d) (χ : DirichletCharacter ℂ d)
    (y : ℝ) (hy : 2 ≤ y) (T : ℝ) (hT : 2 ≤ T) :
    ‖∑ n ∈ Finset.range (⌊y⌋₊ + 1), χ (n : ZMod d) * (vonMangoldt n : ℂ) -
      (((1 / (2 * π) : ℝ) : ℂ) * ∫ t in (-T)..T,
        -(deriv χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I) /
            χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I)) *
          (y : ℂ) ^ (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I) /
          (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      100 * (y * (Real.log ((d : ℝ) * y)) ^ 2 / T +
        y ^ (1 / 2 : ℝ) * (Real.log ((d : ℝ) * y)) ^ 2) := by
  have hy0 : 0 < y := by linarith
  have hlypos : 0 < Real.log y := Real.log_pos (by linarith)
  have ha0 : (fun n : ℕ => χ (n : ZMod d) * (vonMangoldt n : ℂ)) 0 = 0 := by simp
  have hlog : ∀ n : ℕ, ‖(fun n : ℕ => χ (n : ZMod d) * (vonMangoldt n : ℂ)) n‖ ≤ Real.log n := by
    intro n
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    have h1 := χ.norm_le_one (n : ZMod d)
    have h2 : vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
    have h3 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have h4 := norm_nonneg (χ (n : ZMod d))
    nlinarith
  have hF : ∀ t : ℝ,
      (fun s : ℂ => -(deriv χ.LFunction s / χ.LFunction s))
          (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I) =
        ∑' n : ℕ, (fun n : ℕ => χ (n : ZMod d) * (vonMangoldt n : ℂ)) n /
          (n : ℂ) ^ (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I) := by
    intro t
    set s : ℂ := ((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * I with hs
    have hre : 1 < s.re := by
      have : s.re = 1 + 1 / Real.log y := by simp [s]
      rw [this]
      have : 0 < 1 / Real.log y := by positivity
      linarith
    simp only
    rw [χ.LFunction_eq_LSeries hre, χ.deriv_LFunction_eq_deriv_LSeries hre, ← neg_div,
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre, LSeries]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_def]
    split_ifs with h
    · simp [h]
    · rfl
  have h := perron_error_gen (a := fun n : ℕ => χ (n : ZMod d) * (vonMangoldt n : ℂ))
    (F := fun s : ℂ => -(deriv χ.LFunction s / χ.LFunction s)) (x := y) (T := T) hy (by linarith)
    ha0 hlog hF
  have hcoe : (((1 / (2 * π) : ℝ) : ℂ)) = 1 / (2 * (π : ℂ)) := by push_cast; ring
  rw [hcoe]
  refine h.trans ?_
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hW1 : 1 ≤ Real.log (2 * y) := by
    have h4 : Real.log 4 ≤ Real.log (2 * y) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hWL : Real.log (2 * y) ≤ Real.log ((d : ℝ) * y) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hy12 : (1 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hT0 : 0 < T := by linarith
  have hsq : Real.log (2 * y) ^ 2 ≤ Real.log ((d : ℝ) * y) ^ 2 := by gcongr
  have h1 : y * Real.log (2 * y) ^ 2 / T ≤ y * Real.log ((d : ℝ) * y) ^ 2 / T := by gcongr
  have hL1 : 1 ≤ Real.log ((d : ℝ) * y) := by linarith
  have h2 : Real.log (2 * y) ≤ y ^ (1 / 2 : ℝ) * Real.log ((d : ℝ) * y) ^ 2 := by nlinarith
  linarith

end
end PortP


end PerronSection

section
noncomputable section

namespace E5Zeta23

namespace DigammaSeries

open Complex Filter Topology

def wTerm (n : ℕ) (z : ℂ) : ℂ := (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1

set_option maxHeartbeats 1600000 in
lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + wTerm n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by
  unfold wTerm
  ring

set_option maxHeartbeats 1600000 in
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]

set_option maxHeartbeats 1600000 in
lemma norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
  set w : ℂ := z / ((n : ℂ) + 1) with hwdef
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hwnorm : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [hwdef, norm_div, norm_natCast_add_one]
  have hwn : ‖w‖ ≤ 1 := by
    rw [hwnorm, div_le_one hn1]
    exact h
  have hr : ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
    have hx : ‖(-w : ℂ)‖ ≤ 1 := by rwa [norm_neg]
    have h2 := norm_exp_sub_one_sub_id_le hx
    rw [norm_neg] at h2
    calc ‖Complex.exp (-w) - 1 + w‖ = ‖Complex.exp (-w) - 1 - (-w)‖ := by ring_nf
      _ ≤ ‖w‖ ^ 2 := h2
  have hident : wTerm n z = (Complex.exp (-w) - 1 + w) - w ^ 2
      + w * (Complex.exp (-w) - 1 + w) := by
    unfold wTerm
    ring
  have hnw2 : ‖(w : ℂ) ^ 2‖ = ‖w‖ ^ 2 := norm_pow _ _
  calc ‖wTerm n z‖
      ≤ ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ + ‖w * (Complex.exp (-w) - 1 + w)‖ := by
        rw [hident]
        exact norm_add_le _ _
    _ ≤ (‖w‖ ^ 2 + ‖w‖ ^ 2) + ‖w‖ * ‖w‖ ^ 2 := by
        have h1 : ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
          calc ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖
              ≤ ‖Complex.exp (-w) - 1 + w‖ + ‖(w : ℂ) ^ 2‖ := norm_sub_le _ _
            _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
                rw [hnw2]
                exact add_le_add hr le_rfl

        have h2 : ‖w * (Complex.exp (-w) - 1 + w)‖ ≤ ‖w‖ * ‖w‖ ^ 2 := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        linarith
    _ ≤ 3 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwn, sq_nonneg ‖w‖]
    _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hwnorm]

set_option maxHeartbeats 1600000 in
lemma summable_wBound (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
      have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at this
    have := (summable_nat_add_iff 1).mpr h2
    simpa [add_comm] using this
  have h3 : (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2)
      = fun n : ℕ => (3 * R ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
    funext n
    rw [div_pow]
    ring
  rw [h3]
  exact h1.mul_left _

set_option maxHeartbeats 1600000 in
lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖wTerm n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine norm_wTerm_le ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith

set_option maxHeartbeats 1600000 in
lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + wTerm n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)

set_option maxHeartbeats 1600000 in
lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]

set_option maxHeartbeats 1600000 in
lemma inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN

  have hprod : ∏ n ∈ Finset.range N, (1 + wTerm n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    calc ∏ n ∈ Finset.range N, (1 + wTerm n z)
        = ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
            * Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_congr rfl fun n _ => one_add_wTerm n z
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * ∏ n ∈ Finset.range N, Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_mul_distrib
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * Complex.exp (∑ n ∈ Finset.range N, -(z / ((n : ℂ) + 1))) := by
          rw [Complex.exp_sum]
      _ = _ := by rw [← Finset.sum_neg_distrib]

  have hfact_ne : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNz : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hNz]
    congr 2
    rw [show ((N : ℂ)) = (((N : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hNR.le).symm
  have hdenom : ∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))
      = z * ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ']
    rw [Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    ring
  have hfactprod : ((N.factorial : ℕ) : ℂ) = ∏ n ∈ Finset.range N, ((n : ℂ) + 1) := by
    rw [show N.factorial = ∏ n ∈ Finset.range N, (n + 1) from
      (Finset.prod_range_add_one_eq_factorial N).symm]
    push_cast
    rfl
  have hfrac : ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
      = (∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1))) / ((N.factorial : ℕ) : ℂ) := by
    have h1 : ∀ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
        = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) := by
      intro n _
      have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, hfactprod]
  have hsumcast : (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    push_cast
    rfl
  have hzsum : ∑ m ∈ Finset.range N, z / ((m : ℂ) + 1)
      = z * ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

  rw [Complex.GammaSeq, hprod, hfrac, hdenom, hcpow, hzsum, ← hsumcast]
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  set A : ℂ := ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) with hA
  set E1 : ℂ := Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) * z)
    with hE1
  set E2 : ℂ := Complex.exp (((Real.log N : ℝ) : ℂ) * z) with hE2
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE2ne : E2 ≠ 0 := Complex.exp_ne_zero _
  have hexpneg : Complex.exp (-(z * (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)))
      = E1⁻¹ := by
    rw [hE1, ← Complex.exp_neg]
    congr 1
    ring
  rw [hexpneg]
  field_simp

set_option maxHeartbeats 1600000 in
theorem inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hL : Tendsto (fun N => (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hzero)
  have hhar : Tendsto (fun N : ℕ =>
      ((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
    rw [harmonic_cast_eq]
  have hexp : Tendsto (fun N : ℕ => Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) := by
    have h2 : Tendsto (fun N : ℕ =>
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hhar
    exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const z)
  have hP : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (∏' n : ℕ, (1 + wTerm n z))) :=
    (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat
  have hRHS : Tendsto (fun N : ℕ => z * Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
        * ∏' n : ℕ, (1 + wTerm n z))) :=
    (tendsto_const_nhds.mul hexp).mul hP
  have heq : ∀ᶠ N in atTop, (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact inv_gammaSeq_eq hz hN
  exact tendsto_nhds_unique (hL.congr' heq) hRHS

set_option maxHeartbeats 1600000 in
lemma logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
    have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
    push_cast at this ⊢
    convert this using 2
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
    rw [add_assoc]
    exact hzn
  have hfun : (fun s => 1 + wTerm n s)
      = fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))) := by
    funext s
    exact one_add_wTerm n s
  rw [hfun]
  have h1z : (1 + z / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hd1 : HasDerivAt (fun s : ℂ => 1 + s / ((n : ℂ) + 1)) (1 / ((n : ℂ) + 1)) z := by
    have h3 := ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).const_add 1
    simpa [one_div] using h3
  have hd2 : HasDerivAt (fun s : ℂ => Complex.exp (-(s / ((n : ℂ) + 1))))
      (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1)))) z := by
    have hlin : HasDerivAt (fun s : ℂ => -(s / ((n : ℂ) + 1))) (-(1 / ((n : ℂ) + 1))) z := by
      exact ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).neg
    have h5 := hlin.cexp
    simpa [mul_comm] using h5
  have hprod : HasDerivAt
      (fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))))
      (1 / ((n : ℂ) + 1) * Complex.exp (-(z / ((n : ℂ) + 1)))
        + (1 + z / ((n : ℂ) + 1)) * (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1))))) z :=
    hd1.mul hd2
  unfold logDeriv
  rw [Pi.div_apply, hprod.deriv]
  have hexpne : Complex.exp (-(z / ((n : ℂ) + 1))) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (1 : ℂ) + (n : ℂ) + z ≠ 0 := by
    intro h
    apply hzn'
    linear_combination h
  field_simp [h3]
  have h4 : ((1 : ℂ) + (n : ℂ) + z) * ((1 + (n : ℂ) + z)⁻¹) = 1 := mul_inv_cancel₀ h3
  linear_combination (-z) * h4

set_option maxHeartbeats 1600000 in
theorem summable_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  refine Summable.of_norm ?_
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
  · have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
        have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
          funext n
          rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rwa [heq] at h3
      have h4 := (summable_nat_add_iff 1).mpr h2
      simpa [add_comm] using h4
    exact h1.mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hzn
    have hident : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)
        = z / (((n : ℂ) + 1) * (z + n + 1)) := by
      field_simp
      ring
    have h2n : 2 * ‖z‖ ≤ (n : ℝ) := by
      calc 2 * ‖z‖ ≤ (⌈2 * ‖z‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have hlow : ((n : ℝ) + 1) / 2 ≤ ‖z + (n : ℂ) + 1‖ := by
      have h1 : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖z + (n : ℂ) + 1‖ := by
        have h2 := norm_sub_le (z + (n : ℂ) + 1) z
        have h3 : (z + (n : ℂ) + 1) - z = ((n : ℂ) + 1) := by ring
        rw [h3] at h2
        linarith
      rw [norm_natCast_add_one] at h1
      linarith [norm_nonneg z]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hident, norm_div, norm_mul,
      norm_natCast_add_one]
    calc ‖z‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ) + 1‖)
        ≤ ‖z‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by
          gcongr
      _ = 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
          field_simp

set_option maxHeartbeats 1600000 in
theorem hasSum_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
  set γc : ℂ := ((Real.eulerMascheroniConstant : ℝ) : ℂ) with hγc
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  set U : Set ℂ := Metric.ball (0 : ℂ) (‖z‖ + 1) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    rw [hU, Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg z]
  have htend : MultipliableLocallyUniformlyOn (fun n (s : ℂ) => 1 + wTerm n s) U := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add hUopen
      (summable_wBound (‖z‖ + 1)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖ + 1⌉₊] with n hn x hx
      have hx1 : ‖x‖ ≤ ‖z‖ + 1 := by
        rw [hU, Metric.mem_ball, dist_zero_right] at hx
        linarith
      have hn1 : ‖z‖ + 1 ≤ (n : ℝ) + 1 := by
        calc ‖z‖ + 1 ≤ (⌈‖z‖ + 1⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
          _ ≤ (n : ℝ) + 1 := by linarith
      calc ‖wTerm n x‖ ≤ 3 * (‖x‖ / ((n : ℝ) + 1)) ^ 2 :=
            norm_wTerm_le (le_trans hx1 hn1)
        _ ≤ 3 * ((‖z‖ + 1) / ((n : ℝ) + 1)) ^ 2 := by
            gcongr
    · intro n
      have hc : Continuous (wTerm n) := by
        unfold wTerm
        fun_prop
      exact hc.continuousOn
  have hfne : ∀ n : ℕ, (fun s : ℂ => 1 + wTerm n s) z ≠ 0 := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    simp only [one_add_wTerm]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hgne : z * Complex.exp (γc * z) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hPne : (∏' n : ℕ, (1 + wTerm n z)) ≠ 0 := by
    intro h
    have h2 := inv_gamma_eq_prod hz
    rw [← hγc, h, mul_zero] at h2
    exact inv_ne_zero hΓne h2
  have hsummable : Summable fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z := by
    have hcongr : (fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z)
        = fun n : ℕ => -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [hcongr]
    exact (summable_digamma_series hz).neg
  have hlogP : logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z
      = ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    refine logDeriv_tprod_eq_tsum hUopen hzU hfne ?_ hsummable htend hPne
    intro n
    have hd : Differentiable ℂ fun s : ℂ => 1 + wTerm n s := by
      unfold wTerm
      fun_prop
    exact hd.differentiableOn
  have hgdiff : Differentiable ℂ fun s : ℂ => s * Complex.exp (γc * s) := by
    fun_prop
  have hPdiff : DifferentiableAt ℂ (fun s => ∏' n : ℕ, (1 + wTerm n s)) z := by
    have hev : (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s)))
        =ᶠ[nhds z] (fun s => ∏' n : ℕ, (1 + wTerm n s)) := by
      filter_upwards [hopenZ.mem_nhds hz] with s hs
      have h2 := inv_gamma_eq_prod hs
      rw [← hγc] at h2
      have hsne : s * Complex.exp (γc * s) ≠ 0 :=
        mul_ne_zero (Complex.integerComplement.ne_zero hs) (Complex.exp_ne_zero _)
      rw [h2]
      exact mul_div_cancel_left₀ _ hsne
    have hd : DifferentiableAt ℂ
        (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s))) z := by
      refine DifferentiableAt.div ?_ (hgdiff z) hgne
      exact Complex.differentiable_one_div_Gamma z
    exact hd.congr_of_eventuallyEq hev.symm
  have hldinv : logDeriv (fun s => (Complex.Gamma s)⁻¹) z = -Complex.digamma z := by
    have h1 : logDeriv ((·⁻¹) ∘ Complex.Gamma) z
        = logDeriv (·⁻¹) (Complex.Gamma z) * deriv Complex.Gamma z := by
      refine logDeriv_comp ?_ (Complex.differentiableAt_Gamma z hzero)
      exact differentiableAt_inv hΓne
    rw [show (fun s => (Complex.Gamma s)⁻¹) = (·⁻¹) ∘ Complex.Gamma from rfl, h1, logDeriv_inv]
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp
  have hev2 : (fun s => (Complex.Gamma s)⁻¹)
      =ᶠ[nhds z] fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s) := by
    filter_upwards [hopenZ.mem_nhds hz] with s hs
    have h2 := inv_gamma_eq_prod hs
    rw [← hγc] at h2
    rw [h2]
  have hlogeq : logDeriv (fun s => (Complex.Gamma s)⁻¹) z
      = logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z := by
    unfold logDeriv
    rw [Pi.div_apply, Pi.div_apply, hev2.deriv_eq, hev2.eq_of_nhds]
  have hmul : logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z
      = logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z
        + logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z :=
    logDeriv_mul z hgne hPne (hgdiff z) hPdiff
  have hldg : logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z = 1 / z + γc := by
    have hder : HasDerivAt (fun s : ℂ => s * Complex.exp (γc * s))
        (1 * Complex.exp (γc * z) + z * (γc * Complex.exp (γc * z))) z := by
      have h1 : HasDerivAt (fun s : ℂ => Complex.exp (γc * s)) (γc * Complex.exp (γc * z)) z := by
        have hlin : HasDerivAt (fun s : ℂ => γc * s) γc z := by
          simpa using (hasDerivAt_id z).const_mul γc
        have h5 := hlin.cexp
        simpa [mul_comm] using h5
      exact (hasDerivAt_id z).mul h1
    unfold logDeriv
    rw [Pi.div_apply, hder.deriv]
    have he : Complex.exp (γc * z) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hmain : -Complex.digamma z
      = (1 / z + γc) + ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    rw [← hldinv, hlogeq, hmul, hldg, hlogP]
  have htsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      = Complex.digamma z + γc + 1 / z := by
    have h1 : ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z
        = ∑' n : ℕ, -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      congr 1
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [h1, tsum_neg] at hmain
    linear_combination hmain
  have h := (summable_digamma_series hz).hasSum
  rwa [htsum] at h

set_option maxHeartbeats 1600000 in
theorem digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) - 1 / z
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  rw [(hasSum_digamma_series hz).tsum_eq]
  ring

end DigammaSeries

end E5Zeta23

end
end
section
noncomputable section

namespace E5Zeta23

namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

set_option maxHeartbeats 1600000 in
theorem intervalIntegral_mul_const_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  intervalIntegral.integral_mul_const c f

set_option maxHeartbeats 1600000 in
theorem abs_im_le_norm_add {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + w)
  simpa using this

set_option maxHeartbeats 1600000 in
theorem re_add_pos {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
  simp; linarith

set_option maxHeartbeats 1600000 in
theorem add_mem_slitPlane {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_pos hw hx))

set_option maxHeartbeats 1600000 in
theorem add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
  fun h => by have := re_add_pos hw hx; rw [h] at this; simp at this

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_log_add {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
    have := (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

set_option maxHeartbeats 1600000 in
theorem integral_inv_add_eq_log_sub {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) := by
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + w)⁻¹) (uIcc m (m + 1)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact add_ne_zero hw (by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
    (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_log_add hw (by linarith [hx.1]))
    (hcont.intervalIntegrable)]

set_option maxHeartbeats 1600000 in
theorem inv_add_expand {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
    ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
  field_simp
  push_cast
  ring

def eps (w : ℂ) (m : ℝ) : ℂ :=
  ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))

set_option maxHeartbeats 1600000 in
theorem integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
  have hmw := add_ne_zero hw hm
  have hcongr : ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹ = ∫ x in m..(m + 1),
      (((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact inv_add_expand (add_ne_zero hw (by linarith [hx.1])) hmw
  rw [hcongr]
  have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have hR : IntervalIntegrable (fun x : ℝ =>
      ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
  have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
      = ((1 / 2 : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
    have e : (fun x : ℝ => ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2)
        = fun x : ℝ => ((x - m : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
      funext x; rw [div_eq_mul_inv]
    rw [e, intervalIntegral_mul_const_C, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
    simp only [sub_self, add_sub_cancel_left, integral_id]
    norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
    show m + 1 - m = (1 : ℝ) by ring, one_smul]
  unfold eps
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hmw := add_ne_zero hw hm
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  have ht0 : 0 < |w.im| := by linarith
  unfold eps
  calc ‖∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖
      ≤ ∫ x in m..(m + 1), ‖((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ x in m..(m + 1), (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          apply ContinuousOn.div (by fun_prop) (by fun_prop)
          intro x hx
          rw [uIcc_of_le (by linarith)] at hx
          exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
        · exact (by fun_prop : Continuous fun x : ℝ => (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|))
            |>.intervalIntegrable _ _
        · intro x hx
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hxw : |w.im| ≤ ‖(x : ℂ) + w‖ := abs_im_le_norm_add x
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hxw (by positivity)
    _ = 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
        simp only [sub_self, add_sub_cancel_left, integral_pow]
        norm_num
        field_simp

section Seq

variable {w : ℂ}

set_option maxHeartbeats 1600000 in
theorem natp1_re_pos (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
  simp; positivity

set_option maxHeartbeats 1600000 in
theorem natp1_ne_zero (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
  have := natp1_re_pos hw n; rw [h] at this; simp at this

set_option maxHeartbeats 1600000 in
theorem natp1_le_norm (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
  simp at h; linarith

set_option maxHeartbeats 1600000 in
theorem inv_natp1_eq (hw : 0 < w.re) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := integral_inv_add_eq hw hm
  have h2 := integral_inv_add_eq_log_sub hw hm
  rw [h2] at h1
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
  have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
  rw [e1, e2] at h1
  linear_combination (-1 : ℂ) * h1

def rho (w : ℂ) (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))

set_option maxHeartbeats 1600000 in
theorem inv_natp1_sq_eq (hw : 0 < w.re) (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
  have h1 := natp1_ne_zero hw n
  have h2 := natp1_ne_zero hw (n + 1)
  have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
  rw [e] at h2 ⊢
  unfold rho
  field_simp
  ring

set_option maxHeartbeats 1600000 in
theorem norm_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have h1 := natp1_ne_zero hw n
  have hn2 : |w.im| ≤ ‖(n : ℂ) + 2 + w‖ := by
    have := Complex.abs_im_le_norm ((n : ℂ) + 2 + w); simpa using this
  have ht0 : 0 < |w.im| := by linarith
  unfold rho
  rw [norm_div, norm_one, norm_mul, norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left hn2 (by positivity)

set_option maxHeartbeats 1600000 in
theorem norm_eps_natp1_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have := norm_eps_le hw ht (m := (n : ℝ) + 1) (by positivity)
  rw [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] at this
  exact this

set_option maxHeartbeats 1600000 in
theorem psum_eq (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
        - eps w ((n : ℝ) + 1) := by
    intro n _
    have A := inv_natp1_eq hw n
    have B := inv_natp1_sq_eq hw n
    rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
    linear_combination A + (1 / 2 : ℂ) * B
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem norm_sq_natp1_ge (hw : 0 < w.re) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((n : ℂ) + 1 + w).re = (n : ℝ) + 1 + w.re := by simp
  have him : ((n : ℂ) + 1 + w).im = w.im := by simp
  rw [hre, him]
  nlinarith

set_option maxHeartbeats 1600000 in
theorem inv_norm_sq_le_telescope (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) := by
  have h1 := norm_sq_natp1_ge hw n
  have ht0 : 0 < |w.im| := by linarith
  have hpos : 0 < ((n : ℝ) + 1) ^ 2 + w.im ^ 2 := by positivity
  have htele : 1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)
      = 1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|)) := by
    field_simp; ring
  rw [htele]
  have hsq : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + w.im ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos h1
    _ ≤ 2 * (1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|))) := by
        rw [hsq, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - |w.im|)]

set_option maxHeartbeats 1600000 in
theorem sum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| := by
  have ht0 : 0 < |w.im| := by linarith
  calc ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2
      ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) :=
        Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope hw ht n
    _ = 2 * (1 / |w.im| - 1 / ((N : ℝ) + |w.im|)) := by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
          rw [show ((i : ℝ) + 1 + |w.im|) = (((i + 1 : ℕ) : ℝ) + |w.im|) by push_cast; ring]),
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + |w.im|)) N]
        push_cast
        ring
    _ ≤ 2 / |w.im| := by
        have : 0 ≤ 1 / ((N : ℝ) + |w.im|) := by positivity
        rw [div_eq_mul_one_div 2]
        linarith

set_option maxHeartbeats 1600000 in
theorem summable_inv_norm_sq (hw : 0 < w.re) :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (natp1_le_norm hw n) 2)

set_option maxHeartbeats 1600000 in
theorem summable_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (rho w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / |w.im|)) fun n => ?_
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_norm_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖rho w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / |w.im|))
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_norm_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem tsum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)

set_option maxHeartbeats 1600000 in
theorem norm_tsum_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n, rho w n‖ ≤ 2 / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho hw ht)
    _ ≤ ∑' n : ℕ, (1 / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / |w.im|) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / |w.im|) * (2 / |w.im|) := by gcongr
    _ = 2 / w.im ^ 2 := by rw [← sq_abs]; field_simp

set_option maxHeartbeats 1600000 in
theorem norm_tsum_eps_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * |w.im|)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * |w.im|)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * |w.im|)) * (2 / |w.im|) := by gcongr
    _ = (2 / 3) / w.im ^ 2 := by rw [← sq_abs]; field_simp

set_option maxHeartbeats 1600000 in
theorem tendsto_harmonic_sub_clog (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by

  have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)
      = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ)
        - Complex.log (1 + w / ((N : ℂ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by
      field_simp
    have hq : 1 + w / ((N : ℂ) + 1) ≠ 0 := by
      rw [hq']; exact div_ne_zero (natp1_ne_zero hw N) hN1
    have hlog : Complex.log ((N : ℂ) + 1 + w)
        = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
      rw [← Complex.log_ofReal_mul hN hq, hq']
      congr 1
      push_cast
      field_simp
    rw [hlog, E5Zeta23.DigammaSeries.harmonic_cast_eq]
    push_cast
    ring
  simp_rw [hdecomp]
  have h1 : Tendsto (fun N : ℕ => ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N : ℕ => ‖w / ((N : ℂ) + 1)‖) = fun N : ℕ => ‖w‖ * (1 / ((N : ℝ) + 1)) := by
        funext N
        rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      rw [this]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    have hcont : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
    have := hcont.tendsto.comp (by simpa using hq.const_add 1)
    simpa [Function.comp_def] using this
  simpa using h1.sub h2

set_option maxHeartbeats 1600000 in
theorem tendsto_inv_natp1 (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun N => norm_nonneg _) (fun N => ?_)
  rw [norm_inv]
  have h := natp1_le_norm hw N
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos h

set_option maxHeartbeats 1600000 in
theorem digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
  have hmem : w ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    rw [← this] at ht; simp at ht; linarith
  have hL := (E5Zeta23.DigammaSeries.hasSum_digamma_series hmem).tendsto_sum_nat

  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
          + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
      intro N
      rw [psum_eq hw N]
      push_cast
      ring
    simp_rw [e]
    refine (((tendsto_harmonic_sub_clog hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 hw)).add
        (summable_rho hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps hw ht).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this

set_option maxHeartbeats 1600000 in
theorem log_one_add_sub_log (hw : 0 < w.re) :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  have h2 := integral_inv_add_eq_log_sub hw (m := 0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1

set_option maxHeartbeats 1600000 in
theorem norm_eps_zero_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : ‖eps w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp

set_option maxHeartbeats 1600000 in
theorem digamma_stirling (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < |w.im| := by linarith
  have hwn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h1wn : |w.im| ≤ ‖1 + w‖ := by have := Complex.abs_im_le_norm (1 + w); simpa using this
  have hid := digamma_eq hw ht
  have hlog := log_one_add_sub_log hw

  have key : Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← hlog]; ring]
    field_simp
    ring
  rw [key]
  have hsq : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / w.im ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, ← hsq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    calc |w.im| ^ 2 = |w.im| ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w‖ ^ 2 * ‖1 + w‖ := by gcongr
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |w.im| ^ 3 = |w.im| ^ 2 * |w.im| := by ring
    rw [h3]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, rho w n‖ ≤ 1 / 2 * (2 / w.im ^ 2) := h
      _ = 1 / w.im ^ 2 := by ring
  have b4 := norm_tsum_eps_le hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n
        + ∑' n : ℕ, eps w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, rho w n‖
        + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n)
          (∑' n : ℕ, eps w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0) ((1 / 2 : ℂ) * ∑' n, rho w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
        linarith
    _ ≤ (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2 := by
        gcongr
    _ ≤ 3 / w.im ^ 2 := by
        have hpos : 0 < w.im ^ 2 := by rw [← hsq]; positivity
        rw [show (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2
          = (17 / 6) / w.im ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos.le
        norm_num

end Seq

end StirlingVert

end E5Zeta23

end
end


namespace GammaSection

open Filter Function

lemma inv_sq_tsum_le :
    ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 2 ∧
      Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  have hz := hasSum_zeta_two
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hz.summable
  have hs1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr hs
    simpa using this
  refine ⟨?_, hs1⟩
  have h0 := hs.tsum_eq_zero_add
  rw [hz.tsum_eq] at h0
  have h1 : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
    rw [h0]; simp
  rw [h1]
  have := Real.pi_lt_d2
  have hp := Real.pi_pos
  nlinarith

lemma re_not_int (w : ℂ) (hw : w.re = -1 / 4 ∨ w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) :
    ∀ m : ℤ, w.re ≠ m := by
  intro m h
  rcases hw with h' | h' | h' | h' <;> rw [h'] at h
  · have : (4 * m : ℝ) = -1 := by linarith
    have : 4 * m = -1 := by exact_mod_cast this
    omega
  · have : (4 * m : ℝ) = 1 := by linarith
    have : 4 * m = 1 := by exact_mod_cast this
    omega
  · have : (4 * m : ℝ) = 3 := by linarith
    have : 4 * m = 3 := by exact_mod_cast this
    omega
  · have : (4 * m : ℝ) = 5 := by linarith
    have : 4 * m = 5 := by exact_mod_cast this
    omega

lemma not_neg_nat (w : ℂ) (hw : w.re = -1 / 4 ∨ w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) :
    ∀ m : ℕ, w ≠ -m := by
  intro m h
  apply re_not_int w hw (-(m : ℤ))
  rw [h]
  simp

lemma mem_intCompl (w : ℂ) (hw : w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) :
    w ∈ Complex.integerComplement := by
  rintro ⟨m, hm⟩
  apply re_not_int w (Or.inr hw) m
  rw [← hm]
  simp

lemma log_two_le (x : ℝ) (hx : 0 ≤ x) : Real.log 2 ≤ Real.log (x + 2) :=
  Real.log_le_log (by norm_num) (by linarith)

lemma dig_small (w : ℂ) (hw : w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) (him : |w.im| < 1 / 2) :
    ‖Complex.digamma w‖ ≤ 9 := by
  have hre1 : 1 / 4 ≤ w.re := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  have hre2 : w.re ≤ 5 / 4 := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  have hwn : ‖w‖ < 2 := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos (by linarith : (0 : ℝ) < w.re)] at this
    linarith
  have hwn' : 1 / 4 ≤ ‖w‖ := le_trans hre1 (Complex.re_le_norm w)
  have hmem := mem_intCompl w hw
  rw [E5Zeta23.DigammaSeries.digamma_series hmem]
  obtain ⟨hT, hsum⟩ := inv_sq_tsum_le
  have hterm : ∀ n : ℕ, ‖(1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hA : ((n : ℂ) + 1) ≠ 0 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast hn1.ne'
    have hBre : (n : ℝ) + 1 ≤ (w + n + 1).re := by simp; linarith
    have hB : (w + n + 1) ≠ 0 := by
      intro h; rw [h] at hBre; simp at hBre; linarith
    have heq : (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)) = w / (((n : ℂ) + 1) * (w + n + 1)) := by
      field_simp; ring
    rw [heq, norm_div, norm_mul]
    have hnA : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1]
    have hnB : (n : ℝ) + 1 ≤ ‖w + n + 1‖ := le_trans hBre (Complex.re_le_norm _)
    rw [hnA, div_le_iff₀ (by positivity)]
    have : 2 * (1 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) * ‖w + ↑n + 1‖) =
        2 * (‖w + ↑n + 1‖ / ((n : ℝ) + 1)) := by field_simp
    rw [this]
    have : 1 ≤ ‖w + ↑n + 1‖ / ((n : ℝ) + 1) := by rw [le_div_iff₀ hn1]; linarith
    linarith
  have hsum2 : Summable fun n : ℕ => ‖(1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm (hsum.mul_left 2)
  have htsum : ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ ≤ 4 := by
    calc _ ≤ ∑' n : ℕ, ‖(1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ := norm_tsum_le_tsum_norm hsum2
      _ ≤ ∑' n : ℕ, 2 * (1 / ((n : ℝ) + 1) ^ 2) := Summable.tsum_le_tsum hterm hsum2 (hsum.mul_left 2)
      _ = 2 * ∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ 2) := tsum_mul_left
      _ ≤ 4 := by linarith
  have hγ : ‖(Real.eulerMascheroniConstant : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hinv : ‖(1 : ℂ) / w‖ ≤ 4 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  calc ‖-(Real.eulerMascheroniConstant : ℂ) - 1 / w + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖
      ≤ ‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖(1 : ℂ) / w‖ +
          ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))‖ := by
        refine le_trans (norm_add_le _ _) ?_
        gcongr
        refine le_trans (norm_sub_le _ _) ?_
        rw [norm_neg]
    _ ≤ 9 := by linarith

lemma dig_large (w : ℂ) (hw : w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) (him : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w‖ ≤ 26 * Real.log (|w.im| + 2) := by
  have hre1 : 1 / 4 ≤ w.re := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  have hre2 : w.re ≤ 5 / 4 := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  have hS := E5Zeta23.StirlingVert.digamma_stirling (w := w) (by linarith) him
  have him2 : (1 / 4 : ℝ) ≤ w.im ^ 2 := by
    have : (1 / 2 : ℝ) ^ 2 ≤ |w.im| ^ 2 := by gcongr
    rw [sq_abs] at this; linarith
  have h3 : 3 / w.im ^ 2 ≤ 12 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hwn1 : 1 / 2 ≤ ‖w‖ := le_trans him (Complex.abs_im_le_norm w)
  have hwn2 : ‖w‖ ≤ |w.im| + 2 := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos (by linarith : (0 : ℝ) < w.re)] at this
    linarith
  have hL2 := log_two_le |w.im| (abs_nonneg _)
  have hl2 := Real.log_two_gt_d9
  have hlog : ‖Complex.log w‖ ≤ Real.log (|w.im| + 2) + Real.log 2 + Real.pi := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [Complex.log_re, Complex.log_im]
    have ha := Complex.abs_arg_le_pi w
    have hup : Real.log ‖w‖ ≤ Real.log (|w.im| + 2) := Real.log_le_log (by linarith) hwn2
    have hlo : -Real.log 2 ≤ Real.log ‖w‖ := by
      have := Real.log_le_log (by norm_num) hwn1
      rw [one_div, Real.log_inv] at this
      linarith
    have : |Real.log ‖w‖| ≤ Real.log (|w.im| + 2) + Real.log 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have hhalf : ‖(1 / 2 : ℂ) / w‖ ≤ 1 := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    norm_num; linarith
  have hpi := Real.pi_lt_d2
  have e1 := norm_sub_le ((Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) + Complex.log w)
    ((1 / 2 : ℂ) / w)
  have e2 := norm_add_le (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) (Complex.log w)
  calc ‖Complex.digamma w‖
      = ‖(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) + Complex.log w - (1 / 2 : ℂ) / w‖ := by
        congr 1; ring
    _ ≤ ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ + ‖Complex.log w‖ +
          ‖(1 / 2 : ℂ) / w‖ := by linarith
    _ ≤ 12 + (Real.log (|w.im| + 2) + Real.log 2 + Real.pi) + 1 := by linarith
    _ ≤ 26 * Real.log (|w.im| + 2) := by nlinarith

lemma dig_bound (w : ℂ) (hw : w.re = 1 / 4 ∨ w.re = 3 / 4 ∨ w.re = 5 / 4) :
    ‖Complex.digamma w‖ ≤ 26 * Real.log (|w.im| + 2) := by
  rcases lt_or_ge |w.im| (1 / 2) with h | h
  · have := dig_small w hw h
    have := log_two_le |w.im| (abs_nonneg _)
    have := Real.log_two_gt_d9
    linarith
  · exact dig_large w hw h

lemma gammaR_logDeriv (z : ℂ) (t : ℝ) (him : |z.im| = |t|)
    (hre : z.re = -1 / 2 ∨ z.re = 1 / 2 ∨ z.re = 3 / 2 ∨ z.re = 5 / 2) :
    DifferentiableAt ℂ Complex.Gammaℝ z ∧
      ‖logDeriv Complex.Gammaℝ z‖ ≤ 19 * Real.log (|t| + 2) := by
  set u : ℂ := z / 2 with hu
  have hure : u.re = z.re / 2 := by simp [hu]
  have huim : u.im = z.im / 2 := by simp [hu]
  have hure' : u.re = -1 / 4 ∨ u.re = 1 / 4 ∨ u.re = 3 / 4 ∨ u.re = 5 / 4 := by
    rw [hure]; rcases hre with h | h | h | h <;> rw [h] <;> norm_num
  have hun := not_neg_nat u hure'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfun : Complex.Gammaℝ = fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
    funext fun z => Complex.Gammaℝ_def z
  have hP : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-z / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) z := by
    have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) z := by
      simpa using ((hasDerivAt_id z).neg).div_const (2 : ℂ)
    exact h1.const_cpow (Or.inl hpi0)
  have hP0 : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hpi0 h.1
  have hGd : DifferentiableAt ℂ Complex.Gamma u := Complex.differentiableAt_Gamma u hun
  have hQd : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) z :=
    hGd.comp z (differentiableAt_id.div_const (2 : ℂ))
  have hQ0 : Complex.Gamma (z / 2) ≠ 0 := Complex.Gamma_ne_zero hun
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact hP.differentiableAt.mul hQd
  have hmul : logDeriv Complex.Gammaℝ z =
      logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) z + logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) z := by
    rw [hfun]
    exact logDeriv_mul z hP0 hQ0 hP.differentiableAt hQd
  have hPl : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) z = -(Complex.log (Real.pi : ℂ)) / 2 := by
    rw [logDeriv_apply, hP.deriv]
    field_simp
  have hQl : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) z = Complex.digamma u / 2 := by
    have h := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2) (x := z) hGd
      (differentiableAt_id.div_const (2 : ℂ))
    have hd : deriv (fun z : ℂ => z / 2) z = 1 / 2 := by
      simpa using ((hasDerivAt_id z).div_const (2 : ℂ)).deriv
    rw [show (fun z : ℂ => Complex.Gamma (z / 2)) = Complex.Gamma ∘ (fun z : ℂ => z / 2) from rfl, h, hd,
      ← Complex.digamma_def]
    ring
  rw [hmul, hPl, hQl]
  -- bound the digamma value
  have hL2 := log_two_le |t| (abs_nonneg _)
  have hl2 := Real.log_two_gt_d9
  have hdig : ‖Complex.digamma u‖ ≤ 26 * Real.log (|t| + 2) + 4 := by
    have hmono : ∀ v : ℂ, |v.im| = |t| / 2 → Real.log (|v.im| + 2) ≤ Real.log (|t| + 2) := by
      intro v hv
      rw [hv]
      exact Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
    have huim' : |u.im| = |t| / 2 := by rw [huim, abs_div, him]; norm_num
    rcases hure' with h | h
    · have hu1 : (u + 1).re = 3 / 4 := by simp [h]; norm_num
      have hrec := Complex.digamma_apply_add_one u hun
      have hb := dig_bound (u + 1) (Or.inr (Or.inl hu1))
      have him1 : |(u + 1).im| = |t| / 2 := by simpa using huim'
      have hb2 := hmono (u + 1) him1
      have hun' : 1 / 4 ≤ ‖u‖ := by
        have := Complex.abs_re_le_norm u
        rw [h] at this; norm_num at this; linarith
      have hinv : ‖u⁻¹‖ ≤ 4 := by
        rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have : Complex.digamma u = Complex.digamma (u + 1) - u⁻¹ := by rw [hrec]; ring
      rw [this]
      calc ‖Complex.digamma (u + 1) - u⁻¹‖ ≤ ‖Complex.digamma (u + 1)‖ + ‖u⁻¹‖ := norm_sub_le _ _
        _ ≤ 26 * Real.log (|t| + 2) + 4 := by nlinarith
    · have hb := dig_bound u h
      have hb2 := hmono u huim'
      nlinarith
  have hlogpi : ‖Complex.log (Real.pi : ℂ)‖ ≤ 3 := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.log_pos (by linarith [Real.pi_gt_three]))]
    have := Real.log_le_sub_one_of_pos Real.pi_pos
    linarith [Real.pi_lt_d2]
  calc ‖-Complex.log (Real.pi : ℂ) / 2 + Complex.digamma u / 2‖
      ≤ ‖Complex.log (Real.pi : ℂ)‖ / 2 + ‖Complex.digamma u‖ / 2 := by
        refine le_trans (norm_add_le _ _) ?_
        have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [norm_div, norm_div, norm_neg, hn2]
    _ ≤ 19 * Real.log (|t| + 2) := by linarith



theorem gammaFactor_logDeriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ),
      ‖logDeriv (DirichletCharacter.gammaFactor χ) (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖logDeriv (DirichletCharacter.gammaFactor χ) (1 - (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C * Real.log (|t| + 2) := by
  refine ⟨38, by norm_num, ?_⟩
  intro d χ t
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
  have hsre : s.re = -1 / 2 := by simp [hs]
  have hsim : |s.im| = |t| := by simp [hs]
  have hwre : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hwim : |(1 - s).im| = |t| := by simp [hs]
  rcases χ.even_or_odd with he | ho
  · have hfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ :=
      funext fun w => he.gammaFactor_def w
    rw [hfun]
    have h1 := (gammaR_logDeriv s t hsim (Or.inl hsre)).2
    have h2 := (gammaR_logDeriv (1 - s) t hwim (Or.inr (Or.inr (Or.inl hwre)))).2
    linarith
  · have hfun : DirichletCharacter.gammaFactor χ = fun w => Complex.Gammaℝ (w + 1) :=
      funext fun w => ho.gammaFactor_def w
    rw [hfun]
    have hshift : ∀ z : ℂ, DifferentiableAt ℂ Complex.Gammaℝ (z + 1) →
        logDeriv (fun w => Complex.Gammaℝ (w + 1)) z = logDeriv Complex.Gammaℝ (z + 1) := by
      intro z hz
      have h := logDeriv_comp (f := Complex.Gammaℝ) (g := fun w : ℂ => w + 1) (x := z) hz
        (differentiableAt_id.add_const (1 : ℂ))
      have hd : deriv (fun w : ℂ => w + 1) z = 1 := by simp
      rw [show (fun w => Complex.Gammaℝ (w + 1)) = Complex.Gammaℝ ∘ (fun w : ℂ => w + 1) from rfl,
        h, hd, mul_one]
    have hs1re : (s + 1).re = 1 / 2 := by rw [Complex.add_re, hsre]; norm_num
    have hs1im : |(s + 1).im| = |t| := by simpa using hsim
    have hw1re : (1 - s + 1).re = 5 / 2 := by rw [Complex.add_re, hwre]; norm_num
    have hw1im : |(1 - s + 1).im| = |t| := by simpa using hwim
    obtain ⟨d1, h1⟩ := gammaR_logDeriv (s + 1) t hs1im (Or.inr (Or.inl hs1re))
    obtain ⟨d2, h2⟩ := gammaR_logDeriv (1 - s + 1) t hw1im (Or.inr (Or.inr (Or.inr hw1re)))
    rw [hshift s d1, hshift (1 - s) d2]
    linarith


end GammaSection

namespace LeftFESection

open Filter Function

lemma re_not_even (r : ℝ) (hr : r = -1 / 2 ∨ r = 1 / 2 ∨ r = 3 / 2 ∨ r = 5 / 2) :
    ∀ n : ℕ, r ≠ -(2 * (n : ℝ)) := by
  intro n h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hr with rfl | rfl | rfl | rfl
  · have h' : ((4 * n : ℕ) : ℝ) = 1 := by push_cast; linarith
    have h'' : 4 * n = 1 := by exact_mod_cast h'
    omega
  · linarith
  · linarith
  · linarith

lemma gammaR_good (z : ℂ) (hz : ∀ n : ℕ, z.re ≠ -(2 * (n : ℝ))) :
    Complex.Gammaℝ z ≠ 0 ∧ DifferentiableAt ℂ Complex.Gammaℝ z := by
  have h0 : Complex.Gammaℝ z ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    apply hz n
    rw [hn]
    simp
  refine ⟨h0, ?_⟩
  have h1 : DifferentiableAt ℂ (fun w => ((Complex.Gammaℝ w)⁻¹)⁻¹) z :=
    (Complex.differentiable_Gammaℝ_inv z).inv (inv_ne_zero h0)
  simpa only [inv_inv] using h1

lemma G_good {d : ℕ} (χ : DirichletCharacter ℂ d) (z : ℂ) (hz : z.re = -1 / 2 ∨ z.re = 3 / 2) :
    DirichletCharacter.gammaFactor χ z ≠ 0 ∧
      DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) z := by
  rcases χ.even_or_odd with he | ho
  · have hfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ :=
      funext fun w => he.gammaFactor_def w
    rw [hfun]
    exact gammaR_good z (re_not_even _ (by rcases hz with h | h <;> simp [h]))
  · have hfun : DirichletCharacter.gammaFactor χ = fun w => Complex.Gammaℝ (w + 1) :=
      funext fun w => ho.gammaFactor_def w
    have hre : (z + 1).re = z.re + 1 := by simp
    obtain ⟨h0, hd⟩ := gammaR_good (z + 1)
      (re_not_even _ (by rcases hz with h | h <;> rw [hre, h] <;> norm_num))
    rw [hfun]
    refine ⟨h0, ?_⟩
    exact hd.comp z (differentiableAt_id.add_const (1 : ℂ))

lemma lseries_bound (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) (w : ℂ) (hw : w.re = 3 / 2) :
    ‖LSeries f w‖ ≤
      ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ := by
  have hs : (1 : ℝ) < (3 / 2 : ℂ).re := by norm_num
  have hsum : Summable fun n =>
      ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  have hle : ∀ n, ‖LSeries.term f w n‖ ≤
      ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ := by
    intro n
    have h1 := LSeries.norm_term_le (f := f)
      (g := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w (hf n)
    have h2 : ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w n‖ =
        ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hw]
      norm_num
    linarith
  have hsum2 : Summable fun n => ‖LSeries.term f w n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hsum
  calc ‖LSeries f w‖ = ‖∑' n, LSeries.term f w n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term f w n‖ := norm_tsum_le_tsum_norm hsum2
    _ ≤ _ := Summable.tsum_le_tsum hle hsum2 hsum

lemma gf_inv {d : ℕ} (χ : DirichletCharacter ℂ d) :
    DirichletCharacter.gammaFactor χ⁻¹ = DirichletCharacter.gammaFactor χ := by
  have hu : IsUnit (-1 : ZMod d) := isUnit_one.neg
  have h1 : χ⁻¹ (-1) * χ (-1) = 1 := by
    have := congrArg (fun ψ : DirichletCharacter ℂ d => ψ (-1)) (inv_mul_cancel χ)
    simpa only [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply hu] using this
  rcases χ.even_or_odd with he | ho
  · have he' : (χ⁻¹).Even := by
      change χ⁻¹ (-1) = 1
      have h : χ (-1) = 1 := he
      rw [h, mul_one] at h1
      exact h1
    funext w
    rw [he.gammaFactor_def, he'.gammaFactor_def]
  · have ho' : (χ⁻¹).Odd := by
      change χ⁻¹ (-1) = -1
      have h : χ (-1) = -1 := ho
      rw [h] at h1
      linear_combination -h1
    funext w
    rw [ho.gammaFactor_def, ho'.gammaFactor_def]



theorem fe_logDeriv_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ∀ t : ℝ,
        ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
            (Real.log (d : ℝ) : ℂ) +
            logDeriv (DirichletCharacter.gammaFactor χ) (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
            logDeriv (DirichletCharacter.gammaFactor χ)
              (1 - (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ B := by
  set B0 : ℝ := ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
    (3 / 2 : ℂ) n‖ with hB0
  have hB0n : 0 ≤ B0 := tsum_nonneg fun n => norm_nonneg _
  refine ⟨B0 + 1, by linarith, ?_⟩
  intro d hNZ hd χ hprim t
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
  have hsre : s.re = -1 / 2 := by simp [hs]
  have hwre : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hd1 : d ≠ 1 := by omega
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    have h := hprim
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at h
    omega
  set Λc := DirichletCharacter.completedLFunction χ with hΛc
  set G := DirichletCharacter.gammaFactor χ with hG
  set ε := DirichletCharacter.rootNumber χ with hε
  set Λi := DirichletCharacter.completedLFunction χ⁻¹ with hΛi
  have hFE : ∀ z, Λc (1 - z) = (d : ℂ) ^ (z - 1 / 2) * ε * Λi z := fun z =>
    hprim.completedLFunction_one_sub z
  have hχi1 : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ1
  have hLdivi : χ⁻¹.LFunction = fun z => Λi z / G z := by
    funext z
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ z (Or.inr hd1), gf_inv]
  have hΛidiff : Differentiable ℂ Λi := DirichletCharacter.differentiable_completedLFunction hχi1
  have hLdiv : χ.LFunction = fun z => Λc z / G z :=
    funext fun z => DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hd1)
  have hΛdiff : Differentiable ℂ Λc := DirichletCharacter.differentiable_completedLFunction hχ1
  obtain ⟨hGs0, hGsd⟩ := G_good χ s (Or.inl hsre)
  obtain ⟨hGw0, hGwd⟩ := G_good χ (1 - s) (Or.inr hwre)
  have hLw0 : χ.LFunction (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by rw [hwre]; norm_num)
  have hΛw0 : Λc (1 - s) ≠ 0 := by
    intro h
    apply hLw0
    rw [hLdiv]
    simp [h]
  have hLwi0 : χ⁻¹.LFunction (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi1) (by rw [hwre]; norm_num)
  have hΛwi0 : Λi (1 - s) ≠ 0 := by
    intro h
    apply hLwi0
    rw [hLdivi]
    simp [h]
  have hε0 : ε ≠ 0 := by
    intro h
    apply hΛw0
    rw [hFE s, h, mul_zero, zero_mul]
  have hdivlog : ∀ z, Λc z ≠ 0 → G z ≠ 0 → DifferentiableAt ℂ G z →
      logDeriv χ.LFunction z = logDeriv Λc z - logDeriv G z := by
    intro z h1 h2 h3
    rw [hLdiv]
    exact logDeriv_div z h1 h2 (hΛdiff z) h3
  -- the logarithmic derivative of the completed L-function at s
  have hΛfun : Λc = fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε * Λi (1 - z) := by
    funext z
    have h := hFE (1 - z)
    rw [sub_sub_cancel] at h
    exact h
  have hAder : HasDerivAt (fun z : ℂ => (d : ℂ) ^ ((1 - z) - 1 / 2))
      ((d : ℂ) ^ ((1 - s) - 1 / 2) * Complex.log (d : ℂ) * (-1)) s := by
    have h1 : HasDerivAt (fun z : ℂ => (1 - z) - 1 / 2) (-1) s := by
      simpa using ((hasDerivAt_id s).const_sub (1 : ℂ)).sub_const (1 / 2 : ℂ)
    exact h1.const_cpow (Or.inl hdC)
  have hA0 : (d : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hdC h.1
  have hΛs0 : Λc s ≠ 0 := by
    have h := congrFun hΛfun s
    rw [h]
    exact mul_ne_zero (mul_ne_zero hA0 hε0) hΛwi0
  have hlogA : logDeriv (fun z : ℂ => (d : ℂ) ^ ((1 - z) - 1 / 2)) s = -(Real.log d : ℂ) := by
    rw [logDeriv_apply, hAder.deriv, Complex.natCast_log,
      show ∀ a b : ℂ, a * b * (-1) / a = (a / a) * (-b) from fun a b => by ring,
      div_self hA0, one_mul]
  have hcomp : logDeriv (fun z => Λi (1 - z)) s = -logDeriv Λi (1 - s) := by
    have h := logDeriv_comp (f := Λi) (g := fun z : ℂ => 1 - z) (x := s) (hΛidiff (1 - s))
      ((differentiableAt_id).const_sub (1 : ℂ))
    have hd' : deriv (fun z : ℂ => 1 - z) s = -1 := by
      simp
    rw [show (fun z => Λi (1 - z)) = Λi ∘ (fun z : ℂ => 1 - z) from rfl, h, hd']
    ring
  have hlogΛs : logDeriv Λc s = -(Real.log d : ℂ) - logDeriv Λi (1 - s) := by
    have hprod : logDeriv (fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε * Λi (1 - z)) s =
        logDeriv (fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε) s + logDeriv (fun z => Λi (1 - z)) s :=
      logDeriv_mul (f := fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε) (g := fun z => Λi (1 - z)) s
        (mul_ne_zero hA0 hε0) hΛwi0 (hAder.differentiableAt.mul_const ε)
        ((hΛidiff (1 - s)).comp s ((differentiableAt_id).const_sub (1 : ℂ)))
    have hconst : logDeriv (fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε) s =
        logDeriv (fun z : ℂ => (d : ℂ) ^ ((1 - z) - 1 / 2)) s :=
      logDeriv_mul_const s ε hε0
    conv_lhs => rw [hΛfun]
    rw [hprod, hconst, hlogA, hcomp]
    ring
  have hLs := hdivlog s hΛs0 hGs0 hGsd
  have hLw : logDeriv χ⁻¹.LFunction (1 - s) = logDeriv Λi (1 - s) - logDeriv G (1 - s) := by
    rw [hLdivi]
    exact logDeriv_div (1 - s) hΛwi0 hGw0 (hΛidiff (1 - s)) hGwd
  have hkey : deriv χ.LFunction s / χ.LFunction s + (Real.log (d : ℝ) : ℂ) + logDeriv G s +
      logDeriv G (1 - s) = -(deriv χ⁻¹.LFunction (1 - s) / χ⁻¹.LFunction (1 - s)) := by
    rw [← logDeriv_apply, ← logDeriv_apply, hLs, hLw, hlogΛs]
    ring
  rw [hkey]
  have hw1 : 1 < (1 - s).re := by rw [hwre]; norm_num
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ⁻¹ hw1,
    DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hw1, ← neg_div,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ⁻¹ hw1]
  refine le_trans (lseries_bound _ ?_ (1 - s) hwre) (by linarith)
  intro n
  simp only [Pi.mul_apply, norm_mul]
  have := DirichletCharacter.norm_le_one χ⁻¹ (n : ZMod d)
  have h0 : 0 ≤ ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ := norm_nonneg _
  nlinarith


end LeftFESection


namespace LeftLineSection

open Filter Real Finset Function
open scoped Topology BigOperators Classical

lemma pointwise (X a g₁ g₂ : ℂ) (B C L₁ L₂ : ℝ) (hX : ‖X + a + g₁ + g₂‖ ≤ B)
    (ha : ‖a‖ ≤ L₁) (hg : ‖g₁‖ + ‖g₂‖ ≤ C * L₂) : ‖X‖ ≤ B + L₁ + C * L₂ := by
  have h : X = (X + a + g₁ + g₂) - a - g₁ - g₂ := by ring
  have h1 : ‖X‖ ≤ ‖X + a + g₁ + g₂‖ + ‖a‖ + ‖g₁‖ + ‖g₂‖ := by
    calc ‖X‖ = ‖(X + a + g₁ + g₂) - a - g₁ - g₂‖ := by rw [← h]
      _ ≤ ‖(X + a + g₁ + g₂) - a - g₁‖ + ‖g₂‖ := norm_sub_le _ _
      _ ≤ ‖(X + a + g₁ + g₂) - a‖ + ‖g₁‖ + ‖g₂‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖X + a + g₁ + g₂‖ + ‖a‖ + ‖g₁‖ + ‖g₂‖ := by gcongr; exact norm_sub_le _ _
  linarith

theorem left_line_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ y : ℝ, 2 ≤ y → ∀ T : ℝ, 2 ≤ T → T ≤ y →
          ‖((1 / (2 * π) : ℝ) : ℂ) * ∫ t in (-T)..T,
              -(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            A * (y ^ (1 / 2 : ℝ) * (log ((d : ℝ) * y)) ^ 2) := by
  obtain ⟨C, hC, hG⟩ := GammaSection.gammaFactor_logDeriv_bound
  obtain ⟨B, hB, hF⟩ := LeftFESection.fe_logDeriv_bound
  refine ⟨4 * (B + 1 + C), by positivity, ?_⟩
  intro d hNZ hd χ hprim y hy T hT2 hTy
  have hy0 : 0 < y := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set Λy : ℝ := Real.log ((d : ℝ) * y) with hΛy
  have hdy : (6 : ℝ) ≤ (d : ℝ) * y := by nlinarith
  have hΛ1 : 1 ≤ Λy := by
    have h2 : Real.exp 1 ≤ (d : ℝ) * y := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((d : ℝ) * y) := Real.log_le_log (Real.exp_pos 1) h2
  have hlogd : Real.log (d : ℝ) ≤ Λy :=
    Real.log_le_log (by linarith) (by nlinarith)
  set K : ℝ := (B + 1 + C) * Λy with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ t : ℝ, |t| ≤ T →
      ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K := by
    intro t ht
    have h1 := pointwise _ _ _ _ B C (Real.log (d : ℝ)) (Real.log (|t| + 2))
      (hF d hd χ hprim t) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))])
      (hG d χ t)
    have hlt : Real.log (|t| + 2) ≤ Λy :=
      Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
    calc _ ≤ B + Real.log (d : ℝ) + C * Real.log (|t| + 2) := h1
      _ ≤ B * Λy + 1 * Λy + C * Λy := by
          have : B ≤ B * Λy := le_mul_of_one_le_right hB.le hΛ1
          have : C * Real.log (|t| + 2) ≤ C * Λy := mul_le_mul_of_nonneg_left hlt hC.le
          linarith
      _ = K := by rw [hK]; ring
  have hint : ∀ t ∈ Set.uIoc (-T) T,
      ‖-(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * y ^ (-1 / 2 : ℝ) * 2 := by
    intro t ht
    have htT : |t| ≤ T := by
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact abs_le.mpr ⟨ht.1.le, ht.2⟩
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsn : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hsre] at this
      norm_num at this ⊢
      linarith
    have hspos : 0 < ‖s‖ := by linarith
    have hcp : ‖(y : ℂ) ^ s‖ = y ^ (-1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hsre]
    rw [norm_div, norm_mul, norm_neg, hcp, div_le_iff₀ hspos]
    have hp := hpt t htT
    have hyp : 0 ≤ y ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
    calc ‖deriv χ.LFunction s / χ.LFunction s‖ * y ^ (-1 / 2 : ℝ)
        ≤ K * y ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hp hyp
      _ = K * y ^ (-1 / 2 : ℝ) * 2 * (1 / 2) := by ring
      _ ≤ K * y ^ (-1 / 2 : ℝ) * 2 * ‖s‖ :=
          mul_le_mul_of_nonneg_left hsn (by positivity)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hint
  have hTT : |T - -T| = 2 * T := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
  rw [hTT] at hI
  have hyy : y ^ (-1 / 2 : ℝ) * y = y ^ (1 / 2 : ℝ) := by
    have := Real.rpow_add hy0 (-1 / 2 : ℝ) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpi : (1 / (2 * π) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hpi0 : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpi0]
  have hsq : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  have hyp : 0 ≤ y ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  calc 1 / (2 * π) * ‖∫ t in (-T)..T, _‖
      ≤ 1 * (K * y ^ (-1 / 2 : ℝ) * 2 * (2 * T)) :=
        mul_le_mul hpi hI (norm_nonneg _) zero_le_one
    _ ≤ K * y ^ (-1 / 2 : ℝ) * 2 * (2 * y) := by
        rw [one_mul]
        have : 0 ≤ K * y ^ (-1 / 2 : ℝ) * 2 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = 4 * K * (y ^ (-1 / 2 : ℝ) * y) := by ring
    _ = 4 * K * y ^ (1 / 2 : ℝ) := by rw [hyy]
    _ ≤ 4 * (B + 1 + C) * (y ^ (1 / 2 : ℝ) * Λy ^ 2) := by
        rw [hK]
        have h2 : Λy ≤ Λy ^ 2 := by nlinarith
        have : 0 ≤ (B + 1 + C) * y ^ (1 / 2 : ℝ) := by positivity
        nlinarith

end LeftLineSection


namespace ContourSection

namespace Abel4

open Complex Finset Filter
open scoped Topology

noncomputable def F (c : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ c
noncomputable def D1 (c : ℂ) (y : ℝ) : ℂ := F c y - F c (y + 1)
noncomputable def D2 (c : ℂ) (y : ℝ) : ℂ := D1 c y - D1 c (y + 1)
noncomputable def D3 (c : ℂ) (y : ℝ) : ℂ := D2 c y - D2 c (y + 1)
noncomputable def D4 (c : ℂ) (y : ℝ) : ℂ := D3 c y - D3 c (y + 1)

lemma hasDerivAt_F (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => F c x) (c * F (c - 1) y) y := by
  have h := (hasDerivAt_id (y : ℂ)).cpow_const (c := c) (ofReal_mem_slitPlane.2 hy)
  simpa [F] using h.comp_ofReal

lemma hasDerivAt_D1 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D1 c x) (c * D1 (c - 1) y) y := by
  have h1 := hasDerivAt_F c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_F c (by linarith : 0 < y + 1))
  have e1 : (fun x => D1 c x) = (fun x => F c x) - (fun x => F c (x + 1)) := by
    funext x; simp only [D1, Pi.sub_apply]
  rw [e1, show c * D1 (c - 1) y = c * F (c - 1) y - c * F (c - 1) (y + 1) by
    simp only [D1]; ring]
  exact h1.sub h2

lemma hasDerivAt_D2 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D2 c x) (c * D2 (c - 1) y) y := by
  have h1 := hasDerivAt_D1 c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_D1 c (by linarith : 0 < y + 1))
  have e1 : (fun x => D2 c x) = (fun x => D1 c x) - (fun x => D1 c (x + 1)) := by
    funext x; simp only [D2, Pi.sub_apply]
  rw [e1, show c * D2 (c - 1) y = c * D1 (c - 1) y - c * D1 (c - 1) (y + 1) by
    simp only [D2]; ring]
  exact h1.sub h2

lemma hasDerivAt_D3 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D3 c x) (c * D3 (c - 1) y) y := by
  have h1 := hasDerivAt_D2 c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_D2 c (by linarith : 0 < y + 1))
  have e1 : (fun x => D3 c x) = (fun x => D2 c x) - (fun x => D2 c (x + 1)) := by
    funext x; simp only [D3, Pi.sub_apply]
  rw [e1, show c * D3 (c - 1) y = c * D2 (c - 1) y - c * D2 (c - 1) (y + 1) by
    simp only [D3]; ring]
  exact h1.sub h2

lemma step {g h : ℝ → ℂ} {k : ℂ} {M r : ℝ} (hM : 0 ≤ M) (hr : r ≤ 0)
    (hd : ∀ y, 0 < y → HasDerivAt g (k * h y) y)
    (hb : ∀ y, 0 < y → ‖h y‖ ≤ M * y ^ r) {y : ℝ} (hy : 0 < y) :
    ‖g y - g (y + 1)‖ ≤ ‖k‖ * M * y ^ r := by
  have hbd : ∀ z ∈ Set.Ico y (y + 1), ‖k * h z‖ ≤ ‖k‖ * M * y ^ r := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc ‖h z‖ ≤ M * z ^ r := hb z hz0
      _ ≤ M * y ^ r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hz.1 hr) hM
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := y) (b := y + 1)
    (f' := fun z => k * h z)
    (fun z hz => (hd z (lt_of_lt_of_le hy hz.1)).hasDerivWithinAt) hbd (y + 1)
    ⟨by linarith, le_rfl⟩
  have e : y + 1 - y = 1 := by ring
  rw [e, mul_one, norm_sub_rev] at key
  exact key

lemma norm_F (c : ℂ) {y : ℝ} (hy : 0 < y) : ‖F c y‖ = y ^ c.re := by
  simp only [F]; rw [norm_cpow_eq_rpow_re_of_pos hy]

lemma D4_bound (c : ℂ) (hc : c.re - 4 ≤ 0) {y : ℝ} (hy : 0 < y) :
    ‖D4 c y‖ ≤ ‖c‖ * (‖c - 1‖ * (‖c - 2‖ * (‖c - 3‖ * 1))) * y ^ (c.re - 4) := by
  have b1 : ∀ y : ℝ, 0 < y → ‖D1 (c - 3) y‖ ≤ ‖c - 3‖ * 1 * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => F (c - 3) x) (h := fun x => F (c - 4) x) (k := c - 3)
      zero_le_one hc ?_ ?_ hy
    · intro z hz
      have h := hasDerivAt_F (c - 3) hz
      rwa [show c - 3 - 1 = c - 4 by ring] at h
    · intro z hz
      rw [norm_F _ hz, one_mul]
      apply le_of_eq; congr 1
  have b2 : ∀ y : ℝ, 0 < y → ‖D2 (c - 2) y‖ ≤ ‖c - 2‖ * (‖c - 3‖ * 1) * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => D1 (c - 2) x) (h := fun x => D1 (c - 3) x) (k := c - 2)
      (by positivity) hc ?_ b1 hy
    intro z hz
    have h := hasDerivAt_D1 (c - 2) hz
    rwa [show c - 2 - 1 = c - 3 by ring] at h
  have b3 : ∀ y : ℝ, 0 < y → ‖D3 (c - 1) y‖ ≤ ‖c - 1‖ * (‖c - 2‖ * (‖c - 3‖ * 1)) * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => D2 (c - 1) x) (h := fun x => D2 (c - 2) x) (k := c - 1)
      (by positivity) hc ?_ b2 hy
    intro z hz
    have h := hasDerivAt_D2 (c - 1) hz
    rwa [show c - 1 - 1 = c - 2 by ring] at h
  exact step (g := fun x => D3 c x) (h := fun x => D3 (c - 1) x) (k := c)
    (by positivity) hc (fun z hz => hasDerivAt_D3 c hz) b3 hy

noncomputable def K0 (s : ℂ) (n : ℕ) : ℂ := F (-s) ((n : ℝ) + 1)
def Δ (K : ℕ → ℂ) (n : ℕ) : ℂ := K n - K (n + 1)

lemma K4_eq (s : ℂ) (n : ℕ) : Δ (Δ (Δ (Δ (K0 s)))) n = D4 (-s) ((n : ℝ) + 1) := by
  simp only [Δ, K0, D4, D3, D2, D1]; push_cast; ring_nf

lemma norm_K0 (s : ℂ) (n : ℕ) : ‖K0 s n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  rw [K0, norm_F _ (by positivity)]; simp

lemma sumK0 {s : ℂ} (hs : 1 < s.re) : Summable (fun n => ‖K0 s n‖) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)) ^ (-s.re)) := Real.summable_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun n => ?_)
  rw [norm_K0]; push_cast; ring_nf

lemma sumΔ {K : ℕ → ℂ} (h : Summable fun n => ‖K n‖) : Summable fun n => ‖Δ K n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _)
    (h.add ((summable_nat_add_iff 1).mpr h))

lemma sumMul {B K : ℕ → ℂ} {M : ℝ} (hB : ∀ n, ‖B n‖ ≤ M) (h : Summable fun n => ‖K n‖) :
    Summable fun n => B n * K n :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
    (h.mul_left M))

def psum (b : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n + 1), b i

lemma abel (b K : ℕ → ℂ) {M : ℝ} (hB : ∀ n, ‖psum b n‖ ≤ M) (hK : Summable fun n => ‖K n‖) :
    ∑' n, b n * K n = ∑' n, psum b n * Δ K n := by
  have hK1 : Summable fun n => ‖K (n + 1)‖ := (summable_nat_add_iff 1).mpr hK
  have hBK : Summable fun n => psum b n * K n := sumMul hB hK
  have hBK' : Summable fun n => psum b n * K (n + 1) := sumMul hB hK1
  let C : ℕ → ℂ := fun n => (∑ i ∈ range n, b i) * K n
  have hC : Summable C := (summable_nat_add_iff 1).mp hBK'
  have e1 : ∀ n, b n * K n = psum b n * K n - C n := by
    intro n; simp only [psum, C, Finset.sum_range_succ]; ring
  calc ∑' n, b n * K n = ∑' n, (psum b n * K n - C n) := tsum_congr e1
    _ = ∑' n, psum b n * K n - ∑' n, C n := hBK.tsum_sub hC
    _ = ∑' n, psum b n * K n - ∑' n, psum b n * K (n + 1) := by
        rw [hC.tsum_eq_zero_add]; simp [C, psum]
    _ = ∑' n, psum b n * Δ K n := by
        rw [← hBK.tsum_sub hBK']; congr 1; ext n; simp only [Δ]; ring

lemma telescope {K : ℕ → ℂ} (hK : Summable fun n => ‖K n‖) : ∑' n, Δ K n = K 0 := by
  have h0 : Summable K := hK.of_norm
  have h1 : Summable fun n => K (n + 1) := (summable_nat_add_iff 1).mpr h0
  simp only [Δ]; rw [h0.tsum_sub h1, h0.tsum_eq_zero_add]; ring

section Periodic
variable {q : ℕ}

lemma window {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (m : ℕ) :
    ∑ i ∈ range q, b (m + i) = ∑ i ∈ range q, b i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => b (m + i)) q
    have h2 := Finset.sum_range_succ' (fun i => b (m + i)) q
    rw [hper m] at h1
    simp only [add_zero] at h2
    have e : ∑ i ∈ range q, b (m + 1 + i) = ∑ i ∈ range q, b (m + (i + 1)) := by
      apply sum_congr rfl; intro i _; congr 1; omega
    rw [e]
    exact (add_right_cancel (h1.symm.trans h2)).symm

lemma per_mul {f : ℕ → ℂ} (hf : ∀ n, f (n + q) = f n) (r k : ℕ) : f (r + q * k) = f r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, hf, ih]

lemma psum_per {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (hsum : ∑ i ∈ range q, b i = 0)
    (n : ℕ) : psum b (n + q) = psum b n := by
  simp only [psum]
  rw [show n + q + 1 = (n + 1) + q by ring, Finset.sum_range_add, window hper, hsum, add_zero]

lemma psum_bound (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) (n : ℕ) :
    ‖psum b n‖ ≤ q * M := by
  have e : psum b n = psum b (n % q) := by
    conv_lhs => rw [← Nat.mod_add_div n q]
    exact per_mul (psum_per hper hsum) _ _
  rw [e]
  have hr : n % q + 1 ≤ q := Nat.mod_lt n hq
  calc ‖psum b (n % q)‖ ≤ ∑ i ∈ range (n % q + 1), ‖b i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n % q + 1), M := sum_le_sum fun i _ => hb i
    _ = ((n % q + 1 : ℕ) : ℝ) * M := by simp
    _ ≤ q * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hM

noncomputable def mean (q : ℕ) (A : ℕ → ℂ) : ℂ := (∑ i ∈ range q, A i) / q

lemma mean_bound (hq : 0 < q) {A : ℕ → ℂ} {M : ℝ} (hA : ∀ n, ‖A n‖ ≤ M) : ‖mean q A‖ ≤ M := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mean, norm_div, Complex.norm_natCast, div_le_iff₀ hq']
  calc ‖∑ i ∈ range q, A i‖ ≤ ∑ i ∈ range q, ‖A i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range q, M := sum_le_sum fun i _ => hA i
    _ = M * q := by simp [mul_comm]

noncomputable def ctr (q : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ := psum b n - mean q (psum b)

lemma ctr_props (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) :
    (∀ n, ctr q b (n + q) = ctr q b n) ∧ (∑ i ∈ range q, ctr q b i = 0) ∧
      (∀ n, ‖ctr q b n‖ ≤ 2 * (q * M)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨fun n => by simp only [ctr]; rw [psum_per hper hsum], ?_, fun n => ?_⟩
  · simp only [ctr, mean]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  · have h1 := psum_bound hq hM hper hsum hb n
    have h2 := mean_bound hq (psum_bound hq hM hper hsum hb)
    calc ‖ctr q b n‖ ≤ ‖psum b n‖ + ‖mean q (psum b)‖ := norm_sub_le _ _
      _ ≤ 2 * (q * M) := by linarith

end Periodic

lemma K4_le (z : ℂ) (n : ℕ) {R e : ℝ} (hR : ‖z‖ ≤ R) (he : -z.re - 4 ≤ e) (hz : -4 ≤ z.re) :
    ‖Δ (Δ (Δ (Δ (K0 z)))) n‖ ≤ R * ((R + 1) * ((R + 2) * ((R + 3) * 1))) * ((n : ℝ) + 1) ^ e := by
  rw [K4_eq]
  refine (D4_bound (-z) (by simp; linarith) (by positivity)).trans ?_
  have n1 : ‖-z‖ ≤ R := by rw [norm_neg]; exact hR
  have n2 : ‖-z - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simp; linarith)
  have n3 : ‖-z - 2‖ ≤ R + 2 := (norm_sub_le _ _).trans (by simp; linarith)
  have n4 : ‖-z - 3‖ ≤ R + 3 := (norm_sub_le _ _).trans (by simp; linarith)
  have hy : 1 ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hp : ((n : ℝ) + 1) ^ ((-z).re - 4) ≤ ((n : ℝ) + 1) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hy (by simp; linarith)
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
  apply mul_le_mul _ hp (by positivity) (by positivity)
  exact mul_le_mul n1
    (mul_le_mul n2
      (mul_le_mul n3 (mul_le_mul_of_nonneg_right n4 zero_le_one) (by positivity) (by linarith))
      (by positivity) (by linarith))
    (by positivity) hR0

lemma dK0 (n : ℕ) : Differentiable ℂ (fun s => K0 s n) := by
  have hne : ((((n : ℝ) + 1 : ℝ)) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  show Differentiable ℂ (fun s : ℂ => ((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (-s))
  exact Differentiable.const_cpow differentiable_neg (Or.inl hne)

lemma dΔ (K : ℂ → ℕ → ℂ) (h : ∀ n, Differentiable ℂ (fun s => K s n)) (n : ℕ) :
    Differentiable ℂ (fun s => Δ (K s) n) := (h n).sub (h (n + 1))

lemma char_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    ∑ k ∈ range d, χ (k : ZMod d) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ k : ZMod d, χ k := by
      let e : Fin d ≃ ZMod d := Equiv.ofBijective (fun i ↦ (i.val : ZMod d)) ⟨
        fun i j hij ↦ Fin.ext (by
          simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
            using congrArg ZMod.val hij),
        fun k ↦ ⟨⟨k.val, k.val_lt⟩, ZMod.natCast_zmod_val k⟩⟩
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = 0 := χ.sum_eq_zero_of_ne_one hχ

theorem main_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ∀ (t : ℝ) (w : ℂ), w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 4 →
          ‖χ.LFunction w‖ ≤ A * ((d : ℝ) * (|t| + 2)) ^ A := by
  have hZs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
    refine h.congr (fun n => ?_); push_cast; ring_nf
  set Z : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun n => by positivity)
  set A : ℝ := 83 + 5000 * Z with hAdef
  have hA4 : (4 : ℝ) ≤ A := by linarith
  refine ⟨A, by positivity, ?_⟩
  intro d _ hd χ hχ t w hw
  have hdpos : 0 < d := by omega
  have hu1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set u : ℝ := (d : ℝ) with hu
  let b1 : ℕ → ℂ := fun n => χ ((n + 1 : ℕ) : ZMod d)
  have hb1per : ∀ n, b1 (n + d) = b1 n := by
    intro n; simp only [b1]; congr 1; push_cast; simp
  have hb1sum : ∑ i ∈ range d, b1 i = 0 := by
    have hf : ∀ n, (fun i : ℕ => χ (i : ZMod d)) (n + d) = (fun i : ℕ => χ (i : ZMod d)) n := by
      intro n; simp
    have hw1 := window (b := fun i : ℕ => χ (i : ZMod d)) hf 1
    calc ∑ i ∈ range d, b1 i = ∑ i ∈ range d, (fun i : ℕ => χ (i : ZMod d)) (1 + i) :=
          sum_congr rfl (fun i _ => by simp only [b1]; rw [add_comm])
      _ = 0 := by rw [hw1]; exact char_sum χ hχ
  have hb1 : ∀ n, ‖b1 n‖ ≤ 1 := fun n => χ.norm_le_one _
  obtain ⟨hb2per, hb2sum, hb2⟩ := ctr_props hdpos zero_le_one hb1per hb1sum hb1
  set b2 := ctr d b1 with hb2def
  obtain ⟨hb3per, hb3sum, hb3⟩ := ctr_props hdpos (by positivity) hb2per hb2sum hb2
  set b3 := ctr d b2 with hb3def
  obtain ⟨hb4per, hb4sum, hb4⟩ := ctr_props hdpos (by positivity) hb3per hb3sum hb3
  set b4 := ctr d b3 with hb4def
  have hA1 := psum_bound hdpos zero_le_one hb1per hb1sum hb1
  have hA2 := psum_bound hdpos (by positivity) hb2per hb2sum hb2
  have hA3 := psum_bound hdpos (by positivity) hb3per hb3sum hb3
  have hA4' := psum_bound hdpos (by positivity) hb4per hb4sum hb4
  set c1 := mean d (psum b1) with hc1
  set c2 := mean d (psum b2) with hc2
  set c3 := mean d (psum b3) with hc3
  have hc1b : ‖c1‖ ≤ u * 1 := mean_bound hdpos hA1
  have hc2b : ‖c2‖ ≤ u * (2 * (u * 1)) := mean_bound hdpos hA2
  have hc3b : ‖c3‖ ≤ u * (2 * (u * (2 * (u * 1)))) := mean_bound hdpos hA3
  set M4 : ℝ := u * (2 * (u * (2 * (u * (2 * (u * 1)))))) with hM4
  have hM40 : 0 ≤ M4 := by positivity
  let E : ℂ → ℂ := fun s =>
    c1 * K0 s 0 + c2 * Δ (K0 s) 0 + c3 * Δ (Δ (K0 s)) 0 +
      ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 s)))) n
  have hrep : ∀ s : ℂ, 1 < s.re → χ.LFunction s = E s := by
    intro s hs
    have hK0 := sumK0 hs
    have hK1 := sumΔ hK0
    have hK2 := sumΔ hK1
    have hK3 := sumΔ hK2
    have e1 : χ.LFunction s = ∑' n, b1 n * K0 s n := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries,
        (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).tsum_eq_zero_add,
        LSeries.term_zero, zero_add]
      congr 1; ext n
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
      simp only [b1, K0, F, div_eq_mul_inv, ← Complex.cpow_neg]
      push_cast; ring_nf
    have e2 : ∀ n, psum b1 n = b2 n + c1 := by intro n; simp only [hb2def, ctr]; ring
    have e3 : ∀ n, psum b2 n = b3 n + c2 := by intro n; simp only [hb3def, ctr]; ring
    have e4 : ∀ n, psum b3 n = b4 n + c3 := by intro n; simp only [hb4def, ctr]; ring
    rw [e1, abel b1 (K0 s) hA1 hK0]
    simp only [e2, add_mul]
    rw [(sumMul hb2 hK1).tsum_add (hK1.of_norm.mul_left c1), tsum_mul_left, telescope hK0,
      abel b2 (Δ (K0 s)) hA2 hK1]
    simp only [e3, add_mul]
    rw [(sumMul hb3 hK2).tsum_add (hK2.of_norm.mul_left c2), tsum_mul_left, telescope hK1,
      abel b3 (Δ (Δ (K0 s))) hA3 hK2]
    simp only [e4, add_mul]
    rw [(sumMul hb4 hK3).tsum_add (hK3.of_norm.mul_left c3), tsum_mul_left, telescope hK2,
      abel b4 (Δ (Δ (Δ (K0 s)))) hA4' hK3]
    simp only [E]; ring
  have d4 := dΔ _ (dΔ _ (dΔ _ (dΔ _ dK0)))
  have hE : DifferentiableOn ℂ E {z : ℂ | -3 < z.re} := by
    intro s hs
    have hs' : -3 < s.re := hs
    set δ : ℝ := (s.re + 3) / 2 with hδ
    set R : ℝ := ‖s‖ + 1 with hR
    let U : Set ℂ := {z : ℂ | -3 + δ < z.re} ∩ {z : ℂ | ‖z‖ < R}
    have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
    have hsU : s ∈ U := ⟨show -3 + δ < s.re by rw [hδ]; linarith, show ‖s‖ < R by rw [hR]; linarith⟩
    have hu_sum : Summable (fun n : ℕ =>
        M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))) * ((n : ℝ) + 1) ^ (-(1 + δ))) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(1 + δ) < -1))
      refine (h.mul_left (M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))))).congr (fun n => ?_)
      push_cast; ring_nf
    have hT : DifferentiableOn ℂ (fun z => ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 z)))) n) U := by
      refine differentiableOn_tsum_of_summable_norm hu_sum
        (fun n => ((differentiable_const _).mul (d4 n)).differentiableOn) hUo ?_
      intro n z hz
      obtain ⟨hz1, hz2⟩ := hz
      have hz1' : -3 + δ < z.re := hz1
      have hz2' : ‖z‖ < R := hz2
      rw [norm_mul]
      refine (mul_le_mul (hA4' n) (K4_le z n (e := -(1 + δ)) hz2'.le (by linarith) (by linarith))
        (norm_nonneg _) hM40).trans (le_of_eq (by ring))
    have h1 : DifferentiableAt ℂ (fun z => c1 * K0 z 0 + c2 * Δ (K0 z) 0 + c3 * Δ (Δ (K0 z)) 0) s :=
      ((((dK0 0).const_mul c1).add ((dΔ _ dK0 0).const_mul c2)).add
        ((dΔ _ (dΔ _ dK0) 0).const_mul c3)) s
    exact (h1.add (hT.differentiableAt (hUo.mem_nhds hsU))).differentiableWithinAt
  have ho : IsOpen {z : ℂ | -3 < z.re} := isOpen_lt continuous_const continuous_re
  have hcv : Convex ℝ {z : ℂ | -3 < z.re} :=
    (convex_Ioi (-3 : ℝ)).linear_preimage reCLM.toLinearMap
  have hEq : Set.EqOn χ.LFunction E {z : ℂ | -3 < z.re} := by
    refine (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
      |>.eqOn_of_preconnected_of_eventuallyEq (hE.analyticOnNhd ho) hcv.isPreconnected
        (z₀ := 2) (by norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact hrep z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  set s0 : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs0
  have hre : -2 ≤ w.re := by
    have h := Complex.abs_re_le_norm (w - s0)
    have e : (w - s0).re = w.re - 2 := by simp [hs0]
    rw [e] at h
    have := (abs_le.mp (h.trans hw)).1
    linarith
  have hs0n : ‖s0‖ ≤ 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real]
  have hwn : ‖w‖ ≤ |t| + 6 := by
    have h2 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      calc ‖w‖ = ‖s0 + (w - s0)‖ := by ring_nf
        _ ≤ ‖s0‖ + ‖w - s0‖ := norm_add_le _ _
    linarith
  rw [hEq (show -3 < w.re by linarith)]
  simp only [E]
  set R : ℝ := |t| + 6 with hR
  have hR0 : 0 ≤ R := by positivity
  have hK00 : ‖K0 w 0‖ = 1 := by rw [norm_K0]; simp
  have hK01 : ‖K0 w 1‖ ≤ 4 := by
    rw [norm_K0]
    have : (((1 : ℕ) : ℝ) + 1) ^ (-w.re) ≤ (((1 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hK02 : ‖K0 w 2‖ ≤ 9 := by
    rw [norm_K0]
    have : (((2 : ℕ) : ℝ) + 1) ^ (-w.re) ≤ (((2 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hK10 : ‖Δ (K0 w) 0‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hK00]; linarith
  have hK20 : ‖Δ (Δ (K0 w)) 0‖ ≤ 18 := by
    have hΔ1 : ‖Δ (K0 w) 1‖ ≤ 13 := by
      refine (norm_sub_le _ _).trans ?_
      linarith
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hT : ‖∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
      M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))) * Z := by
    refine tsum_of_norm_bounded
      (hZs.hasSum.mul_left (M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))))) ?_
    intro n
    rw [norm_mul]
    exact (mul_le_mul (hA4' n) (K4_le w n (e := -2) hwn (by linarith) (by linarith))
      (norm_nonneg _) hM40).trans (le_of_eq (by ring))
  set X : ℝ := |t| + 2 with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg t; linarith
  have hP : R * ((R + 1) * ((R + 2) * ((R + 3) * 1))) ≤ 625 * X ^ 4 := by
    calc R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))
        ≤ (5 * X) * ((5 * X) * ((5 * X) * ((5 * X) * 1))) := by gcongr <;> linarith
      _ = 625 * X ^ 4 := by ring
  have hmain :
      ‖c1 * K0 w 0 + c2 * Δ (K0 w) 0 + c3 * Δ (Δ (K0 w)) 0 +
          ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
        u * 1 * 1 + u * (2 * (u * 1)) * 5 + u * (2 * (u * (2 * (u * 1)))) * 18 +
          M4 * (625 * X ^ 4) * Z := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hK00]; exact mul_le_mul_of_nonneg_right hc1b zero_le_one
        · rw [norm_mul]; exact mul_le_mul hc2b hK10 (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul hc3b hK20 (norm_nonneg _) (by positivity)
    · refine hT.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hM40) hZ0
  have hX1 : 1 ≤ X := by linarith
  have hpow4 :
      ‖c1 * K0 w 0 + c2 * Δ (K0 w) 0 + c3 * Δ (Δ (K0 w)) 0 +
          ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
        A * (u * X) ^ (4 : ℕ) := by
    refine hmain.trans ?_
    have hv1 : u ≤ u ^ 4 * X ^ 4 :=
      (le_self_pow₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    have hv2 : u ^ 2 ≤ u ^ 4 * X ^ 4 :=
      (pow_le_pow_right₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    have hv3 : u ^ 3 ≤ u ^ 4 * X ^ 4 :=
      (pow_le_pow_right₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    rw [hM4, hAdef, mul_pow]
    nlinarith [mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ u ^ 4 * X ^ 4)]
  refine hpow4.trans ?_
  have huX1 : 1 ≤ u * X := by nlinarith
  have hrpow : (u * X) ^ (4 : ℕ) ≤ (u * X) ^ A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le huX1 (by norm_num; exact hA4)
  exact mul_le_mul_of_nonneg_left hrpow (by positivity)

end Abel4

namespace ContourCore

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

/-! ### Part 1: Elementary 1D pigeonhole -/

lemma pigeonhole_Ioo (a b : ℝ) (hab : a < b) (S : Finset ℝ) :
    ∃ x : ℝ, a < x ∧ x < b ∧ ∀ s ∈ S, (b - a) / (2 * ((S.card : ℝ) + 1)) ≤ |x - s| := by
  set n : ℕ := S.card + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set h : ℝ := (b - a) / (n : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hn_pos
  let bin : ℝ → ℕ := fun s => ⌊(s - a) / h⌋₊
  have hcard : (S.image bin).card < (Finset.range n).card := by
    calc (S.image bin).card ≤ S.card := Finset.card_image_le
      _ < n := Nat.lt_succ_self S.card
      _ = (Finset.range n).card := (Finset.card_range n).symm
  obtain ⟨k, hk_mem, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hk_lt : k < n := Finset.mem_range.mp hk_mem
  refine ⟨a + ((k : ℝ) + 1 / 2) * h, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((k : ℝ) + 1 / 2) * h := by positivity
    linarith
  · have hk1 : ((k : ℝ) + 1 / 2) < (n : ℝ) := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
      linarith
    have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hn_pos.ne'
    nlinarith
  · intro s hs
    have hdist_eq : (b - a) / (2 * ((S.card : ℝ) + 1)) = h / 2 := by
      dsimp only [h, n]; push_cast; field_simp
    rw [hdist_eq]
    by_contra hlt
    push Not at hlt
    have h1 : a + (k : ℝ) * h < s := by
      have := (abs_lt.mp hlt).2
      linarith
    have h2 : s < a + ((k : ℝ) + 1) * h := by
      have := (abs_lt.mp hlt).1
      linarith
    have hdiv1 : (k : ℝ) ≤ (s - a) / h := by
      rw [le_div_iff₀ hh_pos]; linarith
    have hdiv2 : (s - a) / h < (k : ℝ) + 1 := by
      rw [div_lt_iff₀ hh_pos]; linarith
    have hfl : bin s = k := by
      dsimp only [bin]
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hdiv1)]
      exact ⟨hdiv1, hdiv2⟩
    exact hk_not (Finset.mem_image.mpr ⟨s, hs, hfl⟩)

/-! ### Part 2: Rectangle contour integrals for 1/(s-w) and 1/s^2 -/

private lemma integral_x_div_sq_add_sq (a b u d : ℝ) (hd : d ≠ 0) :
    ∫ x in a..b, (x - u) / ((x - u) ^ 2 + d ^ 2) =
      (1 / 2) * Real.log (((b - u) ^ 2 + d ^ 2) / ((a - u) ^ 2 + d ^ 2)) := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + d ^ 2 := fun x => by positivity
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((x - u) ^ 2 + d ^ 2))
        ((x - u) / ((x - u) ^ 2 + d ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (x - u) ^ 2 + d ^ 2) (2 * (x - u)) x := by
      have := ((hasDerivAt_id x).sub_const u).pow 2
      simpa using this.add_const (d ^ 2)
    have h2 := (h1.log (hpos x).ne').const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    have hp := (hpos x).ne'
    field_simp [hp]
  have hcont : ContinuousOn (fun x : ℝ => (x - u) / ((x - u) ^ 2 + d ^ 2)) (Set.uIcc a b) := by
    intro x _
    exact ((continuousAt_id.sub continuousAt_const).div
      (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
      (hpos x).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  rw [← mul_sub, ← Real.log_div (hpos b).ne' (hpos a).ne']

private lemma integral_c_div_sq_add_sq (a b u d : ℝ) (hd : 0 < d) :
    ∫ x in a..b, d / ((x - u) ^ 2 + d ^ 2) =
      Real.arctan ((b - u) / d) - Real.arctan ((a - u) / d) := by
  have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + d ^ 2 := fun x => by positivity
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.arctan ((x - u) / d))
        (d / ((x - u) ^ 2 + d ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (x - u) / d) (1 / d) x := by
      simpa using ((hasDerivAt_id x).sub_const u).div_const d
    have h2 := (Real.hasDerivAt_arctan ((x - u) / d)).comp x h1
    refine h2.congr_deriv ?_
    have hdne : d ≠ 0 := hd.ne'
    have hne1 : 1 + ((x - u) / d) ^ 2 ≠ 0 := by positivity
    have hne2 : (x - u) ^ 2 + d ^ 2 ≠ 0 := (hpos x).ne'
    field_simp [hdne, hne1, hne2]
    ring
  have hcont : ContinuousOn (fun x : ℝ => d / ((x - u) ^ 2 + d ^ 2)) (Set.uIcc a b) := by
    intro x _
    exact (continuousAt_const.div
      (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
      (hpos x).ne').continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

private lemma arctan_add_arctan_inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.arctan (p / q) + Real.arctan (q / p) = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (div_pos hp hq)
  rw [inv_div] at h
  linarith

lemma rect_integral_inv_sub (a b c d : ℝ) (w : ℂ)
    (ha : a < w.re) (hb : w.re < b) (hc : c < w.im) (hd : w.im < d) :
    (((∫ x in a..b, ((x : ℂ) + (c : ℂ) * I - w)⁻¹) -
      (∫ x in a..b, ((x : ℂ) + (d : ℂ) * I - w)⁻¹)) +
      I * (∫ y in c..d, ((b : ℂ) + (y : ℂ) * I - w)⁻¹)) -
      I * (∫ y in c..d, ((a : ℂ) + (y : ℂ) * I - w)⁻¹) = 2 * (Real.pi : ℂ) * I := by
  set u := w.re
  set v := w.im
  have hbu : 0 < b - u := sub_pos.mpr hb
  have hua : 0 < u - a := sub_pos.mpr ha
  have hdv : 0 < d - v := sub_pos.mpr hd
  have hvc : 0 < v - c := sub_pos.mpr hc
  have hinv_eq : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ =
      (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) +
      ((-(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I := by
    intro x y
    have hre : ((x : ℂ) + (y : ℂ) * I - w).re = x - u := by simp [u]
    have him : ((x : ℂ) + (y : ℂ) * I - w).im = y - v := by simp [v]
    apply Complex.ext
    · rw [Complex.inv_re, Complex.normSq_apply, hre, him]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, sq]
    · rw [Complex.inv_im, Complex.normSq_apply, hre, him]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sq]
  have hint_horiz : ∀ y : ℝ, y ≠ v →
      ∫ x in a..b, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ =
        ((∫ x in a..b, (x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) +
        ((∫ x in a..b, -(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I := by
    intro y hy
    have hy0 : y - v ≠ 0 := sub_ne_zero.mpr hy
    have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + (y - v) ^ 2 := fun x => by
      have : 0 < (y - v) ^ 2 := sq_pos_of_ne_zero hy0
      positivity
    have h1 : IntervalIntegrable (fun x : ℝ => (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ))
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      exact Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).div
          (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
          (hpos x).ne') |>.continuousWithinAt
    have h2 : IntervalIntegrable (fun x : ℝ => ((-(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I)
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div
          (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
          (hpos x).ne')).mul continuousAt_const).continuousWithinAt
    simp_rw [hinv_eq]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hint_vert : ∀ x : ℝ, x ≠ u →
      I * (∫ y in c..d, ((x : ℂ) + (y : ℂ) * I - w)⁻¹) =
        ((∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2) : ℝ) : ℂ) +
        ((∫ y in c..d, (x - u) / ((y - v) ^ 2 + (x - u) ^ 2) : ℝ) : ℂ) * I := by
    intro x hx
    have hx0 : x - u ≠ 0 := sub_ne_zero.mpr hx
    have hpos : ∀ y : ℝ, 0 < (y - v) ^ 2 + (x - u) ^ 2 := fun y => by
      have : 0 < (x - u) ^ 2 := sq_pos_of_ne_zero hx0
      positivity
    have h1 : IntervalIntegrable (fun y : ℝ => (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ))
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hp : (x - u) ^ 2 + (y - v) ^ 2 ≠ 0 := by linarith [hpos y]
      exact Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div
          (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).pow 2)) hp)
        |>.continuousWithinAt
    have h2 : IntervalIntegrable (fun y : ℝ => ((-(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I)
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hp : (x - u) ^ 2 + (y - v) ^ 2 ≠ 0 := by linarith [hpos y]
      exact ((Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).neg.div
          (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).pow 2)) hp)).mul
        continuousAt_const).continuousWithinAt
    simp_rw [hinv_eq]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hswap : ∀ y : ℝ, (x - u) ^ 2 + (y - v) ^ 2 = (y - v) ^ 2 + (x - u) ^ 2 := fun y => add_comm _ _
    simp_rw [hswap]
    have hneg : ∫ y in c..d, -(y - v) / ((y - v) ^ 2 + (x - u) ^ 2) =
        -(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by
      simp_rw [neg_div]
      exact intervalIntegral.integral_neg
    rw [hneg, mul_add]
    have hI2 : I * (↑(-∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) * I) =
        ↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by
      push_cast
      calc I * (-(↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2))) * I)
          = -(I * I) * ↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by ring
        _ = ↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by simp
    rw [hI2]
    ring
  rw [hint_horiz c hc.ne, hint_horiz d hd.ne', hint_vert b hb.ne', hint_vert a ha.ne]
  have h1 := integral_x_div_sq_add_sq a b u (c - v) (sub_ne_zero.mpr hc.ne)
  have h2 := integral_x_div_sq_add_sq a b u (d - v) (sub_ne_zero.mpr hd.ne')
  have h3 := integral_x_div_sq_add_sq c d v (b - u) (sub_ne_zero.mpr hb.ne')
  have h4 := integral_x_div_sq_add_sq c d v (a - u) (sub_ne_zero.mpr ha.ne)
  have hc_im : ∫ x in a..b, -(c - v) / ((x - u) ^ 2 + (c - v) ^ 2) =
      Real.arctan ((b - u) / (v - c)) + Real.arctan ((u - a) / (v - c)) := by
    have : ∀ x : ℝ, -(c - v) / ((x - u) ^ 2 + (c - v) ^ 2) = (v - c) / ((x - u) ^ 2 + (v - c) ^ 2) := by
      intro x; congr 1 <;> ring
    simp_rw [this]
    rw [integral_c_div_sq_add_sq a b u (v - c) hvc]
    have : (a - u) / (v - c) = -((u - a) / (v - c)) := by ring
    rw [this, Real.arctan_neg]; ring
  have hd_im : ∫ x in a..b, -(d - v) / ((x - u) ^ 2 + (d - v) ^ 2) =
      -(Real.arctan ((b - u) / (d - v)) + Real.arctan ((u - a) / (d - v))) := by
    have : ∀ x : ℝ, -(d - v) / ((x - u) ^ 2 + (d - v) ^ 2) = -((d - v) / ((x - u) ^ 2 + (d - v) ^ 2)) := by
      intro x; ring
    simp_rw [this, intervalIntegral.integral_neg, integral_c_div_sq_add_sq a b u (d - v) hdv]
    have : (a - u) / (d - v) = -((u - a) / (d - v)) := by ring
    rw [this, Real.arctan_neg]; ring
  have hb_im : ∫ y in c..d, (b - u) / ((y - v) ^ 2 + (b - u) ^ 2) =
      Real.arctan ((d - v) / (b - u)) + Real.arctan ((v - c) / (b - u)) := by
    rw [integral_c_div_sq_add_sq c d v (b - u) hbu]
    have : (c - v) / (b - u) = -((v - c) / (b - u)) := by ring
    rw [this, Real.arctan_neg]; ring
  have ha_im : ∫ y in c..d, (a - u) / ((y - v) ^ 2 + (a - u) ^ 2) =
      -(Real.arctan ((d - v) / (u - a)) + Real.arctan ((v - c) / (u - a))) := by
    have : ∀ y : ℝ, (a - u) / ((y - v) ^ 2 + (a - u) ^ 2) = -((u - a) / ((y - v) ^ 2 + (u - a) ^ 2)) := by
      intro y
      have heq : (a - u) ^ 2 = (u - a) ^ 2 := by ring
      rw [heq]; ring
    simp_rw [this, intervalIntegral.integral_neg, integral_c_div_sq_add_sq c d v (u - a) hua]
    have : (c - v) / (u - a) = -((v - c) / (u - a)) := by ring
    rw [this, Real.arctan_neg]; ring
  rw [h1, h2, h3, h4, hc_im, hd_im, hb_im, ha_im]
  have hBR : 0 < (b - u) ^ 2 + (c - v) ^ 2 := by positivity
  have hBL : 0 < (a - u) ^ 2 + (c - v) ^ 2 := by
    have : 0 < (c - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hc.ne)
    positivity
  have hTR : 0 < (b - u) ^ 2 + (d - v) ^ 2 := by positivity
  have hTL : 0 < (a - u) ^ 2 + (d - v) ^ 2 := by
    have : 0 < (d - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hd.ne')
    positivity
  have hre_zero :
      (1 / 2) * Real.log (((b - u) ^ 2 + (c - v) ^ 2) / ((a - u) ^ 2 + (c - v) ^ 2)) -
      (1 / 2) * Real.log (((b - u) ^ 2 + (d - v) ^ 2) / ((a - u) ^ 2 + (d - v) ^ 2)) +
      (1 / 2) * Real.log (((d - v) ^ 2 + (b - u) ^ 2) / ((c - v) ^ 2 + (b - u) ^ 2)) -
      (1 / 2) * Real.log (((d - v) ^ 2 + (a - u) ^ 2) / ((c - v) ^ 2 + (a - u) ^ 2)) = 0 := by
    rw [Real.log_div hBR.ne' hBL.ne', Real.log_div hTR.ne' hTL.ne',
      Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    have e1 : (d - v) ^ 2 + (b - u) ^ 2 = (b - u) ^ 2 + (d - v) ^ 2 := add_comm _ _
    have e2 : (c - v) ^ 2 + (b - u) ^ 2 = (b - u) ^ 2 + (c - v) ^ 2 := add_comm _ _
    have e3 : (d - v) ^ 2 + (a - u) ^ 2 = (a - u) ^ 2 + (d - v) ^ 2 := add_comm _ _
    have e4 : (c - v) ^ 2 + (a - u) ^ 2 = (a - u) ^ 2 + (c - v) ^ 2 := add_comm _ _
    rw [e1, e2, e3, e4]; ring
  have him_eq :
      (Real.arctan ((b - u) / (v - c)) + Real.arctan ((u - a) / (v - c))) -
      -(Real.arctan ((b - u) / (d - v)) + Real.arctan ((u - a) / (d - v))) +
      (Real.arctan ((d - v) / (b - u)) + Real.arctan ((v - c) / (b - u))) -
      -(Real.arctan ((d - v) / (u - a)) + Real.arctan ((v - c) / (u - a))) = 2 * Real.pi := by
    have p1 := arctan_add_arctan_inv hbu hvc
    have p2 := arctan_add_arctan_inv hua hvc
    have p3 := arctan_add_arctan_inv hbu hdv
    have p4 := arctan_add_arctan_inv hua hdv
    linarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im]
    linarith [hre_zero]
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero]
    exact him_eq

lemma rect_integral_inv_sq (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    (((∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) ^ 2)⁻¹) -
      (∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) ^ 2)⁻¹)) +
      I * (∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) ^ 2)⁻¹)) -
      I * (∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) = 0 := by
  have hhoriz : ∀ y : ℝ, y ≠ 0 →
      ∫ x in a..b, (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹ =
        -((b : ℂ) + (y : ℂ) * I)⁻¹ + ((a : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h =>
      hy (by have := congrArg Complex.im h; simpa using this)
    have hder : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => -((x : ℂ) + (y : ℂ) * I)⁻¹) ((((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have h2 := (h1.inv (hne x)).neg
      refine h2.congr_deriv ?_
      have := hne x
      field_simp [this]
    have hcont : ContinuousOn (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) (Set.uIcc a b) := by
      intro x _
      exact (((Complex.continuous_ofReal.continuousAt.add continuousAt_const).pow 2).inv₀
        (pow_ne_zero 2 (hne x))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    ring
  have hvert : ∀ x : ℝ, x ≠ 0 →
      I * (∫ y in c..d, (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) =
        -((x : ℂ) + (d : ℂ) * I)⁻¹ + ((x : ℂ) + (c : ℂ) * I)⁻¹ := by
    intro x hx
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h =>
      hx (by have := congrArg Complex.re h; simpa using this)
    rw [← intervalIntegral.integral_const_mul]
    have hder : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun y : ℝ => -((x : ℂ) + (y : ℂ) * I)⁻¹) (I * ((((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹)) y := by
      intro y _
      have h1 : HasDerivAt (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) I y := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
        simpa using this
      have h2 := (h1.inv (hne y)).neg
      refine h2.congr_deriv ?_
      have := hne y
      field_simp [this]
    have hcont : ContinuousOn (fun y : ℝ => I * (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) (Set.uIcc c d) := by
      intro y _
      exact (continuousAt_const.mul (((continuousAt_const.add
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).pow 2).inv₀
        (pow_ne_zero 2 (hne y)))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    ring
  rw [hhoriz c hc.ne, hhoriz d hd.ne', hvert b hb.ne', hvert a ha.ne]
  ring

/-! ### Part 3: Zero-freeness and order at 0 of primitive Dirichlet L-functions -/

lemma LFunction_ne_zero_of_re_le_zero {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive) (s : ℂ)
    (hs_re : s.re ≤ 0) (hs_gt : -1 < s.re) (hs0 : s ≠ 0) :
    χ.LFunction s ≠ 0 := by
  have hd1 : d ≠ 1 := by omega
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h; apply hχ1; simpa using congrArg Inv.inv h
  have hLw : χ⁻¹.LFunction (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1) (by simp; linarith)
  have hΛw : χ⁻¹.completedLFunction (1 - s) ≠ 0 := by
    intro h
    apply hLw
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hd1), h, zero_div]
  have hFE := hprim.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hFE
  have hΛs : χ.completedLFunction s ≠ 0 := by
    rw [hFE]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hpow : (d : ℂ) ^ (1 - s - 1 / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hdC h.1
    have hε0 : χ.rootNumber ≠ 0 := by
      intro h0
      have hFE2 := hprim.completedLFunction_one_sub (-1)
      rw [show (1 : ℂ) - (-1) = 2 by ring, h0, mul_zero, zero_mul] at hFE2
      have hL2 : χ.LFunction 2 ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr hd1), hFE2, zero_div] at hL2
      exact hL2 rfl
    exact mul_ne_zero (mul_ne_zero hpow hε0) hΛw
  have hGs : χ.gammaFactor s ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def s]
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      rcases n with _ | n
      · exact hs0 (by simpa using hn)
      · have hre : s.re = -(2 * ((n + 1 : ℕ) : ℝ)) := by
          have := congrArg Complex.re hn; simpa using this
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith
    · rw [ho.gammaFactor_def s]
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      have hre : s.re + 1 = -(2 * (n : ℝ)) := by
        have := congrArg Complex.re hn; simpa using this
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hd1)]
  exact div_ne_zero hΛs hGs

lemma LFunction_order_at_zero {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive) :
    (χ.Odd → χ.LFunction 0 ≠ 0) ∧
    (χ.Even → χ.LFunction 0 = 0 ∧ deriv χ.LFunction 0 ≠ 0) := by
  have hd1 : d ≠ 1 := by omega
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h; apply hχ1; simpa using congrArg Inv.inv h
  have hLw : χ⁻¹.LFunction 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1) (by simp)
  have hΛw : χ⁻¹.completedLFunction 1 ≠ 0 := by
    intro h
    apply hLw
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 1 (Or.inr hd1), h, zero_div]
  have hΛ0 : χ.completedLFunction 0 ≠ 0 := by
    have hFE := hprim.completedLFunction_one_sub 1
    rw [sub_self] at hFE
    rw [hFE]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hpow : (d : ℂ) ^ ((1 : ℂ) - 1 / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hdC h.1
    have hε0 : χ.rootNumber ≠ 0 := by
      intro h0
      have hFE2 := hprim.completedLFunction_one_sub (-1)
      rw [show (1 : ℂ) - (-1) = 2 by ring, h0, mul_zero, zero_mul] at hFE2
      have hL2 : χ.LFunction 2 ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr hd1), hFE2, zero_div] at hL2
      exact hL2 rfl
    exact mul_ne_zero (mul_ne_zero hpow hε0) hΛw
  constructor
  · intro ho
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hd1),
      ho.gammaFactor_def 0, zero_add]
    have hG1 : Complex.Gammaℝ 1 ≠ 0 := by
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      have hre : (1 : ℝ) = -(2 * (n : ℝ)) := by
        have := congrArg Complex.re hn; simpa using this
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact div_ne_zero hΛ0 hG1
  · intro he
    have hL_eq : χ.LFunction = fun s => χ.completedLFunction s * (Complex.Gammaℝ s)⁻¹ := by
      funext s
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hd1),
        he.gammaFactor_def s, div_eq_mul_inv]
    have hG0 : (Complex.Gammaℝ 0)⁻¹ = 0 := by
      rw [Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩, inv_zero]
    refine ⟨by rw [hL_eq]; simp [hG0], ?_⟩
    set ψ : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ (s / 2) / (2 * Complex.Gamma (s / 2 + 1))
    have hinv_eq : ∀ᶠ s : ℂ in nhds 0, (Complex.Gammaℝ s)⁻¹ = s * ψ s := by
      have hball : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
      filter_upwards [hball] with s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [hG0]
      · rw [Complex.Gammaℝ_def, mul_inv]
        have hGadd := Complex.Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)
        have hpi : ((Real.pi : ℂ) ^ (-s / 2))⁻¹ = (Real.pi : ℂ) ^ (s / 2) := by
          rw [← Complex.cpow_neg]; congr 1; ring
        have hGne : Complex.Gamma (s / 2) ≠ 0 := by
          refine Complex.Gamma_ne_zero fun m => ?_
          intro hm
          rcases m with _ | m
          · apply hs0
            have : s / 2 = 0 := by simpa using hm
            exact (div_eq_zero_iff.mp this).resolve_right two_ne_zero
          · rw [Metric.mem_ball, dist_zero_right] at hs
            have hnorm : ‖s / 2‖ = ((m + 1 : ℕ) : ℝ) := by
              rw [hm, norm_neg, Complex.norm_natCast]
            rw [norm_div, Complex.norm_ofNat] at hnorm
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            linarith
        dsimp only [ψ]
        rw [hpi, hGadd]
        field_simp [hGne]
    have hψ_cont : ContinuousAt ψ 0 := by
      dsimp only [ψ]
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h1 : ContinuousAt (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) 0 :=
        ((differentiableAt_id.div_const 2).const_cpow (Or.inl hpi0)).continuousAt
      have h2 : ContinuousAt (fun s : ℂ => 2 * Complex.Gamma (s / 2 + 1)) 0 := by
        have hg : DifferentiableAt ℂ Complex.Gamma (0 / 2 + 1) :=
          Complex.differentiableAt_Gamma _ fun m => by
            intro hm
            have := congrArg Complex.re hm
            simp at this
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith
        exact ((hg.comp 0 ((differentiableAt_id.div_const 2).add_const 1)).const_mul 2).continuousAt
      exact h1.div h2 (by simp [Complex.Gamma_one])
    have hGinv_der : HasDerivAt (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) (ψ 0) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => s * ψ s) (ψ 0) 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hEq : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ,
            ψ t = t⁻¹ • ((0 + t) * ψ (0 + t) - 0 * ψ 0) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : t ≠ 0 := ht
          simp [smul_eq_mul, inv_mul_cancel_left₀ ht0]
        exact (hψ_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq
      exact h1.congr_of_eventuallyEq hinv_eq
    have hL_der : HasDerivAt χ.LFunction (χ.completedLFunction 0 * ψ 0) 0 := by
      have h1 := ((DirichletCharacter.differentiable_completedLFunction hχ1 0).hasDerivAt).mul hGinv_der
      rw [hG0, mul_zero, zero_add] at h1
      rwa [hL_eq]
    rw [hL_der.deriv]
    refine mul_ne_zero hΛ0 ?_
    dsimp only [ψ]
    simp [Complex.Gamma_one]

end ContourCore

namespace LandauDecomp

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

lemma mem_cb {s₀ z : ℂ} {r : ℝ} : z ∈ closedBall s₀ r ↔ ‖z - s₀‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm]

lemma zeta_two_tail :
    ∑' n : ℕ, ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
  have hz := hasSum_zeta_two
  have h := hz.summable.tsum_eq_add_tsum_ite 1
  rw [hz.tsum_eq] at h
  norm_num at h ⊢
  linarith

lemma lower_on_re_two {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = 2 := by simp [hs]
  have hre1 : 1 < s.re := by rw [hre]; norm_num
  have hS : Summable (LSeries.term (fun n : ℕ => χ n) s) := by
    have hbd : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          hre, Real.rpow_two]
        have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
        exact div_le_div_of_nonneg_right hχ (by positivity)
    exact Summable.of_norm_bounded (by simpa using hasSum_zeta_two.summable) hbd
  have hLeq : χ.LFunction s = ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) s n :=
    DirichletCharacter.LFunction_eq_LSeries χ hre1
  rw [hLeq, hS.tsum_eq_add_tsum_ite 1]
  have h1 : LSeries.term (fun n : ℕ => χ n) s 1 = 1 := by
    simp [LSeries.term]
  rw [h1]
  have htail_bd : ‖∑' n : ℕ, ite (n = 1) (0 : ℂ) (LSeries.term (fun n : ℕ => χ n) s n)‖ ≤
      Real.pi ^ 2 / 6 - 1 := by
    rw [← zeta_two_tail]
    have hz2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hsum_r : Summable (fun n : ℕ => ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2)) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by by_cases h : n = 1 <;> simp [h]) hz2
    refine norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum_r) |>.trans
      (Summable.tsum_le_tsum ?_ (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum_r) hsum_r)
    all_goals
      intro n
      by_cases hne : n = 1
      · simp [hne]
      · simp only [hne, ↓reduceIte]
        by_cases hn0 : n = 0
        · subst hn0; simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hn0, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), hre, Real.rpow_two]
          exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ n) (by positivity)
  have htri := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, ite (n = 1) (0 : ℂ) (LSeries.term (fun n : ℕ => χ n) s n)))
  simp only [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

lemma lower_const_pos : (0 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  have hp : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

lemma norm_logDeriv_zero_free (g : ℂ → ℂ) (s₀ : ℂ) (K : ℝ) (hK : 0 < K)
    (hgd : DifferentiableOn ℂ g (closedBall s₀ (3 / 2)))
    (hne : ∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0)
    (hbd : ∀ z ∈ closedBall s₀ (5 / 4), ‖g z‖ ≤ Real.exp K * ‖g s₀‖)
    (s : ℂ) (hs : s ∈ closedBall s₀ 1) :
    ‖deriv g s / g s‖ ≤ 144 * K := by
  rw [mem_cb] at hs
  have hmemU : ∀ z ∈ ball s₀ (5 / 4), ‖z - s₀‖ < 5 / 4 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz; exact hz
  have hgU : ∀ z ∈ ball s₀ (5 / 4), g z ≠ 0 := fun z hz => hne z (mem_cb.mpr (hmemU z hz).le)
  have han : AnalyticOnNhd ℂ g (ball s₀ (3 / 2)) :=
    (hgd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hsub : ball s₀ (5 / 4) ⊆ ball s₀ (3 / 2) := ball_subset_ball (by norm_num)
  have hgdA : ∀ z ∈ ball s₀ (5 / 4), DifferentiableAt ℂ g z := fun z hz =>
    (han z (hsub hz)).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (5 / 4)) := fun z hz =>
    (((han z (hsub hz)).deriv).differentiableAt.div (hgdA z hz) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ (5 / 4), HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h3 := (hgdA z hz).hasDerivAt.mul ((hF z hz).neg).cexp
    refine h3.congr_deriv ?_
    field_simp [hgz]
    ring
  have hs0U : s₀ ∈ ball s₀ (5 / 4) := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ (5 / 4), g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (5 / 4)).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hre : ∀ z ∈ ball s₀ (5 / 4), (F z).re ≤ K := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (mem_cb.mpr (hmemU z hz).le)
    have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_closedBall_self (by norm_num)))
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    exact Real.exp_le_exp.mp (by nlinarith)
  have hBC : ∀ z, ‖z - s₀‖ ≤ 9 / 8 → ‖F z‖ ≤ 18 * K := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) (5 / 4), s₀ + w ∈ ball s₀ (5 / 4) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw; exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 (5 / 4)) := fun w hw =>
      ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 (5 / 4)) {z | z.re ≤ K} :=
      fun w hw => hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.borelCaratheodory_zero hK hhd hmaps (by norm_num) hw (by simp [hF0])
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    calc ‖F z‖ ≤ 2 * K * ‖z - s₀‖ / (5 / 4 - ‖z - s₀‖) := key
      _ ≤ 18 * K := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hK.le]
  have hsU : closedBall s (1 / 8) ⊆ ball s₀ (5 / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ (5 / 4)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
    (hFd.diffContOnCl_ball hsU) (C := 18 * K) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 9 / 8 := by linarith))
  have hsU' : s ∈ ball s₀ (5 / 4) := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 18 * K / (1 / 8) = 144 * K := by ring
  linarith

private lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

private lemma diff_dslope' (f : ℂ → ℂ) (s₀ ρ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hρ : ‖ρ - s₀‖ ≤ 5 / 4) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s₀ (3 / 2)) := by
  have hn : closedBall s₀ (3 / 2) ∈ nhds ρ :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)
  exact (Complex.differentiableOn_dslope hn).mpr hf

private lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 5 / 4) :
    ∀ z ∈ closedBall s₀ (3 / 2), ‖dslope f ρ z‖ ≤ (E * 5) * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f s₀ ρ hf hρ2
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hfg s₀, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 5 / 4 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 5 / 4 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (3 / 2))
    Metric.isBounded_ball (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    have hw' : w ∈ closedBall s₀ (3 / 2) := sphere_subset_closedBall hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 1 / 4 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ E * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw'
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE, norm_nonneg (dslope f ρ s₀)]
  · rw [closure_ball s₀ (by norm_num)]; exact hz

private lemma ord_ne_top (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) (x : ℂ) (hx : ‖x - s₀‖ ≤ 5 / 4) :
    analyticOrderAt f x ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball s₀ (3 / 2)).isPreconnected
    (mem_ball_self (by norm_num)) (by rw [mem_ball, dist_eq_norm]; linarith) h0

private lemma zeros_finite (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ (5 / 4)) := isCompact_closedBall s₀ _
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0} ⊆ Metric.closedBall s₀ (5 / 4) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hxU : x ∈ ball s₀ (3 / 2) := closedBall_subset_ball (by norm_num) hxK
  exact hf0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ (3 / 2)).isPreconnected
    hxU hfr (mem_ball_self (by norm_num)))

private lemma main_ind_exact (s₀ : ℂ) (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ∀ n : ℕ, ∀ f : ℂ → ℂ, ∀ E : ℝ, 0 ≤ E →
    DifferentiableOn ℂ f (closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 5 / 4 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      L.length = n ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 5 / 4) ∧
      (∀ x : ℂ, ‖x - s₀‖ ≤ 5 / 4 → L.count x = analyticOrderNatAt f x) ∧
      (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall s₀ (3 / 2), ‖g z‖ ≤ (E * 5 ^ n) * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f E hE hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 5 / 4 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f s₀ ρ hf hρ2
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ E hE hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 5 / 4 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := fun x => by
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hanG : AnalyticOnNhd ℂ (dslope f ρ) (ball s₀ (3 / 2)) :=
      (hgd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
    have hord_any : ∀ x : ℂ, ‖x - s₀‖ ≤ 5 / 4 → analyticOrderNatAt f x =
        (if x = ρ then 1 else 0) + analyticOrderNatAt (dslope f ρ) x := by
      intro x hx
      have h := analyticOrderNatAt_mul (by fun_prop)
        (hanG x (by rw [mem_ball, dist_eq_norm]; linarith)) (hlin_top x)
        (ord_ne_top _ s₀ hgd hg0 x hx)
      rw [← hfun] at h
      have hlin : analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
        split_ifs with h'
        · subst h'; simp [analyticOrderNatAt]
        · simp [analyticOrderNatAt, h']
      rw [h, hlin]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl (fun x hx => hord_any x (hZs x hx)), Finset.sum_add_distrib,
        Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hlen, hL, hcnt, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) (E * 5) (by positivity) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, ?_, ?_, hne', ?_⟩
    · intro z; rw [hfg z, hfg' z]; simp only [List.map_cons, List.prod_cons, mul_assoc]
    · simp only [List.length_cons, hlen]; omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact hρ2
      · exact hL r h
    · intro x hx
      rw [hord_any x hx, List.count_cons, hcnt x hx]
      by_cases hxr : x = ρ
      · subst hxr; simp [add_comm]
      · simp [hxr, beq_false_of_ne (Ne.symm hxr)]
    · have hn' : n = 1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by rw [← hn, hsum]
      intro z hz
      calc ‖g' z‖ ≤ E * 5 * 5 ^ (∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x) * ‖g' s₀‖ := hb' z hz
        _ = E * 5 ^ n * ‖g' s₀‖ := by rw [hn', pow_add]; ring
  · push Not at hex
    have hn0 : n = 0 := by
      rw [← hn]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx0 : f x ≠ 0 := hex x (hZs x hx)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hx0)]
      simp
    refine ⟨[], f, hf, fun z => by simp, by simp [hn0], fun _ h => by simp at h, ?_,
      fun z hz => hex z (mem_cb.mp hz), ?_⟩
    · intro x hx
      have hx0 : f x ≠ 0 := hex x hx
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hx0)]
      simp
    · intro z hz; rw [hn0, pow_zero, mul_one]; exact hbd z hz

private lemma jensen_count_unit (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 < M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hf0 : f s₀ ≠ 0)
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ M * ‖f s₀‖)
    (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤
      Real.log M / Real.log ((7 / 5 : ℝ) / (5 / 4)) := by
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  let a : ℂ := (f s₀)⁻¹
  let g : ℂ → ℂ := fun z => a * f z
  have ha_ne : a ≠ 0 := inv_ne_zero hf0
  have hga : AnalyticOnNhd ℂ g (closedBall s₀ |(7 / 5 : ℝ)|) := by
    rw [abs_of_pos (by norm_num)]
    exact (analyticOnNhd_const (v := a)).mul (han.mono (closedBall_subset_ball (by norm_num)))
  have hg0 : g s₀ = 1 := inv_mul_cancel₀ hf0
  have hgb : ∀ z ∈ sphere s₀ |(7 / 5 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [abs_of_pos (by norm_num)] at hz
    have hmem : z ∈ closedBall s₀ (3 / 2) :=
      closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall hz)
    have hfz := hbd z hmem
    have hf0pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hf0
    show ‖a * f z‖ ≤ M
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hf0pos]
    linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := s₀) (r := 5 / 4) (R := 7 / 5) (M := M) (f := g)
    (by norm_num) (by norm_num) hM.le hga (by rw [hg0]; exact one_ne_zero) hgb
  rw [hg0, norm_one, div_one] at hJ
  have hsup : (Function.support (MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|))).Finite :=
    (MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|)).finiteSupport (isCompact_closedBall _ _)
  have hga54 : AnalyticOnNhd ℂ g (closedBall s₀ |(5 / 4 : ℝ)|) :=
    hga.mono (closedBall_subset_closedBall (by norm_num))
  have hdiv_nonneg : ∀ u : ℂ, 0 ≤ MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hga54
  have hsum_le : (∑ x ∈ Z, (analyticOrderNatAt f x : ℤ)) ≤
      ∑ᶠ u : ℂ, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u := by
    rw [finsum_eq_sum _ hsup]
    have hZsub : ∀ x ∈ Z, (analyticOrderNatAt f x : ℤ) ≤
        MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x := by
      intro x hx
      have hx_cb : x ∈ closedBall s₀ |(5 / 4 : ℝ)| := by
        rw [abs_of_pos (by norm_num), mem_cb]; exact hZs x hx
      rw [MeromorphicOn.divisor_apply (hga.mono (closedBall_subset_closedBall (by norm_num))).meromorphicOn hx_cb]
      have hfu : AnalyticAt ℂ f x := han x (by rw [mem_ball, dist_eq_norm]; linarith [hZs x hx])
      have hgu : AnalyticAt ℂ g x := (analyticAt_const (v := a)).mul hfu
      have hord_eq : analyticOrderAt g x = analyticOrderAt f x := by
        have hmul := analyticOrderAt_mul (f := fun _ : ℂ => a) (g := f) (analyticAt_const (v := a)) hfu
        have h0 : analyticOrderAt (fun _ : ℂ => a) x = 0 := analyticOrderAt_eq_zero.mpr (Or.inr ha_ne)
        rw [h0, zero_add] at hmul
        exact hmul
      rw [hgu.meromorphicOrderAt_eq, hord_eq]
      have hne : analyticOrderAt f x ≠ ⊤ := ord_ne_top f s₀ hf hf0 x (hZs x hx)
      rw [analyticOrderNatAt, ← ENat.natCast_toNat hne]
      simp
    calc ∑ x ∈ Z, (analyticOrderNatAt f x : ℤ)
        ≤ ∑ x ∈ Z, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x :=
          Finset.sum_le_sum hZsub
      _ ≤ ∑ x ∈ Z ∪ hsup.toFinset, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hdiv_nonneg u)
      _ = ∑ x ∈ hsup.toFinset, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x := by
          refine (Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_).symm
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
          exact hu
  have hcast : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤
      ((∑ᶠ u : ℂ, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u : ℤ) : ℝ) := by
    exact_mod_cast hsum_le
  exact hcast.trans hJ

lemma logDeriv_list_prod_mul (L : List ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : DifferentiableAt ℂ g z) (hg0 : g z ≠ 0) (hL : ∀ ρ ∈ L, z ≠ ρ) :
    deriv (fun w => (L.map (fun ρ => w - ρ)).prod * g w) z /
      ((L.map (fun ρ => z - ρ)).prod * g z) =
    deriv g z / g z + (L.map (fun ρ => (z - ρ)⁻¹)).sum := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr (hL ρ List.mem_cons_self)
    have hL' : ∀ r ∈ L, z ≠ r := fun r hr => hL r (List.mem_cons_of_mem ρ hr)
    have hprod_L : (L.map (fun r => z - r)).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      intro h0
      obtain ⟨r, hr, hzr⟩ := List.mem_map.mp h0
      exact sub_ne_zero.mpr (hL' r hr) hzr
    have hprod_ne : (L.map (fun r => z - r)).prod * g z ≠ 0 := mul_ne_zero hprod_L hg0
    have hdiff_tail : DifferentiableAt ℂ (fun w => (L.map (fun r => w - r)).prod * g w) z := by
      have hp : DifferentiableAt ℂ (fun w => (L.map (fun r => w - r)).prod) z := by
        clear ih hL hL' hprod_L hprod_ne
        induction L with
        | nil => exact differentiableAt_const 1
        | cons r L' ih' =>
          simp only [List.map_cons, List.prod_cons]
          exact (differentiableAt_id.sub_const r).mul ih'
      exact hp.mul hg
    have hfun : (fun w => ((ρ :: L).map (fun r => w - r)).prod * g w) =
        fun w => (w - ρ) * ((L.map (fun r => w - r)).prod * g w) := by
      funext w; simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [hfun]
    have hder : HasDerivAt (fun w => (w - ρ) * ((L.map (fun r => w - r)).prod * g w))
        (1 * ((L.map (fun r => z - r)).prod * g z) +
          (z - ρ) * deriv (fun w => (L.map (fun r => w - r)).prod * g w) z) z :=
      (hasDerivAt_id z |>.sub_const ρ).mul hdiff_tail.hasDerivAt
    rw [hder.deriv]
    have hstep : (1 * ((L.map (fun r => z - r)).prod * g z) +
          (z - ρ) * deriv (fun w => (L.map (fun r => w - r)).prod * g w) z) /
          ((z - ρ) * ((L.map (fun r => z - r)).prod * g z)) =
        (z - ρ)⁻¹ + deriv (fun w => (L.map (fun r => w - r)).prod * g w) z /
          ((L.map (fun r => z - r)).prod * g z) := by
      field_simp [hzρ, hprod_L, hg0]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_assoc]
    rw [hstep, ih hL']
    ring

lemma landau_decomp_LFunction :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ∀ t₀ : ℝ,
        let s₀ : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I
        ∃ (L : List ℂ) (g : ℂ → ℂ),
          DifferentiableOn ℂ g (closedBall s₀ (39 / 10)) ∧
          (∀ z : ℂ, χ.LFunction z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
          (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 13 / 4 ∧ χ.LFunction ρ = 0) ∧
          (∀ ρ : ℂ, ‖ρ - s₀‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
          (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2)) ∧
          (∀ z ∈ closedBall s₀ (13 / 4), g z ≠ 0) ∧
          (∀ z ∈ closedBall s₀ (13 / 5),
            ‖deriv g z / g z‖ ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2))) := by
  obtain ⟨A, hA_pos, hAbel⟩ := Abel4.main_bound
  set m₀ : ℝ := 2 - Real.pi ^ 2 / 6
  have hm₀_pos : 0 < m₀ := lower_const_pos
  set cJ : ℝ := Real.log ((7 / 5 : ℝ) / (5 / 4))
  have hcJ_pos : 0 < cJ := Real.log_pos (by norm_num)
  set K₁ : ℝ := max 1 (A + |Real.log (A / m₀)| + 1)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_L : ℝ := max (K₁ / cJ) (144 * (K₁ + (K₁ / cJ) * Real.log 5) / (13 / 5))
  have hC_L_pos : 0 < C_L := by
    have : 0 < K₁ / cJ := div_pos hK₁_pos hcJ_pos
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C_L, hC_L_pos, ?_⟩
  intro d hNZ hd χ hprim t₀
  set s₀ : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I with hs₀_def
  set sc : ℝ := 13 / 5 with hsc_def
  have hsc_pos : (0 : ℝ) < sc := by norm_num [hsc_def]
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  set X : ℝ := (d : ℝ) * (|t₀| + 2) with hX_def
  have hX6 : (6 : ℝ) ≤ X := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ht2 : (2 : ℝ) ≤ |t₀| + 2 := by linarith [abs_nonneg t₀]
    nlinarith
  have hlogX1 : (1 : ℝ) ≤ Real.log X := by
    have h1 : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  -- Rescale: f(u) = χ.LFunction (s₀ + sc * u)
  let f : ℂ → ℂ := fun u => χ.LFunction (s₀ + (sc : ℂ) * u)
  have hf_diff : Differentiable ℂ f := fun u =>
    (DirichletCharacter.differentiable_LFunction hχ1 _).comp u
      ((differentiableAt_const s₀).add ((differentiableAt_const (sc : ℂ)).mul differentiableAt_id))
  have hf0_norm : m₀ ≤ ‖f 0‖ := by
    simpa [f, s₀, m₀] using lower_on_re_two χ t₀
  have hf0 : f 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm₀_pos hf0_norm)
  set M : ℝ := Real.exp (K₁ * Real.log X) with hM_def
  have hM1 : 1 < M := by
    rw [hM_def, Real.one_lt_exp_iff]
    exact mul_pos hK₁_pos hlogX_pos
  have hf_bd : ∀ u ∈ closedBall (0 : ℂ) (3 / 2), ‖f u‖ ≤ M * ‖f 0‖ := by
    intro u hu
    have hu' : ‖u‖ ≤ 3 / 2 := by simpa [mem_cb] using hu
    have hmem4 : s₀ + (sc : ℂ) * u ∈ closedBall s₀ 4 := by
      rw [mem_cb, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
      rw [hsc_def]; linarith
    have h1 : ‖f u‖ ≤ A * X ^ A := hAbel d hd χ hχ1 t₀ _ hmem4
    have h2 : A * X ^ A / m₀ ≤ M := by
      have heq : A * X ^ A / m₀ = A / m₀ * X ^ A := by ring
      rw [heq]
      have hpos1 : 0 < A / m₀ * X ^ A := by positivity
      rw [← Real.exp_log hpos1, hM_def, Real.exp_le_exp]
      rw [Real.log_mul (div_pos hA_pos hm₀_pos).ne' (Real.rpow_pos_of_pos (by linarith) A).ne',
        Real.log_rpow (by linarith)]
      have hle1 : Real.log (A / m₀) ≤ |Real.log (A / m₀)| := le_abs_self _
      have hle2 : A + |Real.log (A / m₀)| + 1 ≤ K₁ := le_max_right _ _
      nlinarith [abs_nonneg (Real.log (A / m₀))]
    have h3 : A * X ^ A ≤ M * m₀ := (div_le_iff₀ hm₀_pos).mp h2
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left hf0_norm (by positivity)))
  have hfin := zeros_finite f 0 hf_diff.differentiableOn hf0
  let Zf : Finset ℂ := hfin.toFinset
  have hZfs : ∀ x ∈ Zf, ‖x - 0‖ ≤ 5 / 4 := fun x hx => by
    rw [sub_zero]; exact (hfin.mem_toFinset.mp hx).1 |> fun h => by simpa using h
  have hZmem : ∀ z : ℂ, ‖z - 0‖ ≤ 5 / 4 → f z = 0 → z ∈ Zf := fun z hz h0 =>
    hfin.mem_toFinset.mpr ⟨hz, h0⟩
  set n : ℕ := ∑ x ∈ Zf, analyticOrderNatAt f x
  have hn_jensen : (n : ℝ) ≤ (K₁ / cJ) * Real.log X := by
    have hJ := jensen_count_unit f 0 M hM1 hf_diff.differentiableOn hf0 hf_bd Zf hZfs
    rw [hM_def, Real.log_exp] at hJ
    calc (n : ℝ) ≤ K₁ * Real.log X / cJ := hJ
      _ = (K₁ / cJ) * Real.log X := by ring
  obtain ⟨Lu, gu, hgu_diff, hfu_eq, hLu_len, hLu_bd, hLu_cnt, hgu_ne, hgu_bd⟩ :=
    main_ind_exact 0 Zf hZfs n f M (by linarith [hM1]) hf_diff.differentiableOn hf0 hf_bd hZmem rfl
  -- Map back to z-coordinates: z = s₀ + sc * u, u = (z - s₀) / sc
  let L : List ℂ := Lu.map (fun u => s₀ + (sc : ℂ) * u)
  let g : ℂ → ℂ := fun z => ((sc : ℂ) ^ n)⁻¹ * gu ((z - s₀) / (sc : ℂ))
  have hscC : (sc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsc_pos.ne'
  have hL_len : L.length = n := by simp [L, hLu_len]
  have hprod_map : ∀ z : ℂ, (L.map (fun ρ => z - ρ)).prod =
      (sc : ℂ) ^ n * (Lu.map (fun u => (z - s₀) / (sc : ℂ) - u)).prod := by
    intro z
    rw [← hLu_len]
    dsimp only [L]
    rw [List.map_map]
    clear hgu_diff hfu_eq hLu_len hLu_bd hLu_cnt hgu_ne hgu_bd hL_len
    induction Lu with
    | nil => simp
    | cons u Lu' ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Function.comp_apply, pow_succ', ih]
      have h1 : z - (s₀ + (sc : ℂ) * u) = (sc : ℂ) * ((z - s₀) / (sc : ℂ) - u) := by
        field_simp [hscC]; ring
      rw [h1]; ring
  have hmap_cb : ∀ {a : ℝ} {z : ℂ}, z ∈ closedBall s₀ (sc * a) →
      (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) a := by
    intro a z hz
    rw [mem_cb, sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le,
      div_le_iff₀ hsc_pos]
    rw [mem_cb] at hz; linarith
  refine ⟨L, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- DifferentiableOn g on closedBall s₀ (39/10)
    intro z hz
    have hzu : (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) (3 / 2) :=
      hmap_cb (a := 3 / 2) (by rw [show sc * (3 / 2) = 39 / 10 by norm_num [hsc_def]]; exact hz)
    have hlin : DifferentiableOn ℂ (fun w : ℂ => (w - s₀) / (sc : ℂ)) (closedBall s₀ (39 / 10)) :=
      (differentiableOn_id.sub (differentiableOn_const s₀)).div_const (sc : ℂ)
    have hcomp : DifferentiableWithinAt ℂ (fun w => gu ((w - s₀) / (sc : ℂ))) (closedBall s₀ (39 / 10)) z :=
      (hgu_diff _ hzu).comp z (hlin z hz) fun w hw =>
        hmap_cb (a := 3 / 2) (by rw [show sc * (3 / 2) = 39 / 10 by norm_num [hsc_def]]; exact hw)
    exact (differentiableWithinAt_const _).mul hcomp
  · -- Factorization χ.LFunction z = prod * g z
    intro z
    have hz_eq : s₀ + (sc : ℂ) * ((z - s₀) / (sc : ℂ)) = z := by field_simp [hscC]; ring
    have h1 := hfu_eq ((z - s₀) / (sc : ℂ))
    dsimp only [f] at h1
    rw [hz_eq] at h1
    rw [h1, hprod_map z]
    dsimp only [g]
    have hpow : (sc : ℂ) ^ n ≠ 0 := pow_ne_zero n hscC
    field_simp [hpow]
  · -- Every ρ ∈ L has ‖ρ - s₀‖ ≤ 13/4 and χ.LFunction ρ = 0
    intro ρ hρ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hρ
    have hu_bd : ‖u‖ ≤ 5 / 4 := by simpa using hLu_bd u hu
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, hsc_def]
      linarith
    · have h1 := hfu_eq u
      dsimp only [f] at h1
      rw [h1]
      have h0 : (0 : ℂ) ∈ Lu.map (fun r => u - r) :=
        List.mem_map.mpr ⟨u, hu, sub_self u⟩
      rw [List.prod_eq_zero h0, zero_mul]
  · -- Multiplicity count
    intro ρ hρ
    set u : ℂ := (ρ - s₀) / (sc : ℂ)
    have hρ_eq : s₀ + (sc : ℂ) * u = ρ := by dsimp only [u]; field_simp [hscC]; ring
    have hu_bd : ‖u - 0‖ ≤ 5 / 4 := by
      rw [sub_zero]; dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, div_le_iff₀ hsc_pos, hsc_def]
      linarith
    have hinj : Function.Injective (fun w : ℂ => s₀ + (sc : ℂ) * w) := fun w₁ w₂ h => by
      have h1 : (sc : ℂ) * w₁ = (sc : ℂ) * w₂ := add_left_cancel h
      exact mul_left_cancel₀ hscC h1
    have hcnt_L : L.count ρ = Lu.count u := by
      rw [← hρ_eq]
      exact List.count_map_of_injective Lu _ hinj u
    rw [hcnt_L, hLu_cnt u hu_bd]
    -- analyticOrderNatAt f u = analyticOrderNatAt χ.LFunction ρ
    have hord_f : analyticOrderAt f u = analyticOrderAt χ.LFunction ρ := by
      have hL_an : AnalyticAt ℂ χ.LFunction ρ :=
        (DirichletCharacter.differentiable_LFunction hχ1).analyticAt ρ
      have hlin_an : AnalyticAt ℂ (fun w : ℂ => s₀ + (sc : ℂ) * w) u := by fun_prop
      have hne_top : analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
        have h0 : analyticOrderAt χ.LFunction s₀ ≠ ⊤ := by
          rw [analyticOrderAt_eq_zero.mpr (Or.inr (by simpa [f] using hf0))]
          exact ENat.zero_ne_top
        exact ((DirichletCharacter.differentiable_LFunction hχ1).differentiableOn.analyticOnNhd
          isOpen_univ).analyticOrderAt_ne_top_of_isPreconnected
          isPreconnected_univ (Set.mem_univ s₀) (Set.mem_univ ρ) h0
      obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := (hL_an.analyticOrderAt_ne_top).mp hne_top
      have hcomp_eq : f =ᶠ[nhds u] fun w => (w - u) ^ analyticOrderNatAt χ.LFunction ρ •
          ((sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w)) := by
        have hnhds : Filter.Tendsto (fun w : ℂ => s₀ + (sc : ℂ) * w) (nhds u) (nhds ρ) := by
          rw [← hρ_eq]; exact hlin_an.continuousAt.tendsto
        filter_upwards [hnhds.eventually hφ_eq] with w hw
        dsimp only [f]
        rw [hw]
        have hsub : s₀ + (sc : ℂ) * w - ρ = (sc : ℂ) * (w - u) := by rw [← hρ_eq]; ring
        simp only [hsub, smul_eq_mul, mul_pow]
        ring
      have hφ'_an : AnalyticAt ℂ (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ *
          φ (s₀ + (sc : ℂ) * w)) u :=
        (analyticAt_const).mul (by
          rw [← hρ_eq] at hφ_an
          exact AnalyticAt.comp (f := fun w : ℂ => s₀ + (sc : ℂ) * w) (g := φ) hφ_an hlin_an)
      have hφ'_ne : (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * u) ≠ 0 := by
        rw [hρ_eq]; exact mul_ne_zero (pow_ne_zero _ hscC) hφ0
      rw [analyticOrderAt_congr hcomp_eq]
      have h1 := analyticOrderAt_mul (f := fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ)
        (g := fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w))
        (by fun_prop) hφ'_an
      change analyticOrderAt ((fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ) *
        (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w))) u = _
      have hzero : analyticOrderAt
          (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w)) u = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr hφ'_ne)
      rw [h1, hzero, add_zero]
      have hpow_ord : analyticOrderAt (fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ) u =
          analyticOrderNatAt χ.LFunction ρ := by
        generalize analyticOrderNatAt χ.LFunction ρ = k
        induction k with
        | zero => simp [analyticOrderAt_eq_zero]
        | succ m ih =>
          have heq : (fun w : ℂ => (w - u) ^ (m + 1)) = (fun w : ℂ => (w - u) ^ m) * (fun w : ℂ => w - u) := by
            funext w; simp [pow_succ]
          have hmul := analyticOrderAt_mul
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (w - u) ^ m) u)
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - u) u)
          rw [heq, hmul, ih]
          simp
      rw [hpow_ord, analyticOrderNatAt, ENat.natCast_toNat hne_top]
    simp only [analyticOrderNatAt, hord_f]
  · -- Length bound
    rw [hL_len]
    exact hn_jensen.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogX_pos.le)
  · -- g zero-free on closedBall s₀ (13/4)
    intro z hz
    dsimp only [g]
    have hzu : (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) (5 / 4) :=
      hmap_cb (a := 5 / 4) (by rw [show sc * (5 / 4) = 13 / 4 by norm_num [hsc_def]]; exact hz)
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero n hscC)) (hgu_ne _ hzu)
  · -- ‖deriv g z / g z‖ ≤ C_L * log X on closedBall s₀ (13/5)
    intro z hz
    set u : ℂ := (z - s₀) / (sc : ℂ) with hu_def
    have hu_cb : u ∈ closedBall (0 : ℂ) 1 :=
      hmap_cb (a := 1) (by rw [show sc * 1 = 13 / 5 by norm_num [hsc_def]]; exact hz)
    set K : ℝ := (K₁ + (K₁ / cJ) * Real.log 5) * Real.log X
    have hK_pos : 0 < K := by
      have : 0 < Real.log 5 := Real.log_pos (by norm_num)
      positivity
    have hgu_exp : ∀ w ∈ closedBall (0 : ℂ) (5 / 4), ‖gu w‖ ≤ Real.exp K * ‖gu 0‖ := by
      intro w hw
      have h1 := hgu_bd w (closedBall_subset_closedBall (by norm_num) hw)
      have h2 : M * 5 ^ n ≤ Real.exp K := by
        have hpos : 0 < M * 5 ^ n := by positivity
        rw [← Real.exp_log hpos, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
          hM_def, Real.log_exp, Real.log_pow]
        dsimp only [K]
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hgu_logd := norm_logDeriv_zero_free gu 0 K hK_pos hgu_diff hgu_ne hgu_exp u hu_cb
    -- Relate deriv g z / g z = (1 / sc) * (deriv gu u / gu u)
    have hgu_at : DifferentiableAt ℂ gu u := by
      have hopen : IsOpen (ball (0 : ℂ) (3 / 2)) := isOpen_ball
      exact (hgu_diff.mono ball_subset_closedBall).differentiableAt
        (hopen.mem_nhds (closedBall_subset_ball (by norm_num) hu_cb))
    have hg_der : HasDerivAt g (((sc : ℂ) ^ n)⁻¹ * (deriv gu u * (sc : ℂ)⁻¹)) z := by
      have hlin : HasDerivAt (fun w : ℂ => (w - s₀) / (sc : ℂ)) (sc : ℂ)⁻¹ z := by
        simpa [one_div] using ((hasDerivAt_id z).sub_const s₀).div_const (sc : ℂ)
      have hcomp := hgu_at.hasDerivAt.comp z hlin
      exact hcomp.const_mul (((sc : ℂ) ^ n)⁻¹)
    have hlog_eq : deriv g z / g z = (sc : ℂ)⁻¹ * (deriv gu u / gu u) := by
      rw [hg_der.deriv]
      dsimp only [g]
      rw [← hu_def]
      have hpow : ((sc : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hscC)
      have hgu0 : gu u ≠ 0 := hgu_ne u (closedBall_subset_closedBall (by norm_num) hu_cb)
      field_simp [hpow, hgu0, hscC]
    rw [hlog_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
    calc sc⁻¹ * ‖deriv gu u / gu u‖
        ≤ sc⁻¹ * (144 * K) := mul_le_mul_of_nonneg_left hgu_logd (inv_nonneg.mpr hsc_pos.le)
      _ = (144 * (K₁ + (K₁ / cJ) * Real.log 5) / (13 / 5)) * Real.log X := by
          dsimp only [K, sc]; ring
      _ ≤ C_L * Real.log X := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogX_pos.le

end LandauDecomp

namespace RectResidue

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

/-- Contour integral of a function around the boundary of `[a, b] × [c, d]`. -/
noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (((∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I))) +
    I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I))) -
    I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I))

private lemma rectInt_congr {f₁ f₂ : ℂ → ℂ} {a b c d : ℝ}
    (hb : ∀ x ∈ Set.uIcc a b, f₁ ((x : ℂ) + (c : ℂ) * I) = f₂ ((x : ℂ) + (c : ℂ) * I))
    (ht : ∀ x ∈ Set.uIcc a b, f₁ ((x : ℂ) + (d : ℂ) * I) = f₂ ((x : ℂ) + (d : ℂ) * I))
    (hr : ∀ y ∈ Set.uIcc c d, f₁ ((b : ℂ) + (y : ℂ) * I) = f₂ ((b : ℂ) + (y : ℂ) * I))
    (hl : ∀ y ∈ Set.uIcc c d, f₁ ((a : ℂ) + (y : ℂ) * I) = f₂ ((a : ℂ) + (y : ℂ) * I)) :
    rectInt f₁ a b c d = rectInt f₂ a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_congr hb, intervalIntegral.integral_congr ht,
    intervalIntegral.integral_congr hr, intervalIntegral.integral_congr hl]

private lemma rectInt_sub {f₁ f₂ : ℂ → ℂ} {a b c d : ℝ}
    (hf₁_b : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₁_t : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₁_r : ContinuousOn (fun y : ℝ => f₁ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₁_l : ContinuousOn (fun y : ℝ => f₁ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_b : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₂_t : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₂_r : ContinuousOn (fun y : ℝ => f₂ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_l : ContinuousOn (fun y : ℝ => f₂ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d)) :
    rectInt (fun s => f₁ s - f₂ s) a b c d = rectInt f₁ a b c d - rectInt f₂ a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_sub hf₁_b.intervalIntegrable hf₂_b.intervalIntegrable,
    intervalIntegral.integral_sub hf₁_t.intervalIntegrable hf₂_t.intervalIntegrable,
    intervalIntegral.integral_sub hf₁_r.intervalIntegrable hf₂_r.intervalIntegrable,
    intervalIntegral.integral_sub hf₁_l.intervalIntegrable hf₂_l.intervalIntegrable]
  ring

private lemma rectInt_add {f₁ f₂ : ℂ → ℂ} {a b c d : ℝ}
    (hf₁_b : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₁_t : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₁_r : ContinuousOn (fun y : ℝ => f₁ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₁_l : ContinuousOn (fun y : ℝ => f₁ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_b : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₂_t : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₂_r : ContinuousOn (fun y : ℝ => f₂ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_l : ContinuousOn (fun y : ℝ => f₂ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d)) :
    rectInt (fun s => f₁ s + f₂ s) a b c d = rectInt f₁ a b c d + rectInt f₂ a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_add hf₁_b.intervalIntegrable hf₂_b.intervalIntegrable,
    intervalIntegral.integral_add hf₁_t.intervalIntegrable hf₂_t.intervalIntegrable,
    intervalIntegral.integral_add hf₁_r.intervalIntegrable hf₂_r.intervalIntegrable,
    intervalIntegral.integral_add hf₁_l.intervalIntegrable hf₂_l.intervalIntegrable]
  ring

private lemma rectInt_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun s => k * f s) a b c d = k * rectInt f a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma rectInt_multiset_sum (M : Multiset ℂ) (coeff : ℂ → ℂ) (a b c d : ℝ)
    (hM : ∀ w ∈ M, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d) :
    rectInt (fun s => (M.map (fun w => coeff w * (s - w)⁻¹)).sum) a b c d =
      (2 * (Real.pi : ℂ) * I) * (M.map coeff).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    simp [rectInt]
  | cons w M' ih =>
    have hw := hM w (Multiset.mem_cons_self w M')
    have hM' : ∀ r ∈ M', a < r.re ∧ r.re < b ∧ c < r.im ∧ r.im < d :=
      fun r hr => hM r (Multiset.mem_cons_of_mem hr)
    have hne_side : ∀ r : ℂ, a < r.re → r.re < b → c < r.im → r.im < d →
        (∀ x : ℝ, (x : ℂ) + (c : ℂ) * I - r ≠ 0) ∧
        (∀ x : ℝ, (x : ℂ) + (d : ℂ) * I - r ≠ 0) ∧
        (∀ y : ℝ, (b : ℂ) + (y : ℂ) * I - r ≠ 0) ∧
        (∀ y : ℝ, (a : ℂ) + (y : ℂ) * I - r ≠ 0) := by
      intro r h1 h2 h3 h4
      refine ⟨fun x h => h3.ne (by have := congrArg Complex.im h; simp at this; linarith),
        fun x h => h4.ne' (by have := congrArg Complex.im h; simp at this; linarith),
        fun y h => h2.ne' (by have := congrArg Complex.re h; simp at this; linarith),
        fun y h => h1.ne (by have := congrArg Complex.re h; simp at this; linarith)⟩
    have hcont_one : ∀ r : ℂ, a < r.re → r.re < b → c < r.im → r.im < d →
        ContinuousOn (fun x : ℝ => coeff r * ((x : ℂ) + (c : ℂ) * I - r)⁻¹) (Set.uIcc a b) ∧
        ContinuousOn (fun x : ℝ => coeff r * ((x : ℂ) + (d : ℂ) * I - r)⁻¹) (Set.uIcc a b) ∧
        ContinuousOn (fun y : ℝ => coeff r * ((b : ℂ) + (y : ℂ) * I - r)⁻¹) (Set.uIcc c d) ∧
        ContinuousOn (fun y : ℝ => coeff r * ((a : ℂ) + (y : ℂ) * I - r)⁻¹) (Set.uIcc c d) := by
      intro r h1 h2 h3 h4
      obtain ⟨hb, ht, hr, hl⟩ := hne_side r h1 h2 h3 h4
      refine ⟨fun x _ => (continuousAt_const.mul (((Complex.continuous_ofReal.continuousAt.add
          continuousAt_const).sub continuousAt_const).inv₀ (hb x))).continuousWithinAt,
        fun x _ => (continuousAt_const.mul (((Complex.continuous_ofReal.continuousAt.add
          continuousAt_const).sub continuousAt_const).inv₀ (ht x))).continuousWithinAt,
        fun y _ => (continuousAt_const.mul (((continuousAt_const.add
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub
          continuousAt_const).inv₀ (hr y))).continuousWithinAt,
        fun y _ => (continuousAt_const.mul (((continuousAt_const.add
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub
          continuousAt_const).inv₀ (hl y))).continuousWithinAt⟩
    have hcont_ms : ∀ N : Multiset ℂ, (∀ r ∈ N, a < r.re ∧ r.re < b ∧ c < r.im ∧ r.im < d) →
        ContinuousOn (fun x : ℝ => (N.map (fun r => coeff r * ((x : ℂ) + (c : ℂ) * I - r)⁻¹)).sum) (Set.uIcc a b) ∧
        ContinuousOn (fun x : ℝ => (N.map (fun r => coeff r * ((x : ℂ) + (d : ℂ) * I - r)⁻¹)).sum) (Set.uIcc a b) ∧
        ContinuousOn (fun y : ℝ => (N.map (fun r => coeff r * ((b : ℂ) + (y : ℂ) * I - r)⁻¹)).sum) (Set.uIcc c d) ∧
        ContinuousOn (fun y : ℝ => (N.map (fun r => coeff r * ((a : ℂ) + (y : ℂ) * I - r)⁻¹)).sum) (Set.uIcc c d) := by
      intro N
      induction N using Multiset.induction_on with
      | empty => intro _; simp [continuousOn_const]
      | cons r N' ihN =>
        intro hN
        obtain ⟨hr1, hr2, hr3, hr4⟩ := hN r (Multiset.mem_cons_self r N')
        obtain ⟨c1, c2, c3, c4⟩ := hcont_one r hr1 hr2 hr3 hr4
        obtain ⟨d1, d2, d3, d4⟩ := ihN (fun q hq => hN q (Multiset.mem_cons_of_mem hq))
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact ⟨c1.add d1, c2.add d2, c3.add d3, c4.add d4⟩
    obtain ⟨c1, c2, c3, c4⟩ := hcont_one w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    obtain ⟨d1, d2, d3, d4⟩ := hcont_ms M' hM'
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hr : rectInt (fun s => (s - w)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I :=
      ContourCore.rect_integral_inv_sub a b c d w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    rw [rectInt_add c1 c2 c3 c4 d1 d2 d3 d4, ih hM', rectInt_const_mul, hr]
    ring

private lemma hasDerivAt_tendsto_div {f : ℂ → ℂ} {f' z₀ : ℂ} (h : HasDerivAt f f' z₀) :
    Tendsto (fun s : ℂ => (f s - f z₀) * (s - z₀)⁻¹) (nhdsWithin z₀ {z₀}ᶜ) (𝓝 f') := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp h
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [slope, vsub_eq_sub, smul_eq_mul, mul_comm]

set_option maxHeartbeats 800000 in
/-- Exact rectangle residue identity for `-(L'/L)(s) * y^s / s` on `[-1/2, c] × [-T_neg, T_pos]`. -/
lemma perron_rect_residue {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (y c T_pos T_neg : ℝ) (hy : 2 ≤ y) (hc : 1 < c) (hTp : 0 < T_pos) (hTn : 0 < T_neg)
    (hno_top : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I) ≠ 0)
    (hno_bot : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ≠ 0) :
    let g : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (y : ℂ) ^ s / s
    let res0 : ℂ := if χ.Odd then -(deriv χ.LFunction 0 / χ.LFunction 0)
      else -((Real.log y : ℂ) + deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0)
    ∃ Z : Multiset ℂ,
      (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T_neg < ρ.im ∧ ρ.im < T_pos) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → -T_neg < ρ.im → ρ.im < T_pos →
        Z.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
      (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) ∧
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) +
        (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        res0 + ((1 / (2 * Real.pi) : ℝ) : ℂ) * I *
          ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
           (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) := by
  intro g res0
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    hL_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hL2_ne : χ.LFunction 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
  have hord_ne_top : ∀ w : ℂ, analyticOrderAt χ.LFunction w ≠ ⊤ := fun w =>
    hL_an.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ w)
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hL2_ne)]; exact ENat.zero_ne_top)
  -- Rectangle set
  let R_set : Set ℂ := Set.uIcc (-1 / 2 : ℝ) c ×ℂ Set.uIcc (-T_neg) T_pos
  have hR_compact : IsCompact R_set :=
    (isCompact_uIcc.reProdIm isCompact_uIcc)
  have hR_zeros_fin : {z ∈ R_set | χ.LFunction z = 0}.Finite := by
    by_contra hinf
    obtain ⟨x, _, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hR_compact (fun _ h => h.1)
    have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, χ.LFunction z = 0 := by
      rw [accPt_iff_frequently_nhdsNE] at hx; exact hx.mono fun z hz => hz.2
    exact hL2_ne (hL_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ x) hfr (Set.mem_univ 2))
  -- Any zero of L in R_set is either 0 or in (0, 1) × (-T_neg, T_pos)
  have hzero_loc : ∀ z ∈ R_set, χ.LFunction z = 0 →
      z = 0 ∨ (0 < z.re ∧ z.re < 1 ∧ -T_neg < z.im ∧ z.im < T_pos) := by
    intro z hz hLz
    have hz_re : -1 / 2 ≤ z.re ∧ z.re ≤ c := by
      have := hz.1; rw [Set.uIcc_of_le (by linarith)] at this; exact this
    have hz_im : -T_neg ≤ z.im ∧ z.im ≤ T_pos := by
      have := hz.2; rw [Set.uIcc_of_le (by linarith)] at this; exact this
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hlt1 : z.re < 1 := by
        by_contra hge; push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge hLz
      have hgt0 : 0 < z.re := by
        by_contra hle; push Not at hle
        exact ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim z hle (by linarith) hz0 hLz
      have him_lt : z.im < T_pos := by
        refine lt_of_le_of_ne hz_im.2 fun heq => hno_top z.re hz_re.1 hz_re.2 ?_
        have : (z.re : ℂ) + (T_pos : ℂ) * I = z := by rw [← heq]; exact Complex.re_add_im z
        rwa [this]
      have him_gt : -T_neg < z.im := by
        refine lt_of_le_of_ne hz_im.1 fun heq => hno_bot z.re hz_re.1 hz_re.2 ?_
        have : (z.re : ℂ) + ((-T_neg : ℝ) : ℂ) * I = z := by rw [heq]; exact Complex.re_add_im z
        rwa [this]
      exact ⟨hgt0, hlt1, him_gt, him_lt⟩
  let Z_fin : Finset ℂ := hR_zeros_fin.toFinset.filter (fun z => z ≠ 0)
  have hZfin_iff : ∀ ρ : ℂ, ρ ∈ Z_fin ↔
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T_neg < ρ.im ∧ ρ.im < T_pos := by
    intro ρ
    simp only [Z_fin, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hR, hL0⟩, hne0⟩
      exact ⟨hL0, (hzero_loc ρ hR hL0).resolve_left hne0⟩
    · rintro ⟨hL0, h1, h2, h3, h4⟩
      refine ⟨⟨⟨?_, ?_⟩, hL0⟩, fun h => by rw [h] at h1; simp at h1⟩
      · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [Set.uIcc_of_le (by linarith)]; exact ⟨h3.le, h4.le⟩
  let Z : Multiset ℂ := Z_fin.val.bind (fun ρ => Multiset.replicate (analyticOrderNatAt χ.LFunction ρ) ρ)
  have hZ_count : ∀ ρ : ℂ, Z.count ρ =
      if ρ ∈ Z_fin then analyticOrderNatAt χ.LFunction ρ else 0 := by
    intro ρ
    dsimp only [Z]
    rw [Multiset.count_bind]
    have hmap : (Z_fin.val.map (fun r => (Multiset.replicate (analyticOrderNatAt χ.LFunction r) r).count ρ)).sum =
        ∑ r ∈ Z_fin, if r = ρ then analyticOrderNatAt χ.LFunction r else 0 := by
      change ∑ r ∈ Z_fin, (Multiset.replicate (analyticOrderNatAt χ.LFunction r) r).count ρ = _
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Multiset.count_replicate]
    rw [hmap, Finset.sum_ite_eq']
  have hZ_mem : ∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T_neg < ρ.im ∧ ρ.im < T_pos := by
    intro ρ hρ
    have hcpos : 0 < Z.count ρ := Multiset.count_pos.mpr hρ
    rw [hZ_count] at hcpos
    split_ifs at hcpos with h
    · exact (hZfin_iff ρ).mp h
    · omega
  have hZ_cnt_in : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → -T_neg < ρ.im → ρ.im < T_pos →
      Z.count ρ = analyticOrderNatAt χ.LFunction ρ := by
    intro ρ h1 h2 h3 h4
    rw [hZ_count]
    split_ifs with h
    · rfl
    · have hne0 : χ.LFunction ρ ≠ 0 := fun h0 => h ((hZfin_iff ρ).mpr ⟨h0, h1, h2, h3, h4⟩)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne0)]
      simp
  have hZ_cnt_le : ∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ := by
    intro ρ
    rw [hZ_count]
    split_ifs with h
    · rw [analyticOrderNatAt, ENat.natCast_toNat (hord_ne_top ρ)]
    · exact bot_le
  -- Principal parts and pole-subtracted function
  let dbl0 : ℂ := if χ.Odd then 0 else -1
  let P_sum : ℂ → ℂ := fun s =>
    (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum + res0 * s⁻¹ + dbl0 * (s ^ 2)⁻¹
  let F₀ : ℂ → ℂ := fun s => g s - P_sum s
  let S_poles : Finset ℂ := insert 0 Z_fin
  have hS_in_open : ∀ w ∈ S_poles, -1 / 2 < w.re ∧ w.re < c ∧ -T_neg < w.im ∧ w.im < T_pos := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp; exact ⟨by norm_num, by linarith, hTn, hTp⟩
    · obtain ⟨_, h1, h2, h3, h4⟩ := (hZfin_iff w).mp hw'
      exact ⟨by linarith, by linarith, h3, h4⟩
  have hL_ne_off : ∀ s ∈ R_set, s ∉ S_poles → χ.LFunction s ≠ 0 ∧ s ≠ 0 := by
    intro s hs hs_not
    have hs0 : s ≠ 0 := fun h => hs_not (h ▸ Finset.mem_insert_self 0 Z_fin)
    refine ⟨fun hL0 => ?_, hs0⟩
    have hloc := (hzero_loc s hs hL0).resolve_left hs0
    exact hs_not (Finset.mem_insert_of_mem ((hZfin_iff s).mpr ⟨hL0, hloc⟩))
  have hF₀_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ F₀ s := by
    intro s hs hs_not
    obtain ⟨hLs, hs0⟩ := hL_ne_off s hs hs_not
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hg_d : DifferentiableAt ℂ g s := by
      dsimp only [g]
      have h1 : DifferentiableAt ℂ (fun w => -(deriv χ.LFunction w / χ.LFunction w)) s :=
        ((hL_an s (Set.mem_univ s)).deriv.differentiableAt.div (hL_diff s) hLs).neg
      have h2 : DifferentiableAt ℂ (fun w : ℂ => (y : ℂ) ^ w) s :=
        differentiableAt_id.const_cpow (Or.inl hy0)
      exact (h1.mul h2).div differentiableAt_id hs0
    have hZ_d : DifferentiableAt ℂ (fun w => (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹)).sum) s := by
      have hneZ : ∀ ρ ∈ Z, s ≠ ρ := fun ρ hρ heq => by
        subst heq
        exact hs_not (Finset.mem_insert_of_mem ((hZfin_iff s).mpr (hZ_mem s hρ)))
      revert hneZ
      induction Z using Multiset.induction_on with
      | empty => intro _; exact differentiableAt_const 0
      | cons ρ M' ih =>
        intro hne
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have h1 : DifferentiableAt ℂ (fun w => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹) s :=
          differentiableAt_const _ |>.mul
            ((differentiableAt_id.sub_const ρ).inv (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))
        exact h1.add (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
    have hP_d : DifferentiableAt ℂ P_sum s :=
      (hZ_d.add ((differentiableAt_const _).mul (differentiableAt_id.inv hs0))).add
        ((differentiableAt_const _).mul ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hs0)))
    exact hg_d.sub hP_d
  -- Existence of finite limits at every pole w ∈ S_poles
  have hlim_poles : ∀ w ∈ S_poles, ∃ L_w : ℂ, Tendsto F₀ (nhdsWithin w {w}ᶜ) (𝓝 L_w) := by
    intro w hw
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hyp_diff : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) := fun s =>
      differentiableAt_id.const_cpow (Or.inl hy0)
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · -- Pole at w = 0
      have hZ_cont : ContinuousAt (fun s => (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum) 0 := by
        have h0_not : ∀ ρ ∈ Z, (0 : ℂ) ≠ ρ := fun ρ hρ h => by
          have := (hZ_mem ρ hρ).2.1; rw [← h] at this; simp at this
        revert h0_not
        induction Z using Multiset.induction_on with
        | empty => intro _; simp; exact continuousAt_const
        | cons ρ M' ih =>
          intro hne
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : ContinuousAt (fun s => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹) 0 :=
            continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
              (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))
          exact h1.add (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
      rcases χ.even_or_odd with he | ho
      · -- Even character: simple zero at 0
        obtain ⟨hL0_eq, hL0_der⟩ := (ContourCore.LFunction_order_at_zero hd χ hprim).2 he
        have hnot_odd : ¬ χ.Odd := fun ho => (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho hL0_eq
        let φ : ℂ → ℂ := dslope χ.LFunction 0
        have hφ_diff : Differentiable ℂ φ := by
          have := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
            hL_diff.differentiableOn
          exact differentiableOn_univ.mp this
        have hφ0 : φ 0 ≠ 0 := by dsimp only [φ]; rwa [dslope_same]
        have hL_fac : ∀ s : ℂ, χ.LFunction s = s * φ s := fun s => by
          have := sub_smul_dslope χ.LFunction 0 s
          rw [sub_zero, hL0_eq, sub_zero, smul_eq_mul] at this
          exact this.symm
        let e1 : ℂ → ℂ := dslope (fun z : ℂ => (y : ℂ) ^ z) 0
        have he1_diff : Differentiable ℂ e1 :=
          differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
            hyp_diff.differentiableOn)
        have he1_0 : e1 0 = (Real.log y : ℂ) := by
          dsimp only [e1]
          rw [dslope_same]
          have hd_y : HasDerivAt (fun z : ℂ => (y : ℂ) ^ z) ((y : ℂ) ^ (0 : ℂ) * Complex.log (y : ℂ)) 0 := by
            simpa using (hasDerivAt_id 0).const_cpow (Or.inl hy0)
          rw [hd_y.deriv, Complex.cpow_zero, one_mul, Complex.ofReal_log (by linarith)]
        let q : ℂ → ℂ := fun s => (deriv φ s / φ s) * (y : ℂ) ^ s
        have hq_diff : DifferentiableAt ℂ q 0 :=
          ((hφ_diff.analyticAt 0).deriv.differentiableAt.div (hφ_diff 0) hφ0).mul (hyp_diff 0)
        have hq0 : q 0 = deriv φ 0 / deriv χ.LFunction 0 := by
          simp [q, φ, dslope_same]
        have hlim1 : Tendsto (fun s : ℂ => -((e1 s - e1 0) * s⁻¹)) (nhdsWithin 0 {0}ᶜ)
            (𝓝 (-deriv e1 0)) := by
          simpa [sub_zero] using (hasDerivAt_tendsto_div (he1_diff 0).hasDerivAt).neg
        have hlim2 : Tendsto (fun s : ℂ => -((q s - q 0) * s⁻¹)) (nhdsWithin 0 {0}ᶜ)
            (𝓝 (-deriv q 0)) := by
          simpa [sub_zero] using (hasDerivAt_tendsto_div hq_diff.hasDerivAt).neg
        have hlim_all := (hlim1.add hlim2).sub (hZ_cont.tendsto.mono_left nhdsWithin_le_nhds)
        refine ⟨-deriv e1 0 + -deriv q 0 - (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (0 - ρ)⁻¹)).sum, ?_⟩
        refine hlim_all.congr' ?_
        have hφ_ne_ev : ∀ᶠ s in nhds (0 : ℂ), φ s ≠ 0 :=
          (hφ_diff 0).continuousAt.eventually_ne hφ0
        filter_upwards [nhdsWithin_le_nhds hφ_ne_ev, self_mem_nhdsWithin] with s hφs hs0
        have hs0' : s ≠ 0 := hs0
        have hL_der_s : deriv χ.LFunction s = φ s + s * deriv φ s := by
          have hd1 : HasDerivAt (fun w => w * φ w) (1 * φ s + s * deriv φ s) s :=
            (hasDerivAt_id s).mul (hφ_diff s).hasDerivAt
          have : deriv χ.LFunction s = deriv (fun w => w * φ w) s := by
            congr 1; funext w; exact hL_fac w
          rw [this, hd1.deriv, one_mul]
        have hlogd : deriv χ.LFunction s / χ.LFunction s = s⁻¹ + deriv φ s / φ s := by
          rw [hL_der_s, hL_fac s]
          field_simp [hs0', hφs]
        have he1_s : e1 s = ((y : ℂ) ^ s - 1) * s⁻¹ := by
          dsimp only [e1]
          rw [dslope_of_ne _ hs0', slope, vsub_eq_sub, sub_zero, Complex.cpow_zero, smul_eq_mul, mul_comm]
        dsimp only [F₀, P_sum, g, res0, dbl0]
        simp only [hnot_odd, ↓reduceIte]
        rw [hlogd, he1_s, he1_0, hq0]
        dsimp only [q, φ]
        field_simp [hs0', hφs]
        ring
      · -- Odd character: L(0) ≠ 0, simple pole of g at 0
        have hL0 : χ.LFunction 0 ≠ 0 := (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho
        let q : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (y : ℂ) ^ s
        have hq_diff : DifferentiableAt ℂ q 0 :=
          (((hL_an 0 (Set.mem_univ 0)).deriv.differentiableAt.div (hL_diff 0) hL0).neg).mul (hyp_diff 0)
        have hq0 : q 0 = res0 := by simp [q, res0, ho]
        have hlim1 : Tendsto (fun s : ℂ => (q s - q 0) * s⁻¹) (nhdsWithin 0 {0}ᶜ) (𝓝 (deriv q 0)) := by
          simpa [sub_zero] using hasDerivAt_tendsto_div hq_diff.hasDerivAt
        have hlim_all := hlim1.sub (hZ_cont.tendsto.mono_left nhdsWithin_le_nhds)
        refine ⟨deriv q 0 - (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (0 - ρ)⁻¹)).sum, ?_⟩
        refine hlim_all.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs0
        have hs0' : s ≠ 0 := hs0
        dsimp only [F₀, P_sum, g, dbl0]
        simp only [ho, ↓reduceIte, zero_mul, add_zero]
        rw [← hq0]
        dsimp only [q]
        field_simp [hs0']
        ring
    · -- Pole at w = ρ ∈ Z_fin (so ρ ≠ 0)
      obtain ⟨hLρ, hre0, hre1, him1, him2⟩ := (hZfin_iff w).mp hw'
      have hw0 : w ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
      set m : ℕ := analyticOrderNatAt χ.LFunction w
      obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := (hL_an w (Set.mem_univ w)).analyticOrderAt_ne_top.mp (hord_ne_top w)
      let h : ℂ → ℂ := fun s => (y : ℂ) ^ s / s
      have hh_diff : DifferentiableAt ℂ h w := (hyp_diff w).div differentiableAt_id hw0
      -- Split Z into copies of w and everything else
      let Z_other : Multiset ℂ := Z.filter (· ≠ w)
      have hZ_split : ∀ s : ℂ,
          (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum =
          ((m : ℂ) * (-(y : ℂ) ^ w / w) * (s - w)⁻¹) +
          (Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum := by
        intro s
        have hpart : Z = Z.filter (· = w) + Z.filter (· ≠ w) := (Multiset.filter_add_not (· = w) Z).symm
        have hfilt_eq : Z.filter (· = w) = Multiset.replicate m w := by
          ext r
          rw [Multiset.count_filter, Multiset.count_replicate]
          by_cases h : r = w
          · subst h; simp [hZ_cnt_in r hre0 hre1 him1 him2, m]
          · simp [h, Ne.symm h]
        conv_lhs => rw [hpart, hfilt_eq, Multiset.map_add, Multiset.sum_add]
        simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, Z_other]
        ring
      have hZother_cont : ContinuousAt (fun s => (Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum) w := by
        have hw_not : ∀ ρ ∈ Z_other, w ≠ ρ := fun ρ hρ => (Multiset.mem_filter.mp hρ).2.symm
        revert hw_not
        induction Z_other using Multiset.induction_on with
        | empty => intro _; simp; exact continuousAt_const
        | cons ρ M' ih =>
          intro hne
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : ContinuousAt (fun s => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹) w :=
            continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
              (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))
          exact h1.add (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
      have h0_terms_cont : ContinuousAt (fun s : ℂ => res0 * s⁻¹ + dbl0 * (s ^ 2)⁻¹) w :=
        (continuousAt_const.mul (continuousAt_id.inv₀ hw0)).add
          (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hw0)))
      have hφ_term_cont : ContinuousAt (fun s => -(deriv φ s / φ s) * h s) w :=
        ((hφ_an.deriv.continuousAt.div hφ_an.continuousAt hφ0).neg).mul hh_diff.continuousAt
      have hlim_h : Tendsto (fun s => -((m : ℂ) * ((h s - h w) * (s - w)⁻¹)))
          (nhdsWithin w {w}ᶜ) (𝓝 (-((m : ℂ) * deriv h w))) :=
        ((hasDerivAt_tendsto_div hh_diff.hasDerivAt).const_mul (m : ℂ)).neg
      have hlim_all := (hlim_h.add (hφ_term_cont.tendsto.mono_left nhdsWithin_le_nhds)).sub
        ((hZother_cont.add h0_terms_cont).tendsto.mono_left nhdsWithin_le_nhds)
      refine ⟨-((m : ℂ) * deriv h w) + -(deriv φ w / φ w) * h w -
        ((Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹)).sum +
          (res0 * w⁻¹ + dbl0 * (w ^ 2)⁻¹)), ?_⟩
      refine hlim_all.congr' ?_
      have hφ_ne_ev : ∀ᶠ s in nhds w, φ s ≠ 0 := hφ_an.continuousAt.eventually_ne hφ0
      have hφ_diff_ev : ∀ᶠ s in nhds w, DifferentiableAt ℂ φ s :=
        (hφ_an.eventually_analyticAt).mono fun s hs => hs.differentiableAt
      have hL_eq_ev : ∀ᶠ s in nhds w, χ.LFunction =ᶠ[nhds s] fun z => (z - w) ^ m * φ z := by
        have h1 : ∀ᶠ s in nhds w, χ.LFunction s = (s - w) ^ m * φ s :=
          hφ_eq.mono fun s hs => by simpa [smul_eq_mul] using hs
        exact h1.eventually_nhds
      filter_upwards [nhdsWithin_le_nhds hφ_ne_ev, nhdsWithin_le_nhds hφ_diff_ev,
        nhdsWithin_le_nhds hL_eq_ev, nhdsWithin_le_nhds (continuousAt_id.eventually_ne hw0),
        self_mem_nhdsWithin] with s hφs hφd hLeq hs0 hs_ne
      have hsw : s - w ≠ 0 := sub_ne_zero.mpr hs_ne
      have hLs : χ.LFunction s = (s - w) ^ m * φ s := hLeq.self_of_nhds
      have hder_eq : deriv χ.LFunction s =
          ((m : ℂ) * (s - w) ^ (m - 1)) * φ s + (s - w) ^ m * deriv φ s := by
        rw [hLeq.deriv_eq]
        have hd1 : HasDerivAt (fun z : ℂ => (z - w) ^ m) ((m : ℂ) * (s - w) ^ (m - 1)) s := by
          have htmp := (hasDerivAt_pow m (s - w)).comp s ((hasDerivAt_id s).sub_const w)
          simp only [Function.comp_def, id_eq, mul_one] at htmp
          exact htmp
        exact (hd1.mul hφd.hasDerivAt).deriv
      have hlogd : deriv χ.LFunction s / χ.LFunction s = (m : ℂ) * (s - w)⁻¹ + deriv φ s / φ s := by
        rw [hder_eq, hLs]
        cases m with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_sub_one, pow_succ]
          have hpow : (s - w) ^ k ≠ 0 := pow_ne_zero k hsw
          field_simp [hsw, hpow, hφs]
      have hs0' : s ≠ 0 := hs0
      dsimp only [F₀, P_sum, g]
      simp only [Pi.add_apply]
      rw [hZ_split s, hlogd]
      dsimp only [h]
      generalize (Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum = Zs
      field_simp [hsw, hw0, hs0']
      ring
  -- Extend F₀ to F on all of ℂ by filling in the removable singularities
  choose limVal hlimVal using hlim_poles
  let F : ℂ → ℂ := fun s => if hs : s ∈ S_poles then limVal s hs else F₀ s
  have hF_eq_off : ∀ s, s ∉ S_poles → F s = F₀ s := fun s hs => dif_neg hs
  have hF_diff_R : DifferentiableOn ℂ F R_set := by
    intro s hs
    by_cases hsP : s ∈ S_poles
    · -- Removable singularity at s ∈ S_poles
      obtain ⟨h1, h2, h3, h4⟩ := hS_in_open s hsP
      let U : Set ℂ := {z : ℂ | -1 / 2 < z.re ∧ z.re < c ∧ -T_neg < z.im ∧ z.im < T_pos} \
        ↑(S_poles.erase s)
      have hU_open : IsOpen U := by
        have hopen1 : IsOpen {z : ℂ | -1 / 2 < z.re ∧ z.re < c ∧ -T_neg < z.im ∧ z.im < T_pos} :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
           (isOpen_lt Complex.continuous_im continuous_const)))
        exact hopen1.sdiff (Finset.finite_toSet _).isClosed
      have hsU : s ∈ U := ⟨⟨h1, h2, h3, h4⟩, by simp⟩
      have hU_nhds : U ∈ nhds s := hU_open.mem_nhds hsU
      have hU_sub_R : U ⊆ R_set := fun z hz => by
        refine ⟨?_, ?_⟩
        · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hz.1.1.le, hz.1.2.1.le⟩
        · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hz.1.2.2.1.le, hz.1.2.2.2.le⟩
      have hU_diff : DifferentiableOn ℂ F (U \ {s}) := by
        intro z ⟨hzU, hzs⟩
        have hz_not : z ∉ S_poles := fun h => hzU.2 (Finset.mem_erase.mpr ⟨hzs, h⟩)
        have hopen_z : U \ {s} ∈ nhds z := (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hzU, hzs⟩
        have hF_ev : F =ᶠ[nhds z] F₀ := Filter.eventuallyEq_of_mem hopen_z fun w ⟨hwU, hws⟩ =>
          hF_eq_off w (fun h => hwU.2 (Finset.mem_erase.mpr ⟨hws, h⟩))
        exact ((hF₀_diff_off z (hU_sub_R hzU) hz_not).congr_of_eventuallyEq hF_ev).differentiableWithinAt
      have hF_cont : ContinuousAt F s := by
        rw [ContinuousAt, show F s = limVal s hsP from dif_pos hsP]
        have hF_ev : ∀ᶠ z in nhdsWithin s {s}ᶜ, F z = F₀ z := by
          filter_upwards [nhdsWithin_le_nhds hU_nhds, self_mem_nhdsWithin] with z hzU hzs
          exact hF_eq_off z (fun h => hzU.2 (Finset.mem_erase.mpr ⟨hzs, h⟩))
        have ht1 : Tendsto F (nhdsWithin s {s}ᶜ) (𝓝 (limVal s hsP)) :=
          (hlimVal s hsP).congr' (hF_ev.mono fun _ h => h.symm)
        have ht2 : Tendsto F (nhdsWithin s {s}) (𝓝 (limVal s hsP)) := by
          rw [nhdsWithin_singleton, tendsto_pure_left]
          intro t ht; exact mem_of_mem_nhds (by rwa [show F s = limVal s hsP from dif_pos hsP])
        simpa [nhdsWithin_union, Set.compl_union_self, nhdsWithin_univ] using ht1.sup ht2
      have hdiff_U : DifferentiableOn ℂ F U :=
        (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU_nhds).mp ⟨hU_diff, hF_cont⟩
      exact (hdiff_U.differentiableAt hU_nhds).differentiableWithinAt
    · -- Regular point s ∈ R_set \ S_poles
      have hopen : (↑S_poles : Set ℂ)ᶜ ∈ nhds s :=
        (Finset.finite_toSet S_poles).isClosed.isOpen_compl.mem_nhds hsP
      have hF_ev : F =ᶠ[nhds s] F₀ := Filter.eventuallyEq_of_mem hopen fun z hz => hF_eq_off z hz
      exact ((hF₀_diff_off s hs hsP).congr_of_eventuallyEq hF_ev).differentiableWithinAt
  -- Apply Cauchy's theorem on the rectangle [-1/2, c] × [-T_neg, T_pos]
  have hcauchy : rectInt F (-1 / 2) c (-T_neg) T_pos = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (((-1 / 2 : ℝ) : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ((c : ℂ) + (T_pos : ℂ) * I)
      (by simpa [R_set] using hF_diff_R)
    simpa [rectInt, smul_eq_mul] using h
  -- On ∂R, F agrees with F₀ = g - P_sum
  have hside_not_S :
      (∀ x ∈ Set.uIcc (-1 / 2 : ℝ) c, ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ∉ S_poles) ∧
      (∀ x ∈ Set.uIcc (-1 / 2 : ℝ) c, ((x : ℂ) + (T_pos : ℂ) * I) ∉ S_poles) ∧
      (∀ t ∈ Set.uIcc (-T_neg) T_pos, ((c : ℂ) + (t : ℂ) * I) ∉ S_poles) ∧
      (∀ t ∈ Set.uIcc (-T_neg) T_pos, (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ∉ S_poles) := by
    refine ⟨fun x _ h => (hS_in_open _ h).2.2.1.ne (by simp),
      fun x _ h => (hS_in_open _ h).2.2.2.ne' (by simp),
      fun t _ h => (hS_in_open _ h).2.1.ne' (by simp),
      fun t _ h => (hS_in_open _ h).1.ne (by simp)⟩
  have hF_rect : rectInt F₀ (-1 / 2) c (-T_neg) T_pos = 0 := by
    rw [← hcauchy]
    exact rectInt_congr
      (fun x hx => (hF_eq_off _ (hside_not_S.1 x hx)).symm)
      (fun x hx => (hF_eq_off _ (hside_not_S.2.1 x hx)).symm)
      (fun t ht => (hF_eq_off _ (hside_not_S.2.2.1 t ht)).symm)
      (fun t ht => (hF_eq_off _ (hside_not_S.2.2.2 t ht)).symm)
  -- Continuity of g and P_sum on all 4 sides
  have hside_cont : ∀ (hfn : ℂ → ℂ), (∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ hfn s) →
      ContinuousOn (fun x : ℝ => hfn ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) (Set.uIcc (-1 / 2 : ℝ) c) ∧
      ContinuousOn (fun x : ℝ => hfn ((x : ℂ) + (T_pos : ℂ) * I)) (Set.uIcc (-1 / 2 : ℝ) c) ∧
      ContinuousOn (fun t : ℝ => hfn ((c : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T_neg) T_pos) ∧
      ContinuousOn (fun t : ℝ => hfn (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T_neg) T_pos) := by
    intro hfn hd_off
    have hbot_c : Continuous (fun x : ℝ => (x : ℂ) + ((-T_neg : ℝ) : ℂ) * I) := by fun_prop
    have htop_c : Continuous (fun x : ℝ => (x : ℂ) + (T_pos : ℂ) * I) := by fun_prop
    have hright_c : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) := by fun_prop
    have hleft_c : Continuous (fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by fun_prop
    refine ⟨fun x hx => (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + ((-T_neg : ℝ) : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by simpa using hx, by rw [Set.uIcc_of_le (by linarith)]; simp; linarith⟩
          (hside_not_S.1 x hx)).continuousAt hbot_c.continuousAt).continuousWithinAt,
      fun x hx => (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (T_pos : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by simpa using hx, by rw [Set.uIcc_of_le (by linarith)]; simp; linarith⟩
          (hside_not_S.2.1 x hx)).continuousAt htop_c.continuousAt).continuousWithinAt,
      fun t ht => (ContinuousAt.comp (f := fun t : ℝ => (c : ℂ) + (t : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by rw [Set.uIcc_of_le (by linarith)]; simp; linarith, by simpa using ht⟩
          (hside_not_S.2.2.1 t ht)).continuousAt hright_c.continuousAt).continuousWithinAt,
      fun t ht => (ContinuousAt.comp (f := fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by rw [Set.uIcc_of_le (by linarith)]; simp; linarith, by simpa using ht⟩
          (hside_not_S.2.2.2 t ht)).continuousAt hleft_c.continuousAt).continuousWithinAt⟩
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hg_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ g s := by
    intro s hs hs_not
    obtain ⟨hLs, hs0⟩ := hL_ne_off s hs hs_not
    exact ((((hL_an s (Set.mem_univ s)).deriv.differentiableAt.div (hL_diff s) hLs).neg).mul
      (differentiableAt_id.const_cpow (Or.inl hy0))).div differentiableAt_id hs0
  have hZ_diff_off : ∀ s ∈ R_set, s ∉ S_poles →
      DifferentiableAt ℂ (fun w => (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹)).sum) s := by
    intro s _ hs_not
    have hneZ : ∀ ρ ∈ Z, s ≠ ρ := fun ρ hρ heq => by
      subst heq; exact hs_not (Finset.mem_insert_of_mem ((hZfin_iff s).mpr (hZ_mem s hρ)))
    revert hneZ
    induction Z using Multiset.induction_on with
    | empty => intro _; exact differentiableAt_const 0
    | cons ρ M' ih =>
      intro hne
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (differentiableAt_const _ |>.mul
        ((differentiableAt_id.sub_const ρ).inv (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))).add
        (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
  have h01_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ (fun w : ℂ => res0 * w⁻¹) s :=
    fun s hs hs_not => (differentiableAt_const _).mul (differentiableAt_id.inv (hL_ne_off s hs hs_not).2)
  have h02_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ (fun w : ℂ => dbl0 * (w ^ 2)⁻¹) s :=
    fun s hs hs_not => (differentiableAt_const _).mul ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 (hL_ne_off s hs hs_not).2))
  have hP_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ P_sum s :=
    fun s hs hs_not => ((hZ_diff_off s hs hs_not).add (h01_diff_off s hs hs_not)).add (h02_diff_off s hs hs_not)
  obtain ⟨g1, g2, g3, g4⟩ := hside_cont g hg_diff_off
  obtain ⟨p1, p2, p3, p4⟩ := hside_cont P_sum hP_diff_off
  obtain ⟨z1, z2, z3, z4⟩ := hside_cont _ hZ_diff_off
  obtain ⟨o1, o2, o3, o4⟩ := hside_cont _ h01_diff_off
  obtain ⟨q1, q2, q3, q4⟩ := hside_cont _ h02_diff_off
  have hrect_g : rectInt g (-1 / 2) c (-T_neg) T_pos = rectInt P_sum (-1 / 2) c (-T_neg) T_pos := by
    have hsub := rectInt_sub g1 g2 g3 g4 p1 p2 p3 p4
    exact sub_eq_zero.mp (hsub.symm.trans hF_rect)
  have hrect_P : rectInt P_sum (-1 / 2) c (-T_neg) T_pos =
      (2 * (Real.pi : ℂ) * I) * (-(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum + res0) := by
    dsimp only [P_sum]
    have hsq0 : rectInt (fun s : ℂ => (s ^ 2)⁻¹) (-1 / 2) c (-T_neg) T_pos = 0 :=
      ContourCore.rect_integral_inv_sq (-1 / 2) c (-T_neg) T_pos (by norm_num) (by linarith) (by linarith) hTp
    rw [rectInt_add (z1.add o1) (z2.add o2) (z3.add o3) (z4.add o4) q1 q2 q3 q4,
      rectInt_add z1 z2 z3 z4 o1 o2 o3 o4,
      rectInt_multiset_sum Z (fun ρ => -(y : ℂ) ^ ρ / ρ) (-1 / 2) c (-T_neg) T_pos
        (fun ρ hρ => by obtain ⟨_, h1, h2, h3, h4⟩ := hZ_mem ρ hρ; exact ⟨by linarith, by linarith, h3, h4⟩),
      rectInt_const_mul res0 (fun s => s⁻¹),
      rectInt_const_mul dbl0 (fun s => (s ^ 2)⁻¹), hsq0]
    have hinv0 : rectInt (fun s : ℂ => s⁻¹) (-1 / 2) c (-T_neg) T_pos = 2 * (Real.pi : ℂ) * I := by
      simpa [rectInt] using ContourCore.rect_integral_inv_sub (-1 / 2) c (-T_neg) T_pos 0
        (by simp; norm_num) (by simp; linarith) (by simp; exact hTn) (by simp; exact hTp)
    rw [hinv0, mul_zero, add_zero]
    have hneg_sum : (Z.map (fun ρ => -(y : ℂ) ^ ρ / ρ)).sum = -(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum := by
      have : (fun ρ : ℂ => -(y : ℂ) ^ ρ / ρ) = fun ρ : ℂ => -((y : ℂ) ^ ρ / ρ) := by
        funext ρ; ring
      rw [this, show Z.map (fun ρ : ℂ => -((y : ℂ) ^ ρ / ρ)) = (Z.map (fun ρ : ℂ => (y : ℂ) ^ ρ / ρ)).map Neg.neg by
        rw [Multiset.map_map]; rfl, Multiset.sum_map_neg]
      simp
    rw [hneg_sum]
    ring
  -- Rearrange rectInt g = 2πi * (-sum + res0) into the target identity
  refine ⟨Z, hZ_mem, hZ_cnt_in, hZ_cnt_le, ?_⟩
  have heq : rectInt g (-1 / 2) c (-T_neg) T_pos =
      (2 * (Real.pi : ℂ) * I) * (-(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum + res0) :=
    hrect_g.trans hrect_P
  dsimp only [rectInt] at heq
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  -- Multiply heq by (2 * π * I)⁻¹
  have hdiv := congrArg (fun z : ℂ => (2 * (Real.pi : ℂ) * I)⁻¹ * z) heq
  simp only [inv_mul_cancel_left₀ h2piI] at hdiv
  have hfactor : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ := by
    push_cast; rw [one_div]
  rw [hfactor]
  -- Algebraic rearrangement: (2πi)⁻¹ * ((H_b - H_t) + I * J - I * V) = -S + res0
  -- implies (2π)⁻¹ * J + S - (2π)⁻¹ * V = res0 + (2π)⁻¹ * I * (H_b - H_t)
  have hIinv : (2 * (Real.pi : ℂ) * I)⁻¹ = -(2 * (Real.pi : ℂ))⁻¹ * I := by
    field_simp [hpiC, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [hIinv] at hdiv
  have hdiv2 : -((2 * (Real.pi : ℂ))⁻¹ * I) *
      ((∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
       (∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + (T_pos : ℂ) * I))) +
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) -
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
      -(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum + res0 := by
    have hcalc : -(2 * (Real.pi : ℂ))⁻¹ * I *
        ((((∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
           (∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + (T_pos : ℂ) * I))) +
          I * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I))) -
         I * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) =
        -((2 * (Real.pi : ℂ))⁻¹ * I) *
          ((∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
           (∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + (T_pos : ℂ) * I))) +
          (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) -
          (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      have hII : I * I = -1 := Complex.I_mul_I
      linear_combination (-(2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) +
        (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) * hII
    rw [← hcalc]
    exact hdiv
  linear_combination hdiv2

end RectResidue

namespace Assembly

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

/-- Distance bound: for `σ ∈ [-1/2, 5/2]` and `|t - t₀| ≤ 1/2`, `‖(σ + t*I) - (2 + t₀*I)‖ ≤ 13/5`. -/
private lemma mem_cb_13_5 {σ t t₀ : ℝ} (hσ1 : -1 / 2 ≤ σ) (hσ2 : σ ≤ 5 / 2)
    (ht : |t - t₀| ≤ 1 / 2) :
    ((σ : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (13 / 5) := by
  rw [LandauDecomp.mem_cb]
  have hsub : ((σ : ℂ) + (t : ℂ) * I) - ((2 : ℂ) + (t₀ : ℂ) * I) =
      ((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I := by push_cast; ring
  rw [hsub]
  have hnsq : ‖((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I‖ ^ 2 = (σ - 2) ^ 2 + (t - t₀) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have h1 : (σ - 2) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
    have : |σ - 2| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (σ - 2)]
  have h2 : (t - t₀) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (t - t₀)]
    nlinarith [abs_nonneg (t - t₀)]
  have hsq : ‖((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I‖ ^ 2 ≤ (13 / 5 : ℝ) ^ 2 := by
    rw [hnsq]; nlinarith
  nlinarith [norm_nonneg (((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I)]

/-- Norm of `y ^ s` for `y > 0`. -/
private lemma norm_cpow_y {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(y : ℂ) ^ s‖ = y ^ s.re := by
  exact Complex.norm_cpow_eq_rpow_re_of_pos hy s


/-- Bound on `res0 - lowInv` at `s = 0` using `landau_decomp_LFunction` at `t₀ = 0`,
cancelling the low-lying zero poles `1 / ρ` against the corresponding terms in `res0`. -/
private lemma norm_res0_sub_low_le {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (y : ℝ) (hy : 2 ≤ y) (C_L : ℝ) (hC_L : 0 < C_L)
    (L : List ℂ) (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (closedBall (2 : ℂ) (39 / 10)))
    (hfac : ∀ z : ℂ, χ.LFunction z = (L.map (fun ρ => z - ρ)).prod * g z)
    (hL_mem : ∀ ρ ∈ L, ‖ρ - (2 : ℂ)‖ ≤ 13 / 4 ∧ χ.LFunction ρ = 0)
    (hL_cnt : ∀ ρ : ℂ, ‖ρ - (2 : ℂ)‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ)
    (hL_len : (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|(0 : ℝ)| + 2)))
    (hg_ne : ∀ z ∈ closedBall (2 : ℂ) (13 / 4), g z ≠ 0)
    (hg_bd : ∀ z ∈ closedBall (2 : ℂ) (13 / 5),
      ‖deriv g z / g z‖ ≤ C_L * Real.log ((d : ℝ) * (|(0 : ℝ)| + 2)))
    (Z : Multiset ℂ)
    (hZ_strip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    (hZ_cnt_in : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → |ρ.im| < 1 →
      Z.count ρ = analyticOrderNatAt χ.LFunction ρ) :
    let res0 : ℂ := if χ.Odd then -(deriv χ.LFunction 0 / χ.LFunction 0)
      else -((Real.log y : ℂ) + deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0)
    ‖res0 - ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => (1 : ℂ) / ρ).sum‖ ≤
      Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) := by
  intro res0
  set lowInv : ℂ := ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => (1 : ℂ) / ρ).sum
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have h0_cb : (0 : ℂ) ∈ closedBall (2 : ℂ) (13 / 5) := by
    rw [LandauDecomp.mem_cb]; norm_num
  have hg_at0 : DifferentiableAt ℂ g 0 :=
    (hg_diff.mono ball_subset_closedBall).differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) h0_cb))
  have hg0_ne : g 0 ≠ 0 := hg_ne 0 (closedBall_subset_closedBall (by norm_num) h0_cb)
  have hg0_bd : ‖deriv g 0 / g 0‖ ≤ C_L * Real.log ((d : ℝ) * 2) := by
    simpa using hg_bd 0 h0_cb
  have hL_len' : (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * 2) := by simpa using hL_len
  have hcf_list : ∀ (M : List ℂ) (p : ℂ → Bool) (x : ℂ),
      (M.filter p).count x = if p x then M.count x else 0 := by
    intro M p x
    induction M with
    | nil => simp
    | cons a t ih =>
      rw [List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, ih, List.count_cons]
        by_cases hax : a = x
        · subst hax; simp [hpa]
        · have hbeq : (a == x) = false := beq_false_of_ne hax
          simp [hbeq]
      · simp only [↓reduceIte, List.count_cons, ih]
        by_cases hax : a = x
        · subst hax; simp [hpa]
        · have hbeq : (a == x) = false := beq_false_of_ne hax
          simp [hbeq]
  -- Helper: cancel low zeros and bound remaining sum of 1/ρ by L.length
  have hsum_L'_sub : ∀ L' : List ℂ,
      (∀ ρ ∈ L', ρ ≠ 0) →
      (∀ ρ : ℂ, 0 < ρ.re → L'.count ρ = L.count ρ) →
      (∀ ρ : ℂ, L'.count ρ ≤ L.count ρ) →
      (L'.length : ℝ) ≤ (L.length : ℝ) →
      ‖-(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum - lowInv‖ ≤ (L.length : ℝ) := by
    intro L' h0_not hcnt_pos hcnt_le hlen_le
    let pLow : ℂ → Bool := fun ρ => decide (0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1)
    have hneg_eq : -(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum = (L'.map (fun ρ => (1 : ℂ) / ρ)).sum := by
      clear h0_not hcnt_pos hcnt_le hlen_le
      induction L' with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.sum_cons, neg_add, ih]
        congr 1
        simp [one_div]
    have hsplit_C : (L'.map (fun ρ => (1 : ℂ) / ρ)).sum =
        ((L'.filter (fun ρ => pLow ρ)).map (fun ρ => (1 : ℂ) / ρ)).sum +
        ((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => (1 : ℂ) / ρ)).sum := by
      clear h0_not hcnt_pos hcnt_le hlen_le hneg_eq
      induction L' with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases hpr : pLow r
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, List.sum_cons]
          rw [ih]; ring
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, List.sum_cons]
          rw [ih]; ring
    have hmult_eq : (↑(L'.filter (fun ρ => pLow ρ)) : Multiset ℂ) = Z.filter (fun ρ => |ρ.im| < 1) := by
      rw [Multiset.ext]
      intro ρ
      rw [Multiset.coe_count, Multiset.count_filter, hcf_list]
      by_cases hlow : 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1
      · have htrue : pLow ρ = true := by simp [pLow, hlow]
        simp only [htrue, hlow.2.2, ↓reduceIte]
        have hρ_dist : ‖ρ - (2 : ℂ)‖ ≤ 13 / 4 := by
          have hsub2 : ρ - (2 : ℂ) = ((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I := by
            apply Complex.ext <;> simp
          rw [hsub2]
          have hnsq : ‖((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I‖ ^ 2 = (ρ.re - 2) ^ 2 + ρ.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
          have h2 : ρ.im ^ 2 ≤ 1 := by
            rw [← sq_abs ρ.im]; nlinarith [abs_nonneg ρ.im, hlow.2.2]
          have hsq : ‖((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I‖ ^ 2 ≤ (13 / 4 : ℝ) ^ 2 := by
            rw [hnsq]; linarith
          nlinarith [norm_nonneg (((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I)]
        rw [hcnt_pos ρ hlow.1, hL_cnt ρ hρ_dist, hZ_cnt_in ρ hlow.1 hlow.2.1 hlow.2.2]
      · have hfalse : pLow ρ = false := decide_eq_false hlow
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        split_ifs with him
        · symm
          rw [Multiset.count_eq_zero]
          intro hmem
          exact hlow ⟨(hZ_strip ρ hmem).1, (hZ_strip ρ hmem).2, him⟩
        · rfl
    have hsum_low_eq : ((L'.filter (fun ρ => pLow ρ)).map (fun ρ => (1 : ℂ) / ρ)).sum = lowInv := by
      have h1 : (((↑(L'.filter (fun ρ => pLow ρ)) : Multiset ℂ).map (fun ρ => (1 : ℂ) / ρ)).sum) = lowInv := by
        rw [hmult_eq]
      simpa using h1
    rw [hneg_eq, hsplit_C, hsum_low_eq, add_sub_cancel_left]
    have hnorm_sum : ‖((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => (1 : ℂ) / ρ)).sum‖ ≤
        ((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum := by
      generalize L'.filter (fun ρ => !pLow ρ) = M
      induction M with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.sum_cons]
        have hr : ‖(1 : ℂ) / r‖ = 1 / ‖r‖ := by simp
        rw [← hr]
        exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
    refine hnorm_sum.trans ?_
    have hle_len : ((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum ≤
        ((L'.filter (fun ρ => !pLow ρ)).length : ℝ) := by
      have hterm : ∀ ρ ∈ L'.filter (fun ρ => !pLow ρ), 1 / ‖ρ‖ ≤ 1 := by
        intro ρ hρ
        rw [List.mem_filter] at hρ
        have hρL : ρ ∈ L := by
          have hc := List.count_pos_iff.mpr hρ.1
          exact List.count_pos_iff.mp (lt_of_lt_of_le hc (hcnt_le ρ))
        have hρne0 : ρ ≠ 0 := h0_not ρ hρ.1
        obtain ⟨_, hLρ⟩ := hL_mem ρ hρL
        have hre_lt1 : ρ.re < 1 := by
          by_contra hge; push Not at hge
          exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge hLρ
        have hnot_low : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1) := by
          intro h
          have htrue : pLow ρ = true := by simp [pLow, h]
          have h2 := hρ.2
          simp [htrue] at h2
        have hnorm1 : 1 ≤ ‖ρ‖ := by
          by_cases hre0 : 0 < ρ.re
          · have him1 : 1 ≤ |ρ.im| := by
              by_contra hlt; push Not at hlt
              exact hnot_low ⟨hre0, hre_lt1, hlt⟩
            exact him1.trans (Complex.abs_im_le_norm ρ)
          · push Not at hre0
            have hre_le : ρ.re ≤ -1 := by
              by_contra hgt; push Not at hgt
              exact ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim ρ hre0 hgt hρne0 hLρ
            have : 1 ≤ |ρ.re| := by rw [abs_of_nonpos (by linarith)]; linarith
            exact this.trans (Complex.abs_re_le_norm ρ)
        rw [div_le_one (by linarith)]
        exact hnorm1
      clear h0_not hcnt_pos hcnt_le hlen_le hneg_eq hsplit_C hmult_eq hsum_low_eq hnorm_sum
      generalize L'.filter (fun ρ => !pLow ρ) = M at hterm ⊢
      induction M with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hterm r List.mem_cons_self, ih fun q hq => hterm q (List.mem_cons_of_mem r hq)]
    have hlen2 : ((L'.filter (fun ρ => !pLow ρ)).length : ℝ) ≤ (L'.length : ℝ) := by
      exact_mod_cast List.length_filter_le _ _
    linarith
  -- Split on Odd vs Even character
  rcases χ.even_or_odd with he | ho
  · -- Even character: L(0) = 0, simple zero
    obtain ⟨hL0_eq, hL0_der⟩ := (ContourCore.LFunction_order_at_zero hd χ hprim).2 he
    have hnot_odd : ¬ χ.Odd := fun ho => (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho hL0_eq
    have hord0 : analyticOrderNatAt χ.LFunction 0 = 1 := by
      have hds_diff : Differentiable ℂ (dslope χ.LFunction 0) :=
        differentiableOn_univ.mp <|
          (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
            (DirichletCharacter.differentiable_LFunction hχ1).differentiableOn
      have hfun : χ.LFunction = (fun z : ℂ => z - 0) * dslope χ.LFunction 0 := by
        funext z
        by_cases hz : z = 0
        · subst hz; simp [hL0_eq]
        · simp only [Pi.mul_apply, dslope_of_ne _ hz, slope, vsub_eq_sub, sub_zero, hL0_eq, smul_eq_mul]
          field_simp [hz]
      have h1 : analyticOrderAt χ.LFunction 0 = 1 := by
        have hmul := analyticOrderAt_mul (f := fun z : ℂ => z - 0) (g := dslope χ.LFunction 0)
          (analyticAt_id.sub analyticAt_const) (hds_diff.analyticAt 0)
        have ha : analyticOrderAt (fun z : ℂ => z - 0) 0 = 1 := by
          generalize (0 : ℂ) = c
          simp
        have hb : analyticOrderAt (dslope χ.LFunction 0) 0 = 0 :=
          analyticOrderAt_eq_zero.mpr (Or.inr (by rw [dslope_same]; exact hL0_der))
        rw [hfun, hmul, ha, hb, add_zero]
      simp [analyticOrderNatAt, h1]
    have hcnt0 : L.count 0 = 1 := by
      rw [hL_cnt 0 (by norm_num), hord0]
    have h0_mem : (0 : ℂ) ∈ L := List.count_pos_iff.mp (by omega)
    let L' : List ℂ := L.erase 0
    have h0_not_L' : ∀ ρ ∈ L', ρ ≠ 0 := by
      intro ρ hρ h0
      subst h0
      have hc : L'.count 0 = L.count 0 - 1 := List.count_erase_self
      have hc0 : L'.count 0 = 0 := by omega
      exact (List.count_eq_zero.mp hc0) hρ
    have hperm : L.Perm (0 :: L') := List.perm_cons_erase h0_mem
    have hdslope_eq : dslope χ.LFunction 0 = fun z => (L'.map (fun ρ => z - ρ)).prod * g z := by
      funext z
      by_cases hz : z = 0
      · subst hz
        have hcont1 : ContinuousAt (dslope χ.LFunction 0) 0 := by
          have hd' := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
            (DirichletCharacter.differentiable_LFunction hχ1).differentiableOn
          exact (differentiableOn_univ.mp hd' 0).continuousAt
        have hcont2 : ContinuousAt (fun w => (L'.map (fun ρ => w - ρ)).prod * g w) 0 := by
          have hp : ContinuousAt (fun w => (L'.map (fun ρ => w - ρ)).prod) 0 := by
            clear h0_not_L' hperm
            induction L' with
            | nil => simp; exact continuousAt_const
            | cons r t ih =>
              simp only [List.map_cons, List.prod_cons]
              exact (continuousAt_id.sub continuousAt_const).mul ih
          exact hp.mul hg_at0.continuousAt
        have heq_ne : ∀ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ,
            dslope χ.LFunction 0 w = (L'.map (fun ρ => w - ρ)).prod * g w := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hw0 : w ≠ 0 := hw
          rw [dslope_of_ne _ hw0, slope, vsub_eq_sub, sub_zero, hL0_eq, sub_zero, smul_eq_mul]
          rw [hfac w, (hperm.map (fun ρ => w - ρ)).prod_eq]
          simp only [List.map_cons, List.prod_cons, sub_zero]
          field_simp [hw0]
        have ht1 : Tendsto (dslope χ.LFunction 0) (nhdsWithin 0 {0}ᶜ) (𝓝 (dslope χ.LFunction 0 0)) :=
          hcont1.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (dslope χ.LFunction 0) (nhdsWithin 0 {0}ᶜ)
            (𝓝 ((L'.map (fun ρ => (0 : ℂ) - ρ)).prod * g 0)) :=
          (hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq_ne.mono fun _ h => h.symm)
        have : Filter.NeBot (nhdsWithin (0 : ℂ) {0}ᶜ) := by
          rw [nhdsWithin_neBot]
          intro U hU
          obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
          exact ⟨((r / 2 : ℝ) : ℂ), hsub (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]; linarith), Complex.ofReal_ne_zero.mpr (by linarith)⟩
        exact tendsto_nhds_unique ht1 ht2
      · rw [dslope_of_ne _ hz, slope, vsub_eq_sub, sub_zero, hL0_eq, sub_zero, smul_eq_mul]
        rw [hfac z, (hperm.map (fun ρ => z - ρ)).prod_eq]
        simp only [List.map_cons, List.prod_cons, sub_zero]
        field_simp [hz]
    have hlogd0 : deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0 =
        deriv g 0 / g 0 + (L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum := by
      have hd0 : deriv χ.LFunction 0 = dslope χ.LFunction 0 0 := (dslope_same _ _).symm
      rw [hd0, hdslope_eq]
      exact LandauDecomp.logDeriv_list_prod_mul L' g 0 hg_at0 hg0_ne (fun ρ hρ => (h0_not_L' ρ hρ).symm)
    have hres_eq : res0 - lowInv =
        -((Real.log y : ℂ) + deriv g 0 / g 0) +
        (-(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum - lowInv) := by
      dsimp only [res0]
      simp only [hnot_odd, ↓reduceIte, hlogd0]
      ring
    rw [hres_eq]
    have h1 := norm_add_le (-((Real.log y : ℂ) + deriv g 0 / g 0))
      (-(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum - lowInv)
    rw [norm_neg] at h1
    have h2 := norm_add_le (Real.log y : ℂ) (deriv g 0 / g 0)
    have hlogy : ‖(Real.log y : ℂ)‖ = Real.log y := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    have hcnt_pos : ∀ ρ : ℂ, 0 < ρ.re → L'.count ρ = L.count ρ := fun ρ hre => by
      have hne : (0 : ℂ) ≠ ρ := fun h => by rw [← h] at hre; simp at hre
      have h := hperm.count_eq (a := ρ)
      rw [List.count_cons, beq_false_of_ne hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
      exact h.symm
    have hcnt_le : ∀ ρ : ℂ, L'.count ρ ≤ L.count ρ := fun ρ => by
      have h := hperm.count_eq (a := ρ)
      rw [List.count_cons] at h
      omega
    have hlen_le : (L'.length : ℝ) ≤ (L.length : ℝ) := by
      exact_mod_cast List.length_erase_le
    have hsum_bd := hsum_L'_sub L' h0_not_L' hcnt_pos hcnt_le hlen_le
    linarith
  · -- Odd character: L(0) ≠ 0
    have hL0 : χ.LFunction 0 ≠ 0 := (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho
    have h0_not_L : ∀ ρ ∈ L, ρ ≠ 0 := fun ρ hρ h0 => hL0 (h0 ▸ (hL_mem ρ hρ).2)
    have hlogd0 : deriv χ.LFunction 0 / χ.LFunction 0 =
        deriv g 0 / g 0 + (L.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum := by
      have hfeq : χ.LFunction = fun w => (L.map (fun ρ => w - ρ)).prod * g w := funext hfac
      rw [hfeq]
      exact LandauDecomp.logDeriv_list_prod_mul L g 0 hg_at0 hg0_ne (fun ρ hρ => (h0_not_L ρ hρ).symm)
    have hres_eq : res0 - lowInv =
        -(deriv g 0 / g 0) + (-(L.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum - lowInv) := by
      dsimp only [res0]; simp only [ho, ↓reduceIte, hlogd0]; ring
    rw [hres_eq]
    have h1 := norm_add_le (-(deriv g 0 / g 0)) (-(L.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum - lowInv)
    rw [norm_neg] at h1
    have hsum_bd := hsum_L'_sub L h0_not_L (fun _ _ => rfl) (fun _ => le_rfl) le_rfl
    have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    linarith

set_option maxHeartbeats 1200000 in
/-- Master contour-shift theorem with low-zero pole cancellation, valid for every primitive character `χ` mod `d > 2`. -/
theorem contour_shift_cancelled :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ y : ℝ, 2 ≤ y → ∀ T : ℝ, 2 ≤ T → T ≤ y →
          ∃ Z : Multiset ℂ,
            (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
            (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) ∧
            ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T)..T,
              -(deriv χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                (y : ℂ) ^ (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
              ((Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
                ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => (1 : ℂ) / ρ).sum) -
              (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T)..T,
              -(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
              A * (y * (Real.log ((d : ℝ) * y)) ^ 2 / T +
                y ^ (1 / 2 : ℝ) * (Real.log ((d : ℝ) * y)) ^ 2) := by

  obtain ⟨C_L, hC_L_pos, hDecomp⟩ := LandauDecomp.landau_decomp_LFunction
  -- Pick a clean explicit constant A
  set A : ℝ := 100 * (1 + C_L + C_L ^ 2) * (Real.exp 1 + 1)
  have hA_pos : 0 < A := by positivity
  refine ⟨A, hA_pos, ?_⟩
  intro d hNZ hd χ hprim y hy T hT2 hTy
  have hy_pos : 0 < y := by linarith
  have hT_pos : 0 < T := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogy_ge : (2 / 3 : ℝ) < Real.log y := by
    have h1 : Real.exp (2 / 3 : ℝ) < 2 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hcube : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      have hlt8 : (Real.exp (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 := by
        rw [hcube]
        nlinarith [Real.exp_pos 1]
      by_contra hge; push Not at hge
      have : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have := Real.log_lt_log (Real.exp_pos _) (h1.trans_le hy)
    rwa [Real.log_exp] at this
  set c : ℝ := 1 + 1 / Real.log y with hc_def
  have hc_gt1 : 1 < c := by rw [hc_def]; linarith [div_pos one_pos hlogy_pos]
  have hc_le : c ≤ 5 / 2 := by
    rw [hc_def]
    have : 1 / Real.log y ≤ 3 / 2 := by rw [div_le_iff₀ hlogy_pos]; linarith
    linarith
  have hdy_ge6 : (6 : ℝ) ≤ (d : ℝ) * y := by nlinarith
  set Λ : ℝ := Real.log ((d : ℝ) * y) with hΛ_def
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := by
    have h1 : Real.exp 1 ≤ (d : ℝ) * y := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hΛ_pos : 0 < Λ := by linarith
  have hlogy_le_Λ : Real.log y ≤ Λ :=
    Real.log_le_log hy_pos (by nlinarith)
  have hlog2d_le_Λ : Real.log ((d : ℝ) * 2) ≤ Λ :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlogT_le_2Λ : Real.log ((d : ℝ) * (|T - 1 / 2| + 2)) ≤ 2 * Λ := by
    have h1 : |T - 1 / 2| + 2 ≤ 2 * y := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : (d : ℝ) * (|T - 1 / 2| + 2) ≤ ((d : ℝ) * y) ^ 2 := by nlinarith
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlognegT_le_2Λ : Real.log ((d : ℝ) * (|-(T - 1 / 2)| + 2)) ≤ 2 * Λ := by
    rw [abs_neg]; exact hlogT_le_2Λ
  -- Apply Landau decomposition at t₀ = 0, t₀ = T - 1/2, t₀ = -(T - 1/2)
  obtain ⟨L0, g0, hg0_d, hfac0, hL0_m, hL0_c, hL0_len, hg0_ne, hg0_bd⟩ := hDecomp d hd χ hprim 0
  obtain ⟨Lp, gp, hgp_d, hfacp, hLp_m, hLp_c, hLp_len, hgp_ne, hgp_bd⟩ := hDecomp d hd χ hprim (T - 1 / 2)
  obtain ⟨Lm, gm, hgm_d, hfacm, hLm_m, hLm_c, hLm_len, hgm_ne, hgm_bd⟩ := hDecomp d hd χ hprim (-(T - 1 / 2))
  -- Choose T_pos ∈ (T - 1, T) avoiding Lp.map Complex.im, and T_neg ∈ (T - 1, T) avoiding -(Lm.map Complex.im)
  let Sp : Finset ℝ := (Lp.map Complex.im).toFinset
  let Sm : Finset ℝ := (Lm.map (fun ρ => -ρ.im)).toFinset
  obtain ⟨T_pos, hTp_gt, hTp_lt, hTp_sep⟩ := ContourCore.pigeonhole_Ioo (T - 1) T (by linarith) Sp
  obtain ⟨T_neg, hTn_gt, hTn_lt, hTn_sep⟩ := ContourCore.pigeonhole_Ioo (T - 1) T (by linarith) Sm
  have hTp_ge1 : 1 ≤ T_pos := by linarith
  have hTn_ge1 : 1 ≤ T_neg := by linarith
  have hTp_half : T / 2 ≤ T_pos := by linarith
  have hTn_half : T / 2 ≤ T_neg := by linarith
  have hSp_card : (Sp.card : ℝ) ≤ 2 * C_L * Λ := by
    have h1 : Sp.card ≤ Lp.length := by
      calc Sp.card ≤ (Lp.map Complex.im).length := List.toFinset_card_le _
        _ = Lp.length := List.length_map _
    have h2 : (Sp.card : ℝ) ≤ (Lp.length : ℝ) := by exact_mod_cast h1
    nlinarith [hLp_len, hlogT_le_2Λ]
  have hSm_card : (Sm.card : ℝ) ≤ 2 * C_L * Λ := by
    have h1 : Sm.card ≤ Lm.length := by
      calc Sm.card ≤ (Lm.map (fun ρ => -ρ.im)).length := List.toFinset_card_le _
        _ = Lm.length := List.length_map _
    have h2 : (Sm.card : ℝ) ≤ (Lm.length : ℝ) := by exact_mod_cast h1
    nlinarith [hLm_len, hlognegT_le_2Λ]
  have hLp_len_bd : (Lp.length : ℝ) ≤ 2 * C_L * Λ :=
    hLp_len.trans ((mul_le_mul_of_nonneg_left hlogT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  have hLm_len_bd : (Lm.length : ℝ) ≤ 2 * C_L * Λ :=
    hLm_len.trans ((mul_le_mul_of_nonneg_left hlognegT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  have hgp_bd_Λ : ∀ z ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5),
      ‖deriv gp z / gp z‖ ≤ 2 * C_L * Λ := fun z hz =>
    (hgp_bd z hz).trans ((mul_le_mul_of_nonneg_left hlogT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  have hgm_bd_Λ : ∀ z ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5),
      ‖deriv gm z / gm z‖ ≤ 2 * C_L * Λ := fun z hz =>
    (hgm_bd z hz).trans ((mul_le_mul_of_nonneg_left hlognegT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  -- Helper: bound ‖deriv L s / L s‖ on top/bottom horizontal segments and vertical tails
  have htop_sep : ∀ ρ ∈ Lp, 1 / (2 * (2 * C_L * Λ + 1)) ≤ |T_pos - ρ.im| := by
    intro ρ hρ
    have hm : ρ.im ∈ Sp := List.mem_toFinset.mpr (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
    have h1 := hTp_sep ρ.im hm
    have hnum : T - (T - 1) = 1 := by ring
    rw [hnum] at h1
    have hp1 : (0 : ℝ) < 2 * ((Sp.card : ℝ) + 1) := by positivity
    have hp2 : 2 * ((Sp.card : ℝ) + 1) ≤ 2 * (2 * C_L * Λ + 1) := by linarith
    exact (one_div_le_one_div_of_le hp1 hp2).trans h1
  have hbot_sep : ∀ ρ ∈ Lm, 1 / (2 * (2 * C_L * Λ + 1)) ≤ |(-T_neg) - ρ.im| := by
    intro ρ hρ
    have hm : -ρ.im ∈ Sm := List.mem_toFinset.mpr (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
    have h1 := hTn_sep (-ρ.im) hm
    have hnum : T - (T - 1) = 1 := by ring
    rw [hnum] at h1
    have habs : |(-T_neg) - ρ.im| = |T_neg - (-ρ.im)| := by
      rw [← abs_neg]; congr 1; ring
    rw [habs]
    have hp1 : (0 : ℝ) < 2 * ((Sm.card : ℝ) + 1) := by positivity
    have hp2 : 2 * ((Sm.card : ℝ) + 1) ≤ 2 * (2 * C_L * Λ + 1) := by linarith
    exact (one_div_le_one_div_of_le hp1 hp2).trans h1
  -- No zeros on top and bottom segments
  have hno_top : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I) ≠ 0 := by
    intro σ hσ1 hσ2
    have hmem : ((σ : ℂ) + (T_pos : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
      mem_cb_13_5 hσ1 (hσ2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hfacp]
    refine mul_ne_zero ?_ (hgp_ne _ (closedBall_subset_closedBall (by norm_num) hmem))
    refine List.prod_ne_zero ?_
    intro h0
    obtain ⟨ρ, hρ, hsub⟩ := List.mem_map.mp h0
    have him : T_pos - ρ.im = 0 := by
      have := congrArg Complex.im hsub; simpa using this
    have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L * Λ + 1)) := by positivity
    have hle := htop_sep ρ hρ
    rw [him, abs_zero] at hle
    linarith
  have hno_bot : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ≠ 0 := by
    intro σ hσ1 hσ2
    have hmem : ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
      mem_cb_13_5 hσ1 (hσ2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hfacm]
    refine mul_ne_zero ?_ (hgm_ne _ (closedBall_subset_closedBall (by norm_num) hmem))
    refine List.prod_ne_zero ?_
    intro h0
    obtain ⟨ρ, hρ, hsub⟩ := List.mem_map.mp h0
    have him : (-T_neg) - ρ.im = 0 := by
      have := congrArg Complex.im hsub; simpa using this
    have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L * Λ + 1)) := by positivity
    have hle := hbot_sep ρ hρ
    rw [him, abs_zero] at hle
    linarith
  -- Apply the rectangle residue identity!
  let g : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (y : ℂ) ^ s / s
  let res0 : ℂ := if χ.Odd then -(deriv χ.LFunction 0 / χ.LFunction 0)
    else -((Real.log y : ℂ) + deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0)
  obtain ⟨Z, hZ_mem, hZ_cnt_in, hZ_cnt_le, hrect⟩ :=
    RectResidue.perron_rect_residue hd χ hprim y c T_pos T_neg hy hc_gt1
      (by linarith) (by linarith) hno_top hno_bot
  -- Z satisfies all target properties
  refine ⟨Z, ?_, hZ_cnt_le, ?_⟩
  · intro ρ hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := hZ_mem ρ hρ
    exact ⟨h1, h2, h3, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  -- Express the [-T, T] integrals via [-T_neg, T_pos] + top tail [T_pos, T] + bottom tail [-T, -T_neg]
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    hL_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hg_cont_line : ∀ σ : ℝ, (∀ t : ℝ, χ.LFunction ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧ (σ : ℂ) + (t : ℂ) * I ≠ 0) →
      Continuous (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ hne
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨hL, hs0⟩ := hne t
    have hdiff : DifferentiableAt ℂ g ((σ : ℂ) + (t : ℂ) * I) :=
      ((((hL_an _ (Set.mem_univ _)).deriv.differentiableAt.div (hL_diff _) hL).neg).mul
        (differentiableAt_id.const_cpow (Or.inl hy0))).div differentiableAt_id hs0
    have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) := by fun_prop
    exact ContinuousAt.comp (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) (g := g)
      hdiff.continuousAt hline.continuousAt
  have hg_cont_c : Continuous (fun t : ℝ => g ((c : ℂ) + (t : ℂ) * I)) :=
    hg_cont_line c fun t =>
      ⟨DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simp; linarith),
       fun h => by have := congrArg Complex.re h; simp at this; linarith⟩
  have hg_cont_mhalf : Continuous (fun t : ℝ => g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    hg_cont_line (-1 / 2) fun t =>
      ⟨ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim _ (by simp; norm_num) (by simp; norm_num)
        (fun h => by have := congrArg Complex.re h; simp at this),
       fun h => by have := congrArg Complex.re h; simp at this⟩
  have hsplit_int : ∀ f : ℝ → ℂ, Continuous f →
      ∫ t in (-T)..T, f t =
        (∫ t in (-T)..(-T_neg), f t) + (∫ t in (-T_neg)..T_pos, f t) + (∫ t in T_pos..T, f t) := by
    intro f hf
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-T) (-T_neg))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-T_neg) T_pos)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-T) T_pos)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) T_pos T)
    rw [← h2, ← h1]
  -- Algebraic decomposition of the target LHS
  set k : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hk_norm : ‖k‖ ≤ 1 := by
    dsimp only [k]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  set lowInv : ℂ := ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => (1 : ℂ) / ρ).sum
  have hLHS_eq :
      (k * ∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * I)) +
        ((Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum - lowInv) -
        (k * ∫ t in (-T)..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
      (res0 - lowInv) + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                      (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
      k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
      k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)) -
      k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
      k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    rw [hsplit_int _ hg_cont_c, hsplit_int _ hg_cont_mhalf]
    linear_combination hrect
  -- Change the goal's LHS to match hLHS_eq
  change ‖(k * ∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * I)) +
    ((Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum - lowInv) -
    (k * ∫ t in (-T)..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ _
  rw [hLHS_eq]
  -- Now bound each of the 6 pieces!
  -- Piece 1: ‖res0 - lowInv‖
  have hres0_bd : ‖res0 - lowInv‖ ≤ Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) :=
    norm_res0_sub_low_le hd χ hprim y hy C_L hC_L_pos L0 g0 (by simpa using hg0_d) hfac0
      (by simpa using hL0_m) (by simpa using hL0_c) (by simpa using hL0_len)
      (by simpa using hg0_ne) (by simpa using hg0_bd) Z
      (fun ρ hρ => ⟨(hZ_mem ρ hρ).2.1, (hZ_mem ρ hρ).2.2.1⟩)
      (fun ρ h1 h2 h3 => hZ_cnt_in ρ h1 h2 (by linarith [(abs_lt.mp h3).1]) (by linarith [(abs_lt.mp h3).2]))
  -- Helper for pointwise ‖deriv L / L‖ via (Lp, gp) or (Lm, gm)
  have hlogd_bound_gen : ∀ (t₀ : ℝ) (L' : List ℂ) (g' : ℂ → ℂ) (z : ℂ) (δ : ℝ),
      0 < δ →
      z ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (13 / 5) →
      DifferentiableOn ℂ g' (closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (39 / 10)) →
      (∀ w : ℂ, χ.LFunction w = (L'.map (fun ρ => w - ρ)).prod * g' w) →
      (∀ w ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (13 / 4), g' w ≠ 0) →
      ‖deriv g' z / g' z‖ ≤ 2 * C_L * Λ →
      (L'.length : ℝ) ≤ 2 * C_L * Λ →
      (∀ ρ ∈ L', δ ≤ ‖z - ρ‖) →
      ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 2 * C_L * Λ + (2 * C_L * Λ) / δ := by
    intro t₀ L' g' z δ hδ hz_cb hg'_d hfac' hg'_ne hg'_bd hL'_len hsep
    have hg'_at : DifferentiableAt ℂ g' z :=
      (hg'_d.mono ball_subset_closedBall).differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hz_cb))
    have hne : ∀ ρ ∈ L', z ≠ ρ := fun ρ hρ h => by
      have := hsep ρ hρ; rw [h, sub_self, norm_zero] at this; linarith
    have hfeq : χ.LFunction = fun w => (L'.map (fun ρ => w - ρ)).prod * g' w := funext hfac'
    have hld : deriv χ.LFunction z / χ.LFunction z =
        deriv g' z / g' z + (L'.map (fun ρ => (z - ρ)⁻¹)).sum := by
      rw [hfeq]
      exact LandauDecomp.logDeriv_list_prod_mul L' g' z hg'_at
        (hg'_ne z (closedBall_subset_closedBall (by norm_num) hz_cb)) hne
    rw [hld]
    have hsum_bd : ‖(L'.map (fun ρ => (z - ρ)⁻¹)).sum‖ ≤ (L'.length : ℝ) / δ := by
      have h1 : ‖(L'.map (fun ρ => (z - ρ)⁻¹)).sum‖ ≤ (L'.map (fun ρ => ‖(z - ρ)⁻¹‖)).sum := by
        clear hsep hne hld hfeq hL'_len hfac'
        induction L' with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
      have h2 : (L'.map (fun ρ => ‖(z - ρ)⁻¹‖)).sum ≤ (L'.length : ℝ) * (1 / δ) := by
        clear h1 hne hld hfeq hL'_len hfac'
        induction L' with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hr : ‖(z - r)⁻¹‖ ≤ 1 / δ := by
            rw [norm_inv, one_div]; exact inv_anti₀ hδ (hsep r List.mem_cons_self)
          have ht := ih (fun q hq => hsep q (List.mem_cons_of_mem r hq))
          linarith
      linarith [show (L'.length : ℝ) * (1 / δ) = (L'.length : ℝ) / δ by ring]
    have hdiv_le : (L'.length : ℝ) / δ ≤ (2 * C_L * Λ) / δ :=
      div_le_div_of_nonneg_right hL'_len hδ.le
    exact (norm_add_le _ _).trans (add_le_add hg'_bd (hsum_bd.trans hdiv_le))
  -- Bounds on g(s) on horizontal segments: |y^s| ≤ e * y, |s| ≥ T/2
  have hy_c : y ^ c = Real.exp 1 * y := by
    rw [hc_def, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      mul_one_div_cancel hlogy_pos.ne', mul_comm]
  have hM_horiz_bd : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c →
      ‖(y : ℂ) ^ ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤ Real.exp 1 * y ∧
      ‖(y : ℂ) ^ ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤ Real.exp 1 * y := by
    intro σ _ hσ2
    rw [norm_cpow_y hy_pos, norm_cpow_y hy_pos]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have h1 : y ^ σ ≤ y ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2
    rw [hy_c] at h1
    exact ⟨h1, h1⟩
  set M_H : ℝ := (2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * (Real.exp 1 * y) / (T / 2)
  have htop_int_bd : ‖∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤ 3 * M_H := by
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c, ‖g ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤ M_H := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hmem : ((σ : ℂ) + (T_pos : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 hσ.1.le (hσ.2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hld := hlogd_bound_gen (T - 1 / 2) Lp gp _ (1 / (2 * (2 * C_L * Λ + 1))) (by positivity)
        hmem hgp_d hfacp hgp_ne (hgp_bd_Λ _ hmem) hLp_len_bd
        (fun ρ hρ => (htop_sep ρ hρ).trans (by
          have : |((σ : ℂ) + (T_pos : ℂ) * I - ρ).im| = |T_pos - ρ.im| := by simp
          rw [← this]; exact Complex.abs_im_le_norm _))
      have hld' : ‖deriv χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I) /
          χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1)) := by
        rwa [one_div, div_inv_eq_mul] at hld
      have hnorm_s : T / 2 ≤ ‖(σ : ℂ) + (T_pos : ℂ) * I‖ := by
        have hTp_pos : 0 < T_pos := by linarith only [hTp_ge1]
        have him : |((σ : ℂ) + (T_pos : ℂ) * I).im| = T_pos := by simp [abs_of_pos hTp_pos]
        linarith only [him, hTp_half, Complex.abs_im_le_norm ((σ : ℂ) + (T_pos : ℂ) * I)]
      dsimp only [g, M_H]
      rw [norm_div, norm_mul, norm_neg]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hld' (hM_horiz_bd σ hσ.1.le hσ.2).1 (norm_nonneg _) (by positivity))
        (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |c - (-1 / 2 : ℝ)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity) |>.trans_eq (mul_comm _ _))
  have hbot_int_bd : ‖∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤ 3 * M_H := by
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c, ‖g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤ M_H := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hmem : ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 hσ.1.le (hσ.2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hld := hlogd_bound_gen (-(T - 1 / 2)) Lm gm _ (1 / (2 * (2 * C_L * Λ + 1))) (by positivity)
        hmem hgm_d hfacm hgm_ne (hgm_bd_Λ _ hmem) hLm_len_bd
        (fun ρ hρ => (hbot_sep ρ hρ).trans (by
          have : |((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I - ρ).im| = |(-T_neg) - ρ.im| := by simp
          rw [← this]; exact Complex.abs_im_le_norm _))
      have hld' : ‖deriv χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) /
          χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1)) := by
        rwa [one_div, div_inv_eq_mul] at hld
      have hnorm_s : T / 2 ≤ ‖(σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I‖ := by
        have hTn_pos : 0 < T_neg := by linarith only [hTn_ge1]
        have him : |((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I).im| = T_neg := by
          simp [abs_neg, abs_of_pos hTn_pos]
        linarith only [him, hTn_half, Complex.abs_im_le_norm ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)]
      dsimp only [g, M_H]
      rw [norm_div, norm_mul, norm_neg]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hld' (hM_horiz_bd σ hσ.1.le hσ.2).2 (norm_nonneg _) (by positivity))
        (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |c - (-1 / 2 : ℝ)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity) |>.trans_eq (mul_comm _ _))
  -- Bounds on right vertical tails [T_pos, T] and [-T, -T_neg] on Re s = c
  set M_R : ℝ := (2 * C_L * Λ + 2 * C_L * Λ * Λ) * (Real.exp 1 * y) / (T / 2)
  have hrt_top_bd : ‖∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
    have hpt : ∀ t ∈ Set.uIoc T_pos T, ‖g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
      intro t ht
      rw [Set.uIoc_of_le hTp_lt.le] at ht
      have hmem : ((c : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 (by linarith only [hc_gt1]) hc_le
          (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTp_gt, hTp_lt], by linarith only [ht.1, ht.2, hTp_gt, hTp_lt]⟩)
      have hld := hlogd_bound_gen (T - 1 / 2) Lp gp _ (1 / Real.log y) (by positivity)
        hmem hgp_d hfacp hgp_ne (hgp_bd_Λ _ hmem) hLp_len_bd
        (fun ρ hρ => by
          have hre_lt : ρ.re < 1 := by
            by_contra hge; push Not at hge
            exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge (hLp_m ρ hρ).2
          have hre : 1 / Real.log y ≤ ((c : ℂ) + (t : ℂ) * I - ρ).re := by simp [hc_def]; linarith
          exact hre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)))
      have hld' : ‖deriv χ.LFunction ((c : ℂ) + (t : ℂ) * I) / χ.LFunction ((c : ℂ) + (t : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * Λ := by
        have h1 : (2 * C_L * Λ) / (1 / Real.log y) = 2 * C_L * Λ * Real.log y := by rw [one_div, div_inv_eq_mul]
        rw [h1] at hld
        have h2 := mul_le_mul_of_nonneg_left hlogy_le_Λ (by positivity : 0 ≤ 2 * C_L * Λ)
        linarith only [hld, h2]
      have hnorm_s : T / 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have ht_pos : 0 < t := by linarith only [ht.1, hTp_ge1]
        have him : |((c : ℂ) + (t : ℂ) * I).im| = t := by simp [abs_of_pos ht_pos]
        linarith only [him, ht.1, hTp_half, Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = Real.exp 1 * y := by
        rw [norm_cpow_y hy_pos]; simp [hy_c]
      dsimp only [g, M_R]
      rw [norm_div, norm_mul, norm_neg, hys]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hld' (by positivity)) (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |T - T_pos| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_R by positivity)).trans_eq (mul_one _))
  have hrt_bot_bd : ‖∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
    have hpt : ∀ t ∈ Set.uIoc (-T) (-T_neg), ‖g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hmem : ((c : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 (by linarith only [hc_gt1]) hc_le
          (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTn_gt, hTn_lt], by linarith only [ht.1, ht.2, hTn_gt, hTn_lt]⟩)
      have hld := hlogd_bound_gen (-(T - 1 / 2)) Lm gm _ (1 / Real.log y) (by positivity)
        hmem hgm_d hfacm hgm_ne (hgm_bd_Λ _ hmem) hLm_len_bd
        (fun ρ hρ => by
          have hre_lt : ρ.re < 1 := by
            by_contra hge; push Not at hge
            exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge (hLm_m ρ hρ).2
          have hre : 1 / Real.log y ≤ ((c : ℂ) + (t : ℂ) * I - ρ).re := by simp [hc_def]; linarith
          exact hre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)))
      have hld' : ‖deriv χ.LFunction ((c : ℂ) + (t : ℂ) * I) / χ.LFunction ((c : ℂ) + (t : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * Λ := by
        have h1 : (2 * C_L * Λ) / (1 / Real.log y) = 2 * C_L * Λ * Real.log y := by rw [one_div, div_inv_eq_mul]
        rw [h1] at hld
        have h2 := mul_le_mul_of_nonneg_left hlogy_le_Λ (by positivity : 0 ≤ 2 * C_L * Λ)
        linarith only [hld, h2]
      have hnorm_s : T / 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have ht_le : t ≤ 0 := by linarith only [ht.2, hTn_ge1]
        have him : |((c : ℂ) + (t : ℂ) * I).im| = -t := by simp [abs_of_nonpos ht_le]
        linarith only [him, ht.2, hTn_half, Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = Real.exp 1 * y := by
        rw [norm_cpow_y hy_pos]; simp [hy_c]
      dsimp only [g, M_R]
      rw [norm_div, norm_mul, norm_neg, hys]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hld' (by positivity)) (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(-T_neg) - (-T)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_R by positivity)).trans_eq (mul_one _))
  -- Bounds on left vertical tails [T_pos, T] and [-T, -T_neg] on Re s = -1/2
  -- Every zero ρ in Lp or Lm has ρ.re ∈ (-∞, -1] ∪ [0, 1), so |-1/2 - ρ.re| ≥ 1/2!
  have hre_sep_mhalf : ∀ ρ : ℂ, χ.LFunction ρ = 0 → (1 / 2 : ℝ) ≤ |(-1 / 2 : ℝ) - ρ.re| := by
    intro ρ hLρ
    by_cases h0 : ρ = 0
    · subst h0; norm_num
    · by_cases hre0 : 0 < ρ.re
      · rw [abs_of_nonpos (by linarith)]; linarith
      · push Not at hre0
        have hre_le : ρ.re ≤ -1 := by
          by_contra hgt; push Not at hgt
          exact ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim ρ hre0 hgt h0 hLρ
        rw [abs_of_nonneg (by linarith)]; linarith
  set M_L : ℝ := 12 * C_L * Λ
  have hlt_top_bd : ‖∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
    have hpt : ∀ t ∈ Set.uIoc T_pos T, ‖g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
      intro t ht
      rw [Set.uIoc_of_le hTp_lt.le] at ht
      have hmem : (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 le_rfl (by norm_num)
          (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTp_gt, hTp_lt], by linarith only [ht.1, ht.2, hTp_gt, hTp_lt]⟩)
      have hld := hlogd_bound_gen (T - 1 / 2) Lp gp _ (1 / 2) (by norm_num)
        hmem hgp_d hfacp hgp_ne (hgp_bd_Λ _ hmem) hLp_len_bd
        (fun ρ hρ => (hre_sep_mhalf ρ (hLp_m ρ hρ).2).trans (by
          have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I - ρ).re| = |(-1 / 2 : ℝ) - ρ.re| := by simp
          rw [← this]; exact Complex.abs_re_le_norm _))
      have hnorm_s : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
        have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
        linarith only [this, Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
        rw [norm_cpow_y hy_pos]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hy]) (by norm_num)
      dsimp only [g, M_L]
      rw [norm_div, norm_mul, norm_neg]
      have hnum : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
          ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by
        have h1 : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by linarith only [hld]
        exact (mul_le_mul_of_nonneg_left hys (norm_nonneg _)).trans ((mul_one _).le.trans h1)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hnorm_s
      linarith only [hdiv]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |T - T_pos| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hTp_lt])]; linarith only [hTp_gt]
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_L by positivity)).trans_eq (mul_one _))
  have hlt_bot_bd : ‖∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
    have hpt : ∀ t ∈ Set.uIoc (-T) (-T_neg), ‖g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith only [hTn_lt])] at ht
      have hmem : (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 le_rfl (by norm_num) (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTn_gt, hTn_lt], by linarith only [ht.1, ht.2, hTn_gt, hTn_lt]⟩)
      have hld := hlogd_bound_gen (-(T - 1 / 2)) Lm gm _ (1 / 2) (by norm_num)
        hmem hgm_d hfacm hgm_ne (hgm_bd_Λ _ hmem) hLm_len_bd
        (fun ρ hρ => (hre_sep_mhalf ρ (hLm_m ρ hρ).2).trans (by
          have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I - ρ).re| = |(-1 / 2 : ℝ) - ρ.re| := by simp
          rw [← this]; exact Complex.abs_re_le_norm _))
      have hnorm_s : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
        have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
        linarith only [this, Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
        rw [norm_cpow_y hy_pos]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hy]) (by norm_num)
      dsimp only [g, M_L]
      rw [norm_div, norm_mul, norm_neg]
      have hnum : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
          ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by
        have h1 : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by linarith only [hld]
        exact (mul_le_mul_of_nonneg_left hys (norm_nonneg _)).trans ((mul_one _).le.trans h1)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hnorm_s
      linarith only [hdiv]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(-T_neg) - (-T)| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hTn_lt])]; linarith only [hTn_gt]
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_L by positivity)).trans_eq (mul_one _))
  -- Combine all 6 pieces by triangle inequality!
  have htri :
      ‖(res0 - lowInv) + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                      (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
       k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
       k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)) -
       k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
       k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      ‖res0 - lowInv‖ + 6 * M_H + 2 * M_R + 2 * M_L := by
    have hb1 : ‖k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
        (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)))‖ ≤ 6 * M_H := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
      calc ‖k‖ * ‖(∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
            (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))‖
          ≤ 1 * (3 * M_H + 3 * M_H) :=
            mul_le_mul hk_norm ((norm_sub_le _ _).trans (add_le_add hbot_int_bd htop_int_bd))
              (norm_nonneg _) zero_le_one
        _ = 6 * M_H := by ring
    have hb2 : ‖k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ ≤ M_R := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_R := mul_le_mul hk_norm hrt_bot_bd (norm_nonneg _) zero_le_one
        _ = M_R := one_mul _
    have hb3 : ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ ≤ M_R := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_R := mul_le_mul hk_norm hrt_top_bd (norm_nonneg _) zero_le_one
        _ = M_R := one_mul _
    have hb4 : ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ M_L := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_L := mul_le_mul hk_norm hlt_bot_bd (norm_nonneg _) zero_le_one
        _ = M_L := one_mul _
    have hb5 : ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ M_L := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_L := mul_le_mul hk_norm hlt_top_bd (norm_nonneg _) zero_le_one
        _ = M_L := one_mul _
    calc _ ≤ ‖(res0 - lowInv) + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
                k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
                k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)) -
                k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ := norm_sub_le _ _
      _ ≤ ‖(res0 - lowInv) + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
                k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
                k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖(res0 - lowInv) + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
                k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ‖(res0 - lowInv) + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ‖res0 - lowInv‖ + ‖k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
      _ ≤ ‖res0 - lowInv‖ + 6 * M_H + 2 * M_R + 2 * M_L := by linarith only [hb1, hb2, hb3, hb4, hb5]
  -- Final algebraic comparison with A * (y * Λ^2 / T + y^(1/2) * Λ^2) + low_zero_sum
  have hΛ_le_Λ2 : Λ ≤ Λ ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left hΛ_ge1 hΛ_pos.le
  have hy_half_ge1 : (1 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hy]) (by norm_num)
  have hMH_le : 6 * M_H ≤ (12 * (6 * C_L + 8 * C_L ^ 2) * Real.exp 1) * (y * Λ ^ 2 / T) := by
    dsimp only [M_H]
    have hnum : 2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1)) ≤ (6 * C_L + 8 * C_L ^ 2) * Λ ^ 2 := by
      have h1 : 6 * C_L * Λ ≤ 6 * C_L * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ_le_Λ2 (by positivity)
      linarith only [h1]
    have h1 : 6 * ((2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * (Real.exp 1 * y) / (T / 2)) =
        12 * (2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * Real.exp 1 * (y / T) := by ring
    rw [h1]
    have h2 : 12 * (2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * Real.exp 1 * (y / T) ≤
        12 * ((6 * C_L + 8 * C_L ^ 2) * Λ ^ 2) * Real.exp 1 * (y / T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (Real.exp_pos 1).le) (by positivity)
    exact h2.trans_eq (by ring)
  have hMR_le : 2 * M_R ≤ (4 * (4 * C_L) * Real.exp 1) * (y * Λ ^ 2 / T) := by
    dsimp only [M_R]
    have hnum : 2 * C_L * Λ + 2 * C_L * Λ * Λ ≤ (4 * C_L) * Λ ^ 2 := by
      have h1 : 2 * C_L * Λ ≤ 2 * C_L * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ_le_Λ2 (by positivity)
      linarith only [h1]
    have h1 : 2 * ((2 * C_L * Λ + 2 * C_L * Λ * Λ) * (Real.exp 1 * y) / (T / 2)) =
        4 * (2 * C_L * Λ + 2 * C_L * Λ * Λ) * Real.exp 1 * (y / T) := by ring
    rw [h1]
    have h2 : 4 * (2 * C_L * Λ + 2 * C_L * Λ * Λ) * Real.exp 1 * (y / T) ≤
        4 * ((4 * C_L) * Λ ^ 2) * Real.exp 1 * (y / T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (Real.exp_pos 1).le) (by positivity)
    exact h2.trans_eq (by ring)
  have hrest_le : Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) + 2 * M_L ≤
      (1 + 26 * C_L) * (y ^ (1 / 2 : ℝ) * Λ ^ 2) := by
    dsimp only [M_L]
    have h1 : Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) + 2 * (12 * C_L * Λ) ≤ (1 + 26 * C_L) * Λ := by
      have h1a := mul_le_mul_of_nonneg_left hlog2d_le_Λ (by positivity : 0 ≤ 2 * C_L)
      linarith only [hlogy_le_Λ, h1a]
    have h2 : Λ ≤ y ^ (1 / 2 : ℝ) * Λ ^ 2 :=
      hΛ_le_Λ2.trans (by simpa using mul_le_mul_of_nonneg_right hy_half_ge1 (sq_nonneg Λ))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hcoeff1 : 12 * (6 * C_L + 8 * C_L ^ 2) * Real.exp 1 + 4 * (4 * C_L) * Real.exp 1 ≤ A := by
    dsimp only [A]
    have he := (Real.exp_pos 1).le
    have hC := hC_L_pos.le
    have hC2 := sq_nonneg C_L
    nlinarith only [he, hC, hC2]
  have hcoeff2 : 1 + 26 * C_L ≤ A := by
    dsimp only [A]
    have he := (Real.exp_pos 1).le
    have hC := hC_L_pos.le
    have hC2 := sq_nonneg C_L
    nlinarith only [he, hC, hC2]
  have hfinal1 : 6 * M_H + 2 * M_R ≤ A * (y * Λ ^ 2 / T) := by
    have hpos : 0 ≤ y * Λ ^ 2 / T := by positivity
    have hsum : 6 * M_H + 2 * M_R ≤
        (12 * (6 * C_L + 8 * C_L ^ 2) * Real.exp 1 + 4 * (4 * C_L) * Real.exp 1) * (y * Λ ^ 2 / T) := by
      linarith only [hMH_le, hMR_le]
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff1 hpos)
  have hfinal2 : Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) + 2 * M_L ≤ A * (y ^ (1 / 2 : ℝ) * Λ ^ 2) := by
    have hpos : 0 ≤ y ^ (1 / 2 : ℝ) * Λ ^ 2 := by positivity
    exact hrest_le.trans (mul_le_mul_of_nonneg_right hcoeff2 hpos)
  linarith only [htri, hres0_bd, hfinal1, hfinal2]



end Assembly

end ContourSection


namespace FinalAssembly

open Filter Real Finset Function Complex ArithmeticFunction
open scoped Topology BigOperators Classical

lemma no_primitive_two (χ : DirichletCharacter ℂ 2) (h : χ.IsPrimitive) : False := by
  have h1 : χ = 1 := by
    ext a
    have : a = 1 := by
      rcases a with ⟨v, w, h1, h2⟩
      ext
      revert v w
      decide
    simp [this]
  subst h1
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at h
  omega

lemma sum_range_floor (f : ℕ → ℂ) (hf : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (⌊(n : ℝ)⌋₊ + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Nat.floor_natCast, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hf,
    zero_add]
  rfl

lemma norm_cpow_sub_one_div_le {y : ℝ} (hy : 1 ≤ y) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hre : ρ.re ≤ 1 / 2) :
    ‖((y : ℂ) ^ ρ - 1) / ρ‖ ≤ y ^ (1 / 2 : ℝ) * Real.log y := by
  have hy_pos : 0 < y := by linarith
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.log y),
      HasDerivAt (fun t : ℝ => Complex.exp (ρ * (t : ℂ))) (ρ * Complex.exp (ρ * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => ρ * (t : ℂ)) (ρ * 1) u :=
      (Complex.ofRealCLM.hasDerivAt).const_mul ρ
    simpa [mul_comm, mul_one] using h1.cexp
  have hint : IntervalIntegrable (fun t : ℝ => ρ * Complex.exp (ρ * (t : ℂ)))
      MeasureTheory.volume 0 (Real.log y) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcpow : Complex.exp (ρ * (Real.log y : ℂ)) = (y : ℂ) ^ ρ := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
      ← Complex.ofReal_log hy_pos.le, mul_comm]
  have hzero : Complex.exp (ρ * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [hcpow, hzero, intervalIntegral.integral_const_mul] at hftc
  have heq : ((y : ℂ) ^ ρ - 1) / ρ = ∫ t in (0 : ℝ)..(Real.log y), Complex.exp (ρ * (t : ℂ)) := by
    rw [← hftc, mul_div_cancel_left₀ _ hρ0]
  rw [heq]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) (Real.log y), ‖Complex.exp (ρ * (t : ℂ))‖ ≤ y ^ (1 / 2 : ℝ) := by
    intro t ht
    rw [Set.uIoc_of_le hlog_nn] at ht
    rw [Complex.norm_exp, Real.rpow_def_of_pos hy_pos]
    have hre_eq : (ρ * (t : ℂ)).re = ρ.re * t := by simp
    rw [hre_eq]
    apply Real.exp_le_exp.mpr
    have h1 : ρ.re * t ≤ (1 / 2 : ℝ) * t := mul_le_mul_of_nonneg_right hre ht.1.le
    have h2 : (1 / 2 : ℝ) * t ≤ (1 / 2 : ℝ) * Real.log y := by linarith [ht.2]
    linarith
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg hlog_nn] at hbd
  exact hbd

lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

lemma count_le_analyticOrderNatAt {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    {Z : Multiset ℂ} (hcnt : ∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ)
    (ρ : ℂ) : Z.count ρ ≤ analyticOrderNatAt χ.LFunction ρ := by
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    (DirichletCharacter.differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hL2_ne : χ.LFunction 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
  have hne_top : analyticOrderAt χ.LFunction ρ ≠ ⊤ :=
    hL_an.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ ρ)
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hL2_ne)]; exact ENat.zero_ne_top)
  have hcast : (analyticOrderNatAt χ.LFunction ρ : ℕ∞) = analyticOrderAt χ.LFunction ρ :=
    Nat.cast_analyticOrderNatAt hne_top
  have h1 : (Z.count ρ : ℕ∞) ≤ (analyticOrderNatAt χ.LFunction ρ : ℕ∞) := hcast ▸ hcnt ρ
  exact_mod_cast h1

lemma zero_count_slab_le {d : ℕ} [NeZero d] (_hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (_hprim : χ.IsPrimitive)
    (C_L : ℝ)
    (hDecomp : ∀ t₀ : ℝ, ∃ (L : List ℂ) (_ : ℂ → ℂ),
      (∀ ρ : ℂ, ‖ρ - ((2 : ℂ) + (t₀ : ℂ) * I)‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
      (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2)))
    {Z : Multiset ℂ}
    (hZ_strip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    (hZ_cnt : ∀ ρ : ℂ, Z.count ρ ≤ analyticOrderNatAt χ.LFunction ρ)
    (t₀ a b : ℝ) (ha : |a - t₀| ≤ 1) (hb : |b - t₀| ≤ 1) :
    ((Z.filter fun ρ => a ≤ ρ.im ∧ ρ.im ≤ b).card : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2)) := by
  obtain ⟨L, _, hL_cnt, hL_len⟩ := hDecomp t₀
  have hsub : Z.filter (fun ρ => a ≤ ρ.im ∧ ρ.im ≤ b) ≤ (L : Multiset ℂ) := by
    rw [Multiset.le_iff_count]
    intro ρ
    rw [Multiset.coe_count, Multiset.count_filter]
    split_ifs with hcond
    · by_cases hmem : ρ ∈ Z
      · obtain ⟨hre0, hre1⟩ := hZ_strip ρ hmem
        have hdist : ‖ρ - ((2 : ℂ) + (t₀ : ℂ) * I)‖ ≤ 13 / 4 := by
          have hsub2 : ρ - ((2 : ℂ) + (t₀ : ℂ) * I) = ((ρ.re - 2 : ℝ) : ℂ) + ((ρ.im - t₀ : ℝ) : ℂ) * I := by
            apply Complex.ext <;> simp
          rw [hsub2]
          have hnsq : ‖((ρ.re - 2 : ℝ) : ℂ) + ((ρ.im - t₀ : ℝ) : ℂ) * I‖ ^ 2 =
              (ρ.re - 2) ^ 2 + (ρ.im - t₀) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
          have him_bd : |ρ.im - t₀| ≤ 1 := by
            rw [abs_le] at ha hb ⊢
            exact ⟨by linarith [hcond.1, ha.1], by linarith [hcond.2, hb.2]⟩
          have h2 : (ρ.im - t₀) ^ 2 ≤ 1 := by
            rw [← sq_abs (ρ.im - t₀)]; nlinarith [abs_nonneg (ρ.im - t₀)]
          have hsq : ‖((ρ.re - 2 : ℝ) : ℂ) + ((ρ.im - t₀ : ℝ) : ℂ) * I‖ ^ 2 ≤ (13 / 4 : ℝ) ^ 2 := by
            rw [hnsq]; linarith
          nlinarith [norm_nonneg (((ρ.re - 2 : ℝ) : ℂ) + ((ρ.im - t₀ : ℝ) : ℂ) * I)]
        rw [hL_cnt ρ hdist]
        exact hZ_cnt ρ
      · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _
    · exact Nat.zero_le _
  have hcard : (Z.filter fun ρ => a ≤ ρ.im ∧ ρ.im ≤ b).card ≤ L.length := by
    have h1 := Multiset.card_le_card hsub
    simpa using h1
  exact (by exact_mod_cast hcard : ((Z.filter fun ρ => a ≤ ρ.im ∧ ρ.im ≤ b).card : ℝ) ≤ (L.length : ℝ)).trans hL_len

lemma high_zero_inv_im_sum_le {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (C_L : ℝ) (hC_L : 0 < C_L)
    (hDecomp : ∀ t₀ : ℝ, ∃ (L : List ℂ) (_ : ℂ → ℂ),
      (∀ ρ : ℂ, ‖ρ - ((2 : ℂ) + (t₀ : ℂ) * I)‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
      (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2)))
    {T : ℝ} (hT : 2 ≤ T)
    {Z : Multiset ℂ}
    (hZ_mem : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hZ_cnt : ∀ ρ : ℂ, Z.count ρ ≤ analyticOrderNatAt χ.LFunction ρ) :
    ((Z.filter fun ρ => 1 ≤ |ρ.im|).map fun ρ => 1 / |ρ.im|).sum ≤
      2 * C_L * Real.log ((d : ℝ) * (T + 3)) * (1 + Real.log T) := by
  set Zh := Z.filter (fun ρ => 1 ≤ |ρ.im|)
  set N : ℕ := ⌊T⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hN_le_T : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hZ_strip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 := fun ρ hρ => ⟨(hZ_mem ρ hρ).1, (hZ_mem ρ hρ).2.1⟩
  -- For each ρ ∈ Zh, ⌊|ρ.im|⌋₊ ∈ Icc 1 N
  have hfl_mem : ∀ ρ ∈ Zh, ⌊|ρ.im|⌋₊ ∈ Finset.Icc 1 N := by
    intro ρ hρ
    rw [Multiset.mem_filter] at hρ
    refine Finset.mem_Icc.mpr ⟨Nat.le_floor (by exact_mod_cast hρ.2),
      Nat.floor_mono (hZ_mem ρ hρ.1).2.2⟩
  -- Bound (Zh.map (1 / |ρ.im|)).sum via sum over k ∈ Icc 1 N
  have hpart : (Zh.map fun ρ => 1 / |ρ.im|).sum ≤
      ∑ k ∈ Finset.Icc 1 N, ((Zh.filter fun ρ => ⌊|ρ.im|⌋₊ = k).card : ℝ) * (1 / (k : ℝ)) := by
    have h1 : (Zh.map fun ρ => 1 / |ρ.im|).sum ≤
        (Zh.map fun ρ => ∑ k ∈ Finset.Icc 1 N, if ⌊|ρ.im|⌋₊ = k then (1 : ℝ) / (k : ℝ) else 0).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ => ?_
      have hk := hfl_mem ρ hρ
      rw [Finset.sum_ite_eq (Finset.Icc 1 N) ⌊|ρ.im|⌋₊ (fun k => (1 : ℝ) / (k : ℝ)), if_pos hk]
      have hk_pos : (0 : ℝ) < (⌊|ρ.im|⌋₊ : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact one_div_le_one_div_of_le hk_pos (Nat.floor_le (abs_nonneg _))
    refine h1.trans_eq ?_
    clear h1 hfl_mem
    induction Zh using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h
      · simp only [Multiset.card_add, Multiset.card_singleton, Nat.cast_add, Nat.cast_one]; ring
      · simp only [zero_add]
  -- Bound each slab count
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hslab : ∀ k ∈ Finset.Icc 1 N,
      ((Zh.filter fun ρ => ⌊|ρ.im|⌋₊ = k).card : ℝ) ≤ 2 * C_L * Real.log ((d : ℝ) * (T + 3)) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ T := (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ (N : ℝ)).trans hN_le_T
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    let S_pos := Z.filter (fun ρ => (k : ℝ) ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1)
    let S_neg := Z.filter (fun ρ => -((k : ℝ) + 1) ≤ ρ.im ∧ ρ.im ≤ -(k : ℝ))
    have hsub_add : Zh.filter (fun ρ => ⌊|ρ.im|⌋₊ = k) ≤ S_pos + S_neg := by
      rw [Multiset.le_iff_count]
      intro ρ
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
        Multiset.count_filter, Multiset.count_filter]
      by_cases h1 : ⌊|ρ.im|⌋₊ = k
      · simp only [h1, ↓reduceIte]
        have hlo : (k : ℝ) ≤ |ρ.im| := by rw [← h1]; exact Nat.floor_le (abs_nonneg _)
        have hhi : |ρ.im| < (k : ℝ) + 1 := by rw [← h1]; exact Nat.lt_floor_add_one _
        rcases le_or_gt 0 ρ.im with hnn | hneg
        · rw [abs_of_nonneg hnn] at hlo hhi
          have hp : (k : ℝ) ≤ ρ.im ∧ ρ.im ≤ (k : ℝ) + 1 := ⟨hlo, hhi.le⟩
          rw [if_pos hp]; split_ifs <;> omega
        · rw [abs_of_neg hneg] at hlo hhi
          have hn : -((k : ℝ) + 1) ≤ ρ.im ∧ ρ.im ≤ -(k : ℝ) := ⟨by linarith, by linarith⟩
          rw [if_pos hn]; split_ifs <;> omega
      · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
    have hcard_le : ((Zh.filter fun ρ => ⌊|ρ.im|⌋₊ = k).card : ℝ) ≤ (S_pos.card : ℝ) + (S_neg.card : ℝ) := by
      have := Multiset.card_le_card hsub_add
      rw [Multiset.card_add] at this
      exact_mod_cast this
    have hp_bd := zero_count_slab_le hd χ hprim C_L hDecomp hZ_strip hZ_cnt
      ((k : ℝ) + 1 / 2) (k : ℝ) ((k : ℝ) + 1)
      (by norm_num) (by norm_num)
    have hn_bd := zero_count_slab_le hd χ hprim C_L hDecomp hZ_strip hZ_cnt
      (-((k : ℝ) + 1 / 2)) (-((k : ℝ) + 1)) (-(k : ℝ))
      (by rw [show -((k : ℝ) + 1) - -((k : ℝ) + 1 / 2) = -(1 / 2) by ring]; norm_num)
      (by rw [show -(k : ℝ) - -((k : ℝ) + 1 / 2) = 1 / 2 by ring]; norm_num)
    have hlog_le : Real.log ((d : ℝ) * (|(k : ℝ) + 1 / 2| + 2)) ≤ Real.log ((d : ℝ) * (T + 3)) := by
      apply Real.log_le_log (by positivity)
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    have hlog_neg_le : Real.log ((d : ℝ) * (|-((k : ℝ) + 1 / 2)| + 2)) ≤ Real.log ((d : ℝ) * (T + 3)) := by
      rw [abs_neg]; exact hlog_le
    nlinarith [hC_L.le]
  calc (Zh.map fun ρ => 1 / |ρ.im|).sum
      ≤ ∑ k ∈ Finset.Icc 1 N, ((Zh.filter fun ρ => ⌊|ρ.im|⌋₊ = k).card : ℝ) * (1 / (k : ℝ)) := hpart
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (2 * C_L * Real.log ((d : ℝ) * (T + 3))) * (1 / (k : ℝ)) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hslab k hk) (by positivity)
    _ = 2 * C_L * Real.log ((d : ℝ) * (T + 3)) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * C_L * Real.log ((d : ℝ) * (T + 3)) * (1 + Real.log (N : ℝ)) := by
        have hlog_nn : 0 ≤ Real.log ((d : ℝ) * (T + 3)) := by
          apply Real.log_nonneg
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        exact mul_le_mul_of_nonneg_left (harmonic_sum_le N hN1) (by positivity)
    _ ≤ 2 * C_L * Real.log ((d : ℝ) * (T + 3)) * (1 + Real.log T) := by
        have hlog_nn : 0 ≤ Real.log ((d : ℝ) * (T + 3)) := by
          apply Real.log_nonneg
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hlogN : Real.log (N : ℝ) ≤ Real.log T := Real.log_le_log hN_pos hN_le_T
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma multiset_norm_sum_le_finset {Z : Multiset ℂ} {f : ℂ → ℝ} (_hf : ∀ ρ ∈ Z, 0 ≤ f ρ)
    (g : ℂ → ℂ) (hg : ∀ ρ ∈ Z, ‖g ρ‖ ≤ f ρ) :
    ‖(Z.map g).sum‖ ≤ ∑ ρ ∈ Z.toFinset, (Z.count ρ : ℝ) * f ρ := by
  calc ‖(Z.map g).sum‖
      ≤ (Z.map fun ρ => ‖g ρ‖).sum :=
        (norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map]; rfl)
    _ ≤ (Z.map f).sum := Multiset.sum_map_le_sum_map _ _ hg
    _ = ∑ ρ ∈ Z.toFinset, (Z.count ρ : ℝ) * f ρ := by
        clear _hf hg
        induction Z using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
          by_cases ha : a ∈ s.toFinset
          · rw [Finset.insert_eq_of_mem ha]
            have hsum_eq : ∑ ρ ∈ s.toFinset, (((a ::ₘ s).count ρ : ℕ) : ℝ) * f ρ =
                ∑ ρ ∈ s.toFinset, ((s.count ρ : ℝ) * f ρ + if ρ = a then f a else 0) := by
              refine Finset.sum_congr rfl fun ρ _ => ?_
              rw [Multiset.count_cons]
              split_ifs with h
              · subst h; simp only [Nat.cast_add, Nat.cast_one]; ring
              · ring
            rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_ite_eq' s.toFinset a (fun _ => f a),
              if_pos ha]
            ring
          · rw [Finset.sum_insert ha]
            have hcnt0 : s.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
            rw [Multiset.count_cons_self, hcnt0]
            simp only [zero_add, Nat.cast_one, one_mul]
            congr 1
            refine Finset.sum_congr rfl fun ρ hρ => ?_
            have hne : ρ ≠ a := fun h => ha (h ▸ hρ)
            rw [Multiset.count_cons_of_ne hne]


set_option maxHeartbeats 1200000 in
theorem explicit_formula_zero_free :
    ∃ C : ℝ, 0 < C ∧
      ∀ (y q : ℕ) [NeZero q], 2 ≤ y → 2 ≤ q →
        ∀ (η T : ℝ), 0 < η → η ≤ 1 / 2 → 2 ≤ T → T ≤ (y : ℝ) →
          ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
            (∀ s : ℂ, 1 - η < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0) →
            ‖∑ n ∈ Finset.Icc 1 y, χ (n : ZMod q) * (vonMangoldt n : ℂ)‖ ≤
              C * ((y : ℝ) ^ (1 - η) * (Real.log ((q : ℝ) * (y : ℝ))) ^ 2 +
                (y : ℝ) * (Real.log ((q : ℝ) * (y : ℝ))) ^ 2 / T) := by
  obtain ⟨A_cs, hA_cs, hCS⟩ := ContourSection.Assembly.contour_shift_cancelled
  obtain ⟨A_ll, hA_ll, hLL⟩ := LeftLineSection.left_line_bound
  obtain ⟨C_L, hC_L, hDecomp_full⟩ := ContourSection.LandauDecomp.landau_decomp_LFunction
  set C : ℝ := 100 + A_cs + A_ll + 37 * C_L
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro y q hNZ hy2 hq2 η T hη0 hη1 hT2 hTy χ hprim hbox
  have hq3 : 2 < q := by
    by_contra hle
    have hq_eq : q = 2 := by omega
    subst hq_eq
    exact no_primitive_two χ hprim
  have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hy2r : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hy1r : (1 : ℝ) ≤ (y : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < T := by linarith
  set Λy : ℝ := Real.log ((q : ℝ) * (y : ℝ)) with hΛy_def
  have hqy_ge6 : (6 : ℝ) ≤ (q : ℝ) * (y : ℝ) := by nlinarith
  have hΛ_ge1 : (1 : ℝ) ≤ Λy := by
    have h1 : Real.exp 1 ≤ (q : ℝ) * (y : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hΛ_pos : 0 < Λy := by linarith
  set sy : ℝ := Real.sqrt (y : ℝ) with hsy_def
  have hsy_rpow : sy = (y : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (y : ℝ)
  have hsy_ge1 : (1 : ℝ) ≤ sy := by
    rw [hsy_def, Real.le_sqrt (by norm_num) hy_pos.le]; linarith
  have hsy_pos : 0 < sy := by linarith
  set yη : ℝ := (y : ℝ) ^ (1 - η) with hyη_def
  have hsy_le_yη : sy ≤ yη := by
    rw [hsy_rpow, hyη_def]
    exact Real.rpow_le_rpow_of_exponent_le hy1r (by linarith)
  have hyη_pos : 0 < yη := Real.rpow_pos_of_pos hy_pos _
  -- 1. Truncated Perron bound
  have hPerron := PerronSection.PortP.final_bound q hq3 χ (y : ℝ) hy2r T hT2
  -- 2. Cancelled contour shift bound
  obtain ⟨Z, hZ_mem, hZ_cnt_enat, hCS_bd⟩ := hCS q hq3 χ hprim (y : ℝ) hy2r T hT2 hTy
  -- 3. Left-line bound
  have hLL_bd := hLL q hq3 χ hprim (y : ℝ) hy2r T hT2 hTy
  set S : ℂ := ∑ n ∈ Finset.Icc 1 y, χ (n : ZMod q) * (vonMangoldt n : ℂ)
  have hS_eq : S = ∑ n ∈ Finset.range (⌊(y : ℝ)⌋₊ + 1), χ (n : ZMod q) * (vonMangoldt n : ℂ) :=
    (sum_range_floor _ (by simp) y).symm
  set J : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T)..T,
      -(deriv χ.LFunction (((1 + 1 / Real.log (y : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          χ.LFunction (((1 + 1 / Real.log (y : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((y : ℝ) : ℂ) ^ (((1 + 1 / Real.log (y : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        (((1 + 1 / Real.log (y : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  set V : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T)..T,
      -(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((y : ℝ) : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  set lowInv : ℂ := ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => (1 : ℂ) / ρ).sum
  set Zsum : ℂ := (Z.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum
  have hErr_base : ‖S + (Zsum - lowInv)‖ ≤
      (100 + A_cs) * ((y : ℝ) * Λy ^ 2 / T) + (100 + A_cs + A_ll) * (sy * Λy ^ 2) := by
    have hident : S + (Zsum - lowInv) = (S - J) + (J + (Zsum - lowInv) - V) + V := by ring
    have htri : ‖S + (Zsum - lowInv)‖ ≤ ‖S - J‖ + ‖J + (Zsum - lowInv) - V‖ + ‖V‖ := by
      rw [hident]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hP_bd : ‖S - J‖ ≤ 100 * ((y : ℝ) * Λy ^ 2 / T + sy * Λy ^ 2) := by
      rw [hS_eq]
      rwa [← hsy_rpow] at hPerron
    have hCS_bd2 : ‖J + (Zsum - lowInv) - V‖ ≤ A_cs * ((y : ℝ) * Λy ^ 2 / T + sy * Λy ^ 2) := by
      rwa [← hsy_rpow] at hCS_bd
    have hLL_bd2 : ‖V‖ ≤ A_ll * (sy * Λy ^ 2) := by
      rwa [← hsy_rpow] at hLL_bd
    linarith
  set Z_hi : Multiset ℂ := Z.filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re)
  set Z_lo : Multiset ℂ := Z.filter (fun ρ => ¬ ((1 / 2 : ℝ) ≤ ρ.re))
  set Z_hi_low : Multiset ℂ := Z_hi.filter (fun ρ => |ρ.im| < 1)
  set Z_hi_high : Multiset ℂ := Z_hi.filter (fun ρ => ¬ (|ρ.im| < 1))
  set Z_lo_low : Multiset ℂ := Z_lo.filter (fun ρ => |ρ.im| < 1)
  set Z_lo_high : Multiset ℂ := Z_lo.filter (fun ρ => ¬ (|ρ.im| < 1))
  have hZ_split : Z = Z_hi + Z_lo := (Multiset.filter_add_not _ Z).symm
  have hZ_hi_split : Z_hi = Z_hi_low + Z_hi_high := (Multiset.filter_add_not _ Z_hi).symm
  have hZ_lo_split : Z_lo = Z_lo_low + Z_lo_high := (Multiset.filter_add_not _ Z_lo).symm
  have hZ_low_split : Z.filter (fun ρ => |ρ.im| < 1) = Z_hi_low + Z_lo_low := by
    rw [hZ_split, Multiset.filter_add]
  have hZsum_decomp : Zsum - lowInv =
      (Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum +
      (Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum -
      (Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum +
      (Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum +
      (Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum := by
    have h1 : Zsum = (Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum +
        (Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum +
        (Z_lo_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum +
        (Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum := by
      dsimp only [Zsum]
      conv_lhs => rw [hZ_split, hZ_hi_split, hZ_lo_split]
      simp only [Multiset.map_add, Multiset.sum_add]
      ring
    have h2 : lowInv = (Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum +
        (Z_lo_low.map fun ρ => (1 : ℂ) / ρ).sum := by
      dsimp only [lowInv]
      rw [hZ_low_split, Multiset.map_add, Multiset.sum_add]
    have h3 : (Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum =
        (Z_lo_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum -
        (Z_lo_low.map fun ρ => (1 : ℂ) / ρ).sum := by
      clear h1 h2 hErr_base hZ_split hZ_hi_split hZ_lo_split hZ_low_split
      induction Z_lo_low using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
          Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ih, sub_div]
        ring
    rw [h1, h2, h3]; ring
  have hDecomp_simple : ∀ t₀ : ℝ, ∃ (L : List ℂ) (_ : ℂ → ℂ),
      (∀ ρ : ℂ, ‖ρ - ((2 : ℂ) + (t₀ : ℂ) * I)‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
      (L.length : ℝ) ≤ C_L * Real.log ((q : ℝ) * (|t₀| + 2)) := by
    intro t₀
    obtain ⟨L, g, _, _, _, hLc, hLlen, _, _⟩ := hDecomp_full q hq3 χ hprim t₀
    exact ⟨L, g, hLc, hLlen⟩
  have hZ_cnt_nat : ∀ ρ : ℂ, Z.count ρ ≤ analyticOrderNatAt χ.LFunction ρ :=
    fun ρ => count_le_analyticOrderNatAt hq3 χ hprim hZ_cnt_enat ρ
  have hZ_strip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 := fun ρ hρ => ⟨(hZ_mem ρ hρ).2.1, (hZ_mem ρ hρ).2.2.1⟩
  have hlow_card : ((Z.filter fun ρ => |ρ.im| < 1).card : ℝ) ≤ C_L * Real.log ((q : ℝ) * 2) := by
    have hsub : Z.filter (fun ρ => |ρ.im| < 1) ≤ Z.filter (fun ρ => -1 ≤ ρ.im ∧ ρ.im ≤ 1) := by
      rw [Multiset.le_iff_count]
      intro ρ
      rw [Multiset.count_filter, Multiset.count_filter]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
      · exact Nat.zero_le _
      · exact le_rfl
    have h1 : ((Z.filter fun ρ => |ρ.im| < 1).card : ℝ) ≤ ((Z.filter fun ρ => -1 ≤ ρ.im ∧ ρ.im ≤ 1).card : ℝ) := by
      exact_mod_cast Multiset.card_le_card hsub
    have h2 := zero_count_slab_le hq3 χ hprim C_L hDecomp_simple hZ_strip hZ_cnt_nat 0 (-1) 1
      (by norm_num) (by norm_num)
    simpa using h1.trans h2
  have hlog2q_le : Real.log ((q : ℝ) * 2) ≤ Λy :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlogy_le : Real.log (y : ℝ) ≤ Λy :=
    Real.log_le_log hy_pos (by nlinarith)
  have hharm := high_zero_inv_im_sum_le hq3 χ hprim C_L hC_L hDecomp_simple hT2
    (fun ρ hρ => ⟨(hZ_mem ρ hρ).2.1, (hZ_mem ρ hρ).2.2.1, (hZ_mem ρ hρ).2.2.2⟩) hZ_cnt_nat
  have hharm_prod : 2 * C_L * Real.log ((q : ℝ) * (T + 3)) * (1 + Real.log T) ≤ 16 * C_L * Λy ^ 2 := by
    have hlogT3 : Real.log ((q : ℝ) * (T + 3)) ≤ 2 * Λy := by
      have h1' : (q : ℝ) * (T + 3) ≤ ((q : ℝ) * (y : ℝ)) ^ 2 := by nlinarith
      have h2' := Real.log_le_log (by positivity) h1'
      rwa [Real.log_pow, Nat.cast_ofNat] at h2'
    have h1logT : 1 + Real.log T ≤ 4 * Λy := by
      have hlogT_le : Real.log T ≤ Λy := Real.log_le_log hT_pos (by nlinarith)
      linarith
    have h1logT_nn : 0 ≤ 1 + Real.log T := by
      have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      linarith
    have hmul := mul_le_mul hlogT3 h1logT h1logT_nn (by positivity)
    nlinarith [hC_L.le]
  have hZ_re_ub : ∀ ρ ∈ Z, ρ.re ≤ 1 - η := by
    intro ρ hρ
    by_contra hgt
    push_neg at hgt
    exact hbox ρ hgt (hZ_mem ρ hρ).2.2.2 (hZ_mem ρ hρ).1
  -- Term A: Z_hi_low sum of 1/ρ
  have hTermA : ‖(Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum‖ ≤ 2 * C_L * (sy * Λy ^ 2) := by
    have h1 : ‖(Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum‖ ≤ (Z_hi_low.map fun _ => (2 : ℝ)).sum := by
      refine ((norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map])).trans ?_
      refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ => ?_
      have hre : (1 / 2 : ℝ) ≤ ρ.re := (Multiset.mem_filter.mp (Multiset.mem_filter.mp hρ).1).2
      have hnorm : (1 / 2 : ℝ) ≤ ‖ρ‖ :=
        hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm ρ))
      dsimp only [Function.comp_apply]
      rw [norm_div, norm_one]
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hnorm
      linarith
    have h2 : (Z_hi_low.map fun _ => (2 : ℝ)).sum = (Z_hi_low.card : ℝ) * 2 := by
      simp [Multiset.map_const', nsmul_eq_mul, mul_comm]
    have h3 : (Z_hi_low.card : ℝ) ≤ ((Z.filter fun ρ => |ρ.im| < 1).card : ℝ) := by
      have : Z_hi_low ≤ Z.filter (fun ρ => |ρ.im| < 1) := by
        rw [hZ_low_split]; exact Multiset.le_add_right _ _
      exact_mod_cast Multiset.card_le_card this
    have h4 : (2 * C_L) * Real.log ((q : ℝ) * 2) ≤ 2 * C_L * (sy * Λy ^ 2) := by
      have hΛ_le : Λy ≤ sy * Λy ^ 2 := by
        have hΛ2 : Λy ≤ Λy ^ 2 := by nlinarith only [hΛ_ge1]
        nlinarith only [hsy_ge1, hΛ2, hΛ_pos]
      nlinarith only [hC_L, hlog2q_le, hΛ_le]
    nlinarith
  -- Term B: Z_lo_low sum of (y^ρ - 1) / ρ
  have hTermB : ‖(Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum‖ ≤ C_L * (sy * Λy ^ 2) := by
    have h1 : ‖(Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum‖ ≤
        (Z_lo_low.map fun _ => sy * Real.log (y : ℝ)).sum := by
      refine ((norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map])).trans ?_
      refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ => ?_
      have hρlo := (Multiset.mem_filter.mp hρ).1
      have hρZ := (Multiset.mem_filter.mp hρlo).1
      have hre_lt : ρ.re < 1 / 2 := not_le.mp (Multiset.mem_filter.mp hρlo).2
      have hre_pos : 0 < ρ.re := (hZ_mem ρ hρZ).2.1
      have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre_pos; simp at hre_pos
      have hftc := norm_cpow_sub_one_div_le hy1r hρ0 hre_lt.le
      rwa [← hsy_rpow] at hftc
    have h2 : (Z_lo_low.map fun _ => sy * Real.log (y : ℝ)).sum = (Z_lo_low.card : ℝ) * (sy * Real.log (y : ℝ)) := by
      simp [Multiset.map_const', nsmul_eq_mul]
    have h3 : (Z_lo_low.card : ℝ) ≤ ((Z.filter fun ρ => |ρ.im| < 1).card : ℝ) := by
      have : Z_lo_low ≤ Z.filter (fun ρ => |ρ.im| < 1) := by
        rw [hZ_low_split]; exact Multiset.le_add_left _ _
      exact_mod_cast Multiset.card_le_card this
    have hlogy_nn : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg hy1r
    have h4 : (Z_lo_low.card : ℝ) * (sy * Real.log (y : ℝ)) ≤ (C_L * Λy) * (sy * Λy) := by
      apply mul_le_mul (h3.trans (hlow_card.trans (mul_le_mul_of_nonneg_left hlog2q_le hC_L.le)))
        (mul_le_mul_of_nonneg_left hlogy_le hsy_pos.le) (by positivity) (by positivity)
    linarith [h1, h2, h4, show (C_L * Λy) * (sy * Λy) = C_L * (sy * Λy ^ 2) by ring]
  -- Term C: Z_lo_high sum of y^ρ / ρ
  have hTermC : ‖(Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ ≤ 16 * C_L * (sy * Λy ^ 2) := by
    have h1 : ‖(Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ ≤
        sy * (Z_lo_high.map fun ρ => 1 / |ρ.im|).sum := by
      rw [← Multiset.sum_map_mul_left]
      refine ((norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map])).trans ?_
      refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ => ?_
      have hρlo := (Multiset.mem_filter.mp hρ).1
      have him1 : 1 ≤ |ρ.im| := not_lt.mp (Multiset.mem_filter.mp hρ).2
      have hre_lt : ρ.re < 1 / 2 := not_le.mp (Multiset.mem_filter.mp hρlo).2
      dsimp only [Function.comp_apply]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hyr : (y : ℝ) ^ ρ.re ≤ sy := by
        rw [hsy_rpow]; exact Real.rpow_le_rpow_of_exponent_le hy1r hre_lt.le
      have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      calc (y : ℝ) ^ ρ.re / ‖ρ‖ ≤ sy / |ρ.im| :=
            div_le_div₀ hsy_pos.le hyr (by linarith) hnorm
        _ = sy * (1 / |ρ.im|) := by ring
    have hsub_high : Z_lo_high ≤ Z.filter (fun ρ => 1 ≤ |ρ.im|) := by
      rw [Multiset.le_iff_count]
      intro ρ
      rw [Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      split_ifs <;> linarith [Nat.zero_le (Z.count ρ)]
    have hsum_le : (Z_lo_high.map fun ρ => 1 / |ρ.im|).sum ≤
        ((Z.filter fun ρ => 1 ≤ |ρ.im|).map fun ρ => 1 / |ρ.im|).sum := by
      obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := fun ρ : ℂ => 1 / |ρ.im|) hsub_high)
      have hD_nn : 0 ≤ D.sum := Multiset.sum_nonneg fun x hx => by
        have hx2 : x ∈ (Z.filter fun ρ => 1 ≤ |ρ.im|).map fun ρ => 1 / |ρ.im| := by
          rw [hD]; exact Multiset.mem_add.mpr (Or.inr hx)
        obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.mp hx2
        positivity
      rw [hD, Multiset.sum_add]; linarith
    have h2 : sy * (Z_lo_high.map fun ρ => 1 / |ρ.im|).sum ≤ sy * (16 * C_L * Λy ^ 2) :=
      mul_le_mul_of_nonneg_left ((hsum_le.trans hharm).trans hharm_prod) hsy_pos.le
    linarith [h1, h2]
  -- Term D: Z_hi_low sum of y^ρ / ρ
  have hTermD : ‖(Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ ≤ 2 * C_L * (yη * Λy ^ 2) := by
    have h1 : ‖(Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ ≤
        (Z_hi_low.map fun _ => 2 * yη).sum := by
      refine ((norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map])).trans ?_
      refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ => ?_
      have hρhi := (Multiset.mem_filter.mp hρ).1
      have hρZ := (Multiset.mem_filter.mp hρhi).1
      have hre : (1 / 2 : ℝ) ≤ ρ.re := (Multiset.mem_filter.mp hρhi).2
      have hnorm : (1 / 2 : ℝ) ≤ ‖ρ‖ :=
        hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm ρ))
      have hyr : (y : ℝ) ^ ρ.re ≤ yη :=
        Real.rpow_le_rpow_of_exponent_le hy1r (hZ_re_ub ρ hρZ)
      dsimp only [Function.comp_apply]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      calc (y : ℝ) ^ ρ.re / ‖ρ‖ ≤ yη / (1 / 2 : ℝ) :=
            div_le_div₀ hyη_pos.le hyr (by norm_num) hnorm
        _ = 2 * yη := by ring
    have h2 : (Z_hi_low.map fun _ => 2 * yη).sum = (Z_hi_low.card : ℝ) * (2 * yη) := by
      simp [Multiset.map_const', nsmul_eq_mul]
    have h3 : (Z_hi_low.card : ℝ) ≤ ((Z.filter fun ρ => |ρ.im| < 1).card : ℝ) := by
      have : Z_hi_low ≤ Z.filter (fun ρ => |ρ.im| < 1) := by
        rw [hZ_low_split]; exact Multiset.le_add_right _ _
      exact_mod_cast Multiset.card_le_card this
    have h4 : (Z_hi_low.card : ℝ) * (2 * yη) ≤ (C_L * Λy) * (2 * yη) :=
      mul_le_mul_of_nonneg_right
        (h3.trans (hlow_card.trans (mul_le_mul_of_nonneg_left hlog2q_le hC_L.le))) (by positivity)
    have hΛ2 : Λy ≤ Λy ^ 2 := by nlinarith
    have h5 : (C_L * Λy) * (2 * yη) ≤ 2 * C_L * (yη * Λy ^ 2) := by
      have : (C_L * Λy) * (2 * yη) = 2 * C_L * yη * Λy := by ring
      have : 2 * C_L * (yη * Λy ^ 2) = 2 * C_L * yη * Λy ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_left hΛ2 (show 0 ≤ 2 * C_L * yη by positivity)]
    linarith [h1, h2, h4, h5]
  -- Term E: Z_hi_high sum of y^ρ / ρ
  have hTermE : ‖(Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ ≤ 16 * C_L * (yη * Λy ^ 2) := by
    have h1 : ‖(Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ ≤
        yη * (Z_hi_high.map fun ρ => 1 / |ρ.im|).sum := by
      rw [← Multiset.sum_map_mul_left]
      refine ((norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map])).trans ?_
      refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ => ?_
      have hρhi := (Multiset.mem_filter.mp hρ).1
      have hρZ := (Multiset.mem_filter.mp hρhi).1
      have him1 : 1 ≤ |ρ.im| := not_lt.mp (Multiset.mem_filter.mp hρ).2
      dsimp only [Function.comp_apply]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hyr : (y : ℝ) ^ ρ.re ≤ yη :=
        Real.rpow_le_rpow_of_exponent_le hy1r (hZ_re_ub ρ hρZ)
      have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      calc (y : ℝ) ^ ρ.re / ‖ρ‖ ≤ yη / |ρ.im| :=
            div_le_div₀ hyη_pos.le hyr (by linarith) hnorm
        _ = yη * (1 / |ρ.im|) := by ring
    have hsub_high : Z_hi_high ≤ Z.filter (fun ρ => 1 ≤ |ρ.im|) := by
      rw [Multiset.le_iff_count]
      intro ρ
      rw [Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      split_ifs <;> linarith [Nat.zero_le (Z.count ρ)]
    have hsum_le : (Z_hi_high.map fun ρ => 1 / |ρ.im|).sum ≤
        ((Z.filter fun ρ => 1 ≤ |ρ.im|).map fun ρ => 1 / |ρ.im|).sum := by
      obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := fun ρ : ℂ => 1 / |ρ.im|) hsub_high)
      have hD_nn : 0 ≤ D.sum := Multiset.sum_nonneg fun x hx => by
        have hx2 : x ∈ (Z.filter fun ρ => 1 ≤ |ρ.im|).map fun ρ => 1 / |ρ.im| := by
          rw [hD]; exact Multiset.mem_add.mpr (Or.inr hx)
        obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.mp hx2
        positivity
      rw [hD, Multiset.sum_add]; linarith
    have h2 : yη * (Z_hi_high.map fun ρ => 1 / |ρ.im|).sum ≤ yη * (16 * C_L * Λy ^ 2) :=
      mul_le_mul_of_nonneg_left ((hsum_le.trans hharm).trans hharm_prod) hyη_pos.le
    linarith [h1, h2]
  have hS_tri : ‖S‖ ≤ ‖S + (Zsum - lowInv)‖ +
      ‖(Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ +
      ‖(Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ +
      ‖(Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum‖ +
      ‖(Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum‖ +
      ‖(Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ := by
    have hEq : S = (S + (Zsum - lowInv)) -
        (Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum -
        (Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum +
        (Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum -
        (Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum -
        (Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum := by
      rw [hZsum_decomp]; ring
    conv_lhs => rw [hEq]
    calc ‖(S + (Zsum - lowInv)) -
            (Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum -
            (Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum +
            (Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum -
            (Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum -
            (Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖
        ≤ ‖(S + (Zsum - lowInv)) -
            (Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum -
            (Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum +
            (Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum -
            (Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum‖ +
          ‖(Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ := norm_sub_le _ _
      _ ≤ ‖(S + (Zsum - lowInv)) -
            (Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum -
            (Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum +
            (Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum‖ +
          ‖(Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum‖ +
          ‖(Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖(S + (Zsum - lowInv)) -
            (Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum -
            (Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ +
          ‖(Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum‖ +
          ‖(Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum‖ +
          ‖(Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖(S + (Zsum - lowInv)) -
            (Z_hi_low.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ +
          ‖(Z_hi_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ +
          ‖(Z_hi_low.map fun ρ => (1 : ℂ) / ρ).sum‖ +
          ‖(Z_lo_low.map fun ρ => (((y : ℝ) : ℂ) ^ ρ - 1) / ρ).sum‖ +
          ‖(Z_lo_high.map fun ρ => ((y : ℝ) : ℂ) ^ ρ / ρ).sum‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by
          gcongr; exact norm_sub_le _ _
  have hsy_sq : sy * Λy ^ 2 ≤ yη * Λy ^ 2 := mul_le_mul_of_nonneg_right hsy_le_yη (sq_nonneg _)
  have hE1_nn : 0 ≤ (y : ℝ) * Λy ^ 2 / T := by positivity
  have hE2_nn : 0 ≤ yη * Λy ^ 2 := by positivity
  have h1_le : (100 + A_cs) * ((y : ℝ) * Λy ^ 2 / T) ≤ C * ((y : ℝ) * Λy ^ 2 / T) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [hA_ll.le, hC_L.le]) hE1_nn
  have h2_le : (100 + A_cs + A_ll + 19 * C_L) * (sy * Λy ^ 2) ≤
      (100 + A_cs + A_ll + 19 * C_L) * (yη * Λy ^ 2) :=
    mul_le_mul_of_nonneg_left hsy_sq (by positivity)
  have h3_le : (100 + A_cs + A_ll + 19 * C_L) * (yη * Λy ^ 2) +
      2 * C_L * (yη * Λy ^ 2) + 16 * C_L * (yη * Λy ^ 2) = C * (yη * Λy ^ 2) := by
    dsimp only [C]; ring
  linarith [hS_tri, hErr_base, hTermA, hTermB, hTermC, hTermD, hTermE, h1_le, h2_le, h3_le]

lemma poly_exp_small4 (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ U : ℝ, ∀ u ≥ U, u ^ 4 * Real.exp (-(κ * u)) ≤ ε := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  have h2 : Tendsto (fun u : ℝ => (κ * u) ^ 4 * Real.exp (-(κ * u))) atTop (𝓝 0) :=
    h.comp (tendsto_id.const_mul_atTop hκ)
  have hk : 0 < κ ^ 4 := by positivity
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε * κ ^ 4 by positivity))
  obtain ⟨U, hU⟩ := eventually_atTop.mp h3
  refine ⟨U, fun u hu => ?_⟩
  have h4 : (κ * u) ^ 4 * Real.exp (-(κ * u)) < ε * κ ^ 4 := hU u hu
  have h5 : κ ^ 4 * (u ^ 4 * Real.exp (-(κ * u))) < κ ^ 4 * ε := by
    rw [mul_pow] at h4
    linarith
  exact le_of_lt (lt_of_mul_lt_mul_left h5 hk.le)

set_option maxHeartbeats 800000 in
theorem explicit_formula_H3 :
    MajorArc227809.H3 := by
  obtain ⟨C, hC0, hEF⟩ := explicit_formula_zero_free
  intro c hc
  set κ : ℝ := min (1 / 2 : ℝ) (c / 3) with hκdef
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ ≤ c / 3 := min_le_right _ _
  refine ⟨1, κ / 4, by norm_num, by positivity, ?_⟩
  obtain ⟨U, hU⟩ := poly_exp_small4 (κ / 4) (1 / (8 * C)) (by positivity) (by positivity)
  set M : ℝ := max U 100 with hMdef
  have hM100 : 100 ≤ M := le_max_right _ _
  filter_upwards [eventually_ge_atTop (Real.exp (M ^ 2))] with Y hY
  intro q hNZ hq1 hqQ χ hprim hzf
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  have hlogY : M ^ 2 ≤ Real.log Y := by
    rw [← Real.log_exp (M ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hY
  have hlogY0 : 0 ≤ Real.log Y := le_trans (sq_nonneg _) hlogY
  set u : ℝ := Real.sqrt (Real.log Y) with hudef
  have hu2 : u ^ 2 = Real.log Y := Real.sq_sqrt hlogY0
  have huM : M ≤ u := (Real.le_sqrt (by linarith) hlogY0).mpr hlogY
  have hu100 : 100 ≤ u := le_trans hM100 huM
  have huU : U ≤ u := le_trans (le_max_left _ _) huM
  have hu0 : 0 < u := by linarith
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  set y : ℕ := ⌊Y⌋₊ with hydef
  have hY_big : 4 ≤ Y := by
    have h1 : (M ^ 2 : ℝ) + 1 ≤ Real.exp (M ^ 2) := Real.add_one_le_exp _
    nlinarith only [h1, hY, hM100]
  have hy_le_Y : (y : ℝ) ≤ Y := Nat.floor_le hY0.le
  have hY_sub1 : Y - 1 < (y : ℝ) := by linarith [Nat.lt_floor_add_one Y]
  have hy_ge_half : Y / 2 ≤ (y : ℝ) := by linarith
  have hy2 : 2 ≤ y := by
    have : (2 : ℝ) ≤ (y : ℝ) := by linarith
    exact_mod_cast this
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hlogy_lo : u ^ 2 / 2 ≤ Real.log (y : ℝ) := by
    have h1 : Real.log (Y / 2) ≤ Real.log (y : ℝ) := Real.log_le_log (by positivity) hy_ge_half
    rw [Real.log_div hY0.ne' (by norm_num), ← hu2] at h1
    nlinarith only [h1, hlog2, hu100]
  have hlogy_hi : Real.log (y : ℝ) ≤ u ^ 2 := by
    rw [hu2]
    exact Real.log_le_log hy0 hy_le_Y
  set Q : ℝ := Real.exp (1 * u) with hQdef
  have hQ1 : 1 ≤ Q := Real.one_le_exp (by positivity)
  set T : ℝ := Real.exp u with hTdef
  have hT0 : 0 < T := Real.exp_pos _
  have hTu : u + 1 ≤ T := Real.add_one_le_exp u
  have hT2 : 2 ≤ T := by linarith
  have hTy : T ≤ (y : ℝ) := by
    have h1 : u ≤ Real.log (y : ℝ) := by nlinarith only [hlogy_lo, hu100]
    calc T = Real.exp u := rfl
      _ ≤ Real.exp (Real.log (y : ℝ)) := Real.exp_le_exp.mpr h1
      _ = (y : ℝ) := Real.exp_log hy0
  have hlogT2 : Real.log (T + 2) ≤ 1 + u := by
    have h1 : Real.log (T + 2) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne', hTdef, Real.log_exp] at h1
    linarith
  have hlogQT : Real.log (Q * (T + 2)) ≤ 3 * u := by
    rw [Real.log_mul (by positivity) (by linarith), hQdef, Real.log_exp]
    linarith
  have hlogQT0 : 0 < Real.log (Q * (T + 2)) := by
    apply Real.log_pos
    have := mul_le_mul hQ1 (show (4 : ℝ) ≤ T + 2 by linarith) (by norm_num) (by linarith)
    linarith
  set η : ℝ := min (1 / 2 : ℝ) (c / Real.log (Q * (T + 2))) with hηdef
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ c / Real.log (Q * (T + 2)) := min_le_right _ _
  have hκη : κ / u ≤ η := by
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hu0]; nlinarith only [hκ1, hu100]
    · rw [div_le_div_iff₀ hu0 hlogQT0]
      calc κ * Real.log (Q * (T + 2)) ≤ κ * (3 * u) :=
            mul_le_mul_of_nonneg_left hlogQT hκ.le
        _ ≤ (c / 3) * (3 * u) := mul_le_mul_of_nonneg_right hκ2 (by positivity)
        _ = c * u := by ring
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hκ hu0) hκη
  have hbox : ∀ s : ℂ, 1 - η < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0 := by
    intro s hs hsT
    apply hzf s
    have hpos : 0 < Real.log (Q * (|s.im| + 2)) := by
      apply Real.log_pos
      have := mul_le_mul hQ1 (show (2 : ℝ) ≤ |s.im| + 2 by linarith [abs_nonneg s.im])
        (by norm_num) (by linarith)
      linarith
    have hle : Real.log (Q * (|s.im| + 2)) ≤ Real.log (Q * (T + 2)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h1 : c / Real.log (Q * (T + 2)) ≤ c / Real.log (Q * (|s.im| + 2)) :=
      div_le_div_of_nonneg_left hc.le hpos hle
    linarith only [hs, hη2, h1]
  have hq2 : 2 ≤ q := by omega
  have hmain := hEF y q hy2 hq2 η T hη0 hη1 hT2 hTy χ hprim hbox
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlogq : Real.log (q : ℝ) ≤ u := by
    have h1 : Real.log (q : ℝ) ≤ Real.log Q := Real.log_le_log hq0 hqQ
    rw [hQdef, Real.log_exp] at h1
    linarith
  set L : ℝ := Real.log ((q : ℝ) * (y : ℝ)) with hLdef
  have hL0 : 0 ≤ L := by
    apply Real.log_nonneg
    have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hy2r : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
    nlinarith only [hq2r, hy2r]
  have hL : L ≤ 2 * u ^ 2 := by
    rw [hLdef, Real.log_mul hq0.ne' hy0.ne']
    nlinarith only [hlogq, hlogy_hi, hu100]
  have hL2 : L ^ 2 ≤ 4 * u ^ 4 := by
    have h1 := pow_le_pow_left₀ hL0 hL 2
    have h2 : (2 * u ^ 2) ^ 2 = 4 * u ^ 4 := by ring
    linarith only [h1, h2]
  set E : ℝ := Real.exp (-(κ / 4 * u)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hEE : Real.exp (-(κ * u / 2)) = E * E := by
    rw [hEdef, ← Real.exp_add]; congr 1; ring
  have hrp : (y : ℝ) ^ (1 - η) ≤ Y * (E * E) := by
    rw [Real.rpow_sub hy0, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hy0.le,
      Real.rpow_def_of_pos hy0, ← hEE]
    calc (y : ℝ) * Real.exp (Real.log (y : ℝ) * -η)
        ≤ Y * Real.exp (Real.log (y : ℝ) * -η) :=
          mul_le_mul_of_nonneg_right hy_le_Y (Real.exp_pos _).le
      _ ≤ Y * Real.exp (-(κ * u / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hY0.le
          apply Real.exp_le_exp.mpr
          have h1 : κ / u * (u ^ 2 / 2) ≤ η * Real.log (y : ℝ) :=
            mul_le_mul hκη hlogy_lo (by positivity) hη0.le
          have h2 : κ / u * (u ^ 2 / 2) = κ * u / 2 := by field_simp
          have h3 : Real.log (y : ℝ) * -η = -(η * Real.log (y : ℝ)) := by ring
          linarith only [h1, h2, h3]
  have hTinv : (y : ℝ) / T ≤ Y * (E * E) := by
    have h1 : 1 / T ≤ E * E := by
      rw [div_le_iff₀ hT0, ← hEE, hTdef, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith only [hκ1, hu0]
    calc (y : ℝ) / T = (y : ℝ) * (1 / T) := by ring
      _ ≤ Y * (E * E) := mul_le_mul hy_le_Y h1 (by positivity) hY0.le
  have hsmall : u ^ 4 * E ≤ 1 / (8 * C) := by
    have := hU u huU
    rwa [hEdef]
  have hbound : C * ((y : ℝ) ^ (1 - η) * L ^ 2 + (y : ℝ) * L ^ 2 / T) ≤ Y * E := by
    have t1 : (y : ℝ) ^ (1 - η) * L ^ 2 ≤ Y * (E * E) * (4 * u ^ 4) :=
      mul_le_mul hrp hL2 (sq_nonneg _) (by positivity)
    have t2 : (y : ℝ) * L ^ 2 / T ≤ Y * (E * E) * (4 * u ^ 4) := by
      have : (y : ℝ) * L ^ 2 / T = (y : ℝ) / T * L ^ 2 := by ring
      rw [this]
      exact mul_le_mul hTinv hL2 (sq_nonneg _) (by positivity)
    calc C * ((y : ℝ) ^ (1 - η) * L ^ 2 + (y : ℝ) * L ^ 2 / T)
        ≤ C * (Y * (E * E) * (4 * u ^ 4) + Y * (E * E) * (4 * u ^ 4)) :=
          mul_le_mul_of_nonneg_left (add_le_add t1 t2) hC0.le
      _ = Y * E * (8 * C) * (u ^ 4 * E) := by ring
      _ ≤ Y * E * (8 * C) * (1 / (8 * C)) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = Y * E := by field_simp
  have hEeq : Real.exp (-(κ / 4) * Real.sqrt (Real.log Y)) = E := by
    rw [hEdef, ← hudef]; congr 1; ring
  rw [hEeq]
  exact hmain.trans hbound

end FinalAssembly

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3

theorem MajorArc227809.explicit_formula :
    MajorArc227809.H3 :=
  OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3.FinalAssembly.explicit_formula_H3

end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H2.lean (via LTS Wiki)

-- Credit: @bigdegenenergy
-- Effective prime number theorem for Chebyshev psi adapted from @nil-commits, Arithmetica4
-- (commit 023f6441c22a9ca0db1670e351e8ac44f00555ea, Apache-2.0).
noncomputable section

open Complex DirichletCharacter Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect

theorem LSeries_vonMangoldt_eq_neg_deriv_zeta_div {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

theorem LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs, deriv_LFunction_eq_deriv_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs

def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n

theorem chebyshevPsi_nonneg (x : ℝ) : 0 ≤ chebyshevPsi x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

end RHDirect

end


noncomputable section

open Complex DirichletCharacter Finset RHDirect

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect.Stage2DirichletAP

theorem isUnit_zmod_of_coprime {q a : ℕ} (hcop : Nat.Coprime a q) :
    IsUnit (a : ZMod q) :=
  (ZMod.isUnit_iff_coprime a q).mpr hcop

theorem principal_char_apply_nat {q : ℕ} (n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) = if Nat.Coprime n q then 1 else 0 := by
  by_cases hcop : Nat.Coprime n q
  · simp [hcop, MulChar.one_apply (isUnit_zmod_of_coprime hcop)]
  · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
    simp [hcop, MulChar.map_nonunit _ hnu]

end RHDirect.Stage2DirichletAP

end


noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage3RealAnalyticLandau

theorem dirSeriesSummable_iff_real {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : ∀ n, 0 ≤ a n) (s : ℂ) :
    LSeriesSummable (fun n => (a n : ℂ)) s ↔ Summable (fun n : ℕ => a n * (n : ℝ) ^ (-s.re)) := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine summable_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero, ha0]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_of_nonneg (ha n),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Real.rpow_neg hpos.le,
      div_eq_mul_inv]

def stepSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem stepSum_const_on_Ico (a : ℕ → ℂ) (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    stepSum a t = stepSum a (k : ℝ) := by
  unfold stepSum
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr
    ⟨ht1, by exact_mod_cast ht2⟩
  rw [hfl, Nat.floor_natCast]

theorem measurable_stepSum (a : ℕ → ℂ) : Measurable (stepSum a) := by
  have h : stepSum a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ Nat.floor := rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor

private lemma intervalIntegral_stepSum_unit (a : ℕ → ℂ) (k : ℕ) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), stepSum a t * φ' t =
      stepSum a (k : ℝ) * (φ ((k + 1 : ℕ) : ℝ) - φ (k : ℝ)) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      stepSum a t * φ' t = stepSum a (k : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
    rw [stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]

private lemma intervalIntegrable_stepSum_mul_unit (a : ℕ → ℂ) (k : ℕ) {φ' : ℝ → ℂ}
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t => stepSum a t * φ' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hconst : IntervalIntegrable (fun t => stepSum a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine hconst.congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with t hne ht
  rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
  exact (congrArg (· * φ' t) (stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne))).symm

theorem abel_summation_general (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * φ (n : ℝ) =
      stepSum a x * φ x - ∫ t in (1 : ℝ)..x, stepSum a t * φ' t := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  
  have hint_nat : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x →
      IntervalIntegrable (fun t => stepSum a t * φ' t) volume (1 : ℝ) (N : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, a n * φ (n : ℝ) =
        stepSum a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * φ' t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      simp [stepSum]
    | succ m hm ih =>
      intro hm1
      have hm_le : (m : ℝ) ≤ x := le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m, heq_m⟩ := ih hm_le
      have hsub_u : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro t ht
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        exact ⟨le_trans hm1R ht.1, le_trans ht.2 hm1⟩
      have hint_step := intervalIntegrable_stepSum_mul_unit a m (hc.mono hsub_u)
      have hval_step := intervalIntegral_stepSum_unit a m (fun t ht => hd t (hsub_u ht))
        (hc.mono hsub_u)
      refine ⟨hint_m.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, hval_step]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep_succ : stepSum a ((m + 1 : ℕ) : ℝ) = stepSum a (m : ℝ) + a (m + 1) := by
        unfold stepSum
        rw [Nat.floor_natCast, Nat.floor_natCast, hIcc, Finset.sum_insert hnot]
        ring
      rw [hIcc, Finset.sum_insert hnot, heq_m, hstep_succ]
      ring
  obtain ⟨hint_N, heq_N⟩ := hint_nat ⌊x⌋₊ hN1 hfl_le
  
  have hsub_tail : Set.uIcc (⌊x⌋₊ : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hfl_le]
    intro t ht
    exact ⟨le_trans (Nat.one_le_cast.mpr hN1) ht.1, ht.2⟩
  have htail_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (⌊x⌋₊ : ℝ) x →
      stepSum a t * φ' t = stepSum a (⌊x⌋₊ : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hfl_le, Set.mem_Ioc] at ht
    have hlt : t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact Nat.lt_floor_add_one x)
    rw [stepSum_const_on_Ico a ⌊x⌋₊ ht.1.le hlt]
  have hint_tail : IntervalIntegrable (fun t => stepSum a t * φ' t) volume (⌊x⌋₊ : ℝ) x := by
    refine ((hc.mono hsub_tail).intervalIntegrable.const_mul (stepSum a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [htail_ae] with t ht hmem using (ht hmem).symm
  have hval_tail : ∫ t in (⌊x⌋₊ : ℝ)..x, stepSum a t * φ' t =
      stepSum a (⌊x⌋₊ : ℝ) * (φ x - φ (⌊x⌋₊ : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae htail_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub_tail ht))
        (hc.mono hsub_tail).intervalIntegrable]
  have hstep_x : stepSum a x = stepSum a (⌊x⌋₊ : ℝ) := by
    unfold stepSum; rw [Nat.floor_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N hint_tail, hval_tail, heq_N,
    hstep_x]
  ring

theorem abel_summation_dirichlet (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (n : ℂ) ^ (-s) =
      stepSum a x * (x : ℂ) ^ (-s) + s * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
    have h1 : HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)))
        (cexp ((Real.log t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t := by
      exact (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hcp : cexp ((Real.log t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hcp, Complex.cpow_sub _ _ htC, Complex.cpow_one]
    push_cast; field_simp
  have hc : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    refine continuousOn_const.mul ?_
    have hcont_exp : ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ) * (-s - 1))) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans_le ht.1).ne'
    refine hcont_exp.congr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log ht0.le]
  have hab := abel_summation_general a hx hd hc
  have hcast : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((n : ℝ) : ℂ) ^ (-s) = a n * (n : ℂ) ^ (-s) := by
    intro n _; push_cast; rfl
  rw [Finset.sum_congr rfl hcast] at hab
  rw [hab]
  have hint : ∫ t in (1 : ℝ)..x, stepSum a t * ((-s) * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint]
  ring

theorem integrableOn_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_ ?_
  · have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) :=
      Complex.measurable_ofReal.pow_const (-s - 1)
    exact (hE.mul hpow).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖E t‖ * t ^ (-s.re - 1)
        ≤ (C * t ^ θ) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ θ * t ^ (-s.re - 1)) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

theorem hasDerivAt_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set δ : ℝ := (s.re - θ) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0 : 0 < e := by linarith
  have hre : ∀ z ∈ Metric.ball s δ, θ + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have hmeasF : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => E t * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (hE.mul (Complex.measurable_ofReal.pow_const (-z - 1))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((Complex.measurable_ofReal.comp Real.measurable_log).neg).mul
      (Complex.measurable_ofReal.pow_const (-s - 1)))).aestronglyMeasurable
  have hint := integrableOn_mellin_of_rpow_bound hE hbd hs
  have hdom_int : Integrable (fun t : ℝ => C * e⁻¹ * t ^ (-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => E t * (t : ℂ) ^ (-z - 1))
    (F' := fun z t => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall hmeasF) hint hmeasF' ?_ hdom_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re := hre z hz
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre_z : (-z - 1).re = -z.re - 1 := by simp
    rw [hre_z]
    have hz_pow : t ^ (-z.re - 1) ≤ t ^ (-(θ + δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hcomb : t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1)) = t ^ (-1 - δ / 2) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; linarith
    calc ‖E t‖ * (Real.log t * t ^ (-z.re - 1))
        ≤ (C * t ^ θ) * ((e⁻¹ * t ^ e) * t ^ (-(θ + δ) - 1)) := by
          refine mul_le_mul (hbd t ht1.le) ?_ (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul hlog hz_pow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * e⁻¹ * (t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1))) := by ring
      _ = C * e⁻¹ * t ^ (-1 - δ / 2) := by rw [hcomb]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun w : ℂ => E t * (t : ℂ) ^ (-w - 1)) =
        fun w : ℂ => E t * cexp ((Real.log t : ℂ) * (-w - 1)) := by
      funext w
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (-w - 1)) (-(Real.log t : ℂ)) z := by
      have h0 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (Real.log t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    ring

theorem analyticOnNhd_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => 1 + s * ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | θ < s.re} := by
  have hopen : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
  have hd := hasDerivAt_mellin_of_rpow_bound hE hC hbd hs
  exact (differentiableAt_const (1 : ℂ)).add
    (differentiableAt_id.mul hd.differentiableAt) |>.differentiableWithinAt

theorem LSeries_eq_mul_mellin_stepSum {a : ℕ → ℂ} {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1) := by
  
  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
  
  have hBdry : Tendsto (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (-(s.re - θ)))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN, neg_re]
    calc ‖stepSum a (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ (C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (Real.rpow_nonneg hN0.le _)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-s.re)) := by ring
      _ = C * (N : ℝ) ^ (-(s.re - θ)) := by
          rw [← Real.rpow_add hN0]; congr 2; ring
  
  have hint := integrableOn_mellin_of_rpow_bound (measurable_stepSum a) hbd hs
  have hInt : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRHS : Tendsto (fun N : ℕ =>
      stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (0 + s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := abel_summation_dirichlet a (Nat.one_le_cast.mpr hN) s
    simpa [Nat.floor_natCast] using h
  simpa using tendsto_nhds_unique (hLHS.congr' hEq) hRHS

theorem LSeries_sub_pole_eq_mellin_error {a : ℕ → ℂ} {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t) {s : ℂ} (hs : 1 < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s - 1 / (s - 1) =
      1 + s * ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) := by
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ha_pow : (-s).re < -1 := by simp; linarith
  have hlin_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_cpow_of_lt ha_pow zero_lt_one).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    dsimp only
    rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
  have hlin_val : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := fun t ht => by
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      dsimp only
      rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_cpow_of_lt ha_pow zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    have h1s : -s + 1 = -(s - 1) := by ring
    rw [h1s]; field_simp
  have hstep_int : IntegrableOn (fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_mellin_of_rpow_bound (measurable_stepSum a)
      (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs
  have hL := LSeries_eq_mul_mellin_stepSum
    (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs hsum
  have hsub_eq : ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) =
      (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) - 1 / (s - 1) := by
    have hpt : (fun t : ℝ => (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1)) =
        fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1) - (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      funext t; ring
    rw [hpt, integral_sub hstep_int hlin_int, hlin_val]
  rw [hL, hsub_eq]
  field_simp
  ring

theorem chebyshevPsi_eq_mathlib_psi (x : ℝ) :
    chebyshevPsi x = Chebyshev.psi x := by
  unfold chebyshevPsi Chebyshev.psi
  have hset : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ioc 0 ⌊x⌋₊)]
  simp

theorem chebyshevPsi_le_six_mul {t : ℝ} (ht : 1 ≤ t) :
    chebyshevPsi t ≤ 6 * t := by
  rw [chebyshevPsi_eq_mathlib_psi]
  have h := Chebyshev.psi_le ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hl4 : Real.log 4 ≤ 1.4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log t ≤ 2 * Real.sqrt t := by
    have h1 := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h1
    linarith
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have h2 : 2 * Real.sqrt t * Real.log t ≤ 4 * t := by
    calc 2 * Real.sqrt t * Real.log t
        ≤ 2 * Real.sqrt t * (2 * Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * (Real.sqrt t * Real.sqrt t) := by ring
      _ = 4 * t := by rw [hsq]
  nlinarith

end RHDirect.Stage3RealAnalyticLandau

end


noncomputable section

open Complex DirichletCharacter Finset RHDirect

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect.Stage3ZeroFreeRegion

def negLogDerivZeta (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s

def negLogDerivL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s

theorem three_four_one_complex_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.normSq_apply] at h1
    linarith
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  rw [hsq]
  nlinarith [sq_nonneg (1 + z.re)]

theorem negLogDerivZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    negLogDerivZeta s = LSeries (fun n => (Λ n : ℂ)) s :=
  (RHDirect.LSeries_vonMangoldt_eq_neg_deriv_zeta_div hs).symm

theorem negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    negLogDerivL χ s = LSeries (fun n => χ n * (Λ n : ℂ)) s :=
  (RHDirect.LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div χ hs).symm

private lemma LSeries_term_add_I_mul (f : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => f m * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_add _ _ hnC, Complex.cpow_neg]
    ring

theorem three_four_one_negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
      4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
      negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ)) =
    LSeries (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs0,
      negLogDerivL_eq_LSeries χ hs1,
      negLogDerivL_eq_LSeries (χ ^ 2) hs2]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs1
  have hsum2 : LSeriesSummable (fun n => (χ ^ 2) n * (Λ n : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) :=
    (χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n :=
    fun n => LSeries_term_add_I_mul _ σ t n
  have hterm2 : ∀ n, LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsum1' : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum1.congr hterm1
  have hsum2' : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum2.congr hterm2
  unfold LSeries
  rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1'.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1'.mul_left 4)).tsum_add hsum2']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    ring

private lemma real_tsum_nonneg_of_complex {f : ℕ → ℂ} (hf : Summable f)
    (hre : ∀ n, 0 ≤ (f n).re) : 0 ≤ (∑' n, f n).re := by
  have hsum_re : Summable (fun n => (f n).re) := Complex.reCLM.summable hf
  have heq : (∑' n, f n).re = ∑' n, (f n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hf
  rw [heq]
  exact tsum_nonneg hre

private lemma norm_cpow_neg_I_mul_nat {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Complex.norm_natCast_cpow_of_pos hn]
  have hre : (-(I * (t : ℂ))).re = 0 := by simp
  rw [hre, Real.rpow_zero]

theorem three_four_one_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hre_comb :
      3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
          4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
          (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
          4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
          negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
    simp
  rw [hre_comb, three_four_one_negLogDerivL_eq_LSeries χ hσ t]
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr (fun n => LSeries_term_add_I_mul _ σ t n)
  have hsum2 : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) := by
    refine ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).congr fun n => ?_
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsumm : Summable (LSeries.term (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ)) := by
    refine (((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      ring
  refine real_tsum_nonneg_of_complex hsumm fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    rw [hcpow, div_eq_mul_inv, ← Complex.ofReal_inv]
    have hcoeff :
        ((Λ n : ℂ) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
          ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)).re =
        (Λ n * ((n : ℝ) ^ σ)⁻¹) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
      have hreorder :
          (Λ n : ℂ) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
            ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) =
          (((Λ n * ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
        push_cast; ring
      rw [hreorder, Complex.re_ofReal_mul]
    rw [hcoeff]
    refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg hnR.le σ))) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · set z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_sq : (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        have hpow2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = ((n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 := by
          rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
          congr 1; ring
        rw [sq, MulChar.mul_apply, hpow2]
        dsimp only [z]
        ring
      have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hu
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [norm_mul, norm_cpow_neg_I_mul_nat hn t, mul_one]
        exact χ.norm_le_one _
      have hre_z :
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re =
          3 + 4 * z.re + (z ^ 2).re := by
        rw [h1, hz_sq]
        have h4 : 4 * χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ))) = 4 * z := by
          dsimp only [z]; ring
        rw [h4]
        simp
      rw [hre_z]
      exact three_four_one_complex_nonneg hz_norm
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
      simp

theorem negLogDerivL_one_re_le_negLogDerivZeta_re {q : ℕ} [NeZero q] {σ : ℝ} (hσ : 1 < σ) :
    (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re ≤ (negLogDerivZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs, negLogDerivZeta_eq_LSeries hs]
  have hsum1 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs
  have hsumZ : LSeriesSummable (fun n => (Λ n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hdiff : 0 ≤ (LSeries (fun n => (Λ n : ℂ)) (σ : ℂ) -
      LSeries (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ)).re := by
    unfold LSeries
    rw [← Summable.tsum_sub hsumZ hsum1]
    refine real_tsum_nonneg_of_complex (Summable.sub hsumZ hsum1) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn.ne', ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
      rw [hcpow]
      by_cases hu : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply hu, one_mul, sub_self, Complex.zero_re]
      · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, sub_zero, ← Complex.ofReal_div,
          Complex.ofReal_re]
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)
  simpa [Complex.sub_re] using hdiff

theorem three_four_one_zeta_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h1 := three_four_one_negLogDerivL_re_nonneg χ hσ t
  have h2 := negLogDerivL_one_re_le_negLogDerivZeta_re (q := q) hσ
  linarith

theorem three_four_one_zeta_re_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivZeta ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := three_four_one_zeta_negLogDerivL_re_nonneg (1 : DirichletCharacter ℂ 1) hσ t
  have hL : ∀ s : ℂ, negLogDerivL (1 : DirichletCharacter ℂ 1) s = negLogDerivZeta s := fun s => by
    unfold negLogDerivL negLogDerivZeta
    rw [DirichletCharacter.LFunction_modOne_eq]
  rw [one_pow, hL, hL] at h
  exact h

end RHDirect.Stage3ZeroFreeRegion

end


noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage4ExplicitFormula

theorem integral_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ = Real.pi / c := by
  have h1 : (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) =
      fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ := by
    funext t
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc.ne', hc2]
  rw [h1, integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) c⁻¹,
    integral_univ_inv_one_add_sq]
  simp only [inv_inv, smul_eq_mul, abs_of_pos hc]
  field_simp [hc.ne']

theorem integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) := by
  have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 : Integrable (fun t : ℝ => (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    h1.comp_mul_left' (inv_ne_zero hc.ne')
  refine (h2.const_mul (c ^ 2)⁻¹).congr (Eventually.of_forall fun t => ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc.ne', hc2]

def cesaro1Integrand (y c t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) /
    (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))

def perronKernel1Full (y c : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, cesaro1Integrand y c t

private lemma norm_sq_vertical_eq (c t : ℝ) :
    ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private lemma norm_cesaro1Integrand_le_inv_sq_add_sq {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (t : ℝ) :
    ‖cesaro1Integrand y c t‖ ≤ y ^ c * (c ^ 2 + t ^ 2)⁻¹ := by
  unfold cesaro1Integrand
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
  rw [hre]
  have hle : ‖(c : ℂ) + I * (t : ℂ)‖ ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    have hsq : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 ≤ ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 := by
      have h1 : ‖(c : ℂ) + I * (t : ℂ)‖ ^ 2 = c ^ 2 + t ^ 2 := norm_sq_vertical_eq c t
      have h2 : ‖(c : ℂ) + 1 + I * (t : ℂ)‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        have : (c : ℂ) + 1 + I * (t : ℂ) = ((c + 1 : ℝ) : ℂ) + I * (t : ℂ) := by push_cast; ring
        rw [this, norm_sq_vertical_eq]
      nlinarith
    nlinarith [norm_nonneg ((c : ℂ) + I * (t : ℂ)), norm_nonneg ((c : ℂ) + 1 + I * (t : ℂ))]
  have hden_pos : 0 < c ^ 2 + t ^ 2 := by positivity
  have hprod : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ := by
    calc c ^ 2 + t ^ 2 = ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + I * (t : ℂ)‖ := by
          rw [← sq, norm_sq_vertical_eq]
      _ ≤ ‖(c : ℂ) + I * (t : ℂ)‖ * ‖(c : ℂ) + 1 + I * (t : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) hden_pos hprod

theorem continuous_cesaro1Integrand {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Continuous (cesaro1Integrand y c) := by
  unfold cesaro1Integrand
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpow : Continuous (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) := by
    have hEq : (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) =
        fun t : ℝ => cexp (Complex.log (y : ℂ) * ((c : ℂ) + I * (t : ℂ))) :=
      funext fun t => Complex.cpow_def_of_ne_zero hyC _
    rw [hEq]; fun_prop
  refine hpow.div (by fun_prop) fun t => mul_ne_zero ?_ ?_
  · intro h
    have := congrArg Complex.re h
    simp at this; linarith
  · intro h
    have := congrArg Complex.re h
    simp at this; linarith

theorem integrable_cesaro1Integrand {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (cesaro1Integrand y c) :=
  ((integrable_inv_sq_add_sq hc).const_mul (y ^ c)).mono'
    (continuous_cesaro1Integrand hy hc).aestronglyMeasurable
    (Eventually.of_forall (norm_cesaro1Integrand_le_inv_sq_add_sq hy hc))

set_option maxHeartbeats 2000000 in
theorem perronKernel1Full_eq_max {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    perronKernel1Full y c = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
  
  let h : ℝ → ℂ := fun u =>
    ((Real.exp (-c * max u 0) - Real.exp (-(c + 1) * max u 0) : ℝ) : ℂ)
  have hh_cont : Continuous h := by
    dsimp only [h]; fun_prop
  have hh_le_zero : ∀ u ≤ (0 : ℝ), h u = 0 := by
    intro u hu
    simp [h, max_eq_right hu]
  have hh_pos : ∀ u : ℝ, 0 < u →
      h u = cexp (-(c : ℂ) * (u : ℂ)) - cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ)) := by
    intro u hu
    simp only [h, max_eq_left hu.le, Complex.ofReal_sub, Complex.ofReal_exp]
    push_cast
    rfl
  have hh_int : Integrable h := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
        (fun u hu => (hh_le_zero u hu).symm) measurableSet_Iic
    · have hi1 : IntegrableOn (fun u : ℝ => cexp (-(c : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp [hc]) 0
      have hi2 : IntegrableOn (fun u : ℝ => cexp (-((c + 1 : ℝ) : ℂ) * (u : ℂ))) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
      exact (hi1.sub hi2).congr_fun (fun u hu => (hh_pos u hu).symm) measurableSet_Ioi
  
  have hf_eq : ∀ ξ : ℝ, FourierTransform.fourier h ξ =
      1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
           ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := by
    intro ξ
    rw [Real.fourier_eq']
    have hsplit : ∫ u : ℝ, cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u =
        (∫ u in Iic (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) +
        (∫ u in Ioi (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
      have hint_all : Integrable (fun u : ℝ =>
          cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u) := by
        refine hh_int.norm.mono' ?_ (Eventually.of_forall fun u => ?_)
        · exact ((by fun_prop : Continuous fun u : ℝ =>
            cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I)).smul hh_cont).aestronglyMeasurable
        · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    rw [hsplit]
    have hleft : ∫ u in Iic (0 : ℝ), cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      rw [hh_le_zero u hu, smul_zero]
    rw [hleft, zero_add]
    set a₁ : ℂ := -((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    set a₂ : ℂ := -((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))
    have ha₁ : a₁.re < 0 := by simp [a₁, hc]
    have ha₂ : a₂.re < 0 := by simp [a₂]; linarith
    have hcongr : Set.EqOn
        (fun u : ℝ => cexp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * I) • h u)
        (fun u : ℝ => cexp (a₁ * (u : ℂ)) - cexp (a₂ * (u : ℂ))) (Ioi 0) := by
      intro u hu
      dsimp only
      rw [smul_eq_mul, hh_pos u hu, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have hinner : inner ℝ u ξ = u * ξ := by simp [mul_comm]
      rw [hinner]
      congr 1
      · congr 1; dsimp only [a₁]; push_cast; ring
      · congr 1; dsimp only [a₂]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (integrableOn_exp_mul_complex_Ioi ha₁ 0) (integrableOn_exp_mul_complex_Ioi ha₂ 0),
      integral_exp_mul_complex_Ioi ha₁ 0, integral_exp_mul_complex_Ioi ha₂ 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hne₁ : (c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hne₂ : (c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    dsimp only [a₁, a₂]
    field_simp [hne₁, hne₂]
    ring
  
  have hfh_int : Integrable (FourierTransform.fourier h) := by
    have hfun : FourierTransform.fourier h = fun ξ : ℝ =>
        1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
             ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := funext hf_eq
    rw [hfun]
    have hdom : Integrable (fun ξ : ℝ => (c ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
      (integrable_inv_sq_add_sq hc).comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    refine hdom.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have hcont : Continuous (fun ξ : ℝ =>
          1 / (((c : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
               ((c : ℂ) + 1 + I * ((2 * Real.pi * ξ : ℝ) : ℂ)))) := by
        refine continuous_const.div (by fun_prop) fun ξ => mul_ne_zero ?_ ?_
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      exact hcont.aestronglyMeasurable
    · have h0 := norm_cesaro1Integrand_le_inv_sq_add_sq one_pos hc (2 * Real.pi * ξ)
      simpa [cesaro1Integrand, Complex.one_cpow] using h0
  
  have hinv := hh_int.fourierInv_fourier_eq hfh_int (hh_cont.continuousAt (x := Real.log y))
  rw [Real.fourierInv_eq'] at hinv
  have hsub : ∫ ξ : ℝ, cexp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) •
      FourierTransform.fourier h ξ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
    have hrew : (fun ξ : ℝ =>
        cexp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) •
          FourierTransform.fourier h ξ) =
        fun ξ : ℝ => (fun t : ℝ => cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
          (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi * ξ) := by
      funext ξ
      rw [hf_eq ξ, smul_eq_mul, mul_one_div]
      have hinner : inner ℝ ξ (Real.log y) = Real.log y * ξ := rfl
      rw [hinner]
      congr 2
      push_cast; ring
    rw [hrew]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun t : ℝ => cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) (2 * Real.pi)
    rw [hcomp]
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [abs_of_pos (inv_pos.mpr h2pi), Complex.real_smul, Complex.ofReal_inv]
  rw [hsub] at hinv
  
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hmul := congrArg ((y : ℂ) ^ (c : ℂ) * ·) hinv
  have hLHS : (y : ℂ) ^ (c : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, cexp (I * (t : ℂ) * (Real.log y : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) =
      perronKernel1Full y c := by
    unfold perronKernel1Full
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    unfold cesaro1Integrand
    rw [mul_div_assoc', Complex.cpow_def_of_ne_zero hyC, Complex.cpow_def_of_ne_zero hyC,
      ← Complex.ofReal_log hy.le, ← Complex.exp_add]
    congr 2; ring
  have hRHS : (y : ℂ) ^ (c : ℂ) * h (Real.log y) = ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hy.le]
    by_cases hy1 : 1 ≤ y
    · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hmax : max (1 - 1 / y) 0 = 1 - 1 / y := by
        rw [max_eq_left]
        have : 1 / y ≤ 1 := (div_le_one hy).mpr hy1
        linarith
      rw [hmax]
      dsimp only [h]
      rw [max_eq_left hlog_nn, ← Complex.ofReal_mul]
      congr 1
      have h1 : y ^ c * Real.exp (-c * Real.log y) = 1 := by
        rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
        have : Real.log y * c + -c * Real.log y = 0 := by ring
        rw [this, Real.exp_zero]
      have h2 : y ^ c * Real.exp (-(c + 1) * Real.log y) = 1 / y := by
        rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
        have : Real.log y * c + -(c + 1) * Real.log y = -Real.log y := by ring
        rw [this, Real.exp_neg, Real.exp_log hy, one_div]
      rw [mul_sub, h1, h2]
    · push Not at hy1
      have hlog_np : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1.le
      have hmax : max (1 - 1 / y) 0 = 0 := by
        rw [max_eq_right]
        have : 1 ≤ 1 / y := (one_le_div hy).mpr hy1.le
        linarith
      rw [hmax, hh_le_zero (Real.log y) hlog_np, mul_zero, Complex.ofReal_zero]
  rw [hLHS, hRHS] at hmul
  exact hmul

private lemma integral_diff_Icc_tail {f : ℝ → ℂ} (hf : Integrable f) {T : ℝ} (hT : 0 < T) :
    (∫ t in (-T)..T, f t) - (∫ t : ℝ, f t) =
      -((∫ t in Iic (-T), f t) + (∫ t in Ioi T, f t)) := by
  have h1 : (∫ t in Iic (-T), f t) + (∫ t in Ioc (-T) T, f t) = ∫ t in Iic T, f t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioc_eq_Iic (by linarith)]
  have h2 : (∫ t in Iic T, f t) + (∫ t in Ioi T, f t) = ∫ t : ℝ, f t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  linear_combination h1 + h2

private lemma integral_Ioi_inv_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, (t ^ 2)⁻¹ = 1 / T := by
  have hcongr : Set.EqOn (fun t : ℝ => (t ^ 2)⁻¹) (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi T) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := hT.trans ht
    rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
  have hpow : T ^ (-2 + 1 : ℝ) = T⁻¹ := by
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow]
  field_simp [hT.ne']
  ring

private lemma integral_Iic_neg_eq_Ioi (g : ℝ → ℝ) (T : ℝ) :
    ∫ t in Iic (-T), g (-t) = ∫ t in Ioi T, g t := by
  rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self _ volume,
    ← MeasureTheory.integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : T ≤ t
  · have h1 : -t ∈ Iic (-T) := by simp [ht]
    have h2 : t ∈ Ici T := ht
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : -t ∉ Iic (-T) := by simp [ht]
    have h2 : t ∉ Ici T := ht
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma chebyshevPsi_nonneg (x : ℝ) : 0 ≤ RHDirect.chebyshevPsi x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem chebyshevPsi_le_six_mul {x : ℝ} (hx : 1 ≤ x) :
    RHDirect.chebyshevPsi x ≤ 6 * x := by
  have hx0 : 0 < x := by linarith
  have hpsi : RHDirect.chebyshevPsi x = Chebyshev.psi x := by
    unfold RHDirect.chebyshevPsi Chebyshev.psi
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp
  rw [hpsi]
  have h1 := Chebyshev.psi_le hx
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx : Real.log x ≤ 2 * Real.sqrt x := by
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have h3 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  nlinarith

set_option maxHeartbeats 2000000 in
theorem tsum_vonMangoldt_mul_rpow_le {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c) ≤ 6 * c / (c - 1) := by
  have hc0 : 0 < c := by linarith
  have hsumm : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (c : ℂ)).mp
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    simpa using h
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  by_cases hN : N ≤ 1
  · interval_cases N <;> simp [div_nonneg (by positivity : 0 ≤ 6 * c) (by linarith : 0 ≤ c - 1)]
  · push Not at hN
    set M : ℕ := N - 1
    have hM1 : 1 ≤ M := by omega
    have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hrange : ∑ n ∈ Finset.range N, Λ n * (n : ℝ) ^ (-c) =
        ∑ n ∈ Finset.Icc 1 M, Λ n * (n : ℝ) ^ (-c) := by
      have hsub : Finset.range N = insert 0 (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      simp
    rw [hrange]
    have hab := Stage3RealAnalyticLandau.abel_summation_dirichlet (fun n => (Λ n : ℂ)) hMR (c : ℂ)
    have hre := congrArg Complex.re hab
    have hLHS : (∑ n ∈ Finset.Icc 1 ⌊(M : ℝ)⌋₊, (Λ n : ℂ) * (n : ℂ) ^ (-(c : ℂ))).re =
        ∑ n ∈ Finset.Icc 1 M, Λ n * (n : ℝ) ^ (-c) := by
      rw [Nat.floor_natCast, Complex.re_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have hpow : (n : ℂ) ^ (-(c : ℂ)) = (((n : ℝ) ^ (-c) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]; simp
      rw [hpow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hstep : ∀ t : ℝ, Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t =
        (RHDirect.chebyshevPsi t : ℂ) := fun t => by
      unfold Stage3RealAnalyticLandau.stepSum RHDirect.chebyshevPsi
      rw [Complex.ofReal_sum]
      have hsub : Finset.range (⌊t⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp)]; simp
    have hMpow : ((M : ℝ) : ℂ) ^ (-(c : ℂ)) = (((M : ℝ) ^ (-c) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith)]; simp
    have hint_re : (∫ t in (1 : ℝ)..(M : ℝ),
        Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t * (t : ℂ) ^ (-(c : ℂ) - 1)).re =
        ∫ t in (1 : ℝ)..(M : ℝ), RHDirect.chebyshevPsi t * t ^ (-c - 1) := by
      have hcongr : Set.EqOn
          (fun t : ℝ => Stage3RealAnalyticLandau.stepSum (fun n => (Λ n : ℂ)) t * (t : ℂ) ^ (-(c : ℂ) - 1))
          (fun t : ℝ => ((RHDirect.chebyshevPsi t * t ^ (-c - 1) : ℝ) : ℂ)) (Set.uIcc 1 M) := by
        intro t ht
        dsimp only
        rw [Set.uIcc_of_le hMR] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        rw [hstep t, Complex.ofReal_mul]
        congr 1
        rw [Complex.ofReal_cpow ht0.le]; simp
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [hLHS, hstep M, hMpow, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.re_ofReal_mul, hint_re] at hre
    rw [hre]
    
    have hpsiM : RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c) ≤ 6 * (M : ℝ) ^ (1 - c) := by
      have h1 : RHDirect.chebyshevPsi M ≤ 6 * (M : ℝ) := chebyshevPsi_le_six_mul hMR
      have hpow : (M : ℝ) * (M : ℝ) ^ (-c) = (M : ℝ) ^ (1 - c) := by
        calc (M : ℝ) * (M : ℝ) ^ (-c) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-c) := by rw [Real.rpow_one]
          _ = (M : ℝ) ^ (1 + -c) := (Real.rpow_add (by linarith) _ _).symm
          _ = (M : ℝ) ^ (1 - c) := by rw [sub_eq_add_neg]
      calc RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c)
          ≤ (6 * (M : ℝ)) * (M : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)
        _ = 6 * ((M : ℝ) * (M : ℝ) ^ (-c)) := by ring
        _ = 6 * (M : ℝ) ^ (1 - c) := by rw [hpow]
    have hint_le : ∫ t in (1 : ℝ)..(M : ℝ), RHDirect.chebyshevPsi t * t ^ (-c - 1) ≤
        ∫ t in (1 : ℝ)..(M : ℝ), 6 * t ^ (-c) := by
      have hint1 : IntervalIntegrable (fun t : ℝ => RHDirect.chebyshevPsi t * t ^ (-c - 1))
          volume (1 : ℝ) M := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hMR).mpr ?_
        refine Integrable.mono'
          (integrableOn_const (C := 6 * (M : ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
        · have hm : Measurable RHDirect.chebyshevPsi := by
            have h : RHDirect.chebyshevPsi =
                (fun k : ℕ => ∑ n ∈ Finset.range (k + 1), Λ n) ∘ Nat.floor := rfl
            rw [h]; exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor
          exact (hm.mul (measurable_id.pow_const _)).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
          have ht1 : 1 ≤ t := ht.1.le
          have ht0 : 0 < t := by linarith
          have hpow_le : t ^ (-c - 1) ≤ 1 := by
            calc t ^ (-c - 1) ≤ t ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
              _ = 1 := Real.rpow_zero t
          rw [Real.norm_of_nonneg (mul_nonneg (chebyshevPsi_nonneg t)
            (Real.rpow_nonneg ht0.le _))]
          calc RHDirect.chebyshevPsi t * t ^ (-c - 1)
              ≤ RHDirect.chebyshevPsi t * 1 :=
                mul_le_mul_of_nonneg_left hpow_le (chebyshevPsi_nonneg t)
            _ = RHDirect.chebyshevPsi t := mul_one _
            _ ≤ 6 * t := chebyshevPsi_le_six_mul ht1
            _ ≤ 6 * (M : ℝ) := by linarith [ht.2]
      have hint2 : IntervalIntegrable (fun t : ℝ => 6 * t ^ (-c)) volume (1 : ℝ) M := by
        have hc_cont : ContinuousOn (fun t : ℝ => 6 * t ^ (-c)) (Set.uIcc 1 M) := by
          rw [Set.uIcc_of_le hMR]
          exact continuousOn_const.mul
            (continuousOn_id.rpow_const fun t ht => Or.inl (by simp; linarith [ht.1]))
        exact hc_cont.intervalIntegrable
      refine intervalIntegral.integral_mono_on hMR hint1 hint2 fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have hpow : t * t ^ (-c - 1) = t ^ (-c) := by
        calc t * t ^ (-c - 1) = t ^ (1 : ℝ) * t ^ (-c - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (-c - 1)) := (Real.rpow_add ht0 _ _).symm
          _ = t ^ (-c) := by congr 1; ring
      calc RHDirect.chebyshevPsi t * t ^ (-c - 1)
          ≤ (6 * t) * t ^ (-c - 1) :=
            mul_le_mul_of_nonneg_right (chebyshevPsi_le_six_mul ht.1) (Real.rpow_nonneg ht0.le _)
        _ = 6 * (t * t ^ (-c - 1)) := by ring
        _ = 6 * t ^ (-c) := by rw [hpow]
    have hint_eval : ∫ t in (1 : ℝ)..(M : ℝ), 6 * t ^ (-c) =
        6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, fun h => by
          rw [Set.uIcc_of_le hMR] at h; linarith [h.1]⟩)]
      rw [Real.one_rpow]
      have heq : -c + 1 = 1 - c := by ring
      rw [heq]
      field_simp [show c - 1 ≠ 0 by linarith, show 1 - c ≠ 0 by linarith]
      ring
    have hstep1 : RHDirect.chebyshevPsi M * (M : ℝ) ^ (-c) +
        c * ∫ t in (1 : ℝ)..(M : ℝ), RHDirect.chebyshevPsi t * t ^ (-c - 1) ≤
        6 * (M : ℝ) ^ (1 - c) + c * (6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1)) := by
      linarith [mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval) hc0.le]
    have hstep2 : 6 * (M : ℝ) ^ (1 - c) + c * (6 * (1 - (M : ℝ) ^ (1 - c)) / (c - 1)) =
        6 * c / (c - 1) - 6 * (M : ℝ) ^ (1 - c) / (c - 1) := by
      field_simp [show c - 1 ≠ 0 by linarith]
      ring
    have hnn : 0 ≤ 6 * (M : ℝ) ^ (1 - c) / (c - 1) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
    linarith

def psi1Char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (Λ n : ℂ) * χ n * ((max (x - (n : ℝ)) 0 : ℝ) : ℂ)

def truncatedPerronPsi1 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x c T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T,
      Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
        (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))

private lemma psi1Char_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)))
      (psi1Char χ x) := by
  have hEq : ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      (if n = 0 then (0 : ℂ)
       else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ))) = psi1Char χ x := by
    unfold psi1Char
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [if_neg hn0, ← Complex.ofReal_mul]
      congr 2
      rw [mul_max_of_nonneg _ _ hx.le, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne', mul_zero]
  rw [← hEq]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have hn' : ⌊x⌋₊ + 1 ≤ n := by simpa using hn
  have hn0 : n ≠ 0 := by omega
  rw [if_neg hn0]
  have hlt : x < (n : ℝ) := by
    have h1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at h2; linarith
  have hmax : max (1 - (n : ℝ) / x) 0 = 0 :=
    max_eq_right (by rw [sub_nonpos, one_le_div hx]; exact hlt.le)
  rw [hmax]; simp

private lemma norm_negLogDerivL_le_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))‖ ≤
      ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c) := by
  have hs : 1 < ((c : ℂ) + I * (t : ℂ)).re := by simp [hc]
  rw [Stage3ZeroFreeRegion.negLogDerivL_eq_LSeries χ hs]
  have hsumL : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((c : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  have hsumR : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (c : ℂ)).mp
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    simpa using h
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsumL.norm).trans (hsumL.norm.tsum_le_tsum (fun n => ?_) hsumR)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hn]
    have hre : ((c : ℂ) + I * (t : ℂ)).re = c := by simp
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hre, Real.rpow_neg hnR.le, div_eq_mul_inv]
    calc ‖χ (n : ZMod q)‖ * Λ n * ((n : ℝ) ^ c)⁻¹
        ≤ 1 * Λ n * ((n : ℝ) ^ c)⁻¹ := by
          gcongr; exact χ.norm_le_one _
      _ = Λ n * ((n : ℝ) ^ c)⁻¹ := by ring

set_option maxHeartbeats 2000000 in
theorem psi1Char_eq_perron_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    psi1Char χ x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ,
          Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
            (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
            (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
  have hc0 : 0 < c := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0
    else (Λ n : ℂ) * χ n * (x : ℂ) * cesaro1Integrand (x / (n : ℝ)) c t
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (integrable_cesaro1Integrand (div_pos hx hnR) hc0).const_mul _
  have hsumR : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-c)) := by
    have h := (Stage3RealAnalyticLandau.dirSeriesSummable_iff_real
      (a := fun n => Λ n) (by simp) (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (c : ℂ)).mp
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    simpa using h
  have hF_sum_norm : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hsumR.mul_left (x ^ (c + 1) * (Real.pi / c)))
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc ∫ t : ℝ, ‖(Λ n : ℂ) * χ n * (x : ℂ) * cesaro1Integrand (x / (n : ℝ)) c t‖
          ≤ ∫ t : ℝ, (Λ n * x * (x / (n : ℝ)) ^ c) * (c ^ 2 + t ^ 2)⁻¹ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((integrable_inv_sq_add_sq hc0).const_mul _) (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_of_nonneg hx.le]
            calc Λ n * ‖χ n‖ * x * ‖cesaro1Integrand (x / (n : ℝ)) c t‖
                ≤ Λ n * 1 * x * ((x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹) := by
                  gcongr
                  · exact χ.norm_le_one _
                  · exact norm_cesaro1Integrand_le_inv_sq_add_sq (div_pos hx hnR) hc0 t
              _ = Λ n * x * (x / (n : ℝ)) ^ c * (c ^ 2 + t ^ 2)⁻¹ := by ring
        _ = (Λ n * x * (x / (n : ℝ)) ^ c) * (Real.pi / c) := by
            rw [integral_const_mul, integral_inv_sq_add_sq hc0]
        _ = x ^ (c + 1) * (Real.pi / c) * (Λ n * (n : ℝ) ^ (-c)) := by
            rw [Real.div_rpow hx.le hnR.le, Real.rpow_add hx, Real.rpow_one,
              Real.rpow_neg hnR.le, div_eq_mul_inv]
            ring
  
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
  
  have htsum_t : ∀ t : ℝ, ∑' n : ℕ, F n t =
      Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
        (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
        (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))) := by
    intro t
    have hs : 1 < ((c : ℂ) + I * (t : ℂ)).re := by simp [hc]
    rw [Stage3ZeroFreeRegion.negLogDerivL_eq_LSeries χ hs]
    set W : ℂ := (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
      (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
    have hsumL : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((c : ℂ) + I * (t : ℂ)) :=
      χ.LSeriesSummable_twist_vonMangoldt hs
    have h1 := (hsumL.hasSum.mul_right W).tsum_eq
    rw [mul_div_assoc]
    change ∑' n : ℕ, F n t = (∑' n : ℕ, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((c : ℂ) + I * (t : ℂ)) n) * W
    rw [← h1]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term]
    · simp only [F, LSeries.term, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      unfold cesaro1Integrand
      have hpow1 : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) =
          (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) := by
        have hxnC : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hx hnR).ne'
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
        rw [Complex.cpow_def_of_ne_zero hxnC, Complex.cpow_def_of_ne_zero hxC,
          Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub, ← Complex.ofReal_log (div_pos hx hnR).le,
          Real.log_div hx.ne' hnR.ne', ← Complex.ofReal_log hx.le, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hnR.le]
        congr 1; push_cast; ring
      have hpow2 : (x : ℂ) * (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) =
          (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) := by
        have hadd : (c : ℂ) + 1 + I * (t : ℂ) = 1 + ((c : ℂ) + I * (t : ℂ)) := by ring
        rw [hadd, Complex.cpow_add 1 ((c : ℂ) + I * (t : ℂ)) hxC, Complex.cpow_one]
      rw [hpow1]
      dsimp only [W]
      calc (Λ n : ℂ) * χ (n : ZMod q) * (x : ℂ) *
              ((x : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) /
                (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))))
          = χ (n : ZMod q) * (Λ n : ℂ) / (n : ℂ) ^ ((c : ℂ) + I * (t : ℂ)) *
              (((x : ℂ) * (x : ℂ) ^ ((c : ℂ) + I * (t : ℂ))) /
                (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))) := by ring
        _ = _ := by rw [hpow2]
  simp_rw [htsum_t] at hswap
  
  have hmul := hswap.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hterm_eq : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
      if n = 0 then (0 : ℂ)
      else (Λ n : ℂ) * χ n * ((x : ℂ) * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [integral_const_mul, mul_left_comm]
      change (Λ n : ℂ) * χ n * (x : ℂ) * perronKernel1Full (x / (n : ℝ)) c = _
      rw [perronKernel1Full_eq_max (div_pos hx hnR) hc0]
      have hdiv : 1 / (x / (n : ℝ)) = (n : ℝ) / x := by field_simp [hx.ne', hnR.ne']
      rw [hdiv]
      ring
  have hsum1 := hmul.congr_fun fun n => (hterm_eq n).symm
  exact (psi1Char_hasSum χ hx).unique hsum1

set_option maxHeartbeats 2000000 in
theorem norm_psi1Char_sub_truncatedPerron_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 < T) :
    ‖psi1Char χ x - truncatedPerronPsi1 χ x c T‖ ≤
      (6 * c / Real.pi) * x ^ (c + 1) / ((c - 1) * T) := by
  have hc0 : 0 < c := by linarith
  set f : ℝ → ℂ := fun t =>
    Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ)) *
      (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ)) /
      (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))
  set S : ℝ := ∑' n : ℕ, Λ n * (n : ℝ) ^ (-c)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hS_le : S ≤ 6 * c / (c - 1) := tsum_vonMangoldt_mul_rpow_le hc
  have hf_meas : AEStronglyMeasurable f volume := by
    have hcont : Continuous f := by
      dsimp only [f]
      have hL : Continuous (fun t : ℝ => Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))) := by
        unfold Stage3ZeroFreeRegion.negLogDerivL
        have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
        have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s : ℂ | 1 < s.re} := by
          intro s hs
          have hs1 : s ≠ 1 := fun h => by subst h; simp at hs
          exact (DirichletCharacter.differentiableAt_LFunction χ s (.inl hs1)).differentiableWithinAt
        have hcontL : ContinuousOn (DirichletCharacter.LFunction χ) {s : ℂ | 1 < s.re} :=
          hdiff.continuousOn
        have hcontL' : ContinuousOn (deriv (DirichletCharacter.LFunction χ)) {s : ℂ | 1 < s.re} :=
          (hdiff.deriv hopen).continuousOn
        have hmap : Continuous (fun t : ℝ => (c : ℂ) + I * (t : ℂ)) := by fun_prop
        have hmem : ∀ t : ℝ, ((c : ℂ) + I * (t : ℂ)) ∈ {s : ℂ | 1 < s.re} := fun t => by simp [hc]
        refine (hcontL'.comp_continuous hmap hmem).neg.div (hcontL.comp_continuous hmap hmem) fun t => ?_
        have hs1 : (c : ℂ) + I * (t : ℂ) ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hs1) (by simp [hc.le])
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have hpow : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ))) := by
        have hEq : (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + 1 + I * (t : ℂ))) =
            fun t : ℝ => cexp (Complex.log (x : ℂ) * ((c : ℂ) + 1 + I * (t : ℂ))) :=
          funext fun t => Complex.cpow_def_of_ne_zero hxC _
        rw [hEq]; fun_prop
      refine (hL.mul hpow).div (by fun_prop) fun t => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    exact hcont.aestronglyMeasurable
  have hf_norm_all : ∀ t : ℝ, ‖f t‖ ≤ (S * x ^ (c + 1)) * (c ^ 2 + t ^ 2)⁻¹ := by
    intro t
    dsimp only [f]
    have hre : ((c : ℂ) + 1 + I * (t : ℂ)).re = c + 1 := by simp
    have h0 := norm_cesaro1Integrand_le_inv_sq_add_sq one_pos hc0 t
    have hden : ‖(1 : ℂ) / (((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ)))‖ ≤
        (c ^ 2 + t ^ 2)⁻¹ := by
      simpa [cesaro1Integrand, Complex.one_cpow] using h0
    rw [mul_div_assoc, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
    have hden' : x ^ (c + 1) / ‖((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))‖ ≤
        x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le _)
      simpa [norm_div, norm_one, one_div] using hden
    calc ‖Stage3ZeroFreeRegion.negLogDerivL χ ((c : ℂ) + I * (t : ℂ))‖ *
            (x ^ (c + 1) / ‖((c : ℂ) + I * (t : ℂ)) * ((c : ℂ) + 1 + I * (t : ℂ))‖)
        ≤ S * (x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) :=
          mul_le_mul (norm_negLogDerivL_le_tsum χ hc t) hden' (by positivity) hS_nn
      _ = S * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by ring
  have hf_int : Integrable f :=
    ((integrable_inv_sq_add_sq hc0).const_mul (S * x ^ (c + 1))).mono' hf_meas
      (Eventually.of_forall hf_norm_all)
  have hf_norm_t : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ S * x ^ (c + 1) / t ^ 2 := by
    intro t ht
    have h1 := hf_norm_all t
    have h2 : (c ^ 2 + t ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_ne_zero ht) (by linarith [sq_nonneg c])
    calc ‖f t‖ ≤ S * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := h1
      _ ≤ S * x ^ (c + 1) * (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = S * x ^ (c + 1) / t ^ 2 := by rw [div_eq_mul_inv]
  rw [psi1Char_eq_perron_integral χ hx hc]
  unfold truncatedPerronPsi1
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, f t) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, f t)‖ ≤ _
  rw [← mul_sub, ← neg_sub (∫ t in (-T)..T, f t), integral_diff_Icc_tail hf_int hT, neg_neg,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_sq : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / t ^ 2) (Ioi T) := by
    have h1 : IntegrableOn (fun t : ℝ => (S * x ^ (c + 1)) * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul (S * x ^ (c + 1))
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    have ht0 : 0 < t := hT.trans ht
    rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  have hpos_tail : ‖∫ t in Ioi T, f t‖ ≤ S * x ^ (c + 1) / T := by
    calc ‖∫ t in Ioi T, f t‖ ≤ ∫ t in Ioi T, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, S * x ^ (c + 1) / t ^ 2 :=
          setIntegral_mono_on hf_int.integrableOn.norm hint_sq measurableSet_Ioi fun t ht =>
            hf_norm_t t (hT.trans ht).ne'
      _ = S * x ^ (c + 1) / T := by
          simp_rw [div_eq_mul_inv]; rw [integral_const_mul, integral_Ioi_inv_sq hT]; ring
  have hint_sq_neg : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / (-t) ^ 2) (Iic (-T)) := by
    have h1 : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / t ^ 2) (Ici T) :=
      hint_sq.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
    have h2 : IntegrableOn (fun t : ℝ => S * x ^ (c + 1) / (-t) ^ 2) (Neg.neg ⁻¹' Ici T) := h1.comp_neg
    have hset : Neg.neg ⁻¹' Ici T = Iic (-T) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
    rwa [hset] at h2
  have hneg_tail : ‖∫ t in Iic (-T), f t‖ ≤ S * x ^ (c + 1) / T := by
    calc ‖∫ t in Iic (-T), f t‖ ≤ ∫ t in Iic (-T), ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Iic (-T), S * x ^ (c + 1) / (-t) ^ 2 :=
          setIntegral_mono_on hf_int.integrableOn.norm hint_sq_neg measurableSet_Iic fun t ht => by
            have ht0 : t ≠ 0 := by linarith [Set.mem_Iic.mp ht]
            simpa [neg_sq] using hf_norm_t t ht0
      _ = ∫ t in Ioi T, S * x ^ (c + 1) / t ^ 2 :=
          integral_Iic_neg_eq_Ioi (fun u => S * x ^ (c + 1) / u ^ 2) T
      _ = S * x ^ (c + 1) / T := by
          simp_rw [div_eq_mul_inv]; rw [integral_const_mul, integral_Ioi_inv_sq hT]; ring
  calc (2 * Real.pi)⁻¹ * ‖(∫ t in Iic (-T), f t) + (∫ t in Ioi T, f t)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * (S * x ^ (c + 1) / T)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by positivity)
    _ = S * x ^ (c + 1) / (Real.pi * T) := by field_simp [Real.pi_ne_zero, hT.ne']
    _ ≤ (6 * c / (c - 1)) * x ^ (c + 1) / (Real.pi * T) := by gcongr
    _ = (6 * c / Real.pi) * x ^ (c + 1) / ((c - 1) * T) := by
        field_simp [Real.pi_ne_zero, hT.ne', show c - 1 ≠ 0 by linarith]

end RHDirect.Stage4ExplicitFormula

end


noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage5ZetaZeroFree

theorem borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

theorem borelCaratheodory_deriv_at_center {f : ℂ → ℂ} {z₀ : ℂ} {M R : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) :
    ‖deriv f z₀‖ ≤ (2 / R) * (M - (f z₀).re) := by
  have hd : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => ‖(f (z₀ + (t : ℂ)) - f z₀) / (t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv f z₀‖) := by
    have h1 : Tendsto (fun w : ℂ => (f (z₀ + w) - f z₀) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f z₀)) := by
      have hs := hd.tendsto_slope_zero
      refine hs.congr' (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    exact (h1.comp h2).norm
  have hlim_rhs : Tendsto (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / R) * (M - (f z₀).re))) := by
    have hcont : ContinuousAt (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re)) 0 := by
      have hsub : ContinuousAt (fun t : ℝ => R - t) 0 := continuousAt_const.sub continuousAt_id
      have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
      exact ((continuousAt_const.div hsub hne).mul continuousAt_const)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht0 : 0 < t := ht.1
  have htR : t < R := ht.2
  have hbc := borelCaratheodory_sub_center hR htR hf hre
    (z := z₀ + (t : ℂ)) (r := t) (by simp [Real.norm_of_nonneg ht0.le])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
  have hmul : (2 / (R - t)) * (M - (f z₀).re) * t = (2 * t / (R - t)) * (M - (f z₀).re) := by
    ring
  linarith

private lemma circleIntegral_sub_sq_inv_mul_eq_deriv {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ Metric.ball c R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f z = (2 * Real.pi * I) * deriv f w := by
  have hmem_nhds : Metric.closedBall c R ∈ 𝓝 w :=
    Filter.mem_of_superset (Metric.ball_mem_nhds w (sub_pos.mpr (Metric.mem_ball.mp hw)))
      (fun x hx => by
        rw [Metric.mem_closedBall]
        exact le_of_lt (lt_of_le_of_lt (dist_triangle x w c) (by
          rw [Metric.mem_ball] at hx
          linarith)))
  have hds_diff : DifferentiableOn ℂ (dslope f w) (Metric.closedBall c R) :=
    (Complex.differentiableOn_dslope hmem_nhds).mpr hf
  have hds_dc : DiffContOnCl ℂ (dslope f w) (Metric.ball c R) := by
    refine ⟨hds_diff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR.ne']
    exact hds_diff.continuousOn
  have hcauchy := hds_dc.circleIntegral_sub_inv_smul hw
  rw [dslope_same] at hcauchy
  
  have hzero : ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f w = 0 := by
    unfold circleIntegral
    have hcm_ne : ∀ θ : ℝ, circleMap c R θ - w ≠ 0 := by
      intro θ h0
      have heq : circleMap c R θ = w := sub_eq_zero.mp h0
      have hdist : dist w c = R := by
        rw [← heq]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere c hR.le θ)
      exact (Metric.mem_ball.mp hw).ne hdist
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => -(circleMap c R t - w)⁻¹ * f w)
          (deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => circleMap c R t - w) (deriv (circleMap c R) θ) θ := by
        rw [deriv_circleMap]
        exact (hasDerivAt_circleMap c R θ).sub_const w
      have h2 := (h1.inv (hcm_ne θ)).neg.mul_const (f w)
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hcm_ne θ]
    have hcont : ContinuousOn (fun θ : ℝ =>
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w))
        (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
      have hEq : (fun θ : ℝ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap c R θ
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap c R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => (circleMap c R θ - w)⁻¹ ^ 2 * f w)
          (Set.uIcc 0 (2 * Real.pi)) :=
        ((ContinuousOn.inv₀ ((continuous_circleMap c R).continuousOn.sub continuousOn_const)
          (fun θ _ => hcm_ne θ)).pow 2).mul continuousOn_const
      exact h1.smul h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h2pi : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simp [circleMap, Complex.exp_two_pi_mul_I]
    rw [h2pi, sub_self]
  have hcongr : EqOn (fun z : ℂ => (z - w)⁻¹ • dslope f w z)
      (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z - (z - w)⁻¹ ^ 2 * f w) (Metric.sphere c R) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hzw : z ≠ w := by
      intro h; subst h; exact (Metric.mem_ball.mp hw).ne hz
    dsimp only
    rw [dslope_of_ne f hzw, slope_def_field, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzw]
  have hint1 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      (hf.continuousOn.mono Metric.sphere_subset_closedBall)
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hint2 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f w) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      continuousOn_const
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hsub := circleIntegral.integral_sub hint1 hint2
  rw [hzero, sub_zero] at hsub
  rw [← hsub, ← circleIntegral.integral_congr hR.le hcongr]
  simpa [smul_eq_mul] using hcauchy

set_option maxHeartbeats 2000000 in
theorem borelCaratheodory_deriv_le {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ R))
    (hre : ∀ ζ ∈ Metric.closedBall z₀ R, (f ζ).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖deriv f z‖ ≤ (2 * R / (R - r) ^ 2) * (M - (f z₀).re) := by
  have hz_ball : z ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hz hrR
  set w : ℂ := z - z₀ with hw_def
  have hw_norm : ‖w‖ ≤ r := hz
  have hw_lt : ‖w‖ < R := lt_of_le_of_lt hz hrR
  
  have hcauchy := circleIntegral_sub_sq_inv_mul_eq_deriv hR hz_ball hf

  have hden_ne : ∀ ζ ∈ Metric.closedBall z₀ R,
      (R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀) ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ w * (ζ - z₀) := sub_eq_zero.mp h0
    have hn := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
    have hlt : ‖w‖ * ‖ζ - z₀‖ < R ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg (ζ - z₀)]
    linarith
  have hconj_zero :
      ∮ ζ in C(z₀, R), f ζ * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀))⁻¹ ^ 2 = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty ?_ ?_
    · refine (hf.continuousOn.mul continuousOn_const).mul ?_
      refine (ContinuousOn.inv₀ (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (fun ζ hζ => hden_ne ζ hζ)).pow 2
    · intro ζ hζ
      have hζ_ball : ζ ∈ Metric.ball z₀ R := hζ.1
      have hζ_cb : ζ ∈ Metric.closedBall z₀ R := Metric.ball_subset_closedBall hζ_ball
      have hf_at : DifferentiableAt ℂ f ζ :=
        (hf.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
      have hden_at : DifferentiableAt ℂ
          (fun u : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ w * (u - z₀)) ζ :=
        (differentiableAt_const _).sub
          ((differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _)))
      exact (hf_at.mul (differentiableAt_const _)).mul ((hden_at.inv (hden_ne ζ hζ_cb)).pow 2)
  
  have hM_zero : ∮ ζ in C(z₀, R), (ζ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ) = 0 := by
    have hconst := circleIntegral_sub_sq_inv_mul_eq_deriv (f := fun _ => ((2 * M : ℝ) : ℂ))
      hR hz_ball (differentiableOn_const _)
    simpa [deriv_const] using hconst
  
  have hmean := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hR Set.countable_empty hf.continuousOn
    (fun ζ hζ => (hf.mono Metric.ball_subset_closedBall).differentiableAt
      (Metric.isOpen_ball.mem_nhds hζ.1))
  
  unfold circleIntegral at hcauchy hconj_zero hM_zero hmean
  
  have hkern_conj : ∀ θ : ℝ,
      starRingEnd ℂ (deriv (circleMap z₀ R) θ *
        (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) =
      -(deriv (circleMap z₀ R) θ *
        ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) := by
    intro θ
    set e : ℂ := cexp ((θ : ℂ) * I) with he_def
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have he_conj : starRingEnd ℂ e = e⁻¹ := by
      rw [he_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        Complex.exp_neg]
    have hcm : circleMap z₀ R θ - z₀ = (R : ℂ) * e := by simp [circleMap, he_def]
    have hcm_z : circleMap z₀ R θ - z = (R : ℂ) * e - w := by
      rw [hw_def]; simp [circleMap, he_def]; ring
    have hdcm : deriv (circleMap z₀ R) θ = (R : ℂ) * e * I := by
      rw [deriv_circleMap, circleMap, zero_add, he_def]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hsub_ne : (R : ℂ) * e - w ≠ 0 := by
      intro h0
      have h1 : (R : ℂ) * e = w := sub_eq_zero.mp h0
      have hn := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, he_def,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      linarith
    rw [hcm, hcm_z, hdcm, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_inv₀, map_sub, map_pow, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
      he_conj, Complex.conj_conj]
    have hfac : (R : ℂ) ^ 2 - w * ((R : ℂ) * e⁻¹) = (R : ℂ) * e⁻¹ * ((R : ℂ) * e - w) := by
      field_simp [he_ne]
    rw [hfac]
    field_simp [hRne, he_ne, hsub_ne]
  
  have hconj_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) = 0 := by
    have hint_conj : IntervalIntegrable (fun θ : ℝ =>
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2))
        volume 0 (2 * Real.pi) := by
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact deriv_circleMap z₀ R θ
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ) * (R : ℂ) ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) :=
        (hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
          (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))).mul
          continuousOn_const
      have h3 : ContinuousOn (fun θ : ℝ =>
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul
          ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const))) fun θ _ => ?_).pow 2
        exact hden_ne _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
      exact (h1.mul (h2.mul h3)).intervalIntegrable
    have h1 : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) = 0 := by
      simpa [smul_eq_mul] using congrArg (starRingEnd ℂ) hconj_zero
    rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe,
      ← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_conj] at h1
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) = 0 := by
      refine Eq.trans ?_ h1
      refine intervalIntegral.integral_congr fun θ _ => (hkern_conj θ).symm
    rw [intervalIntegral.integral_neg] at h2
    exact neg_eq_zero.mp h2
  
  have hcont_f : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ)) (Set.uIcc 0 (2 * Real.pi)) :=
    hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
      (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
  have hcont_kern : ContinuousOn (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2) (Set.uIcc 0 (2 * Real.pi)) := by
    refine ContinuousOn.mul ?_ ?_
    · show ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi))
      have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap z₀ R θ
      rw [hEq]
      exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
    · refine (ContinuousOn.inv₀ ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const)
        fun θ _ => ?_).pow 2
      intro h0
      have h1 : circleMap z₀ R θ = z := sub_eq_zero.mp h0
      have h2 : dist z z₀ = R := by
        rw [← h1]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
      rw [Metric.mem_ball] at hz_ball
      linarith
  have hint_f : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul hcont_f).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hint_fc : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (Complex.continuous_conj.comp_continuousOn hcont_f)).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply, Function.comp]; ring
  have hint_M : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (continuousOn_const (c := ((2 * M : ℝ) : ℂ)))).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hcomb : (2 * Real.pi * I) * deriv f z =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
          (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
    have h1 : (2 * Real.pi * I) * deriv f z =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ))) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))) := by
      simp only [smul_eq_mul] at hcauchy hM_zero
      rw [hcauchy, hconj_int, hM_zero]
      ring
    rw [h1, ← intervalIntegral.integral_add hint_f hint_fc,
      ← intervalIntegral.integral_sub (hint_f.add hint_fc) hint_M]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hre_sum : f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) =
        (((2 * (f (circleMap z₀ R θ)).re : ℝ) : ℂ)) := by
      simpa using Complex.add_conj (f (circleMap z₀ R θ))
    calc deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)) +
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) -
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))
        = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) - ((2 * M : ℝ) : ℂ)) := by
          ring
      _ = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
          rw [hre_sum]; push_cast; ring
  
  have hmean_re :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (f (circleMap z₀ R θ)).re) =
        2 * Real.pi * (M - (f z₀).re) := by
    have hsimpl : ∀ θ : ℝ,
        deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) =
          I * f (circleMap z₀ R θ) := by
      intro θ
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
      have h1 : circleMap z₀ R θ - z₀ = circleMap 0 R θ := by simp [circleMap]
      have hne : circleMap 0 R θ ≠ 0 := by
        simp [circleMap, hR.ne', Complex.exp_ne_zero]
      rw [h1]
      field_simp [hne]
    have hmean2 : I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        (2 * Real.pi * I) * f z₀ := by
      rw [← intervalIntegral.integral_const_mul]
      have hEq : ∫ θ in (0 : ℝ)..(2 * Real.pi), I * f (circleMap z₀ R θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) :=
        intervalIntegral.integral_congr fun θ _ => (hsimpl θ).symm
      rw [hEq]
      simpa [smul_eq_mul] using hmean
    have hmean3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        ((2 * Real.pi : ℝ) : ℂ) * f z₀ := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [hmean2]; push_cast; ring
    have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap z₀ R θ)).re =
        2 * Real.pi * (f z₀).re := by
      have h1 := congrArg Complex.re hmean3
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hcont_f.intervalIntegrable] at h1
      simpa [Complex.reCLM_apply] using h1
    have hint_re : IntervalIntegrable (fun θ : ℝ => (f (circleMap z₀ R θ)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp_continuousOn hcont_f).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_re,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hre_int]
    ring
  
  have hnorm_lhs : ‖(2 * Real.pi * I) * deriv f z‖ = (2 * Real.pi) * ‖deriv f z‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hRr_pos : 0 < R - r := by linarith
  have hnorm_bound :
      (2 * Real.pi) * ‖deriv f z‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * R / (R - r) ^ 2) * (M - (f (circleMap z₀ R θ)).re) := by
    rw [← hnorm_lhs, hcomb]
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on h2pi_pos.le ?_ ?_ fun θ _ => ?_
    · exact ((hcont_kern.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hcont_f).sub
          continuousOn_const)))).norm).intervalIntegrable
    · exact (continuousOn_const.mul (continuousOn_const.sub
        (Complex.continuous_re.comp_continuousOn hcont_f))).intervalIntegrable
    · have hmem : circleMap z₀ R θ ∈ Metric.closedBall z₀ R :=
        Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ)
      have hMge : 0 ≤ M - (f (circleMap z₀ R θ)).re := sub_nonneg.mpr (hre _ hmem)
      have hdist : R - r ≤ ‖circleMap z₀ R θ - z‖ := by
        have htri : ‖circleMap z₀ R θ - z₀‖ ≤ ‖circleMap z₀ R θ - z‖ + ‖z - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (circleMap z₀ R θ - z) (z - z₀)
        have hnormR : ‖circleMap z₀ R θ - z₀‖ = R := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
        linarith
      have hd_norm : ‖deriv (circleMap z₀ R) θ‖ = R := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]
        simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere (0 : ℂ) hR.le θ)
      rw [norm_mul, norm_mul, norm_pow, norm_inv, hd_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos two_pos, abs_sub_comm, abs_of_nonneg hMge]
      have hinv_le : (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 ≤ ((R - r) ^ 2)⁻¹ := by
        rw [← inv_pow]
        simpa [inv_pow] using inv_anti₀ (sq_pos_of_pos hRr_pos) (pow_le_pow_left₀ hRr_pos.le hdist 2)
      calc R * (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 * (2 * (M - (f (circleMap z₀ R θ)).re))
          ≤ R * ((R - r) ^ 2)⁻¹ * (2 * (M - (f (circleMap z₀ R θ)).re)) := by
            gcongr
        _ = 2 * R / (R - r) ^ 2 * (M - (f (circleMap z₀ R θ)).re) := by ring
  rw [intervalIntegral.integral_const_mul, hmean_re] at hnorm_bound
  have hfinal : (2 * Real.pi) * ‖deriv f z‖ ≤
      (2 * Real.pi) * ((2 * R / (R - r) ^ 2) * (M - (f z₀).re)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal h2pi_pos

def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma blaschkeFactor_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith

theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := blaschkeFactor_denom_ne_zero hR hρ hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [hzr, map_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (w - a) = Complex.normSq w - 2 * (w * starRingEnd ℂ a).re + Complex.normSq a := by
      rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + Complex.normSq a * Complex.normSq w := by
      rw [Complex.normSq_sub, map_pow, Complex.normSq_ofReal, map_mul, Complex.normSq_conj]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, Complex.conj_conj]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, Complex.re_ofReal_mul]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := Complex.conj_re (a * starRingEnd ℂ w)
          rw [map_mul, Complex.conj_conj, mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]

theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold blaschkeFactor
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [blaschkeFactor_eval_center hR, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le]

theorem blaschkeFactor_hasDerivAt_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    HasDerivAt (blaschkeFactor s₀ R ρ)
      (1 / (R : ℂ) - (ρ - s₀) * starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 3) s₀ := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using (hasDerivAt_const s₀ ((R : ℂ) ^ 2)).fun_sub h1
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 hRne]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_logDeriv_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀ =
      1 / (s₀ - ρ) - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
  rw [(blaschkeFactor_hasDerivAt_center hR).deriv, blaschkeFactor_eval_center hR]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsub : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub' : ρ - s₀ ≠ 0 := sub_ne_zero.mpr hne
  have hneg : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
    rw [← map_neg]; congr 1; ring
  rw [hneg]
  field_simp [hRne, hsub, hsub']
  ring

theorem blaschkeFactor_logDeriv_center_re {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  rw [blaschkeFactor_logDeriv_center hR hne, Complex.sub_re, one_div, Complex.inv_re,
    Complex.normSq_eq_norm_sq]
  have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hR2, Complex.div_ofReal_re, Complex.conj_re]
  ring

lemma blaschkeFactor_logDeriv_center_re_nonneg {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hne : ρ ≠ s₀) (hρR : ‖ρ - s₀‖ < R) (hre : ρ.re ≤ s₀.re) :
    0 ≤ (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re := by
  rw [blaschkeFactor_logDeriv_center_re hR hne]
  have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hnorm_lt : ‖s₀ - ρ‖ < R := by rwa [norm_sub_rev]
  have h1 : 1 / R ^ 2 ≤ 1 / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hnorm_lt.le 2)
  exact mul_nonneg (by simp [hre]) (sub_nonneg.mpr h1)

set_option maxHeartbeats 2000000 in
theorem exists_blaschke_factorization {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot
  
  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      · 
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      · 
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          
          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * blaschkeFactor s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := blaschkeFactor_denom_ne_zero hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, blaschkeFactor]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, blaschkeFactor_norm_center hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, List.map_cons, List.prod_cons]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : blaschkeFactor s₀ R ρ ρ = 0 := by simp [blaschkeFactor]
    have hprod_zero : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hden := blaschkeFactor_denom_ne_zero hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold blaschkeFactor at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL

set_option maxHeartbeats 2000000 in
theorem hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

theorem exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (List.mem_cons_self ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (List.mem_cons_self ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    field_simp [ha_nz]

set_option maxHeartbeats 2000000 in
theorem landau_negLogDeriv_full {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖) :
    ∃ L : List ℂ,
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      (-deriv g s₀ / g s₀).re ≤
        (2 / r) * Real.log M -
          (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, h, hL, hL_cov, hh_an, hh_nz, hh_eq, hh_M⟩ :=
    exists_blaschke_factorization hr hrR hg hg0
      (fun z hz => hbd z (Metric.sphere_subset_closedBall hz))
  
  have hprod_le_one : ‖(L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, ‖ρ - s₀‖ ≤ R) →
        ‖(l.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons, norm_mul]
        have ha : ‖blaschkeFactor s₀ R a s₀‖ ≤ 1 := by
          rw [blaschkeFactor_norm_center hR]
          exact (div_le_one hR).mpr (hl a (List.mem_cons_self ..))
        have ht := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))
        nlinarith [norm_nonneg (blaschkeFactor s₀ R a s₀),
          norm_nonneg (t.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod]
    refine haux L fun ρ hρ => ?_
    have h1 : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL ρ hρ).1
    exact h1.trans hrR.le
  have hh0_ge : ‖g s₀‖ ≤ ‖h s₀‖ := by
    have h1 := congrArg norm (hh_eq s₀ (Metric.mem_closedBall_self hR.le))
    rw [norm_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le_one
  have hh0_ne : h s₀ ≠ 0 := hh_nz s₀ (Metric.mem_closedBall_self hr.le)
  have hh0_pos : 0 < ‖h s₀‖ := norm_pos_iff.mpr hh0_ne
  
  have hh_diff : DifferentiableOn ℂ h (Metric.ball s₀ r) :=
    (hh_an.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))).differentiableOn
  obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
    exists_holomorphic_log_ball hr hh_diff (fun z hz => hh_nz z (Metric.ball_subset_closedBall hz))
  have hLog_diff : DifferentiableOn ℂ Log (Metric.ball s₀ r) :=
    fun z hz => (hLog_d z hz).differentiableAt.differentiableWithinAt
  have hLog_re : ∀ z ∈ Metric.ball s₀ r, (Log z).re ≤ Real.log M := by
    intro z hz
    have h1 : Real.exp (Log z).re = ‖h z / h s₀‖ := by
      rw [← Complex.norm_exp, hLog_exp z hz]
    have h2 : ‖h z / h s₀‖ ≤ M := by
      rw [norm_div, div_le_iff₀ hh0_pos]
      have hhz : ‖h z‖ ≤ M * ‖g s₀‖ :=
        hh_M z (Metric.closedBall_subset_closedBall hrR.le (Metric.ball_subset_closedBall hz))
      have hM0 : 0 ≤ M := by linarith
      exact hhz.trans (mul_le_mul_of_nonneg_left hh0_ge hM0)
    have h3 : (Log z).re = Real.log ‖h z / h s₀‖ := by
      rw [← h1, Real.log_exp]
    rw [h3]
    have hpos : 0 < ‖h z / h s₀‖ := by
      rw [norm_div]
      exact div_pos (norm_pos_iff.mpr (hh_nz z (Metric.ball_subset_closedBall hz))) hh0_pos
    exact Real.log_le_log hpos h2
  have hbc_h : ‖deriv h s₀ / h s₀‖ ≤ (2 / r) * Real.log M := by
    have h1 := borelCaratheodory_deriv_at_center hr hLog_diff hLog_re
    rw [(hLog_d s₀ (Metric.mem_ball_self hr)).deriv, hLog0, Complex.zero_re, sub_zero] at h1
    exact h1
  
  have hB_nz : ∀ ρ ∈ L, blaschkeFactor s₀ R ρ s₀ ≠ 0 := by
    intro ρ hρ
    rw [blaschkeFactor_eval_center hR]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ hρ).2.1))
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hP_d := hasDerivAt_logDeriv_list_prod (s₀ := s₀) (L := L)
    (F := fun ρ z => blaschkeFactor s₀ R ρ z)
    (F' := fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀)
    (fun ρ _ => (blaschkeFactor_hasDerivAt_center hR).congr_deriv
      (blaschkeFactor_hasDerivAt_center hR).deriv.symm)
    hB_nz
  have hh_at : HasDerivAt h (deriv h s₀) s₀ :=
    (hh_an s₀ (Metric.mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
  have hmul_d := hh_at.fun_mul hP_d
  have hEq_nhds : g =ᶠ[𝓝 s₀] fun z => h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod := by
    filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
    exact hh_eq z hz
  have hg_d : deriv g s₀ =
      deriv h s₀ * (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod +
      h s₀ * ((L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod *
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum) := by
    rw [hEq_nhds.deriv_eq, hmul_d.deriv]
  have hP_ne : (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod ≠ 0 :=
    List.prod_ne_zero (by
      intro hmem
      obtain ⟨ρ, hρL, h0⟩ := List.mem_map.mp hmem
      exact hB_nz ρ hρL h0)
  have hlogd : deriv g s₀ / g s₀ =
      deriv h s₀ / h s₀ +
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum := by
    rw [hg_d, hh_eq s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [hh0_ne, hP_ne]
  have hre_sum :
      ((L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
      (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    have hmap_re : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ ≠ s₀) →
        ((l.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
        (l.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        rw [blaschkeFactor_logDeriv_center_re hR (hl a (List.mem_cons_self ..)),
          ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))]
    exact hmap_re L (fun ρ hρ => (hL ρ hρ).2.1)
  have hneg_le : (-(deriv h s₀ / h s₀)).re ≤ (2 / r) * Real.log M := by
    rw [Complex.neg_re]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (deriv h s₀ / h s₀))).1
    linarith
  refine ⟨L, hL, hL_cov, ?_⟩
  have hneg_eq : -deriv g s₀ / g s₀ = -(deriv g s₀ / g s₀) := by ring
  rw [hneg_eq, hlogd, neg_add, Complex.add_re, Complex.neg_re, Complex.neg_re, hre_sum]
  rw [Complex.neg_re] at hneg_le
  linarith

theorem landau_negLogDeriv_le {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re) :
    (-deriv g s₀ / g s₀).re ≤ (2 / r) * Real.log M := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, _, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hsum_nonneg :
      0 ≤ (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨ρ, hρL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  linarith

theorem landau_negLogDeriv_le_one_zero {g : ℂ → ℂ} {s₀ ρ₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₀_mem : ρ₀ ∈ Metric.closedBall s₀ r) (hρ₀_zero : g ρ₀ = 0) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₀).re / R ^ 2 - (1 / (s₀ - ρ₀)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hρ₀L : ρ₀ ∈ L := hL_cov ρ₀ hρ₀_mem hρ₀_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nonneg : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  have hterm_le : φ ρ₀ ≤ (L.map φ).sum := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₀ ∈ l → φ ρ₀ ≤ (l.map φ).sum := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro hl hmem
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have ht_nn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun x hx => by
            obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hx
            exact hl ρ (List.mem_cons_of_mem _ hρt)
          linarith
        · have ha_nn : 0 ≤ φ a := hl a (List.mem_cons_self ..)
          have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ)) ht
          linarith
    exact haux L hφ_nonneg hρ₀L
  have hφ_eq : φ ρ₀ = (1 / (s₀ - ρ₀)).re - (s₀ - ρ₀).re / R ^ 2 := by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ₀)).re = (s₀ - ρ₀).re / ‖s₀ - ρ₀‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  linarith

def fractNat (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)

lemma fractNat_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fractNat t :=
  sub_nonneg.mpr (Nat.floor_le ht)

lemma fractNat_lt_one (t : ℝ) : fractNat t < 1 := by
  unfold fractNat
  linarith [Nat.lt_floor_add_one t]

lemma norm_fractNat_le_one {t : ℝ} (ht : 0 ≤ t) : ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (fractNat_nonneg ht)]
  exact (fractNat_lt_one t).le

lemma measurable_fractNat : Measurable fractNat :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)

private lemma stepSum_const_one (t : ℝ) :
    Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t = (⌊t⌋₊ : ℂ) := by
  unfold Stage3RealAnalyticLandau.stepSum
  simp

private lemma isPreconnected_re_pos_sdiff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  
  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, ?_⟩
    intro h; have := congrArg Complex.re h; norm_num at this
  have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
      JoinedIn U a b := by
    intro a b ha hb hmem
    refine ⟨{
      toFun := fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => hmem t t.2⟩
  have hjoin2 : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
    intro z hz
    have hz_re : 0 < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · by_cases hgt : 1 < z.re
      · refine hseg z 2 hz h2U fun t ht => ?_
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = (1 - t) * z.re + 2 * t := by
          simp [Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re by rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
        intro h1
        have h1' : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = 1 := by
          rw [Set.mem_singleton_iff] at h1; rw [h1, Complex.one_re]
        rw [hre] at h1'
        have hnn : 0 ≤ (1 - t) * (z.re - 1) := mul_nonneg (by linarith [ht.2]) (by linarith)
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith
      · 
        have hlt : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hgt) fun heq =>
          hz_ne (Complex.ext heq (by simpa using him))
        have hzI : z + I ∈ U := by
          refine ⟨by simpa using hz_re, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp [him] at this
        have h2I : (2 : ℂ) + I ∈ U := by
          refine ⟨by norm_num, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp at this
        have h1 : JoinedIn U z (z + I) := hseg z (z + I) hz hzI fun t ht => by
          have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re = z.re := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re by rw [hre]; exact hz_re, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; linarith
        have h2 : JoinedIn U (z + I) (2 + I) := hseg (z + I) (2 + I) hzI h2I fun t ht => by
          have hre : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re = (1 - t) * z.re + 2 * t := by
            simp [Complex.mul_re]; ring
          have him' : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).im = 1 := by
            simp [Complex.mul_im, him]
          refine ⟨show 0 < ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re by
            rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; norm_num at this
        have h3 : JoinedIn U (2 + I) 2 := hseg (2 + I) 2 h2I h2U fun t ht => by
          have hre : ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re = 2 := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
        exact (h1.trans h2).trans h3
    · 
      set w : ℂ := (2 : ℂ) + I * (z.im : ℂ)
      have hw : w ∈ U := by
        refine ⟨by simp [w], ?_⟩
        intro h1; have := congrArg Complex.re h1; simp [w] at this
      have h1 : JoinedIn U z w := hseg z w hz hw fun t ht => by
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * w).re = (1 - t) * z.re + 2 * t := by
          simp [w, Complex.mul_re]; ring
        have him' : ((1 - (t : ℂ)) * z + (t : ℂ) * w).im = z.im := by
          simp [w, Complex.mul_im]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * w).re by
          rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2], ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; exact him this
      have h2 : JoinedIn U w 2 := hseg w 2 hw h2U fun t ht => by
        have hre : ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re = 2 := by
          simp [w, Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨2, h2U, fun z hz => (hjoin2 z hz).symm⟩
  exact hpc.isConnected.isPreconnected

theorem riemannZeta_sub_pole_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) =
      1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hLHS_an : AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hz1 : z ≠ 1 := hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have hE_meas : Measurable (fun t : ℝ => -((fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖-((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact norm_fractNat_le_one (zero_le_one.trans ht)
  have hRHS_an : AnalyticOnNhd ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U := by
    have h1 := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
    have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ), (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
      funext z
      have hneg : (fun t : ℝ => (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
          fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by funext t; ring
      rw [hneg, integral_neg]
      ring
    rw [hEq] at h1
    exact h1.mono (fun z hz => hz.1)
  have hEq_gt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta z - 1 / (z - 1) =
        1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    intro z hz
    have hL_eq : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have h1 := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz
      rw [ArithmeticFunction.LSeries_zeta_eq] at h1
      exact h1
    have hsum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z := by
      have h1 := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]
    have hbd_step : ∀ t : ℝ, 1 ≤ t → ‖Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1 * t := by
      intro t ht
      rw [stepSum_const_one, one_mul, Complex.norm_natCast]
      exact Nat.floor_le (zero_le_one.trans ht)
    have hmel := Stage3RealAnalyticLandau.LSeries_sub_pole_eq_mellin_error hbd_step hz hsum
    rw [hL_eq] at hmel
    rw [hmel]
    have hpt : (fun t : ℝ => (Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t - (t : ℂ)) *
          (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t
      rw [stepSum_const_one]
      unfold fractNat
      push_cast
      ring
    rw [hpt, integral_neg]
    ring
  have hEv : (fun z : ℂ => riemannZeta z - 1 / (z - 1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hEq_gt1 z hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, fun h => by
    have := congrArg Complex.re h; norm_num at this⟩
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_re_pos_sdiff_one
    h2U hEv ⟨hs, hs1⟩

lemma norm_eulerMaclaurin_tail_le {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hre : -s.re - 1 < -1 := by linarith
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hre ha0
  have hint_val : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt hre ha0]
    have h1 : -s.re - 1 + 1 = -s.re := by ring
    rw [h1]; field_simp [hs.ne']
  calc ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun t ht => ?_
        · have hint_full : IntegrableOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
            Stage3RealAnalyticLandau.integrableOn_mellin_of_rpow_bound
              (Complex.measurable_ofReal.comp measurable_fractNat)
              (fun u hu => by simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans hu)) hs
          exact (hint_full.mono_set (Ioi_subset_Ioi ha)).norm
        · have ht0 : 0 < t := ha0.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre' : (-s - 1).re = -s.re - 1 := by simp
          rw [hre']
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (norm_fractNat_le_one ht0.le)
    _ = a ^ (-s.re) / s.re := hint_val

theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs hs1
  have hzeta : riemannZeta s =
      1 / (s - 1) + 1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    linear_combination hem
  have htail := norm_eulerMaclaurin_tail_le le_rfl hs
  rw [Real.one_rpow] at htail
  rw [hzeta]
  calc ‖1 / (s - 1) + 1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ‖1 / (s - 1) + 1‖ + ‖s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (‖1 / (s - 1)‖ + ‖(1 : ℂ)‖) + ‖s‖ * ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ := by
        rw [norm_mul]; gcongr; exact norm_add_le _ _
    _ ≤ (1 / ‖s - 1‖ + 1) + ‖s‖ * (1 / s.re) := by
        rw [norm_div, norm_one]; gcongr
    _ = 1 / ‖s - 1‖ + 1 + ‖s‖ / s.re := by ring

theorem norm_riemannZeta_strip_le {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 3 * (|s.im| + 2) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h, Complex.one_im, abs_zero] at him; linarith
  have hbd := norm_riemannZeta_le_of_re_pos hs0 hs1
  have hsub_ge : 1 ≤ ‖s - 1‖ := by
    have h1 := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith
  have hinv_le : 1 / ‖s - 1‖ ≤ 1 := (div_le_one (by linarith)).mpr hsub_ge
  have hnorm_s : ‖s‖ ≤ |s.im| + 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at h1
    linarith
  have hdiv_le : ‖s‖ / s.re ≤ 2 * (|s.im| + 2) := by
    rw [div_le_iff₀ hs0]
    nlinarith [abs_nonneg s.im]
  linarith

theorem riemannZeta_real_bounds {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs0 hs1
  have hreal_int : ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
      (((∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    exact Complex.ofRealCLM.integral_comp_comm (by
      have hre : -σ - 1 < -1 := by linarith
      refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
        ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le)
  have hzeta_real : riemannZeta (σ : ℂ) =
      (((1 / (σ - 1) + 1 - σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have h1 : riemannZeta (σ : ℂ) =
        1 / ((σ : ℂ) - 1) + 1 - (σ : ℂ) * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) := by
      linear_combination hem
    rw [h1, hreal_int]
    push_cast; rfl
  have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _)
  have hint_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
    have hre : -σ - 1 < -1 := by linarith
    have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hre zero_lt_one
    have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
      refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
    have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
      rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
      have h1 : -σ - 1 + 1 = -σ := by ring
      rw [h1]; field_simp [(by linarith : σ ≠ 0)]
    rw [← hval]
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
  rw [hzeta_real, Complex.ofReal_im, Complex.ofReal_re]
  have hσ_pos : 0 < σ := by linarith
  have hσ1_ne : σ - 1 ≠ 0 := by linarith
  have hupper : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [hσ1_ne]; ring
  have hmul_le : σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hint_le hσ_pos.le
    rw [mul_one_div_cancel hσ_pos.ne'] at h1
    exact h1
  refine ⟨rfl, ?_, ?_⟩
  · linarith
  · linarith [mul_nonneg hσ_pos.le hint_nn]

private lemma norm_LSeries_le_riemannZeta_real {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

theorem norm_riemannZeta_and_inv_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have h1 : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    refine norm_LSeries_le_riemannZeta_real (fun n => ?_) hσ t
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [ArithmeticFunction.zeta_apply, hn]
  have h2 : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
    have hinv : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have hne : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re hs.le
      rw [div_eq_iff hne, mul_comm, hmul]
    rw [hinv]
    exact norm_LSeries_le_riemannZeta_real norm_moebius_le_one hσ t
  exact ⟨h1, h2, (riemannZeta_real_bounds hσ).2.2⟩

set_option maxHeartbeats 2000000 in
theorem negLogDerivZeta_real_le {σ : ℝ} (hσ : 1 < σ) :
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hE_meas : Measurable (fun t : ℝ => ((fractNat t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_fractNat
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht; simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans ht)
  
  have hI_d := Stage3RealAnalyticLandau.hasDerivAt_mellin_of_rpow_bound hE_meas zero_le_one hE_bd hs0
  have hEq : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z : ℂ =>
      1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with z hz
    linear_combination riemannZeta_sub_pole_eq_eulerMaclaurin hz.1 hz.2
  have hpole_d : HasDerivAt (fun z : ℂ => 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) := by
    have h1 := ((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (sub_ne_zero.mpr hs1)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [one_div])).congr_deriv ?_
    ring
  have hzeta_d : deriv riemannZeta (σ : ℂ) =
      -1 / ((σ : ℂ) - 1) ^ 2 -
        (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
        (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [hEq.deriv_eq]
    have h1 := (hpole_d.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul hI_d)
    rw [h1.deriv]
    ring
  
  have hint_real1 : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
    have hre : -σ - 1 < -1 := by linarith
    refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
      ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
  have hreal1 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re =
      ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real1
    simpa [Complex.ofRealCLM_apply] using congrArg Complex.re hcomm
  have hint_real2 : IntegrableOn (fun t : ℝ => -(fractNat t * Real.log t * t ^ (-σ - 1))) (Ioi (1 : ℝ)) := by
    set e : ℝ := (σ - 1) / 2
    have he0 : 0 < e := by dsimp only [e]; linarith
    have hre : e - σ - 1 < -1 := by dsimp only [e]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt hre zero_lt_one).const_mul e⁻¹).mono'
      (((measurable_fractNat.mul Real.measurable_log).mul (measurable_id.pow_const _)).neg.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le)
      (Real.log_nonneg ht1.le)) (Real.rpow_nonneg ht0.le _))]
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    have hcomb : t ^ e * t ^ (-σ - 1) = t ^ (e - σ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h1 : fractNat t * Real.log t ≤ 1 * (e⁻¹ * t ^ e) :=
      mul_le_mul (fractNat_lt_one t).le hlog (Real.log_nonneg ht1.le) zero_le_one
    calc fractNat t * Real.log t * t ^ (-σ - 1)
        ≤ (1 * (e⁻¹ * t ^ e)) * t ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      _ = e⁻¹ * (t ^ e * t ^ (-σ - 1)) := by ring
      _ = e⁻¹ * t ^ (e - σ - 1) := by rw [hcomb]
  have hreal2 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
        (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re =
      -(∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)))
        (fun t : ℝ => (((-(fractNat t * Real.log t * t ^ (-σ - 1)) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real2
    simpa [Complex.ofRealCLM_apply, integral_neg] using congrArg Complex.re hcomm
  have hneg_deriv_re : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have h1 : (-deriv riemannZeta (σ : ℂ)).re =
        1 / (σ - 1) ^ 2 +
          (∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1)) -
          σ * (∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
      rw [hzeta_d]
      have hp : (1 / ((σ : ℂ) - 1) ^ 2).re = 1 / (σ - 1) ^ 2 := by
        have hcast : ((σ : ℂ) - 1) ^ 2 = ((((σ - 1) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [neg_sub, Complex.sub_re, Complex.re_ofReal_mul, hreal1, hreal2]
      have hp' : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
        rw [neg_div, Complex.neg_re, hp]
      rw [hp']
      ring
    rw [h1]
    have hint1_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
      have hre : -σ - 1 < -1 := by linarith
      have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt hre zero_lt_one
      have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
        refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
        rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
      have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
        rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
        have h2 : -σ - 1 + 1 = -σ := by ring
        rw [h2]; field_simp [(by linarith : σ ≠ 0)]
      rw [← hval]
      refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
    have hint2_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      exact mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.log_nonneg ht1.le))
        (Real.rpow_nonneg ht0.le _)
    nlinarith
  
  obtain ⟨hz_im, hz_ge, _⟩ := riemannZeta_real_bounds hσ
  have hz_pos : 0 < (riemannZeta (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hz_ge
  have hz_eq : riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hz_im])
  unfold Stage3ZeroFreeRegion.negLogDerivZeta
  rw [hz_eq, Complex.div_ofReal_re]
  have hσ1_pos : 0 < σ - 1 := by linarith
  have hσ_pos : 0 < σ := by linarith
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := by
        refine div_le_div₀ (by positivity) hneg_deriv_re (by positivity) hz_ge
    _ = 1 / (σ - 1) + (σ - 1) / σ := by
        field_simp [hσ1_pos.ne', hσ_pos.ne']
    _ ≤ 1 / (σ - 1) + 1 := by
        have hfrac : (σ - 1) / σ ≤ 1 := (div_le_one hσ_pos).mpr (by linarith)
        linarith

theorem norm_negLogDerivZeta_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖Stage3ZeroFreeRegion.negLogDerivZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤
      (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ∧
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  refine ⟨?_, negLogDerivZeta_real_le hσ⟩
  rw [Stage3ZeroFreeRegion.negLogDerivZeta_eq_LSeries hs,
    Stage3ZeroFreeRegion.negLogDerivZeta_eq_LSeries hsσ]
  have hsumσ := ArithmeticFunction.LSeriesSummable_vonMangoldt hsσ
  have hsumt := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  unfold LSeries
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumσ]
  refine (norm_tsum_le_tsum_norm hsumt.norm).trans ?_
  refine hsumt.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsumσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
    rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma numerical_dlvp_closing : 87 + 40 * Real.log (48000 : ℝ) < 1000 := by
  have hpow : (48000 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
  have hlog : Real.log (48000 : ℝ) ≤ 16 * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 48000) hpow
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  linarith

set_option maxHeartbeats 2000000 in
theorem riemannZeta_zeroFree_large_im {s : ℂ} (him : 4 ≤ |s.im|)
    (hre : 1 - 1 / (14000 * Real.log (|s.im| + 2)) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  intro hz
  
  have hlt1 : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hz
  set γ : ℝ := s.im
  set β : ℝ := s.re
  set L : ℝ := Real.log (|γ| + 2)
  have hL_gt1 : 1 < L := by
    have h6 : Real.exp 1 < |γ| + 2 := by linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) h6)
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  set δ : ℝ := 1 / (2000 * L)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hβ_gt : 7 / 8 < β := by
    have h1 : 1 / (14000 * L) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  set σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hσ_le : σ ≤ 5 / 4 := by linarith
  
  set s₁ : ℂ := (σ : ℂ) + I * (γ : ℂ)
  have hs₁_re : s₁.re = σ := by simp [s₁]
  have hs₁_im : s₁.im = γ := by simp [s₁]
  have hs₁_an : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall s₁ (1 / 2)) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton (x := (1 : ℂ)))).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    intro h1
    rw [h1] at hz
    have him_diff := Complex.abs_im_le_norm (1 - s₁)
    rw [Complex.sub_im, Complex.one_im, hs₁_im] at him_diff
    have hge4 : 4 ≤ |0 - γ| := by simpa [abs_neg] using him
    linarith
  have hs₁_nz : riemannZeta s₁ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs₁_re]; linarith)
  set M₁ : ℝ := 12 * (|γ| + 2) / δ
  have hM₁_ge1 : 1 ≤ M₁ := by
    dsimp only [M₁]
    rw [le_div_iff₀ hδ_pos]
    linarith [abs_nonneg γ]
  have hs₁_bd : ∀ z ∈ Metric.closedBall s₁ (1 / 2), ‖riemannZeta z‖ ≤ M₁ * ‖riemannZeta s₁‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm (z - s₁)).trans hz))
    have him_diff := (abs_le.mp ((Complex.abs_im_le_norm (z - s₁)).trans hz))
    rw [Complex.sub_re, hs₁_re] at hre_diff
    rw [Complex.sub_im, hs₁_im] at him_diff
    have hz_re_lo : 1 / 2 ≤ z.re := by linarith
    have hz_re_hi : z.re ≤ 2 := by linarith
    have hz_im_lo : 1 ≤ |z.im| := by
      have : |γ| - 1 / 2 ≤ |z.im| := by
        have htri : |γ| ≤ |z.im| + |z.im - γ| := by
          have := abs_sub_le γ z.im 0
          linarith [abs_sub_comm γ z.im, show |γ - 0| = |γ| by simp, show |z.im - 0| = |z.im| by simp]
        linarith [(abs_le.mpr him_diff)]
      linarith
    have hz_im_hi : |z.im| ≤ |γ| + 1 / 2 := by
      have htri : |z.im| ≤ |γ| + |z.im - γ| := by
        simpa [add_sub_cancel] using abs_add_le γ (z.im - γ)
      linarith [(abs_le.mpr him_diff)]
    have hz_strip : ‖riemannZeta z‖ ≤ 6 * (|γ| + 2) := by
      have h := norm_riemannZeta_strip_le hz_re_lo hz_re_hi hz_im_lo
      linarith
    have hinv_s₁ : ‖1 / riemannZeta s₁‖ ≤ 2 / δ := by
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 γ
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      have hle : σ / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact (h.2.1.trans h.2.2).trans hle
    have h1 : ‖riemannZeta z‖ / ‖riemannZeta s₁‖ ≤ M₁ := by
      rw [← norm_div, show riemannZeta z / riemannZeta s₁ = riemannZeta z * (1 / riemannZeta s₁) by ring,
        norm_mul]
      calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₁‖
          ≤ (6 * (|γ| + 2)) * (2 / δ) :=
            mul_le_mul hz_strip hinv_s₁ (norm_nonneg _) (by positivity)
        _ = M₁ := by dsimp only [M₁]; ring
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₁_nz)).mp h1
  have hs₁_zeros : ∀ ρ ∈ Metric.closedBall s₁ (1 / 4), riemannZeta ρ = 0 → ρ.re ≤ s₁.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hs₁_re] at hgt; linarith) hρ0
  have hs_mem : s ∈ Metric.closedBall s₁ (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : s - s₁ = (((β - σ : ℝ) : ℂ)) := Complex.ext (by simp [s₁, β]) (by simp [s₁, γ])
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hlandau₁ := landau_negLogDeriv_le_one_zero (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM₁_ge1 hs₁_an hs₁_nz hs₁_bd hs₁_zeros hs_mem hz
  have hs₁_sub_s : s₁ - s = (((σ - β : ℝ) : ℂ)) := Complex.ext (by simp [s₁, β]) (by simp [s₁, γ])
  have hre_inv : (1 / (s₁ - s)).re = 1 / (σ - β) := by
    rw [hs₁_sub_s, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre_err : (s₁ - s).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [hs₁_sub_s, Complex.ofReal_re, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    have hle : σ - β ≤ 1 / 4 := by dsimp only [σ]; linarith
    linarith
  have hbound₁ : (Stage3ZeroFreeRegion.negLogDerivZeta s₁).re ≤
      8 * Real.log M₁ + 1 - 1 / (σ - β) := by
    unfold Stage3ZeroFreeRegion.negLogDerivZeta
    rw [hre_inv] at hlandau₁
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8] at hlandau₁
    linarith
  
  set s₂ : ℂ := (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ)
  have hs₂_re : s₂.re = σ := by simp [s₂]
  have hs₂_im : s₂.im = 2 * γ := by simp [s₂]
  have hs₂_an : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall s₂ (1 / 2)) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton (x := (1 : ℂ)))).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    intro h1
    rw [h1] at hz
    have him_diff := Complex.abs_im_le_norm (1 - s₂)
    rw [Complex.sub_im, Complex.one_im, hs₂_im] at him_diff
    have hge8 : 8 ≤ |0 - 2 * γ| := by
      rw [zero_sub, abs_neg, abs_mul, abs_of_pos two_pos]; linarith
    linarith
  have hs₂_nz : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re]; linarith)
  set M₂ : ℝ := 24 * (|γ| + 2) / δ
  have hM₂_ge1 : 1 ≤ M₂ := by
    dsimp only [M₂]
    rw [le_div_iff₀ hδ_pos]
    linarith [abs_nonneg γ]
  have hs₂_bd : ∀ z ∈ Metric.closedBall s₂ (1 / 2), ‖riemannZeta z‖ ≤ M₂ * ‖riemannZeta s₂‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hz))
    have him_diff := (abs_le.mp ((Complex.abs_im_le_norm (z - s₂)).trans hz))
    rw [Complex.sub_re, hs₂_re] at hre_diff
    rw [Complex.sub_im, hs₂_im] at him_diff
    have hz_re_lo : 1 / 2 ≤ z.re := by linarith
    have hz_re_hi : z.re ≤ 2 := by linarith
    have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_pos two_pos]
    have hz_im_lo : 1 ≤ |z.im| := by
      have htri : |2 * γ| ≤ |z.im| + |z.im - 2 * γ| := by
        have := abs_sub_le (2 * γ) z.im 0
        linarith [abs_sub_comm (2 * γ) z.im, show |2 * γ - 0| = |2 * γ| by simp,
          show |z.im - 0| = |z.im| by simp]
      linarith [(abs_le.mpr him_diff)]
    have hz_im_hi : |z.im| ≤ 2 * |γ| + 1 / 2 := by
      have htri : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by
        simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      linarith [(abs_le.mpr him_diff)]
    have hz_strip : ‖riemannZeta z‖ ≤ 12 * (|γ| + 2) := by
      have h := norm_riemannZeta_strip_le hz_re_lo hz_re_hi hz_im_lo
      linarith
    have hinv_s₂ : ‖1 / riemannZeta s₂‖ ≤ 2 / δ := by
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 (2 * γ)
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      have hle : σ / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact (h.2.1.trans h.2.2).trans hle
    have h1 : ‖riemannZeta z‖ / ‖riemannZeta s₂‖ ≤ M₂ := by
      rw [← norm_div, show riemannZeta z / riemannZeta s₂ = riemannZeta z * (1 / riemannZeta s₂) by ring,
        norm_mul]
      calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₂‖
          ≤ (12 * (|γ| + 2)) * (2 / δ) :=
            mul_le_mul hz_strip hinv_s₂ (norm_nonneg _) (by positivity)
        _ = M₂ := by dsimp only [M₂]; ring
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₂_nz)).mp h1
  have hs₂_zeros : ∀ ρ ∈ Metric.closedBall s₂ (1 / 4), riemannZeta ρ = 0 → ρ.re ≤ s₂.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re] at hgt; linarith) hρ0
  have hbound₂ : (Stage3ZeroFreeRegion.negLogDerivZeta s₂).re ≤ 8 * Real.log M₂ := by
    have h := landau_negLogDeriv_le (r := 1 / 4) (R := 1 / 2)
      (by norm_num) (by norm_num) hM₂_ge1 hs₂_an hs₂_nz hs₂_bd hs₂_zeros
    unfold Stage3ZeroFreeRegion.negLogDerivZeta
    have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
    rw [h8] at h
    exact h
  
  have hbound₀ : (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := negLogDerivZeta_real_le hσ1
    have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hσ_sub] at h
  
  have h341 := Stage3ZeroFreeRegion.three_four_one_zeta_re_nonneg hσ1 γ
  have h2it : (σ : ℂ) + 2 * I * (γ : ℂ) = s₂ := by dsimp only [s₂]; push_cast; ring
  rw [h2it] at h341
  
  have hM₁_le_M₂ : M₁ ≤ M₂ := by
    dsimp only [M₁, M₂]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg γ]) hδ_pos.le
  have hlogM₁ : Real.log M₁ ≤ Real.log M₂ := Real.log_le_log (by linarith) hM₁_le_M₂
  have hlogM₂ : Real.log M₂ ≤ Real.log (48000 : ℝ) + 2 * L := by
    have hL_le : L ≤ |γ| + 2 := (Real.log_le_sub_one_of_pos (by linarith [abs_nonneg γ])).trans (by linarith)
    have hM₂_le : M₂ ≤ 48000 * (|γ| + 2) ^ 2 := by
      have hM₂_eq : M₂ = 48000 * (|γ| + 2) * L := by
        dsimp only [M₂, δ]; field_simp [hL_pos.ne']; ring
      rw [hM₂_eq]
      nlinarith [abs_nonneg γ]
    calc Real.log M₂ ≤ Real.log (48000 * (|γ| + 2) ^ 2) := Real.log_le_log (by linarith) hM₂_le
      _ = Real.log (48000 : ℝ) + Real.log ((|γ| + 2) ^ 2) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log (48000 : ℝ) + 2 * L := by rw [Real.log_pow]; push_cast; rfl
  
  have herr_strict : 7 + 32 * Real.log M₁ + 8 * Real.log M₂ < 1 / (2 * δ) := by
    have h1000 : 1000 * L = 1 / (2 * δ) := by
      dsimp only [δ]; field_simp [hL_pos.ne']; ring
    have hcomb : 7 + 32 * Real.log M₁ + 8 * Real.log M₂ ≤ (87 + 40 * Real.log (48000 : ℝ)) * L := by
      nlinarith [hlogM₁, hlogM₂, hL_gt1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 48000)]
    have h2 : (87 + 40 * Real.log (48000 : ℝ)) * L < 1000 * L :=
      mul_lt_mul_of_pos_right numerical_dlvp_closing hL_pos
    linarith
  have hineq_strict : 4 / (σ - β) < 7 / (2 * δ) := by
    have h1 : 4 / (σ - β) < 3 / δ + 1 / (2 * δ) := by
      have h4 : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
      have h3 : 3 * (1 / δ) = 3 / δ := by ring
      linarith
    have h2 : 3 / δ + 1 / (2 * δ) = 7 / (2 * δ) := by field_simp [hδ_pos.ne']; ring
    linarith
  have hσβ_pos : 0 < σ - β := by linarith
  have hmul_strict : 8 * δ < 7 * (σ - β) := by
    have h := (div_lt_div_iff₀ hσβ_pos (by positivity : (0 : ℝ) < 2 * δ)).mp hineq_strict
    linarith
  have hβ_strict : β < 1 - δ / 7 := by dsimp only [σ] at hmul_strict; linarith
  have hδ7 : δ / 7 = 1 / (14000 * L) := by
    dsimp only [δ]; field_simp [hL_pos.ne']; ring
  linarith

theorem riemannZeta_zeroFree_bounded_im :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ s : ℂ, |s.im| ≤ 4 → 1 - ε₀ ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  set K : Set ℂ := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ 4}
  have hK_comp : IsCompact K := by
    have hsub : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-4 : ℝ) 4) := by
      ext z
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by
          apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [hsub]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hfin : (K ∩ riemannZetaZeros).Finite := hK_comp.inter_riemannZetaZeros_finite
  set F : Finset ℂ := hfin.toFinset
  
  have hall_pos : ∀ z ∈ F, 0 < 1 - z.re := by
    intro z hz
    have hmem : z ∈ K ∩ riemannZetaZeros := hfin.mem_toFinset.mp hz
    have hz0 : riemannZeta z = 0 := mem_riemannZetaZeros.mp hmem.2
    have hlt : z.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz0
    linarith
  by_cases hF : F.Nonempty
  · set m : ℝ := F.inf' hF (fun z => 1 - z.re)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hF).mpr hall_pos
    refine ⟨min (1 / 4) (m / 2), by positivity, fun s him hre _ hz => ?_⟩
    have hlt1 : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz
    have hsK : s ∈ K := ⟨by linarith [min_le_left (1 / 4 : ℝ) (m / 2)], hlt1.le, him⟩
    have hsF : s ∈ F := hfin.mem_toFinset.mpr ⟨hsK, mem_riemannZetaZeros.mpr hz⟩
    have hm_le : m ≤ 1 - s.re := Finset.inf'_le (fun z => 1 - z.re) hsF
    linarith [min_le_right (1 / 4 : ℝ) (m / 2)]
  · refine ⟨1 / 4, by norm_num, fun s him hre _ hz => ?_⟩
    have hlt1 : s.re < 1 := by
      by_contra hge; push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hz
    have hsK : s ∈ K := ⟨by linarith, hlt1.le, him⟩
    have hsF : s ∈ F := hfin.mem_toFinset.mpr ⟨hsK, mem_riemannZetaZeros.mpr hz⟩
    exact hF ⟨s, hsF⟩

theorem riemannZeta_deLaValleePoussin_zeroFree :
    ∃ c : ℝ, 0 < c ∧
      ∀ s : ℂ, 1 - c / Real.log (|s.im| + 2) ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  obtain ⟨ε₀, hε₀, hbdd⟩ := riemannZeta_zeroFree_bounded_im
  set c : ℝ := min (1 / 14000) (ε₀ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun s hre hs1 => ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlog_pos : 0 < Real.log (|s.im| + 2) := lt_of_lt_of_le hlog2 hlog_ge
  by_cases him : 4 ≤ |s.im|
  · refine riemannZeta_zeroFree_large_im him ?_
    have hc1 : c ≤ 1 / 14000 := min_le_left _ _
    have hdiv : c / Real.log (|s.im| + 2) ≤ 1 / (14000 * Real.log (|s.im| + 2)) := by
      have h1 := div_le_div_of_nonneg_right hc1 hlog_pos.le
      linarith [show (1 / 14000 : ℝ) / Real.log (|s.im| + 2) =
          1 / (14000 * Real.log (|s.im| + 2)) by ring]
    linarith
  · push Not at him
    refine hbdd s him.le ?_ hs1
    have hc2 : c ≤ ε₀ * Real.log 2 := min_le_right _ _
    have hdiv : c / Real.log (|s.im| + 2) ≤ ε₀ := by
      rw [div_le_iff₀ hlog_pos]
      exact hc2.trans (mul_le_mul_of_nonneg_left hlog_ge hε₀.le)
    linarith

end RHDirect.Stage5ZetaZeroFree

end


noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage6EffectivePNT

def zetaReg (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))

def negLogDerivZetaReg (z : ℂ) : ℂ :=
  -deriv zetaReg z / zetaReg z

theorem zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg]

theorem zetaReg_eq_mul_riemannZeta {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    zetaReg z = (z - 1) * riemannZeta z := by
  unfold zetaReg
  rw [← Stage5ZetaZeroFree.riemannZeta_sub_pole_eq_eulerMaclaurin hz hz1]
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hne]
  ring

theorem differentiableOn_zetaReg : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re} := by
  have hE_meas : Measurable (fun t : ℝ => -((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp Stage5ZetaZeroFree.measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t →
      ‖-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact Stage5ZetaZeroFree.norm_fractNat_le_one (zero_le_one.trans ht)
  have hH_an := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
  have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ),
        (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
      fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    funext z
    have hneg : (fun t : ℝ => (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t; ring
    rw [hneg, integral_neg]; ring
  rw [hEq] at hH_an
  have hH_diff : DifferentiableOn ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) {z : ℂ | 0 < z.re} :=
    hH_an.differentiableOn
  unfold zetaReg
  exact (differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul hH_diff)

theorem negLogDerivZetaReg_eq_sub_pole {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1)
    (hnz : riemannZeta z ≠ 0) :
    negLogDerivZetaReg z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hev : zetaReg =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hz, hz1⟩] with w hw
    exact zetaReg_eq_mul_riemannZeta hw.1 hw.2
  have hdz : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz1).hasDerivAt
  have hderiv_eq : deriv zetaReg z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [hev.deriv_eq, hdz.deriv, one_mul]
  unfold negLogDerivZetaReg
  rw [hderiv_eq, zetaReg_eq_mul_riemannZeta hz hz1]
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hsub_ne, hnz]
  ring

theorem isOpen_re_pos_zetaReg_ne_zero :
    IsOpen {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousOn zetaReg {z : ℂ | 0 < z.re} := differentiableOn_zetaReg.continuousOn
  have hset : {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} =
      {z : ℂ | 0 < z.re} ∩ zetaReg ⁻¹' ({(0 : ℂ)}ᶜ) := by
    ext z; simp
  rw [hset]
  exact hcont.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl

theorem differentiableOn_negLogDerivZetaReg :
    DifferentiableOn ℂ negLogDerivZetaReg {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
  have hU := isOpen_re_pos_zetaReg_ne_zero
  have hsub : {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} ⊆ {z : ℂ | 0 < z.re} := fun _ hz => hz.1
  have hdiff : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} :=
    differentiableOn_zetaReg.mono hsub
  unfold negLogDerivZetaReg
  exact (hdiff.deriv hU).neg.div hdiff fun _ hz => hz.2

set_option maxHeartbeats 2000000 in
theorem negLogDerivZeta_zeroFree_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ s : ℂ, 1 - c₁ / Real.log (|s.im| + 2) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
        ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C₁ * (Real.log (|s.im| + 2)) ^ 2 := by
  obtain ⟨c₀, hc₀_pos, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  set c : ℝ := min c₀ (1 / 4) with hc_def
  have hc_pos : 0 < c := lt_min hc₀_pos (by norm_num)
  have hc_le_c₀ : c ≤ c₀ := min_le_left _ _
  have hc_le_qtr : c ≤ 1 / 4 := min_le_right _ _
  set c₁ : ℝ := c / 16 with hc₁_def
  have hc₁_pos : 0 < c₁ := by positivity
  set C_right : ℝ := 1 / c₁ + 1
  set C_left : ℝ := (16 / c) * (Real.log (112 / c) + 2)
  have h112_gt1 : (1 : ℝ) < 112 / c := by
    rw [one_lt_div hc_pos]; linarith
  have hC_left_pos : 0 < C_left := by
    have hlog_pos : 0 < Real.log (112 / c) := Real.log_pos h112_gt1
    positivity
  set C₁ : ℝ := max C_right C_left
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC_left_pos (le_max_right _ _)
  refine ⟨c₁, hc₁_pos, C₁, hC₁_pos, fun s hre_lo hre_hi him => ?_⟩
  set t : ℝ := s.im
  set L : ℝ := Real.log (|t| + 2) with hL_def
  have ht2_ge3 : (3 : ℝ) ≤ |t| + 2 := by linarith
  have ht2_pos : 0 < |t| + 2 := by linarith
  have hL_gt1 : 1 < L := by
    have h3 : Real.exp 1 < |t| + 2 := by linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) h3)
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  by_cases hright : 1 + c₁ / L ≤ s.re
  · 
    have hs_re_gt1 : 1 < s.re := by
      have : 0 < c₁ / L := div_pos hc₁_pos hL_pos
      linarith
    have hs_eq : s = (s.re : ℂ) + I * (t : ℂ) := by
      apply Complex.ext <;> simp [t]
    have hbd := Stage5ZetaZeroFree.norm_negLogDerivZeta_of_one_lt_re hs_re_gt1 t
    have hnorm_le : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + 1 := by
      have h1 := hbd.1.trans hbd.2
      unfold Stage3ZeroFreeRegion.negLogDerivZeta at h1
      rwa [← hs_eq] at h1
    have hinv_le : 1 / (s.re - 1) ≤ L / c₁ := by
      rw [div_le_div_iff₀ (by linarith) hc₁_pos, one_mul]
      have h1 : c₁ / L ≤ s.re - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
      rw [div_mul_cancel₀ _ hL_pos.ne'] at h2
      linarith
    have hL_le_L2 : L ≤ L ^ 2 := by nlinarith
    have h1_le_L2 : 1 ≤ L ^ 2 := by nlinarith
    have hC_right_le : C_right ≤ C₁ := le_max_left _ _
    calc ‖-deriv riemannZeta s / riemannZeta s‖
        ≤ 1 / (s.re - 1) + 1 := hnorm_le
      _ ≤ (1 / c₁) * L + 1 := by linarith [show L / c₁ = (1 / c₁) * L by ring]
      _ ≤ (1 / c₁) * L ^ 2 + 1 * L ^ 2 := by
          have h1 : (1 / c₁) * L ≤ (1 / c₁) * L ^ 2 :=
            mul_le_mul_of_nonneg_left hL_le_L2 (by positivity)
          linarith
      _ = C_right * L ^ 2 := by dsimp only [C_right]; ring
      _ ≤ C₁ * L ^ 2 := mul_le_mul_of_nonneg_right hC_right_le (sq_nonneg L)
  · 
    push Not at hright
    set η : ℝ := c / (8 * L) with hη_def
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 32 := by
      dsimp only [η]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set R_open : ℝ := 5 * η
    set R : ℝ := 4 * η
    set r : ℝ := 2 * η
    have hR_open_pos : 0 < R_open := by positivity
    have hR_pos : 0 < R := by positivity
    have hrR : r < R := by dsimp only [r, R]; linarith
    set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + I * (t : ℂ) with hs₀_def
    have hs₀_re : s₀.re = 1 + η := by simp [s₀]
    have hs₀_im : s₀.im = t := by simp [s₀]
    
    have hball_ne1 : ∀ z ∈ Metric.ball s₀ R_open, z ≠ 1 := by
      intro z hz h1
      subst h1
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have him_diff := (Complex.abs_im_le_norm ((1 : ℂ) - s₀)).trans_lt hz
      rw [Complex.sub_im, Complex.one_im, hs₀_im, zero_sub, abs_neg] at him_diff
      have hR_lt : R_open < 1 := by dsimp only [R_open]; linarith
      linarith
    have hball_nz : ∀ z ∈ Metric.ball s₀ R_open, riemannZeta z ≠ 0 := by
      intro z hz
      have hz1 : z ≠ 1 := hball_ne1 z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz.le)
      have him_diff := abs_le.mp ((Complex.abs_im_le_norm (z - s₀)).trans hz.le)
      rw [Complex.sub_re, hs₀_re] at hre_diff
      rw [Complex.sub_im, hs₀_im] at him_diff
      have hz_im_le : |z.im| ≤ |t| + 1 / 2 := by
        have htri : |z.im| ≤ |t| + |z.im - t| := by
          simpa [add_sub_cancel] using abs_add_le t (z.im - t)
        have hR_le_half : R_open ≤ 1 / 2 := by dsimp only [R_open]; linarith
        linarith [abs_le.mpr him_diff]
      have hlog_le : Real.log (|z.im| + 2) ≤ 2 * L := by
        have hsq : |z.im| + 2 ≤ (|t| + 2) ^ 2 := by nlinarith
        have h1 := Real.log_le_log (by linarith [abs_nonneg z.im]) hsq
        rw [Real.log_pow] at h1
        simpa [L] using h1
      have hlogz_pos : 0 < Real.log (|z.im| + 2) :=
        Real.log_pos (by linarith [abs_nonneg z.im])
      have hdiv_ge : c / (2 * L) ≤ c₀ / Real.log (|z.im| + 2) := by
        calc c / (2 * L) ≤ c / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_left hc_pos.le hlogz_pos hlog_le
          _ ≤ c₀ / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_right hc_le_c₀ hlogz_pos.le
      have h4η : 4 * η = c / (2 * L) := by dsimp only [η]; ring
      have hz_re_ge : 1 - c₀ / Real.log (|z.im| + 2) ≤ z.re := by
        dsimp only [R_open] at hre_diff
        linarith
      exact hzf₀ z hz_re_ge hz1
    have hball_diff : DifferentiableOn ℂ riemannZeta (Metric.ball s₀ R_open) := fun z hz =>
      (differentiableAt_riemannZeta (hball_ne1 z hz)).differentiableWithinAt
    
    obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
      Stage5ZetaZeroFree.exists_holomorphic_log_ball hR_open_pos hball_diff hball_nz
    have hcb_sub : Metric.closedBall s₀ R ⊆ Metric.ball s₀ R_open :=
      Metric.closedBall_subset_ball (by dsimp only [R, R_open]; linarith)
    have hLog_diff_cb : DifferentiableOn ℂ Log (Metric.closedBall s₀ R) := fun z hz =>
      (hLog_d z (hcb_sub hz)).differentiableAt.differentiableWithinAt
    
    set M : ℝ := (Real.log (112 / c) + 2) * L with hM_def
    have hLog_re_le : ∀ z ∈ Metric.closedBall s₀ R, (Log z).re ≤ M := by
      intro z hz
      have hz_ball : z ∈ Metric.ball s₀ R_open := hcb_sub hz
      have hz1 : z ≠ 1 := hball_ne1 z hz_ball
      have hznz : riemannZeta z ≠ 0 := hball_nz z hz_ball
      have hs₀_nz : riemannZeta s₀ ≠ 0 := hball_nz s₀ (Metric.mem_ball_self hR_open_pos)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz)
      have him_diff := abs_le.mp ((Complex.abs_im_le_norm (z - s₀)).trans hz)
      rw [Complex.sub_re, hs₀_re] at hre_diff
      rw [Complex.sub_im, hs₀_im] at him_diff
      have hR_le_8 : R ≤ 1 / 8 := by dsimp only [R]; linarith
      have hz_re_lo : 1 / 2 ≤ z.re := by linarith
      have hz_re_hi : z.re ≤ 2 := by linarith
      have hz_im_lo : 1 / 2 ≤ |z.im| := by
        have htri : |t| ≤ |z.im| + |z.im - t| := by
          have := abs_sub_le t z.im 0
          linarith [abs_sub_comm t z.im, show |t - 0| = |t| by simp, show |z.im - 0| = |z.im| by simp]
        linarith [abs_le.mpr him_diff]
      have hz_im_hi : |z.im| ≤ |t| + 1 / 8 := by
        have htri : |z.im| ≤ |t| + |z.im - t| := by
          simpa [add_sub_cancel] using abs_add_le t (z.im - t)
        linarith [abs_le.mpr him_diff]
      have hz_bd : ‖riemannZeta z‖ ≤ 7 * (|t| + 2) := by
        have h1 := Stage5ZetaZeroFree.norm_riemannZeta_le_of_re_pos (by linarith : 0 < z.re) hz1
        have hsub_ge : 1 / 2 ≤ ‖z - 1‖ := by
          have := Complex.abs_im_le_norm (z - 1)
          simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
          linarith
        have hinv_le : 1 / ‖z - 1‖ ≤ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < ‖z - 1‖)]; linarith
        have hnorm_z : ‖z‖ ≤ 2 * (|t| + 2) := by
          have := Complex.norm_le_abs_re_add_abs_im z
          rw [abs_of_pos (by linarith : 0 < z.re)] at this
          linarith
        have hdiv_le : ‖z‖ / z.re ≤ 4 * (|t| + 2) := by
          rw [div_le_iff₀ (by linarith : 0 < z.re)]
          nlinarith
        linarith
      have hinv_s₀ : ‖1 / riemannZeta s₀‖ ≤ 16 * L / c := by
        have h := Stage5ZetaZeroFree.norm_riemannZeta_and_inv_of_one_lt_re (by linarith : 1 < 1 + η) t
        have h1 := h.2.1.trans h.2.2
        have hsub : (1 + η) - 1 = η := by ring
        rw [hsub] at h1
        have hs₀_eq' : ((1 + η : ℝ) : ℂ) + I * (t : ℂ) = s₀ := rfl
        rw [hs₀_eq'] at h1
        have h2 : (1 + η) / η ≤ 2 / η := div_le_div_of_nonneg_right (by linarith) hη_pos.le
        have h3 : 2 / η = 16 * L / c := by dsimp only [η]; field_simp [hc_pos.ne', hL_pos.ne']; ring
        linarith
      have hratio_le : ‖riemannZeta z / riemannZeta s₀‖ ≤ (112 / c) * (|t| + 2) ^ 2 := by
        have hL_le_t2 : L ≤ |t| + 2 :=
          (Real.log_le_sub_one_of_pos ht2_pos).trans (by linarith)
        rw [show riemannZeta z / riemannZeta s₀ = riemannZeta z * (1 / riemannZeta s₀) by ring,
          norm_mul]
        calc ‖riemannZeta z‖ * ‖1 / riemannZeta s₀‖
            ≤ (7 * (|t| + 2)) * (16 * L / c) :=
              mul_le_mul hz_bd hinv_s₀ (norm_nonneg _) (by positivity)
          _ = (112 / c) * ((|t| + 2) * L) := by ring
          _ ≤ (112 / c) * ((|t| + 2) * (|t| + 2)) := by
              gcongr
          _ = (112 / c) * (|t| + 2) ^ 2 := by ring
      have hre_eq : (Log z).re = Real.log ‖riemannZeta z / riemannZeta s₀‖ := by
        have hexp : Real.exp (Log z).re = ‖riemannZeta z / riemannZeta s₀‖ := by
          rw [← Complex.norm_exp, hLog_exp z hz_ball]
        rw [← hexp, Real.log_exp]
      have hratio_pos : 0 < ‖riemannZeta z / riemannZeta s₀‖ :=
        norm_pos_iff.mpr (div_ne_zero hznz hs₀_nz)
      rw [hre_eq]
      calc Real.log ‖riemannZeta z / riemannZeta s₀‖
          ≤ Real.log ((112 / c) * (|t| + 2) ^ 2) := Real.log_le_log hratio_pos hratio_le
        _ = Real.log (112 / c) + Real.log ((|t| + 2) ^ 2) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (112 / c) + 2 * L := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ (Real.log (112 / c) + 2) * L := by
            nlinarith [Real.log_pos h112_gt1]
    
    have hs_dist : ‖s - s₀‖ ≤ r := by
      have hdiff : s - s₀ = (((s.re - (1 + η) : ℝ) : ℂ)) :=
        Complex.ext (by simp [s₀]) (by simp [s₀, t])
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hc₁_eq : c₁ / L = η / 2 := by dsimp only [c₁, η]; ring
      dsimp only [r]
      constructor <;> linarith
    have hbc := Stage5ZetaZeroFree.borelCaratheodory_deriv_le hR_pos hrR hLog_diff_cb hLog_re_le hs_dist
    have hs_ball : s ∈ Metric.ball s₀ R_open :=
      hcb_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hs_dist.trans hrR.le))
    rw [(hLog_d s hs_ball).deriv, hLog0, Complex.zero_re, sub_zero] at hbc
    have hcoeff : 2 * R / (R - r) ^ 2 = 16 * L / c := by
      dsimp only [R, r, η]
      field_simp [hc_pos.ne', hL_pos.ne']
      ring
    rw [hcoeff] at hbc
    have hneg_norm : ‖-deriv riemannZeta s / riemannZeta s‖ = ‖deriv riemannZeta s / riemannZeta s‖ := by
      rw [neg_div, norm_neg]
    rw [hneg_norm]
    calc ‖deriv riemannZeta s / riemannZeta s‖
        ≤ (16 * L / c) * M := hbc
      _ = C_left * L ^ 2 := by dsimp only [C_left, M]; ring
      _ ≤ C₁ * L ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg L)

theorem negLogDerivZeta_sub_pole_bounded_near_one :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      (∀ s : ℂ, 1 - c₂ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 →
        zetaReg s ≠ 0 ∧ ‖negLogDerivZetaReg s‖ ≤ C₂) ∧
      (∀ s : ℂ, 1 - c₂ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 → s ≠ 1 →
        ‖(-deriv riemannZeta s / riemannZeta s) - 1 / (s - 1)‖ ≤ C₂) := by
  obtain ⟨c₀, hc₀_pos, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set c₂ : ℝ := min (1 / 4) (c₀ / (2 * Real.log 3)) with hc₂_def
  have hc₂_pos : 0 < c₂ := lt_min (by norm_num) (by positivity)
  have hc₂_le_qtr : c₂ ≤ 1 / 4 := min_le_left _ _
  have hc₂_le_log : c₂ ≤ c₀ / (2 * Real.log 3) := min_le_right _ _
  set K : Set ℂ := {z : ℂ | 1 - c₂ ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1}
  have hK_comp : IsCompact K := by
    have hsub : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 - c₂) 2 ×ˢ Set.Icc (-1 : ℝ) 1) := by
      ext z
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext (by simp) (by simp)⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [hsub]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hK_sub : K ⊆ {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
    intro z hz
    have hz_re : 0 < z.re := by linarith [hz.1]
    refine ⟨hz_re, ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; rw [zetaReg_one]; exact one_ne_zero
    · rw [zetaReg_eq_mul_riemannZeta hz_re hz1]
      refine mul_ne_zero (sub_ne_zero.mpr hz1) ?_
      have hlog_le : Real.log (|z.im| + 2) ≤ Real.log 3 :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith [hz.2.2])
      have hlog_pos : 0 < Real.log (|z.im| + 2) :=
        Real.log_pos (by linarith [abs_nonneg z.im])
      have hdiv : c₂ ≤ c₀ / Real.log (|z.im| + 2) := by
        calc c₂ ≤ c₀ / (2 * Real.log 3) := hc₂_le_log
          _ ≤ c₀ / Real.log 3 := div_le_div_of_nonneg_left hc₀_pos.le hlog3_pos (by linarith)
          _ ≤ c₀ / Real.log (|z.im| + 2) := div_le_div_of_nonneg_left hc₀_pos.le hlog_pos hlog_le
      exact hzf₀ z (by linarith [hz.1]) hz1
  have hcont_K : ContinuousOn negLogDerivZetaReg K :=
    (differentiableOn_negLogDerivZetaReg.mono hK_sub).continuousOn
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont_K
  set C₂ : ℝ := max M 1
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c₂, hc₂_pos, C₂, hC₂_pos, ?_, ?_⟩
  · intro s hlo hhi him
    have hsK : s ∈ K := ⟨hlo, hhi, him⟩
    exact ⟨(hK_sub hsK).2, (hM s hsK).trans (le_max_left _ _)⟩
  · intro s hlo hhi him hs1
    have hsK : s ∈ K := ⟨hlo, hhi, him⟩
    have hs_re : 0 < s.re := (hK_sub hsK).1
    have hsnz : riemannZeta s ≠ 0 := by
      have hreg := (hK_sub hsK).2
      rw [zetaReg_eq_mul_riemannZeta hs_re hs1] at hreg
      exact (mul_ne_zero_iff.mp hreg).2
    rw [← negLogDerivZetaReg_eq_sub_pole hs_re hs1 hsnz]
    exact (hM s hsK).trans (le_max_left _ _)

def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * max (x - (n : ℝ)) 0

theorem psi1_nonneg (x : ℝ) : 0 ≤ psi1 x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_right _ _)

theorem psi1_eq_psi1Char_one (x : ℝ) :
    (psi1 x : ℂ) = Stage4ExplicitFormula.psi1Char (1 : DirichletCharacter ℂ 1) x := by
  unfold psi1 Stage4ExplicitFormula.psi1Char
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Stage2DirichletAP.principal_char_apply_nat (q := 1) n]
  simp

lemma negLogDerivL_one_eq_negLogDerivZeta (s : ℂ) :
    Stage3ZeroFreeRegion.negLogDerivL (1 : DirichletCharacter ℂ 1) s =
      Stage3ZeroFreeRegion.negLogDerivZeta s := by
  unfold Stage3ZeroFreeRegion.negLogDerivL Stage3ZeroFreeRegion.negLogDerivZeta
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  rw [hL]

set_option maxHeartbeats 2000000 in
theorem integral_boundary_rect_inv_sub_one {σ c T : ℝ} (hσ : σ < 1) (hc : 1 < c) (hT : 0 < T) :
    ((∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)) +
      I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) -
      I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * Real.pi * I := by
  set a : ℝ := c - 1
  set b : ℝ := 1 - σ
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb : 0 < b := by dsimp only [b]; linarith
  
  have hright : I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * I * (Real.arctan (T / a) : ℂ) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_r : ℝ → ℂ := fun t =>
      ((Real.log (a ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + I * (Real.arctan (t / a) : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt F_r (I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have hden_pos : 0 < a ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => Real.log (a ^ 2 + u ^ 2) / 2) (t / (a ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => a ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (a ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log hden_pos.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / a)) (a / (a ^ 2 + t ^ 2)) t := by
        have hlin : HasDerivAt (fun u : ℝ => u / a) (1 / a) t := by
          simpa using (hasDerivAt_id t).div_const a
        refine (hlin.arctan).congr_deriv ?_
        field_simp [ha.ne', hden_pos.ne']
      have h3 := h1.ofReal_comp.add (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hca : (c : ℂ) + (t : ℂ) * I - 1 = (a : ℂ) + (t : ℂ) * I := by
        dsimp only [a]; push_cast; ring
      rw [hca]
      have hne1 : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hdenC : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff hne1, ← mul_div_assoc, ← add_div, div_mul_eq_mul_div,
        div_eq_iff hdenC]
      linear_combination ((t : ℂ) * (a : ℂ)) * Complex.I_sq
    have hcont : ContinuousOn (fun t : ℝ => I * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) (Set.uIcc (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F_r]
    have hneg_sq : (-T) ^ 2 = T ^ 2 := by ring
    have hneg_div : -T / a = -(T / a) := neg_div a T
    rw [hneg_sq, hneg_div, Real.arctan_neg]
    push_cast; ring
  
  have hleft : I • (∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      -(2 * I * (Real.arctan (T / b) : ℂ)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    set F_l : ℝ → ℂ := fun t =>
      ((Real.log (b ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) - I * (Real.arctan (t / b) : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt F_l (I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) t := by
      intro t _
      have hden_pos : 0 < b ^ 2 + t ^ 2 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => Real.log (b ^ 2 + u ^ 2) / 2) (t / (b ^ 2 + t ^ 2)) t := by
        have hsq : HasDerivAt (fun u : ℝ => b ^ 2 + u ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_const t (b ^ 2)).fun_add (hasDerivAt_pow 2 t)
        refine ((hsq.log hden_pos.ne').div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / b)) (b / (b ^ 2 + t ^ 2)) t := by
        have hlin : HasDerivAt (fun u : ℝ => u / b) (1 / b) t := by
          simpa using (hasDerivAt_id t).div_const b
        refine (hlin.arctan).congr_deriv ?_
        field_simp [hb.ne', hden_pos.ne']
      have h3 := h1.ofReal_comp.sub (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hσb : (σ : ℂ) + (t : ℂ) * I - 1 = -(b : ℂ) + (t : ℂ) * I := by
        dsimp only [b]; push_cast; ring
      rw [hσb]
      have hne1 : -(b : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hdenC : (b : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      push_cast
      rw [← div_eq_mul_inv, eq_div_iff hne1, ← mul_div_assoc, ← sub_div, div_mul_eq_mul_div,
        div_eq_iff hdenC]
      linear_combination (-(t : ℂ) * (b : ℂ)) * Complex.I_sq
    have hcont : ContinuousOn (fun t : ℝ => I * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹) (Set.uIcc (-T) T) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_)
      have := congrArg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F_l]
    have hneg_sq : (-T) ^ 2 = T ^ 2 := by ring
    have hneg_div : -T / b = -(T / b) := neg_div b T
    rw [hneg_sq, hneg_div, Real.arctan_neg]
    push_cast; ring
  
  have hhoriz : (∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) =
      2 * I * ((Real.arctan (a / T) : ℂ) + (Real.arctan (b / T) : ℂ)) := by
    have hcont_bot : ContinuousOn (fun u : ℝ => ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) (Set.uIcc σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
    have hcont_top : ContinuousOn (fun u : ℝ => ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) (Set.uIcc σ c) :=
      ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
    rw [← intervalIntegral.integral_sub hcont_bot.intervalIntegrable hcont_top.intervalIntegrable]
    set F_h : ℝ → ℂ := fun u => 2 * I * (Real.arctan ((u - 1) / T) : ℂ)
    have hderiv : ∀ u ∈ Set.uIcc σ c,
        HasDerivAt F_h (((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ - ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) u := by
      intro u _
      have hden_pos : 0 < (u - 1) ^ 2 + T ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => Real.arctan ((x - 1) / T))
          (T / ((u - 1) ^ 2 + T ^ 2)) u := by
        have hlin : HasDerivAt (fun x : ℝ => (x - 1) / T) (1 / T) u := by
          simpa using ((hasDerivAt_id u).sub_const 1).div_const T
        refine (hlin.arctan).congr_deriv ?_
        field_simp [hT.ne', hden_pos.ne']
        ring
      refine (h1.ofReal_comp.const_mul (2 * I)).congr_deriv ?_
      have hne1 : (u : ℂ) + ((-T : ℝ) : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hne2 : (u : ℂ) + (T : ℂ) * I - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hprod : ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1) * ((u : ℂ) + (T : ℂ) * I - 1) =
          ((u : ℂ) - 1) ^ 2 + (T : ℂ) ^ 2 := by
        push_cast
        linear_combination -((T : ℂ) ^ 2) * Complex.I_sq
      rw [inv_sub_inv hne1 hne2, hprod]
      push_cast
      rw [← mul_div_assoc]
      congr 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_bot.sub hcont_top).intervalIntegrable]
    dsimp only [F_h]
    have hσ1 : (σ - 1) / T = -(b / T) := by dsimp only [b]; ring
    have hc1 : (c - 1) / T = a / T := rfl
    rw [hc1, hσ1, Real.arctan_neg]
    push_cast; ring
  
  rw [hhoriz, hright, hleft]
  have hpi_a : Real.arctan (T / a) + Real.arctan (a / T) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hT ha)
    rw [inv_div] at h
    linarith
  have hpi_b : Real.arctan (T / b) + Real.arctan (b / T) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hT hb)
    rw [inv_div] at h
    linarith
  have hpiC : ((Real.arctan (T / a) : ℂ) + (Real.arctan (a / T) : ℂ)) +
      ((Real.arctan (T / b) : ℂ) + (Real.arctan (b / T) : ℂ)) = (Real.pi : ℂ) := by
    norm_cast
    linarith
  calc 2 * I * ((Real.arctan (a / T) : ℂ) + (Real.arctan (b / T) : ℂ)) +
          2 * I * (Real.arctan (T / a) : ℂ) - -(2 * I * (Real.arctan (T / b) : ℂ))
      = 2 * I * (((Real.arctan (T / a) : ℂ) + (Real.arctan (a / T) : ℂ)) +
          ((Real.arctan (T / b) : ℂ) + (Real.arctan (b / T) : ℂ))) := by ring
    _ = 2 * I * (Real.pi : ℂ) := by rw [hpiC]
    _ = 2 * Real.pi * I := by ring

set_option maxHeartbeats 2000000 in
theorem perron_contour_shift_psi1 {x σ c T : ℝ} (hx : 0 < x)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hc1 : 1 < c) (hT : 0 < T)
    (hzf : ∀ z : ℂ, σ ≤ z.re → z.re ≤ c → |z.im| ≤ T → z ≠ 1 → riemannZeta z ≠ 0) :
    let F : ℂ → ℂ := fun s =>
      Stage3ZeroFreeRegion.negLogDerivZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1))
    Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T -
        ((x : ℂ) ^ 2 / 2) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
      ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
      ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
  intro F
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set W : ℂ → ℂ := fun s => (x : ℂ) ^ (s + 1) / (s * (s + 1))
  have hW_one : W 1 = (x : ℂ) ^ 2 / 2 := by
    dsimp only [W]
    rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    ring
  have hW_diff : DifferentiableOn ℂ W {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs_re : 0 < s.re := hs
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s := by
      have hEq : (fun z : ℂ => (x : ℂ) ^ (z + 1)) =
          fun z : ℂ => cexp (Complex.log (x : ℂ) * (z + 1)) :=
        funext fun z => Complex.cpow_def_of_ne_zero hxC _
      rw [hEq]; fun_prop
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_re; exact lt_irrefl 0 hs_re
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact (hpow.div (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1)))
      (mul_ne_zero hs0 hs1)).differentiableWithinAt
  set H₁ : ℂ → ℂ := fun s => negLogDerivZetaReg s * W s + dslope W 1 s
  
  set U : Set ℂ := {s : ℂ | 0 < s.re ∧ zetaReg s ≠ 0}
  have hrect_sub : Set.uIcc σ c ×ℂ Set.uIcc (-T) T ⊆ U := by
    intro z hz
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : σ ≤ c),
      Set.uIcc_of_le (by linarith : -T ≤ T)] at hz
    have hz_re : 0 < z.re := lt_of_lt_of_le hσ0 hz.1.1
    refine ⟨hz_re, ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; rw [zetaReg_one]; exact one_ne_zero
    · rw [zetaReg_eq_mul_riemannZeta hz_re hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1)
        (hzf z hz.1.1 hz.1.2 (abs_le.mpr hz.2) hz1)
  have hH₁_diff : DifferentiableOn ℂ H₁ (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := by
    have hds_diff : DifferentiableOn ℂ (dslope W 1) {s : ℂ | 0 < s.re} :=
      (Complex.differentiableOn_dslope
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))).mpr hW_diff
    have h1 : DifferentiableOn ℂ H₁ U :=
      (differentiableOn_negLogDerivZetaReg.mul (hW_diff.mono fun _ h => h.1)).add
        (hds_diff.mono fun _ h => h.1)
    exact h1.mono hrect_sub
  
  set z₀ : ℂ := (σ : ℂ) + ((-T : ℝ) : ℂ) * I
  set w₀ : ℂ := (c : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = σ := by simp [z₀]
  have hz₀_im : z₀.im = -T := by simp [z₀]
  have hw₀_re : w₀.re = c := by simp [w₀]
  have hw₀_im : w₀.im = T := by simp [w₀]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H₁ z₀ w₀
    (by simpa [hz₀_re, hz₀_im, hw₀_re, hw₀_im] using hH₁_diff)
  simp only [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hcauchy
  
  have hdecomp : ∀ s ∈ U, s ≠ 1 → F s = H₁ s + ((x : ℂ) ^ 2 / 2) * (s - 1)⁻¹ := by
    intro s hs hs1
    have hsnz : riemannZeta s ≠ 0 := by
      have hreg := hs.2
      rw [zetaReg_eq_mul_riemannZeta hs.1 hs1] at hreg
      exact (mul_ne_zero_iff.mp hreg).2
    have hreg_eq := negLogDerivZetaReg_eq_sub_pole hs.1 hs1 hsnz
    dsimp only [F, H₁, Stage3ZeroFreeRegion.negLogDerivZeta]
    rw [hreg_eq, dslope_of_ne W hs1, slope_def_field, hW_one]
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    dsimp only [W]
    field_simp [hsub_ne]
    ring
  
  have hH₁_cont : ContinuousOn H₁ (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := hH₁_diff.continuousOn
  have hbot_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) volume σ c := by
    refine (hH₁_cont.comp (by fun_prop) fun u hu => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [hu, Set.left_mem_uIcc]
  have htop_H₁ : IntervalIntegrable (fun u : ℝ => H₁ ((u : ℂ) + (T : ℂ) * I)) volume σ c := by
    refine (hH₁_cont.comp (by fun_prop) fun u hu => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [hu, Set.right_mem_uIcc]
  have hright_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((c : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine (hH₁_cont.comp (by fun_prop) fun t ht => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [ht, Set.right_mem_uIcc]
  have hleft_H₁ : IntervalIntegrable (fun t : ℝ => H₁ ((σ : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    refine (hH₁_cont.comp (by fun_prop) fun t ht => ?_).intervalIntegrable
    rw [Complex.mem_reProdIm]; simp [ht, Set.left_mem_uIcc]
  have hbot_inv : IntervalIntegrable (fun u : ℝ => ((x : ℂ) ^ 2 / 2) * ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹)
      volume σ c :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)).intervalIntegrable
  have htop_inv : IntervalIntegrable (fun u : ℝ => ((x : ℂ) ^ 2 / 2) * ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)
      volume σ c :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)).intervalIntegrable
  have hright_inv : IntervalIntegrable (fun t : ℝ => ((x : ℂ) ^ 2 / 2) * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹)
      volume (-T) T :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable
  have hleft_inv : IntervalIntegrable (fun t : ℝ => ((x : ℂ) ^ 2 / 2) * ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹)
      volume (-T) T :=
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable
  
  have hbot_F : ∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I) =
      (∫ u in σ..c, H₁ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ u in σ..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hbot_H₁ hbot_inv]
    refine intervalIntegral.integral_congr fun u hu => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [hu, Set.left_mem_uIcc]
    · have := congrArg Complex.im h1; simp at this; linarith
  have htop_F : ∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I) =
      (∫ u in σ..c, H₁ ((u : ℂ) + (T : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ u in σ..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add htop_H₁ htop_inv]
    refine intervalIntegral.integral_congr fun u hu => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [hu, Set.right_mem_uIcc]
    · have := congrArg Complex.im h1; simp at this; linarith
  have hright_F : ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H₁ ((c : ℂ) + (t : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hright_H₁ hright_inv]
    refine intervalIntegral.integral_congr fun t ht => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [ht, Set.right_mem_uIcc]
    · have := congrArg Complex.re h1; simp at this; linarith
  have hleft_F : ∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, H₁ ((σ : ℂ) + (t : ℂ) * I)) +
      ((x : ℂ) ^ 2 / 2) * ∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * I - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hleft_H₁ hleft_inv]
    refine intervalIntegral.integral_congr fun t ht => hdecomp _ (hrect_sub ?_) fun h1 => ?_
    · rw [Complex.mem_reProdIm]; simp [ht, Set.left_mem_uIcc]
    · have := congrArg Complex.re h1; simp at this; linarith
  
  have hres := integral_boundary_rect_inv_sub_one hσ1 hc1 hT
  have hrect_F :
      ((∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I))) +
      I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) =
      (2 * Real.pi * I) * ((x : ℂ) ^ 2 / 2) := by
    rw [hbot_F, htop_F, hright_F, hleft_F]
    simp only [smul_eq_mul] at hcauchy hres
    linear_combination hcauchy + ((x : ℂ) ^ 2 / 2) * hres
  
  have htrunc_eq :
      Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) := by
    unfold Stage4ExplicitFormula.truncatedPerronPsi1
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [F]
    rw [negLogDerivL_one_eq_negLogDerivZeta, mul_comm I (t : ℂ)]
    have hadd : (c : ℂ) + 1 + (t : ℂ) * I = (c : ℂ) + (t : ℂ) * I + 1 := by ring
    rw [hadd]
  rw [htrunc_eq]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h2piI_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    have : (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    exact mul_ne_zero h2pi_ne hI_ne
  
  apply mul_left_cancel₀ h2piI_ne
  have h2pi_cast : (2 * Real.pi * I : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ = I := by
    have : (2 * Real.pi * I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, mul_comm _ I, mul_assoc, mul_inv_cancel₀ h2pi_ne, mul_one]
  calc (2 * Real.pi * I : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) - (x : ℂ) ^ 2 / 2)
      = I * (∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I)) - (2 * Real.pi * I : ℂ) * ((x : ℂ) ^ 2 / 2) := by
        rw [mul_sub, ← mul_assoc, h2pi_cast]
    _ = I * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
        (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
        (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
        linear_combination hrect_F
    _ = (2 * Real.pi * I : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * I)) +
          (2 * Real.pi * I : ℂ)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + (T : ℂ) * I)) -
          (2 * Real.pi * I : ℂ)⁻¹ * (∫ u in σ..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) := by
        rw [mul_sub, mul_add, ← mul_assoc, h2pi_cast, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ h2piI_ne, one_mul, one_mul]

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos u)).mpr h1

private lemma sq_mul_exp_neg_two_le_one {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-2 * u) ≤ 1 := by
  have h1 := mul_exp_neg_le_one u
  have h2 : u ^ 2 * Real.exp (-2 * u) = (u * Real.exp (-u)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [h2]
  nlinarith [mul_nonneg hu (Real.exp_pos (-u)).le]

set_option maxHeartbeats 2000000 in
theorem effective_pnt_psi1 :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |psi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hbd₁⟩ := negLogDerivZeta_zeroFree_bound
  obtain ⟨c₂, hc₂, C₂, hC₂, hbd₂, hbd₂'⟩ := negLogDerivZeta_sub_pole_bounded_near_one
  obtain ⟨c₀, hc₀, hzf₀⟩ := Stage5ZetaZeroFree.riemannZeta_deLaValleePoussin_zeroFree
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  
  set c_star : ℝ := min (min c₀ c₁) (min (c₂ * Real.log 2) (1 / 4)) with hc_star_def
  have hc_star_pos : 0 < c_star := by positivity
  have hc_star_le_c₀ : c_star ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_star_le_c₁ : c_star ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hc_star_le_c₂ : c_star ≤ c₂ * Real.log 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_star_le_qtr : c_star ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  
  set α : ℝ := Real.sqrt (c_star / 2) with hα_def
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = c_star / 2 := Real.sq_sqrt (by positivity)
  set c_fin : ℝ := α / 2 with hc_fin_def
  have hc_fin_pos : 0 < c_fin := by positivity
  
  set x₀ : ℝ := max 2 (Real.exp (1 / α ^ 2)) with hx₀_def
  have hx₀_ge2 : 2 ≤ x₀ := le_max_left _ _
  
  set K_left : ℝ := C₁ + 2 * (C₂ + 1 / c_star)
  have hK_left_pos : 0 < K_left := by positivity
  set K_large : ℝ :=
    (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) * (16 / α ^ 2)
  have hK_large_pos : 0 < K_large := by positivity
  
  have hlarge : ∀ x : ℝ, x₀ ≤ x →
      |psi1 x - x ^ 2 / 2| ≤ K_large * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
    intro x hx
    have hx2 : 2 ≤ x := hx₀_ge2.trans hx
    have hx0 : 0 < x := by linarith
    set Lx : ℝ := Real.log x with hLx_def
    have hLx_ge_log2 : Real.log 2 ≤ Lx := Real.log_le_log (by norm_num) hx2
    have hLx_pos : 0 < Lx := hlog2_pos.trans_le hLx_ge_log2
    have hLx_ge_inv : 1 / α ^ 2 ≤ Lx := by
      have hexp : Real.exp (1 / α ^ 2) ≤ x := (le_max_right _ _).trans hx
      exact (Real.log_exp (1 / α ^ 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp)
    have hα_sqrt_ge1 : 1 ≤ α * Real.sqrt Lx := by
      have hsq : 1 ^ 2 ≤ (α * Real.sqrt Lx) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hLx_pos.le, one_pow]
        have h := mul_le_mul_of_nonneg_left hLx_ge_inv (sq_nonneg α)
        rwa [mul_one_div_cancel (sq_pos_of_pos hα_pos).ne'] at h
      nlinarith [mul_nonneg hα_pos.le (Real.sqrt_nonneg Lx)]
    set T : ℝ := Real.exp (α * Real.sqrt Lx) with hT_def
    have hT_pos : 0 < T := Real.exp_pos _
    have hT_ge_e : Real.exp 1 ≤ T := Real.exp_le_exp.mpr hα_sqrt_ge1
    have hT_ge2 : 2 ≤ T := by linarith [Real.exp_one_gt_d9]
    have hlogT : Real.log T = α * Real.sqrt Lx := Real.log_exp _
    set LT : ℝ := Real.log (T + 2) with hLT_def
    have hLT_ge1 : 1 ≤ LT := by
      have h : Real.exp 1 ≤ T + 2 := by linarith
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h)
    have hLT_pos : 0 < LT := zero_lt_one.trans_le hLT_ge1
    have hLT_le : LT ≤ 2 * (α * Real.sqrt Lx) := by
      have hle2T : T + 2 ≤ 2 * T := by linarith
      have h1 : LT ≤ Real.log (2 * T) := Real.log_le_log (by linarith) hle2T
      rw [Real.log_mul (by norm_num) hT_pos.ne', hlogT] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    
    set c : ℝ := 1 + 1 / (2 * Lx) with hc_def
    have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos (by linarith : 0 < 2 * Lx)]
    have hc_le2 : c ≤ 2 := by
      have h2Lx : 1 ≤ 2 * Lx := by linarith [Real.log_two_gt_d9]
      have : 1 / (2 * Lx) ≤ 1 := (div_le_one (by linarith)).mpr h2Lx
      dsimp only [c]; linarith
    have hx_pow_c : x ^ (c + 1) ≤ 2 * x ^ 2 := by
      have h1 : x ^ (c + 1) = x ^ 2 * x ^ (1 / (2 * Lx)) := by
        rw [show c + 1 = (2 : ℝ) + 1 / (2 * Lx) by dsimp only [c]; ring,
          Real.rpow_add hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast]
      have h2 : x ^ (1 / (2 * Lx)) = Real.exp (1 / 2) := by
        rw [Real.rpow_def_of_pos hx0, ← hLx_def]
        congr 1; field_simp [hLx_pos.ne']
      have h3 : Real.exp (1 / 2) ≤ 2 := by
        have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      rw [h1, h2]
      nlinarith [sq_nonneg x]
    set σ_T : ℝ := 1 - c_star / LT with hσ_def
    have hσ_lt1 : σ_T < 1 := by dsimp only [σ_T]; linarith [div_pos hc_star_pos hLT_pos]
    have hσ_ge_half : 1 / 2 ≤ σ_T := by
      have h1 : c_star / LT ≤ 1 / 4 := by
        calc c_star / LT ≤ c_star / 1 := div_le_div_of_nonneg_left hc_star_pos.le zero_lt_one hLT_ge1
          _ = c_star := div_one _
          _ ≤ 1 / 4 := hc_star_le_qtr
      dsimp only [σ_T]; linarith
    have hσ_pos : 0 < σ_T := by linarith
    have hσ_ge_c₂ : 1 - c₂ ≤ σ_T := by
      have hlog2_le_LT : Real.log 2 ≤ LT := Real.log_le_log (by norm_num) (by linarith)
      have h1 : c_star / LT ≤ c₂ := by
        rw [div_le_iff₀ hLT_pos]
        exact hc_star_le_c₂.trans (mul_le_mul_of_nonneg_left hlog2_le_LT hc₂.le)
      dsimp only [σ_T]; linarith
    
    have hzf_rect : ∀ z : ℂ, σ_T ≤ z.re → z.re ≤ c → |z.im| ≤ T → z ≠ 1 → riemannZeta z ≠ 0 := by
      intro z hlo _ him hz1
      have hlog_le : Real.log (|z.im| + 2) ≤ LT :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)
      have hlog_pos : 0 < Real.log (|z.im| + 2) := Real.log_pos (by linarith [abs_nonneg z.im])
      have h1 : c_star / LT ≤ c₀ / Real.log (|z.im| + 2) := by
        calc c_star / LT ≤ c_star / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_left hc_star_pos.le hlog_pos hlog_le
          _ ≤ c₀ / Real.log (|z.im| + 2) :=
              div_le_div_of_nonneg_right hc_star_le_c₀ hlog_pos.le
      exact hzf₀ z (by linarith) hz1
    
    set F : ℂ → ℂ := fun s =>
      Stage3ZeroFreeRegion.negLogDerivZeta s * (x : ℂ) ^ (s + 1) / (s * (s + 1))
    
    have htrunc_err :
        ‖(psi1 x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖ ≤
          (48 / Real.pi) * x ^ 2 * Lx / T := by
      rw [psi1_eq_psi1Char_one]
      have h0 := Stage4ExplicitFormula.norm_psi1Char_sub_truncatedPerron_le
        (1 : DirichletCharacter ℂ 1) hx0 hc_gt1 hT_pos
      have hc_sub : c - 1 = 1 / (2 * Lx) := by dsimp only [c]; ring
      rw [hc_sub] at h0
      calc ‖Stage4ExplicitFormula.psi1Char (1 : DirichletCharacter ℂ 1) x -
              Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖
          ≤ (6 * c / Real.pi) * x ^ (c + 1) / (1 / (2 * Lx) * T) := h0
        _ ≤ (6 * 2 / Real.pi) * (2 * x ^ 2) / (1 / (2 * Lx) * T) := by
            gcongr
        _ = (48 / Real.pi) * x ^ 2 * Lx / T := by
            field_simp [Real.pi_ne_zero, hLx_pos.ne', hT_pos.ne']; ring
    
    have hshift := perron_contour_shift_psi1 hx0 hσ_pos hσ_lt1 hc_gt1 hT_pos hzf_rect
    
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖∫ u in σ_T..c, F ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      intro sgn hsgn
      have hle : σ_T ≤ c := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2) fun u hu => ?_).trans ?_
      · rw [Set.uIoc_of_le hle] at hu
        set z : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I
        have hz_re : z.re = u := by simp [z]
        have hz_im : z.im = sgn * T := by simp [z]
        have hz_abs_im : |z.im| = T := by
          rw [hz_im, abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
        have hz_re_lo : 1 - c₁ / Real.log (|z.im| + 2) ≤ z.re := by
          rw [hz_re, hz_abs_im]
          have : c_star / LT ≤ c₁ / LT := div_le_div_of_nonneg_right hc_star_le_c₁ hLT_pos.le
          dsimp only [σ_T] at hu; linarith [hu.1]
        have hz_re_hi : z.re ≤ 2 := by rw [hz_re]; linarith [hu.2]
        have hnd := hbd₁ z hz_re_lo hz_re_hi (by rw [hz_abs_im]; linarith)
        rw [hz_abs_im] at hnd
        have hpow_norm : ‖(x : ℂ) ^ (z + 1)‖ ≤ x ^ (c + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          have hre1 : (z + 1).re = u + 1 := by simp [hz_re]
          rw [hre1]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hu.2])
        have hden_ge : T ^ 2 ≤ ‖z * (z + 1)‖ := by
          rw [norm_mul]
          have h1 : T ≤ ‖z‖ := by rw [← hz_abs_im]; exact Complex.abs_im_le_norm z
          have h2 : T ≤ ‖z + 1‖ := by
            have := Complex.abs_im_le_norm (z + 1)
            simpa [hz_abs_im] using this
          nlinarith
        dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [norm_div, norm_mul]
        calc ‖-deriv riemannZeta z / riemannZeta z‖ * ‖(x : ℂ) ^ (z + 1)‖ / ‖z * (z + 1)‖
            ≤ (C₁ * LT ^ 2) * x ^ (c + 1) / T ^ 2 := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul hnd hpow_norm (norm_nonneg _) (by positivity))
                (sq_pos_of_pos hT_pos) hden_ge
          _ = C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hlen : c - σ_T ≤ 2 := by linarith
        calc C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 * (c - σ_T)
            ≤ C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = 2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by ring
    have htop_bd : ‖∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)‖ ≤
        2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      simpa using hhoriz_bd 1 (by norm_num)
    have hbot_bd : ‖∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
        2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 := by
      simpa using hhoriz_bd (-1) (by norm_num)
    
    have hleft_cont : ContinuousOn (fun t : ℝ => F ((σ_T : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
      have hopen := isOpen_re_pos_zetaReg_ne_zero
      have hmap : Continuous (fun t : ℝ => (σ_T : ℂ) + (t : ℂ) * I) := by fun_prop
      have hmem : ∀ t ∈ Set.Icc (-T) T, (σ_T : ℂ) + (t : ℂ) * I ∈ {z : ℂ | 0 < z.re ∧ zetaReg z ≠ 0} := by
        intro t ht
        refine ⟨by simp [hσ_pos], ?_⟩
        have hne1 : (σ_T : ℂ) + (t : ℂ) * I ≠ 1 := fun h1 => by
          have := congrArg Complex.re h1; simp at this; linarith
        rw [zetaReg_eq_mul_riemannZeta (by simp [hσ_pos]) hne1]
        exact mul_ne_zero (sub_ne_zero.mpr hne1)
          (hzf_rect _ (by simp) (by simp; linarith) (by simp [abs_le, ht.1, ht.2]) hne1)
      have hnd_cont : ContinuousOn (fun t : ℝ => Stage3ZeroFreeRegion.negLogDerivZeta ((σ_T : ℂ) + (t : ℂ) * I))
          (Set.Icc (-T) T) := by
        have hreg_cont : ContinuousOn (fun t : ℝ => negLogDerivZetaReg ((σ_T : ℂ) + (t : ℂ) * I) +
            1 / ((σ_T : ℂ) + (t : ℂ) * I - 1)) (Set.Icc (-T) T) := by
          refine (differentiableOn_negLogDerivZetaReg.continuousOn.comp hmap.continuousOn hmem).add ?_
          refine continuousOn_const.div (by fun_prop) fun t _ h0 => ?_
          have := congrArg Complex.re h0; simp at this; linarith
        refine hreg_cont.congr fun t ht => ?_
        have hne1 : (σ_T : ℂ) + (t : ℂ) * I ≠ 1 := fun h1 => by
          have := congrArg Complex.re h1; simp at this; linarith
        have hnz : riemannZeta ((σ_T : ℂ) + (t : ℂ) * I) ≠ 0 :=
          hzf_rect _ (by simp) (by simp; linarith) (by simp [abs_le, ht.1, ht.2]) hne1
        dsimp only [Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [negLogDerivZetaReg_eq_sub_pole (by simp [hσ_pos]) hne1 hnz]
        ring
      have hpow_cont : Continuous (fun t : ℝ => (x : ℂ) ^ (((σ_T : ℂ) + (t : ℂ) * I) + 1)) := by
        have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
        have hEq : (fun t : ℝ => (x : ℂ) ^ (((σ_T : ℂ) + (t : ℂ) * I) + 1)) =
            fun t : ℝ => cexp (Complex.log (x : ℂ) * (((σ_T : ℂ) + (t : ℂ) * I) + 1)) :=
          funext fun t => Complex.cpow_def_of_ne_zero hxC _
        rw [hEq]; fun_prop
      refine (hnd_cont.mul hpow_cont.continuousOn).div (by fun_prop) fun t _ => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hint_seg : ∀ a b : ℝ, -T ≤ a → a ≤ b → b ≤ T →
        IntervalIntegrable (fun t : ℝ => F ((σ_T : ℂ) + (t : ℂ) * I)) volume a b := by
      intro a b ha hab hb
      refine (hleft_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
    
    have hsplit_left :
        ∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I) =
          (∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_seg (-T) (-1) le_rfl (by linarith) (by linarith))
        (hint_seg (-1) 1 (by linarith) (by norm_num) (by linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_seg (-T) 1 le_rfl (by linarith) (by linarith))
        (hint_seg 1 T (by linarith) (by linarith) le_rfl)
      rw [h1, h2]
    
    have hleft_tail_pt : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T →
        ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) / t ^ 2 := by
      intro t ht1 htT
      set z : ℂ := (σ_T : ℂ) + (t : ℂ) * I
      have hz_re : z.re = σ_T := by simp [z]
      have hz_im : z.im = t := by simp [z]
      have hlog_le : Real.log (|t| + 2) ≤ LT := Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
      have hlog_pos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
      have hz_re_lo : 1 - c₁ / Real.log (|z.im| + 2) ≤ z.re := by
        rw [hz_re, hz_im]
        have h1 : c_star / LT ≤ c₁ / Real.log (|t| + 2) := by
          calc c_star / LT ≤ c_star / Real.log (|t| + 2) :=
                div_le_div_of_nonneg_left hc_star_pos.le hlog_pos hlog_le
            _ ≤ c₁ / Real.log (|t| + 2) :=
                div_le_div_of_nonneg_right hc_star_le_c₁ hlog_pos.le
        dsimp only [σ_T]; linarith
      have hnd := hbd₁ z hz_re_lo (by rw [hz_re]; linarith) (by rw [hz_im]; exact ht1)
      have hnd' : ‖-deriv riemannZeta z / riemannZeta z‖ ≤ C₁ * LT ^ 2 := by
        rw [hz_im] at hnd
        exact hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_le 2) hC₁.le)
      have hpow : ‖(x : ℂ) ^ (z + 1)‖ = x ^ (σ_T + 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp [hz_re]
      have hden : t ^ 2 ≤ ‖z * (z + 1)‖ := by
        rw [norm_mul]
        have h1 : |t| ≤ ‖z‖ := by rw [← hz_im]; exact Complex.abs_im_le_norm z
        have h2 : |t| ≤ ‖z + 1‖ := by
          have := Complex.abs_im_le_norm (z + 1); simpa [hz_im] using this
        have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        rw [hsq]
        exact mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg z)
      have ht2_pos : 0 < t ^ 2 := by
        have : t ≠ 0 := fun h => by rw [h, abs_zero] at ht1; linarith
        positivity
      dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
      rw [norm_div, norm_mul, hpow]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnd' (Real.rpow_nonneg hx0.le _))
        ht2_pos hden
    have hinv_sq_1T : ∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹ ≤ 1 := by
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) T, HasDerivAt (fun u : ℝ => -(u⁻¹)) (t ^ 2)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact ((hasDerivAt_inv ht0).neg).congr_deriv (by ring)
      have hc_inv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (1 : ℝ) T) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (by linarith [ht.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_inv.intervalIntegrable]
      have : 0 ≤ T⁻¹ := inv_nonneg.mpr hT_pos.le
      linarith
    have hinv_sq_neg : ∫ t in (-T)..(-1 : ℝ), (t ^ 2)⁻¹ ≤ 1 := by
      have hd : ∀ t ∈ Set.uIcc (-T) (-1 : ℝ), HasDerivAt (fun u : ℝ => -(u⁻¹)) (t ^ 2)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.2]
        exact ((hasDerivAt_inv ht0).neg).congr_deriv (by ring)
      have hc_inv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (-T) (-1 : ℝ)) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (by linarith [ht.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_inv.intervalIntegrable]
      have : 0 ≤ T⁻¹ := inv_nonneg.mpr hT_pos.le
      simp only [inv_neg, neg_neg, inv_one]
      linarith
    have hleft_pos_bd : ‖∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        C₁ * LT ^ 2 * x ^ (σ_T + 1) := by
      have hint_dom : IntervalIntegrable (fun t : ℝ => C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹)
          volume (1 : ℝ) T := by
        refine (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact pow_ne_zero 2 (by linarith [ht.1])
      calc ‖∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t in (1 : ℝ)..T, ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (1 : ℝ)..T, C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hint_seg 1 T (by linarith) (by linarith) le_rfl).norm hint_dom fun t ht => ?_
            rw [← div_eq_mul_inv]
            exact hleft_tail_pt t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)
              (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.2)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) * ∫ t in (1 : ℝ)..T, (t ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) * 1 :=
            mul_le_mul_of_nonneg_left hinv_sq_1T (by positivity)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) := mul_one _
    have hleft_neg_bd : ‖∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        C₁ * LT ^ 2 * x ^ (σ_T + 1) := by
      have hint_dom : IntervalIntegrable (fun t : ℝ => C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹)
          volume (-T) (-1 : ℝ) := by
        refine (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun t ht => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact pow_ne_zero 2 (by linarith [ht.2])
      calc ‖∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t in (-T)..(-1 : ℝ), ‖F ((σ_T : ℂ) + (t : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (-T)..(-1 : ℝ), C₁ * LT ^ 2 * x ^ (σ_T + 1) * (t ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hint_seg (-T) (-1) le_rfl (by linarith) (by linarith)).norm hint_dom fun t ht => ?_
            rw [← div_eq_mul_inv]
            exact hleft_tail_pt t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
              (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1])
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) * ∫ t in (-T)..(-1 : ℝ), (t ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C₁ * LT ^ 2 * x ^ (σ_T + 1) * 1 :=
            mul_le_mul_of_nonneg_left hinv_sq_neg (by positivity)
        _ = C₁ * LT ^ 2 * x ^ (σ_T + 1) := mul_one _
    
    have hleft_mid_bd : ‖∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        4 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1)) fun t ht => ?_).trans ?_
      · rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        set z : ℂ := (σ_T : ℂ) + (t : ℂ) * I
        have hz_re : z.re = σ_T := by simp [z]
        have hz_im : z.im = t := by simp [z]
        have hz1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; rw [hz_re] at this; simp at this; linarith
        have hreg := hbd₂' z (by rw [hz_re]; exact hσ_ge_c₂) (by rw [hz_re]; linarith)
          (by rw [hz_im, abs_le]; exact ⟨ht.1.le, ht.2⟩) hz1
        have hpole_bd : ‖(1 : ℂ) / (z - 1)‖ ≤ LT / c_star := by
          rw [norm_div, norm_one]
          have hre_sub : c_star / LT ≤ ‖z - 1‖ := by
            have := Complex.abs_re_le_norm (z - 1)
            rw [Complex.sub_re, hz_re, Complex.one_re, show σ_T - 1 = -(c_star / LT) by dsimp only [σ_T]; ring,
              abs_neg, abs_of_pos (div_pos hc_star_pos hLT_pos)] at this
            exact this
          have h1 : 1 / ‖z - 1‖ ≤ 1 / (c_star / LT) :=
            div_le_div_of_nonneg_left zero_le_one (div_pos hc_star_pos hLT_pos) hre_sub
          simpa [one_div_div] using h1
        have hnd_bd : ‖-deriv riemannZeta z / riemannZeta z‖ ≤ (C₂ + 1 / c_star) * LT ^ 2 := by
          have htri : ‖-deriv riemannZeta z / riemannZeta z‖ ≤
              ‖(-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1)‖ + ‖(1 : ℂ) / (z - 1)‖ := by
            simpa [sub_add_cancel] using
              norm_add_le ((-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1)) (1 / (z - 1))
          have hLT_le_sq : LT ≤ LT ^ 2 := by nlinarith
          have h1_le_sq : 1 ≤ LT ^ 2 := by nlinarith
          calc ‖-deriv riemannZeta z / riemannZeta z‖
              ≤ C₂ + LT / c_star := by linarith
            _ = C₂ * 1 + (1 / c_star) * LT := by ring
            _ ≤ C₂ * LT ^ 2 + (1 / c_star) * LT ^ 2 := by
                have h1 : C₂ * 1 ≤ C₂ * LT ^ 2 := mul_le_mul_of_nonneg_left h1_le_sq hC₂.le
                have h2 : (1 / c_star) * LT ≤ (1 / c_star) * LT ^ 2 :=
                  mul_le_mul_of_nonneg_left hLT_le_sq (by positivity)
                linarith
            _ = (C₂ + 1 / c_star) * LT ^ 2 := by ring
        have hpow : ‖(x : ℂ) ^ (z + 1)‖ = x ^ (σ_T + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp [hz_re]
        have hden : 1 / 2 ≤ ‖z * (z + 1)‖ := by
          rw [norm_mul]
          have h1 : 1 / 2 ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z; rw [hz_re, abs_of_pos hσ_pos] at this; linarith
          have h2 : 1 ≤ ‖z + 1‖ := by
            have := Complex.abs_re_le_norm (z + 1)
            have hre1 : (z + 1).re = σ_T + 1 := by simp [hz_re]
            rw [hre1, abs_of_pos (by linarith)] at this; linarith
          nlinarith
        dsimp only [F, Stage3ZeroFreeRegion.negLogDerivZeta]
        rw [norm_div, norm_mul, hpow]
        calc ‖-deriv riemannZeta z / riemannZeta z‖ * x ^ (σ_T + 1) / ‖z * (z + 1)‖
            ≤ ((C₂ + 1 / c_star) * LT ^ 2) * x ^ (σ_T + 1) / (1 / 2) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hnd_bd (Real.rpow_nonneg hx0.le _)) (by norm_num) hden
          _ = 2 * (C₂ + 1 / c_star) * LT ^ 2 * x ^ (σ_T + 1) := by ring
      · norm_num
        linarith
    have hleft_bd : ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
        2 * K_left * LT ^ 2 * x ^ (σ_T + 1) := by
      rw [hsplit_left]
      have htri1 := norm_add_le
        ((∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I)) +
          (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I)))
        (∫ t in (1 : ℝ)..T, F ((σ_T : ℂ) + (t : ℂ) * I))
      have htri2 := norm_add_le
        (∫ t in (-T)..(-1 : ℝ), F ((σ_T : ℂ) + (t : ℂ) * I))
        (∫ t in (-1 : ℝ)..1, F ((σ_T : ℂ) + (t : ℂ) * I))
      dsimp only [K_left]
      linarith
    
    have hshift_bd :
        ‖Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2)‖ ≤
          (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) +
          (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
      rw [hshift]
      have hnorm_2pi : ‖(((2 * Real.pi : ℝ) : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hnorm_2piI : ‖((2 * Real.pi * I : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have htri :
          ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)) -
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤
          (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ +
          (2 * Real.pi)⁻¹ * ‖∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)‖ +
          (2 * Real.pi)⁻¹ * ‖∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := by
        have h1 := norm_sub_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
            ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)))
          (((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I)))
        have h2 := norm_add_le
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)))
          (((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)))
        simp only [norm_mul, hnorm_2pi, hnorm_2piI] at h1 h2
        linarith
      have hterm_left : (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖ ≤
          (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) := by
        calc (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * K_left * LT ^ 2 * x ^ (σ_T + 1)) :=
              mul_le_mul_of_nonneg_left hleft_bd (by positivity)
          _ = (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) := by field_simp [Real.pi_ne_zero]
      have hterm_horiz : ∀ Ival : ℂ, ‖Ival‖ ≤ 2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2 →
          (2 * Real.pi)⁻¹ * ‖Ival‖ ≤ (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
        intro Ival hIval
        have hxc_div : x ^ (c + 1) / T ^ 2 ≤ x ^ 2 / T := by
          have h1 : x ^ (c + 1) / T ^ 2 ≤ (2 * x ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right hx_pow_c (sq_nonneg T)
          have h2 : 2 * x ^ 2 / T ^ 2 ≤ x ^ 2 / T := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hT_pos) hT_pos]
            have hT2 : 2 * T ≤ T ^ 2 := by nlinarith
            nlinarith [sq_nonneg x]
          linarith
        calc (2 * Real.pi)⁻¹ * ‖Ival‖
            ≤ (2 * Real.pi)⁻¹ * (2 * C₁ * LT ^ 2 * x ^ (c + 1) / T ^ 2) :=
              mul_le_mul_of_nonneg_left hIval (by positivity)
          _ = (C₁ / Real.pi) * LT ^ 2 * (x ^ (c + 1) / T ^ 2) := by
              field_simp [Real.pi_ne_zero, hT_pos.ne']
          _ ≤ (C₁ / Real.pi) * LT ^ 2 * (x ^ 2 / T) :=
              mul_le_mul_of_nonneg_left hxc_div (by positivity)
          _ = (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by ring
      have htop_h := hterm_horiz _ htop_bd
      have hbot_h := hterm_horiz _ hbot_bd
      change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, F ((σ_T : ℂ) + (t : ℂ) * I)) +
          ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + (T : ℂ) * I)) -
          ((2 * Real.pi * I : ℂ))⁻¹ * (∫ u in σ_T..c, F ((u : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤ _
      have hsum2 : (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T + (C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T =
          (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by ring
      linarith
    
    have htotal : |psi1 x - x ^ 2 / 2| ≤
        (48 / Real.pi) * x ^ 2 * Lx / T +
        (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) +
        (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T := by
      have hcast : |psi1 x - x ^ 2 / 2| = ‖(psi1 x : ℂ) - ((x : ℂ) ^ 2 / 2)‖ := by
        have h : (psi1 x : ℂ) - ((x : ℂ) ^ 2 / 2) = (((psi1 x - x ^ 2 / 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [h, Complex.norm_real, Real.norm_eq_abs]
      rw [hcast]
      have htri : ‖(psi1 x : ℂ) - ((x : ℂ) ^ 2 / 2)‖ ≤
          ‖(psi1 x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T‖ +
          ‖Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2)‖ := by
        have h1 := norm_add_le
          ((psi1 x : ℂ) - Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T)
          (Stage4ExplicitFormula.truncatedPerronPsi1 (1 : DirichletCharacter ℂ 1) x c T - ((x : ℂ) ^ 2 / 2))
        rwa [sub_add_sub_cancel] at h1
      linarith
    
    have hx_left_exp : x ^ (σ_T + 1) ≤ x ^ 2 * Real.exp (-α * Real.sqrt Lx) := by
      have h1 : x ^ (σ_T + 1) = x ^ 2 * x ^ (-(c_star / LT)) := by
        rw [show σ_T + 1 = (2 : ℝ) + (-(c_star / LT)) by dsimp only [σ_T]; ring,
          Real.rpow_add hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast]
      have h2 : x ^ (-(c_star / LT)) = Real.exp (-(c_star * Lx / LT)) := by
        rw [Real.rpow_def_of_pos hx0, ← hLx_def]; congr 1; ring
      have hexp_le : -(c_star * Lx / LT) ≤ -α * Real.sqrt Lx := by
        have hsqrt_pos : 0 < Real.sqrt Lx := Real.sqrt_pos.mpr hLx_pos
        have hdiv : α * Real.sqrt Lx ≤ c_star * Lx / LT := by
          rw [le_div_iff₀ hLT_pos]
          calc α * Real.sqrt Lx * LT
              ≤ α * Real.sqrt Lx * (2 * (α * Real.sqrt Lx)) :=
                mul_le_mul_of_nonneg_left hLT_le (by positivity)
            _ = 2 * α ^ 2 * (Real.sqrt Lx) ^ 2 := by ring
            _ = 2 * (c_star / 2) * Lx := by rw [hα_sq, Real.sq_sqrt hLx_pos.le]
            _ = c_star * Lx := by ring
        linarith
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (sq_nonneg x)
    have hinvT : (1 : ℝ) / T = Real.exp (-α * Real.sqrt Lx) := by
      rw [hT_def, one_div, ← Real.exp_neg]; congr 1; ring
    have hLT_sq : LT ^ 2 ≤ (4 * α ^ 2) * Lx := by
      have h1 := pow_le_pow_left₀ hLT_pos.le hLT_le 2
      have h2 : (2 * (α * Real.sqrt Lx)) ^ 2 = (4 * α ^ 2) * Lx := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hLx_pos.le]; ring
      linarith
    
    have habsorb : Lx * Real.exp (-α * Real.sqrt Lx) ≤ (16 / α ^ 2) * Real.exp (-c_fin * Real.sqrt Lx) := by
      have hsplit : Real.exp (-α * Real.sqrt Lx) =
          Real.exp (-2 * ((α / 4) * Real.sqrt Lx)) * Real.exp (-c_fin * Real.sqrt Lx) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_fin]; ring
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hu_nn : 0 ≤ (α / 4) * Real.sqrt Lx := by positivity
      have hsq_id : Lx * Real.exp (-2 * ((α / 4) * Real.sqrt Lx)) =
          (16 / α ^ 2) * (((α / 4) * Real.sqrt Lx) ^ 2 * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))) := by
        have h1 : Lx = (16 / α ^ 2) * ((α / 4) * Real.sqrt Lx) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hLx_pos.le]
          field_simp [hα_pos.ne']; ring
        have h2 := congrArg (· * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))) h1
        simpa only [mul_assoc] using h2
      calc Lx * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))
          = (16 / α ^ 2) * (((α / 4) * Real.sqrt Lx) ^ 2 * Real.exp (-2 * ((α / 4) * Real.sqrt Lx))) := hsq_id
        _ ≤ (16 / α ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (sq_mul_exp_neg_two_le_one hu_nn) (by positivity)
        _ = 16 / α ^ 2 := mul_one _
    
    have hterm1 : (48 / Real.pi) * x ^ 2 * Lx / T =
        (48 / Real.pi) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by
      rw [div_eq_mul_inv, ← one_div, hinvT]; ring
    have hterm2 : (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1) ≤
        ((K_left / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by
      calc (K_left / Real.pi) * LT ^ 2 * x ^ (σ_T + 1)
          ≤ (K_left / Real.pi) * ((4 * α ^ 2) * Lx) * (x ^ 2 * Real.exp (-α * Real.sqrt Lx)) := by
            gcongr
        _ = ((K_left / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by ring
    have hterm3 : (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 / T ≤
        ((2 * C₁ / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by
      rw [div_eq_mul_inv, ← one_div, hinvT]
      calc (2 * C₁ / Real.pi) * LT ^ 2 * x ^ 2 * Real.exp (-α * Real.sqrt Lx)
          ≤ (2 * C₁ / Real.pi) * ((4 * α ^ 2) * Lx) * x ^ 2 * Real.exp (-α * Real.sqrt Lx) := by
            gcongr
        _ = ((2 * C₁ / Real.pi) * (4 * α ^ 2)) * x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by ring
    calc |psi1 x - x ^ 2 / 2|
        ≤ (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) *
            x ^ 2 * (Lx * Real.exp (-α * Real.sqrt Lx)) := by linarith
      _ ≤ (48 / Real.pi + (K_left / Real.pi + 2 * C₁ / Real.pi) * (4 * α ^ 2)) *
            x ^ 2 * ((16 / α ^ 2) * Real.exp (-c_fin * Real.sqrt Lx)) := by
          gcongr
      _ = K_large * x ^ 2 * Real.exp (-c_fin * Real.sqrt Lx) := by dsimp only [K_large]; ring
  
  set C_small : ℝ := (13 / 2) * Real.exp (c_fin * Real.sqrt (Real.log x₀))
  set C_fin : ℝ := max K_large C_small
  have hC_fin_pos : 0 < C_fin := lt_of_lt_of_le hK_large_pos (le_max_left _ _)
  refine ⟨c_fin, hc_fin_pos, C_fin, hC_fin_pos, fun x hx2 => ?_⟩
  by_cases hge : x₀ ≤ x
  · exact (hlarge x hge).trans (by gcongr; exact le_max_left _ _)
  · push Not at hge
    have hpsi1_le : psi1 x ≤ 6 * x ^ 2 := by
      have h1 : psi1 x ≤ x * RHDirect.chebyshevPsi x := by
        unfold psi1 RHDirect.chebyshevPsi
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have hmax : max (x - (n : ℝ)) 0 ≤ x := max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
      have h2 := Stage4ExplicitFormula.chebyshevPsi_le_six_mul (by linarith : 1 ≤ x)
      nlinarith
    have habs_le : |psi1 x - x ^ 2 / 2| ≤ (13 / 2) * x ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [psi1_nonneg x]
    have hexp_ge : Real.exp (-c_fin * Real.sqrt (Real.log x₀)) ≤ Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
      apply Real.exp_le_exp.mpr
      have hlog : Real.log x ≤ Real.log x₀ := Real.log_le_log (by linarith) hge.le
      have hsqrt : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log x₀) := Real.sqrt_le_sqrt hlog
      nlinarith
    have hcancel : C_small * Real.exp (-c_fin * Real.sqrt (Real.log x₀)) = 13 / 2 := by
      dsimp only [C_small]
      rw [mul_assoc, ← Real.exp_add]
      have : c_fin * Real.sqrt (Real.log x₀) + -c_fin * Real.sqrt (Real.log x₀) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    calc |psi1 x - x ^ 2 / 2|
        ≤ (13 / 2) * x ^ 2 := habs_le
      _ = C_small * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x₀)) := by
          rw [← hcancel]; ring
      _ ≤ C_small * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
          gcongr
      _ ≤ C_fin * x ^ 2 * Real.exp (-c_fin * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _

theorem psi1_diff_sandwich {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    h * Chebyshev.psi x ≤ psi1 (x + h) - psi1 x ∧
    psi1 (x + h) - psi1 x ≤ h * Chebyshev.psi (x + h) := by
  have hpsi_eq : ∀ y : ℝ, Chebyshev.psi y = RHDirect.chebyshevPsi y := fun y =>
    (Stage3RealAnalyticLandau.chebyshevPsi_eq_mathlib_psi y).symm
  rw [hpsi_eq x, hpsi_eq (x + h)]
  have hfl_le : ⌊x⌋₊ + 1 ≤ ⌊x + h⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1
  have hsub : Finset.range (⌊x⌋₊ + 1) ⊆ Finset.range (⌊x + h⌋₊ + 1) := Finset.range_mono hfl_le
  
  have hpsi1_ext : psi1 x = ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), Λ n * max (x - (n : ℝ)) 0 := by
    unfold psi1
    refine Finset.sum_subset hsub fun n _ hn => ?_
    have hgt : ⌊x⌋₊ + 1 ≤ n := by simpa [Finset.mem_range] using hn
    have hnx : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hgt)
    rw [max_eq_right (by linarith), mul_zero]
  have hdiff : psi1 (x + h) - psi1 x =
      ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
    rw [hpsi1_ext]
    unfold psi1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hdiff]
  constructor
  · 
    unfold RHDirect.chebyshevPsi
    rw [Finset.mul_sum]
    calc ∑ n ∈ Finset.range (⌊x⌋₊ + 1), h * Λ n
        = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_le : (n : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
            (Nat.floor_le hx)
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      _ ≤ ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), Λ n * (max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_
          refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
          rw [sub_nonneg]
          exact max_le_max (by linarith) le_rfl
  · 
    unfold RHDirect.chebyshevPsi
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hstep : max (x + h - (n : ℝ)) 0 - max (x - (n : ℝ)) 0 ≤ h := by
      rcases le_or_gt (n : ℝ) x with hle | hgt
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith : x - (n : ℝ) ≤ 0), sub_zero]
        exact max_le (by linarith) hh
    have h1 := mul_le_mul_of_nonneg_left hstep (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    linarith

set_option maxHeartbeats 2000000 in
theorem effective_pnt_psi :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, C, hC, hpsi1⟩ := effective_pnt_psi1
  set c' : ℝ := c / 4 with hc'_def
  have hc'_pos : 0 < c' := by positivity
  set K_large : ℝ := 1 / 4 + 20 * C
  have hK_large_pos : 0 < K_large := by positivity
  
  have hge4 : ∀ x : ℝ, 4 ≤ x →
      |Chebyshev.psi x - x| ≤ K_large * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
    intro x hx4
    have hx2 : 2 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    set Lx : ℝ := Real.log x with hLx_def
    have hLx_pos : 0 < Lx := Real.log_pos (by linarith)
    set E_val : ℝ := Real.exp (-c' * Real.sqrt Lx) with hE_def
    have hE_pos : 0 < E_val := Real.exp_pos _
    have hE_le1 : E_val ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg Lx])
    set h : ℝ := (x / 2) * E_val with hh_def
    have hh_pos : 0 < h := by positivity
    have hh_le_half : h ≤ x / 2 := by nlinarith
    have hxh_ge2 : 2 ≤ x - h := by linarith
    have hxh_le : x - h ≤ x := by linarith
    have hxph_ge2 : 2 ≤ x + h := by linarith
    have hxph_le2x : x + h ≤ 2 * x := by linarith
    
    have hexp_half : Real.exp (-c * Real.sqrt (Real.log (x - h))) ≤ E_val ^ 2 := by
      have hlog_ge : Lx / 2 ≤ Real.log (x - h) := by
        have h1 : x / 2 ≤ x - h := by linarith
        have h2 : Real.log (x / 2) ≤ Real.log (x - h) := Real.log_le_log (by linarith) h1
        rw [Real.log_div hx0.ne' two_ne_zero] at h2
        have hlog4 : 2 * Real.log 2 ≤ Lx := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx4
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at this
          simpa [Lx] using this
        linarith
      have hsqrt_ge : Real.sqrt Lx / 2 ≤ Real.sqrt (Real.log (x - h)) := by
        have hsq : (Real.sqrt Lx / 2) ^ 2 ≤ Real.log (x - h) := by
          rw [div_pow, Real.sq_sqrt hLx_pos.le]; norm_num; linarith
        exact Real.le_sqrt_of_sq_le hsq
      have hE2 : E_val ^ 2 = Real.exp (-(c / 2) * Real.sqrt Lx) := by
        rw [hE_def, ← Real.exp_nat_mul]; congr 1; dsimp only [c']; push_cast; ring
      rw [hE2]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp_x : Real.exp (-c * Real.sqrt Lx) ≤ E_val ^ 2 := by
      have hE2 : E_val ^ 2 = Real.exp (-(c / 2) * Real.sqrt Lx) := by
        rw [hE_def, ← Real.exp_nat_mul]; congr 1; dsimp only [c']; push_cast; ring
      rw [hE2]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg Lx]
    have hexp_plus : Real.exp (-c * Real.sqrt (Real.log (x + h))) ≤ E_val ^ 2 := by
      have hlog_ge : Lx ≤ Real.log (x + h) := Real.log_le_log hx0 (by linarith)
      have h1 : Real.exp (-c * Real.sqrt (Real.log (x + h))) ≤ Real.exp (-c * Real.sqrt Lx) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.sqrt_le_sqrt hlog_ge]
      exact h1.trans hexp_x
    have hE_sub : |psi1 (x - h) - (x - h) ^ 2 / 2| ≤ C * x ^ 2 * E_val ^ 2 := by
      calc |psi1 (x - h) - (x - h) ^ 2 / 2|
          ≤ C * (x - h) ^ 2 * Real.exp (-c * Real.sqrt (Real.log (x - h))) := hpsi1 (x - h) hxh_ge2
        _ ≤ C * x ^ 2 * E_val ^ 2 := by
            have hsq : (x - h) ^ 2 ≤ x ^ 2 := by nlinarith
            gcongr
    have hE_cur : |psi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * E_val ^ 2 := by
      calc |psi1 x - x ^ 2 / 2|
          ≤ C * x ^ 2 * Real.exp (-c * Real.sqrt Lx) := hpsi1 x hx2
        _ ≤ C * x ^ 2 * E_val ^ 2 := by gcongr
    have hE_add : |psi1 (x + h) - (x + h) ^ 2 / 2| ≤ 4 * C * x ^ 2 * E_val ^ 2 := by
      calc |psi1 (x + h) - (x + h) ^ 2 / 2|
          ≤ C * (x + h) ^ 2 * Real.exp (-c * Real.sqrt (Real.log (x + h))) := hpsi1 (x + h) hxph_ge2
        _ ≤ C * (2 * x) ^ 2 * E_val ^ 2 := by
            have hsq : (x + h) ^ 2 ≤ (2 * x) ^ 2 := by nlinarith
            gcongr
        _ = 4 * C * x ^ 2 * E_val ^ 2 := by ring
    
    have hup_sand := (psi1_diff_sandwich hx0.le hh_pos.le).1
    have hlo_sand := (psi1_diff_sandwich (by linarith : 0 ≤ x - h) hh_pos.le).2
    rw [sub_add_cancel] at hlo_sand
    rw [abs_le]
    constructor
    · 
      have h1 : h * Chebyshev.psi x ≥ h * x - h ^ 2 / 2 +
          (psi1 x - x ^ 2 / 2) - (psi1 (x - h) - (x - h) ^ 2 / 2) := by
        linarith [show x ^ 2 / 2 - (x - h) ^ 2 / 2 = h * x - h ^ 2 / 2 by ring]
      have h2 : -(2 * C * x ^ 2 * E_val ^ 2) ≤
          (psi1 x - x ^ 2 / 2) - (psi1 (x - h) - (x - h) ^ 2 / 2) := by
        linarith [(abs_le.mp hE_cur).1, (abs_le.mp hE_sub).2]
      have h3 : h * (Chebyshev.psi x - x) ≥ -h ^ 2 / 2 - 2 * C * x ^ 2 * E_val ^ 2 := by linarith
      have h4 : -((1 / 4 + 4 * C) * x * E_val) ≤ Chebyshev.psi x - x := by
        have hrhs : h * (-((1 / 4 + 4 * C) * x * E_val)) = -h ^ 2 / 2 - 2 * C * x ^ 2 * E_val ^ 2 := by
          dsimp only [h]; ring
        have : h * (-((1 / 4 + 4 * C) * x * E_val)) ≤ h * (Chebyshev.psi x - x) := by linarith
        exact le_of_mul_le_mul_left this hh_pos
      have hC_nn : 0 ≤ C * x * E_val := by positivity
      dsimp only [K_large]
      linarith
    · 
      have h1 : h * Chebyshev.psi x ≤ h * x + h ^ 2 / 2 +
          (psi1 (x + h) - (x + h) ^ 2 / 2) - (psi1 x - x ^ 2 / 2) := by
        linarith [show (x + h) ^ 2 / 2 - x ^ 2 / 2 = h * x + h ^ 2 / 2 by ring]
      have h2 : (psi1 (x + h) - (x + h) ^ 2 / 2) - (psi1 x - x ^ 2 / 2) ≤
          5 * C * x ^ 2 * E_val ^ 2 := by
        linarith [(abs_le.mp hE_add).2, (abs_le.mp hE_cur).1]
      have h3 : h * (Chebyshev.psi x - x) ≤ h ^ 2 / 2 + 5 * C * x ^ 2 * E_val ^ 2 := by linarith
      have h4 : Chebyshev.psi x - x ≤ (1 / 4 + 10 * C) * x * E_val := by
        have hrhs : h * ((1 / 4 + 10 * C) * x * E_val) = h ^ 2 / 2 + 5 * C * x ^ 2 * E_val ^ 2 := by
          dsimp only [h]; ring
        have : h * (Chebyshev.psi x - x) ≤ h * ((1 / 4 + 10 * C) * x * E_val) := by linarith
        exact le_of_mul_le_mul_left this hh_pos
      have hC_nn : 0 ≤ C * x * E_val := by positivity
      dsimp only [K_large]
      linarith
  
  set C_small : ℝ := 7 * Real.exp (c' * Real.sqrt (Real.log 4))
  set C_fin : ℝ := max K_large C_small
  have hC_fin_pos : 0 < C_fin := lt_of_lt_of_le hK_large_pos (le_max_left _ _)
  refine ⟨c', hc'_pos, C_fin, hC_fin_pos, fun x hx2 => ?_⟩
  by_cases hx4 : 4 ≤ x
  · exact (hge4 x hx4).trans (by gcongr; exact le_max_left _ _)
  · push Not at hx4
    have hpsi_le : Chebyshev.psi x ≤ 6 * x := by
      rw [← Stage3RealAnalyticLandau.chebyshevPsi_eq_mathlib_psi]
      exact Stage4ExplicitFormula.chebyshevPsi_le_six_mul (by linarith)
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have habs : |Chebyshev.psi x - x| ≤ 7 * x := by
      rw [abs_le]; constructor <;> linarith
    have hexp_ge : Real.exp (-c' * Real.sqrt (Real.log 4)) ≤ Real.exp (-c' * Real.sqrt (Real.log x)) := by
      apply Real.exp_le_exp.mpr
      have hsqrt := Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hx4.le)
      nlinarith
    have hcancel : C_small * Real.exp (-c' * Real.sqrt (Real.log 4)) = 7 := by
      dsimp only [C_small]
      rw [mul_assoc, ← Real.exp_add]
      have : c' * Real.sqrt (Real.log 4) + -c' * Real.sqrt (Real.log 4) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    calc |Chebyshev.psi x - x|
        ≤ 7 * x := habs
      _ = C_small * x * Real.exp (-c' * Real.sqrt (Real.log 4)) := by rw [← hcancel]; ring
      _ ≤ C_small * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by gcongr
      _ ≤ C_fin * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by gcongr; exact le_max_right _ _

end RHDirect.Stage6EffectivePNT

end


end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
-- Adapted: the primitive Siegel-Walfisz bound keeps its exponential saving.
open Filter Real Finset
open scoped BigOperators Classical
namespace MajorArc227809

def PrimitiveSW : Prop :=
  ∀ B : ℕ, ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ᶠ Y : ℝ in atTop,
      ∀ (q : ℕ) (_ : NeZero q), 1 < q → (q : ℝ) ≤ Real.log Y ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
            Y * Real.exp (-c₂ * Real.sqrt (Real.log Y))

namespace SubLP
private lemma pow_log_le_exp_const_sqrt (M : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y : ℝ in atTop, Real.log Y ^ M ≤ Real.exp (κ * Real.sqrt (Real.log Y)) := by
  have hlo : (fun t : ℝ => t ^ (2 * M)) =o[atTop] Real.exp := isLittleO_pow_exp_atTop
  have hev_t : ∀ᶠ t : ℝ in atTop, (1 / κ ^ (2 * M)) * t ^ (2 * M) ≤ Real.exp t := by
    have hc : 0 < κ ^ (2 * M) := pow_pos hκ _
    have hbound := hlo.bound hc
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rw [Real.norm_of_nonneg (pow_nonneg ht0 _), Real.norm_of_nonneg (Real.exp_pos t).le] at ht
    rw [one_div_mul_eq_div, div_le_iff₀ hc]
    linarith
  have htend : Tendsto (fun Y : ℝ => κ * Real.sqrt (Real.log Y)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hκ
  filter_upwards [htend.eventually hev_t, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ))] with Y hY hlog0
  have hsq : (1 / κ ^ (2 * M)) * (κ * Real.sqrt (Real.log Y)) ^ (2 * M) = Real.log Y ^ M := by
    rw [mul_pow, pow_mul (Real.sqrt (Real.log Y)), Real.sq_sqrt hlog0]
    have hne : κ ^ (2 * M) ≠ 0 := (pow_pos hκ _).ne'
    field_simp
  rwa [hsq] at hY

private theorem primitive_sw_of_lp_siegel_ef : H1 → H2 → H3 → PrimitiveSW := by
  intro h1 h2 h3 B
  obtain ⟨c, hc, hLP⟩ := h1
  obtain ⟨c₁, c₂, hc₁, hc₂, hEF⟩ := h3 c hc
  refine ⟨c₂, hc₂, ?_⟩
  set ε : ℝ := 1 / (2 * (B + 1 : ℕ) : ℝ)
  have hε : 0 < ε := by positivity
  obtain ⟨c_s, hc_s, hSiegel⟩ := h2 ε hε
  have htend_sq : Tendsto (fun Y : ℝ => Real.sqrt (Real.log Y)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have htend_Q : Tendsto (fun Y : ℝ => Real.exp (c₁ * Real.sqrt (Real.log Y))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (htend_sq.const_mul_atTop hc₁)
  have hev_d0 : ∀ᶠ Y : ℝ in atTop,
      Real.log Y ^ B < ((c_s * c₁ / c) * Real.sqrt (Real.log Y)) ^ (2 * (B + 1)) := by
    have hCpos : 0 < (c_s * c₁ / c) ^ (2 * (B + 1)) := pow_pos (by positivity) _
    filter_upwards [Real.tendsto_log_atTop.eventually
        (eventually_gt_atTop (max 1 (1 / (c_s * c₁ / c) ^ (2 * (B + 1)))))] with Y hY
    have hlog_gt1 : 1 < Real.log Y := lt_of_le_of_lt (le_max_left _ _) hY
    have hlog_gtC : 1 / (c_s * c₁ / c) ^ (2 * (B + 1)) < Real.log Y := lt_of_le_of_lt (le_max_right _ _) hY
    have hpow : ((c_s * c₁ / c) * Real.sqrt (Real.log Y)) ^ (2 * (B + 1)) =
        (c_s * c₁ / c) ^ (2 * (B + 1)) * Real.log Y ^ (B + 1) := by
      rw [mul_pow, pow_mul (Real.sqrt (Real.log Y)), Real.sq_sqrt (by linarith)]
    rw [hpow, pow_succ]
    have hmul : 1 < (c_s * c₁ / c) ^ (2 * (B + 1)) * Real.log Y := by
      have := mul_lt_mul_of_pos_left hlog_gtC hCpos
      have hsimp : (c_s * c₁ / c) ^ (2 * (B + 1)) * (1 / (c_s * c₁ / c) ^ (2 * (B + 1))) = 1 := by
        field_simp
      linarith
    have hBp : 0 < Real.log Y ^ B := pow_pos (by linarith) B
    nlinarith
  have hev_beta_pos : ∀ᶠ Y : ℝ in atTop, 2 * c < c₁ * Real.sqrt (Real.log Y) :=
    (htend_sq.const_mul_atTop hc₁).eventually (eventually_gt_atTop (2 * c))
  filter_upwards [hEF, htend_Q.eventually (eventually_ge_atTop (3 : ℝ)),
    pow_log_le_exp_const_sqrt B hc₁, 
    hev_d0, hev_beta_pos, eventually_gt_atTop (1 : ℝ)] with
    Y hEF_Y hQ3 hqQ hd0_big hbeta_pos hY1
  set Q : ℝ := Real.exp (c₁ * Real.sqrt (Real.log Y))
  obtain ⟨d₀, hd₀_spec, hzf⟩ := hLP Q hQ3
  have hd₀_gt : d₀ = 1 ∨ Real.log Y ^ B < (d₀ : ℝ) := by
    rcases hd₀_spec with h1_eq | ⟨hNZ, χ₀, hprim₀, hne1, hsq1, β₀, hβlo, hβlt1, hL0⟩
    · exact Or.inl h1_eq
    · right
      have hd₀_gt1 : 1 < d₀ := by
        by_contra hle
        have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero hNZ.out
        have hd₀1 : d₀ = 1 := by omega
        exact hne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
          (Nat.eq_one_of_dvd_one (hd₀1 ▸ χ₀.conductor_dvd_level)))
      have hlog2Q : Real.log (2 * Q) = Real.log 2 + c₁ * Real.sqrt (Real.log Y) := by
        dsimp [Q]
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2Q_ge : c₁ * Real.sqrt (Real.log Y) < Real.log (2 * Q) := by linarith
      have hlog2Q_pos : 0 < Real.log (2 * Q) := by linarith
      have hβpos : 0 < β₀ := by
        have : c / Real.log (2 * Q) < 1 / 2 := by
          rw [div_lt_div_iff₀ hlog2Q_pos (by norm_num)]; linarith
        linarith
      have hβhi := hSiegel d₀ hNZ hd₀_gt1 χ₀ hprim₀ hne1 hsq1 β₀ hβpos hβlt1 hL0
      have hd₀_pos_r : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
      have hineq : c_s / (d₀ : ℝ) ^ ε < c / Real.log (2 * Q) := by linarith
      have hineq2 : c_s / (d₀ : ℝ) ^ ε < c / (c₁ * Real.sqrt (Real.log Y)) :=
        lt_trans hineq (div_lt_div_of_pos_left hc (by linarith) hlog2Q_ge)
      have hd0_eps : (c_s * c₁ / c) * Real.sqrt (Real.log Y) < (d₀ : ℝ) ^ ε := by
        have hden1 : 0 < (d₀ : ℝ) ^ ε := Real.rpow_pos_of_pos hd₀_pos_r ε
        have hden2 : 0 < c₁ * Real.sqrt (Real.log Y) := by linarith
        rw [div_lt_div_iff₀ hden1 hden2] at hineq2
        rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
        linarith
      have hd0_pow : ((c_s * c₁ / c) * Real.sqrt (Real.log Y)) ^ (2 * (B + 1)) < (d₀ : ℝ) := by
        have h1 := pow_lt_pow_left₀ hd0_eps (by positivity) (by omega : 2 * (B + 1) ≠ 0)
        have h2 : ((d₀ : ℝ) ^ ε) ^ (2 * (B + 1)) = (d₀ : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd₀_pos_r.le]
          have hexp : ε * ((2 * (B + 1) : ℕ) : ℝ) = 1 := by
            dsimp [ε]
            have : (2 * (B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp
          rw [hexp, Real.rpow_one]
        rwa [h2] at h1
      exact lt_trans hd0_big hd0_pow
  intro q hNZq hq1 hq_le χ hχ_prim
  have hqQ_le : (q : ℝ) ≤ Q := le_trans hq_le hqQ
  have hd₀_ndvd : d₀ = 1 ∨ ¬ d₀ ∣ q := by
    rcases hd₀_gt with h1_eq | hgt
    · exact Or.inl h1_eq
    · right
      intro hdvd
      have : (d₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdvd
      linarith
  have hzf_q := hzf q hNZq hq1 hqQ_le hd₀_ndvd χ hχ_prim
  have hef_q := hEF_Y q hNZq hq1 hqQ_le χ hχ_prim hzf_q
  exact hef_q

end SubLP

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

private lemma dirichletChar_norm_le_one {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (a : ZMod d) :
    ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hpow : (χ (u : ZMod d)) ^ Fintype.card (ZMod d)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard_pos : 0 < Fintype.card (ZMod d)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : 1 < ‖χ (u : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ := one_lt_pow₀ hgt hcard_pos.ne'
    linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    norm_num

private lemma sum_vonMangoldt_not_coprime_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n ≤
      (d : ℝ) * Real.log (N : ℝ) := by
  let S := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hS_eq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_filter_ne_zero]
    congr 1; ext n; simp only [S, Finset.mem_filter]; tauto
  rw [hS_eq]
  let T := d.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k))
  have hsub : S ⊆ T := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hncop, hΛ_ne⟩ := hn
    have hpp : IsPrimePow n := by
      by_contra h
      exact hΛ_ne (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg h])
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
    have hpd : p ∣ d := by
      by_contra hnd
      apply hncop
      exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left k
    have hd0 : d ≠ 0 := by omega
    have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
    have hk_le : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    exact Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_le⟩, rfl⟩⟩
  have hterm_le : ∀ p ∈ d.primeFactors,
      ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n ≤
        Real.log (N : ℝ) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    calc ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n
        ≤ ∑ k ∈ Finset.Icc 1 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          exact (ArithmeticFunction.vonMangoldt_apply_pow hk0).trans (ArithmeticFunction.vonMangoldt_apply_prime hp_prime)
      _ = (Nat.log p N : ℝ) * Real.log (p : ℝ) := by simp
      _ = Real.log ((p : ℝ) ^ (Nat.log p N)) := (Real.log_pow (p : ℝ) (Nat.log p N)).symm
      _ ≤ Real.log (N : ℝ) := by
          apply Real.log_le_log (pow_pos (by exact_mod_cast hp_prime.pos) _)
          exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
  have hpf_card : (d.primeFactors.card : ℝ) ≤ (d : ℝ) := by
    have : d.primeFactors.card ≤ d := by
      have hsubd : d.primeFactors ⊆ Finset.Icc 1 d := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hne := (Nat.mem_primeFactors.mp hp).2.2
        exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.dvd_of_mem_primeFactors hp)⟩
      calc d.primeFactors.card ≤ (Finset.Icc 1 d).card := Finset.card_le_card hsubd
        _ = d := by simp
    exact_mod_cast this
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ T, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ d.primeFactors, ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
          ArithmeticFunction.vonMangoldt n :=
        sum_biUnion_le_nonneg d.primeFactors
          (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k))
          ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _p ∈ d.primeFactors, Real.log (N : ℝ) := Finset.sum_le_sum hterm_le
    _ = (d.primeFactors.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hpf_card hlogN_nn

private lemma imprimitive_psi_diff_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) [NeZero d]
    (χ : DirichletCharacter ℂ d) :
    ‖(∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (∑ n ∈ Finset.Icc 1 N, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖ ≤
      (d : ℝ) * Real.log (N : ℝ) := by
  have : NeZero χ.conductor := ⟨by
    intro h0
    have hdvd := χ.conductor_dvd_level
    rw [h0, zero_dvd_iff] at hdvd
    omega⟩
  rw [← Finset.sum_sub_distrib]
  have hdiff_zero : ∀ n ∈ Finset.Icc 1 N, Nat.Coprime n d →
      χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
        χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ) = 0 := by
    intro n _ hcop
    have hchange : χ (n : ZMod d) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
      have hcopZ : IsCoprime (n : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ.primitiveCharacter)
        χ.conductor_dvd_level hcopZ
      rw [χ.changeLevel_primitiveCharacter] at h
      simpa only [Int.cast_natCast] using h
    rw [hchange, sub_self]
  calc ‖∑ n ∈ Finset.Icc 1 N, (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d),
          ‖χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        by_cases hcop : Nat.Coprime n d
        · rw [if_neg (not_not.mpr hcop), hdiff_zero n hn hcop, norm_zero]
        · rw [if_pos hcop]
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hncop : ¬ Nat.Coprime n d := (Finset.mem_filter.mp hn).2
        have hnu : ¬ IsUnit (n : ZMod d) := fun hu => hncop ((ZMod.isUnit_iff_coprime n d).mp hu)
        rw [MulChar.map_nonunit χ hnu, zero_mul, zero_sub, norm_neg, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 := dirichletChar_norm_le_one χ.primitiveCharacter (n : ZMod χ.conductor)
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    _ ≤ (d : ℝ) * Real.log (N : ℝ) := sum_vonMangoldt_not_coprime_le N d hN hd

private lemma psi_ap_orthogonality_le {d r N : ℕ} (hd : 1 ≤ d) [NeZero d] (hrd : Nat.Coprime r d)
    {E : ℝ} (hE : 0 ≤ E)
    (hχ_bound : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ E) :
    |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n)| ≤ E := by
  have hur : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hrd
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < d)).ne'
  have hpoint : ∀ n : ℕ,
      ((if n ≡ r [MOD d] then (1 : ℂ) else 0) -
        (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ((1 : ℂ) / (Nat.totient d : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
    intro n
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hur (n : ZMod d)
    have hsplit : ∑ χ : DirichletCharacter ℂ d, χ (r : ZMod d)⁻¹ * χ (n : ZMod d) =
        (1 : DirichletCharacter ℂ d) (r : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (n : ZMod d) +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * χ (n : ZMod d) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 1)).symm
    have h1r : (1 : DirichletCharacter ℂ d) (r : ZMod d)⁻¹ = 1 :=
      MulChar.one_apply ⟨⟨(r : ZMod d)⁻¹, (r : ZMod d),
        by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hur, ZMod.mul_inv_of_unit _ hur⟩, rfl⟩
    have h1n : (1 : DirichletCharacter ℂ d) (n : ZMod d) = if Nat.Coprime n d then 1 else 0 := by
      by_cases hcop : Nat.Coprime n d
      · rw [if_pos hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hcop)]
      · rw [if_neg hcop, MulChar.map_nonunit 1 (fun hu => hcop ((ZMod.isUnit_iff_coprime n d).mp hu))]
    have hmod_iff : (r : ZMod d) = (n : ZMod d) ↔ n ≡ r [MOD d] := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
    rw [hsplit, h1r, one_mul, h1n] at horth
    have hsum_er : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        χ (r : ZMod d)⁻¹ * χ (n : ZMod d) =
        (if n ≡ r [MOD d] then (Nat.totient d : ℂ) else 0) - (if Nat.Coprime n d then 1 else 0) := by
      have : (if (r : ZMod d) = (n : ZMod d) then (Nat.totient d : ℂ) else 0) =
          (if n ≡ r [MOD d] then (Nat.totient d : ℂ) else 0) := by
        simp only [hmod_iff]
      rw [this] at horth
      linear_combination horth
    have hfactor : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) =
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * χ (n : ZMod d)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun χ _ => by ring)
    rw [hfactor, hsum_er]
    split_ifs <;> field_simp <;> ring
  have hcast_eq :
      (((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) =
      ((1 : ℂ) / (Nat.totient d : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    have hlhs :
        (((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N,
          ((if n ≡ r [MOD d] then (1 : ℂ) else 0) -
            (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      split_ifs <;> simp <;> ring
    rw [hlhs]
    calc ∑ n ∈ Finset.Icc 1 N,
          ((if n ≡ r [MOD d] then (1 : ℂ) else 0) -
            (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) * (ArithmeticFunction.vonMangoldt n : ℂ)
        = ∑ n ∈ Finset.Icc 1 N, ((1 : ℂ) / (Nat.totient d : ℂ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
              χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) :=
          Finset.sum_congr rfl (fun n _ => hpoint n)
      _ = ((1 : ℂ) / (Nat.totient d : ℂ)) *
          ∑ n ∈ Finset.Icc 1 N, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
          rw [← Finset.mul_sum]
      _ = ((1 : ℂ) / (Nat.totient d : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            ∑ n ∈ Finset.Icc 1 N, χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
          rw [Finset.sum_comm]
      _ = ((1 : ℂ) / (Nat.totient d : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl (fun χ _ => (Finset.mul_sum _ _ _).symm)
  have hnorm_eq :
      |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n)| =
      ‖(((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [hnorm_eq, hcast_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hcard_le : (((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card : ℝ) ≤ (Nat.totient d : ℝ) := by
    have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card ≤
        Fintype.card (DirichletCharacter ℂ d) := Finset.card_erase_le
    have h2 : Fintype.card (DirichletCharacter ℂ d) = Nat.totient d := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    exact_mod_cast h1.trans_eq h2
  calc (1 / (Nat.totient d : ℝ)) *
        ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
      ≤ (1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          ‖χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (Nat.totient d : ℝ)) *
        ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum (fun χ hχ => ?_)
        rw [norm_mul]
        have h1 := dirichletChar_norm_le_one χ (r : ZMod d)⁻¹
        have h2 := hχ_bound χ (Finset.ne_of_mem_erase hχ)
        exact le_trans (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) (by linarith)
    _ = (1 / (Nat.totient d : ℝ)) * ((((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card : ℝ) * E) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (Nat.totient d : ℝ)) * ((Nat.totient d : ℝ) * E) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hE) (by positivity)
    _ = E := by field_simp

end MajorArc227809
end
section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a129758.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a284049.lean (via LTS Wiki)
-- Credit: @avivorly
namespace MajorArc227809
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The divisor expression for the Ramanujan sum. -/
def ramanujanDivisorSum (q d : ℕ) : ℤ :=
  ∑ e ∈ q.divisors, if e ∣ d then (e : ℤ) * μ (q / e) else 0

noncomputable def ramanujanPhase (q a d : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * d : ℕ) : ℂ) / (q : ℂ))

noncomputable def ramanujanPhaseSum (q d : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ramanujanPhase q a d

private theorem sum_ramanujanPhase (q d : ℕ) (hq : 0 < q) :
    (∑ a ∈ Finset.range q, ramanujanPhase q a d) = if q ∣ d then (q : ℂ) else 0 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let e := ZMod.finEquiv q
  have he (a : Fin q) : e.toEquiv a = (a.val : ZMod q) := by
    apply ZMod.val_injective q
    rw [ZMod.val_natCast_of_lt a.isLt]
    cases q with
    | zero => exact Fin.elim0 a
    | succ n => rfl
  have hcast : ((d : ℕ) : ZMod q) = 0 ↔ q ∣ d := ZMod.natCast_eq_zero_iff d q
  calc
    _ = ∑ a : Fin q, ramanujanPhase q a d := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ a : ZMod q, ZMod.stdAddChar ((d : ZMod q) * a) := by
      apply Fintype.sum_equiv e.toEquiv
      intro a
      rw [he]
      rw [mul_comm, ← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
      simp only [ramanujanPhase, Int.cast_natCast]
    _ = _ := by
      by_cases h : q ∣ d
      · simp [h, hcast.mpr h, nsmul_eq_mul]
      · rw [if_neg h]
        have hd0 : (d : ZMod q) ≠ 0 := fun hd => h (hcast.mp hd)
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hd0)

private theorem sum_ramanujanPhase_multiples {q e : ℕ} (he : e ∈ q.divisors) (d : ℕ) :
    (∑ a ∈ Finset.range q, if e ∣ a then ramanujanPhase q a d else 0) =
      if q / e ∣ d then ((q / e : ℕ) : ℂ) else 0 := by
  have hepos := Nat.pos_of_mem_divisors he
  obtain ⟨hedvd, hq⟩ := Nat.mem_divisors.mp he
  have hqeq : q / e * e = q := Nat.div_mul_cancel hedvd
  have hdpos : 0 < q / e := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hedvd) hepos
  let g (a : ℕ) := a * e
  have hG : (Finset.range (q / e)).image g = (Finset.range q).filter (fun a => e ∣ a) := by
    ext a
    constructor
    · intro ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      have hlt := Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hk) hepos
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hqeq ▸ hlt), dvd_mul_left _ _⟩
    · intro ha
      obtain ⟨haR, haD⟩ := Finset.mem_filter.mp ha
      have haeq := Nat.div_mul_cancel haD
      have hlt : a / e * e < q / e * e := by simpa only [haeq, hqeq] using Finset.mem_range.mp haR
      exact Finset.mem_image.mpr ⟨a / e, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_right hlt), haeq⟩
  rw [← Finset.sum_filter, ← hG, Finset.sum_image]
  · rw [← sum_ramanujanPhase (q / e) d hdpos]
    apply Finset.sum_congr rfl
    intro a _
    unfold ramanujanPhase g
    congr 1
    have hc : ((q / e : ℕ) : ℂ) * (e : ℂ) = (q : ℂ) := by exact_mod_cast hqeq
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hq) (Nat.cast_ne_zero.mpr hdpos.ne')).2
    push_cast
    rw [← hc]
    ring
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hepos hab

private theorem sum_moebius_common_divisors (q a : ℕ) (hq : 0 < q) :
    (∑ e ∈ q.divisors, if e ∣ a then (μ e : ℂ) else 0) = if a.Coprime q then 1 else 0 := by
  have hG : q.divisors.filter (fun e => e ∣ a) = (a.gcd q).divisors := by
    ext e
    have hq0 : q ≠ 0 := hq.ne'
    have hg0 : a.gcd q ≠ 0 := (Nat.gcd_pos_of_pos_right a hq).ne'
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [← Finset.sum_filter, hG, ← Int.cast_sum]
  have hz := congrArg (fun f : ArithmeticFunction ℤ => f (a.gcd q))
    ArithmeticFunction.moebius_mul_coe_zeta
  change (μ * ζ : ArithmeticFunction ℤ) (a.gcd q) = (1 : ArithmeticFunction ℤ) (a.gcd q) at hz
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hz
  simp only [hz, Nat.coprime_iff_gcd_eq_one, Int.cast_ite, Int.cast_one, Int.cast_zero]

private theorem sum_divisor_complement (q : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ e ∈ q.divisors, f e (q / e)) = ∑ e ∈ q.divisors, f (q / e) e := by
  calc
    _ = ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2 := by
      rw [← Nat.map_div_right_divisors, Finset.sum_map]
      rfl
    _ = _ := by
      rw [← Nat.map_div_left_divisors, Finset.sum_map]
      rfl

/-- The finite rational-frequency sum equals its integer Möbius divisor expression. -/
theorem ramanujanPhaseSum_eq_divisorSum {q : ℕ} (hq : 0 < q) (d : ℕ) :
    ramanujanPhaseSum q d = (ramanujanDivisorSum q d : ℂ) := by
  unfold ramanujanPhaseSum
  rw [Finset.sum_filter]
  calc
    _ = ∑ a ∈ Finset.range q, ramanujanPhase q a d *
        ∑ e ∈ q.divisors, if e ∣ a then (μ e : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [sum_moebius_common_divisors q a hq]
      split_ifs <;> simp
    _ = ∑ e ∈ q.divisors, (μ e : ℂ) *
        ∑ a ∈ Finset.range q, if e ∣ a then ramanujanPhase q a d else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp [mul_comm]
    _ = ∑ e ∈ q.divisors, if q / e ∣ d then (μ e : ℂ) * (q / e : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [sum_ramanujanPhase_multiples he]
      split_ifs <;> simp
    _ = ∑ e ∈ q.divisors, if e ∣ d then (μ (q / e) : ℂ) * (e : ℂ) else 0 :=
      sum_divisor_complement q (fun e j => if j ∣ d then (μ e : ℂ) * (j : ℂ) else 0)
    _ = _ := by
      simp only [ramanujanDivisorSum, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp [mul_comm]

private theorem ramanujanPhase_mod (q a n : ℕ) (hq : 0 < q) :
    ramanujanPhase q (n % q) a = ramanujanPhase q n a := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have phase (r : ℕ) : ramanujanPhase q r a = ZMod.stdAddChar ((r : ZMod q) * (a : ZMod q)) := by
    rw [← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
    simp only [ramanujanPhase, Int.cast_natCast]
  rw [phase, phase, ZMod.natCast_mod]

private theorem ramanujanPhaseSum_of_coprime {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    ramanujanPhaseSum q a = (μ q : ℂ) := by
  rw [ramanujanPhaseSum_eq_divisorSum hq, ramanujanDivisorSum]
  have hq₀ : q ≠ 0 := hq.ne'
  have hs : (∑ e ∈ q.divisors, if e ∣ a then (e : ℤ) * μ (q / e) else 0) = μ q := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro e he hne
      have hd : ¬e ∣ a := by
        intro hd
        have hg := Nat.dvd_gcd hd (Nat.mem_divisors.mp he).1
        change a.gcd q = 1 at ha
        rw [ha] at hg
        exact hne (Nat.dvd_one.mp hg)
      simp only [if_neg hd]
    · intro hmiss
      exact (hmiss (Nat.mem_divisors.mpr ⟨one_dvd _, hq₀⟩)).elim
  exact congrArg (fun z : ℤ => (z : ℂ)) hs

end MajorArc227809
end

section
namespace MajorArc227809
open Filter Real Finset
open scoped BigOperators Classical

noncomputable def phase (q : ℕ) (a : ℤ) (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) * (n : ℂ))

noncomputable def err (u q : ℕ) (a : ℤ) : ℝ :=
  ‖(∑ n ∈ Finset.Icc 1 u, (ArithmeticFunction.vonMangoldt n : ℂ) * phase q a n)
        - (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) * (u : ℂ)‖

lemma norm_phase (q : ℕ) (a : ℤ) (n : ℕ) : ‖phase q a n‖ = 1 :=
  OMA.R_mo_227809_R1.aux_norm_exp_phase _ n

lemma phase_eq (q : ℕ) [NeZero q] (a : ℤ) (n : ℕ) :
    phase q a n = ramanujanPhase q n ((a : ZMod q).val) := by
  have h1 : phase q a n = ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) := by
    rw [← Int.cast_natCast (R := ZMod q), ← Int.cast_mul, ZMod.stdAddChar_coe, phase]
    congr 1
    push_cast
    ring
  have h2 : ramanujanPhase q n ((a : ZMod q).val) =
      ZMod.stdAddChar ((n : ZMod q) * (((a : ZMod q).val : ℕ) : ZMod q)) := by
    rw [← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
    simp only [ramanujanPhase, Int.cast_natCast]
  rw [h1, h2, ZMod.natCast_zmod_val, mul_comm]

lemma coprime_val (q : ℕ) [NeZero q] (a : ℤ) (h : Nat.Coprime (Int.natAbs a) q) :
    ((a : ZMod q).val).Coprime q := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, ZMod.coe_int_isUnit_iff_isCoprime,
    Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
  exact h

lemma sum_mod_eq (u q r : ℕ) (hr : r < q) :
    (∑ n ∈ (Finset.Icc 1 u).filter (fun n => n % q = r), ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ (Finset.Icc 1 u).filter (fun n => n ≡ r [MOD q]), ArithmeticFunction.vonMangoldt n := by
  congr 1
  apply Finset.filter_congr
  intro n _
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr]

/-- Finite reduction of the rational exponential sum to character sums and `ψ`. -/
lemma err_le (u q : ℕ) [NeZero q] (a : ℤ) (hu : 1 ≤ u) (hcop : Nat.Coprime (Int.natAbs a) q)
    {E F : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 u, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ E)
    (hF : |Chebyshev.psi (u : ℝ) - u| ≤ F) :
    err u q a ≤ q * (E + F + q * Real.log u) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set b := (a : ZMod q).val with hb
  have hbc : b.Coprime q := coprime_val q a hcop
  set P : ℕ → ℝ := fun r =>
    ∑ n ∈ (Finset.Icc 1 u).filter (fun n => n % q = r), ArithmeticFunction.vonMangoldt n with hP
  set M : ℕ → ℝ := fun r => if r.Coprime q then (u : ℝ) / (q.totient : ℝ) else 0 with hM
  have hsum : (∑ n ∈ Finset.Icc 1 u, (ArithmeticFunction.vonMangoldt n : ℂ) * phase q a n) =
      ∑ r ∈ Finset.range q, (P r : ℂ) * ramanujanPhase q r b := by
    have hm (n : ℕ) (_ : n ∈ Finset.Icc 1 u) : n % q ∈ Finset.range q :=
      Finset.mem_range.mpr (Nat.mod_lt n hq)
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hP]
    dsimp only
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [phase_eq, ← ramanujanPhase_mod q b n hq, (Finset.mem_filter.mp hn).2]
  have hmain : (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) * (u : ℂ) =
      ∑ r ∈ Finset.range q, (M r : ℂ) * ramanujanPhase q r b := by
    have he (r : ℕ) : (M r : ℂ) * ramanujanPhase q r b =
        if r.Coprime q then ((u : ℂ) / (q.totient : ℂ)) * ramanujanPhase q r b else 0 := by
      by_cases hr : r.Coprime q
      · simp only [hM, if_pos hr, Complex.ofReal_div, Complex.ofReal_natCast]
      · simp only [hM, if_neg hr, Complex.ofReal_zero, zero_mul]
    simp_rw [he]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    change _ = ((u : ℂ) / (q.totient : ℂ)) * ramanujanPhaseSum q b
    rw [ramanujanPhaseSum_of_coprime hq hbc]
    ring
  have hnc := sum_vonMangoldt_not_coprime_le u q hu hq
  have hnc0 : 0 ≤ ∑ n ∈ (Finset.Icc 1 u).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hF0 : 0 ≤ F := (abs_nonneg _).trans hF
  have hpsi : Chebyshev.psi (u : ℝ) =
      (∑ n ∈ (Finset.Icc 1 u).filter (fun n => Nat.Coprime n q), ArithmeticFunction.vonMangoldt n) +
      ∑ n ∈ (Finset.Icc 1 u).filter (fun n => ¬ Nat.Coprime n q), ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter_add_sum_filter_not, Chebyshev.psi, Nat.floor_natCast]
    rfl
  have hphi : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hres : ∀ r < q, |P r - M r| ≤ E + F + q * Real.log u := by
    intro r hr
    by_cases hrc : r.Coprime q
    · have h1 := psi_ap_orthogonality_le hq hrc hE hχ
      simp only [hP, hM, if_pos hrc]
      rw [sum_mod_eq u q r hr]
      set T := ∑ n ∈ (Finset.Icc 1 u).filter (fun n => Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n
      set T' := ∑ n ∈ (Finset.Icc 1 u).filter (fun n => ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n
      have h2 : |T - u| ≤ F + q * Real.log u := by
        rw [hpsi] at hF
        rw [abs_le] at hF ⊢
        constructor <;> linarith
      have h3 : |1 / (q.totient : ℝ) * T - u / q.totient| ≤ |T - u| := by
        rw [show 1 / (q.totient : ℝ) * T - u / q.totient = (T - u) / q.totient by ring, abs_div,
          abs_of_pos (by linarith : (0 : ℝ) < q.totient)]
        exact div_le_self (abs_nonneg _) hphi
      refine (abs_sub_le _ (1 / (q.totient : ℝ) * T) _).trans ?_
      linarith
    · simp only [hP, hM, if_neg hrc, sub_zero]
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
      have : (∑ n ∈ (Finset.Icc 1 u).filter (fun n => n % q = r),
          ArithmeticFunction.vonMangoldt n) ≤ q * Real.log u := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg) hnc
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        refine ⟨hn.1, fun h => hrc ?_⟩
        rw [← hn.2, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
        exact h
      linarith
  unfold err
  rw [hsum, hmain, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ r ∈ Finset.range q, ‖(P r : ℂ) * ramanujanPhase q r b -
        (M r : ℂ) * ramanujanPhase q r b‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range q, (E + F + q * Real.log u) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hp : ‖ramanujanPhase q r b‖ = 1 := by
        rw [hb, ← phase_eq, norm_phase]
      rw [← sub_mul, norm_mul, hp, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact hres r (Finset.mem_range.mp hr)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

lemma char_le (u q : ℕ) [NeZero q] (hu : 1 ≤ u) {E : ℝ}
    (hprim : ∀ (d : ℕ) (_ : NeZero d), 1 < d → d ≤ q →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
          ‖∑ n ∈ Finset.Icc 1 u, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ E)
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) :
    ‖∑ n ∈ Finset.Icc 1 u, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
      E + q * Real.log u := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_dvd : χ.conductor ∣ q := χ.conductor_dvd_level
  have hq_pos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hq_dvd hq
  have : NeZero χ.conductor := ⟨hq_pos.ne'⟩
  have hq_gt1 : 1 < χ.conductor := by
    by_contra hle
    have hq1 : χ.conductor = 1 := by omega
    exact hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hq1)
  have hprim_is : χ.primitiveCharacter.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def,
        ← DirichletCharacter.conductor_changeLevel χ.primitiveCharacter χ.conductor_dvd_level,
        χ.changeLevel_primitiveCharacter]
  have h1 := hprim χ.conductor inferInstance hq_gt1 (Nat.le_of_dvd hq hq_dvd)
    χ.primitiveCharacter hprim_is
  have h2 := imprimitive_psi_diff_le hq hu χ
  have h3 := norm_add_le
    ((∑ n ∈ Finset.Icc 1 u, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (∑ n ∈ Finset.Icc 1 u, χ.primitiveCharacter (n : ZMod χ.conductor) *
        (ArithmeticFunction.vonMangoldt n : ℂ)))
    (∑ n ∈ Finset.Icc 1 u, χ.primitiveCharacter (n : ZMod χ.conductor) *
        (ArithmeticFunction.vonMangoldt n : ℂ))
  rw [sub_add_cancel] at h3
  linarith

lemma err_triv (u q : ℕ) (a : ℤ) (hq : 1 ≤ q) : err u q a ≤ u * Real.log u + u := by
  have hA := OMA.R_mo_227809_R1.aux_norm_sum_le u (((a : ℝ) / (q : ℝ) : ℝ))
  have hM : ‖(ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)‖ ≤ 1 := by
    refine (OMA.R_mo_227809_R1.aux_norm_coeff q hq).trans ?_
    have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
    rw [div_le_one (by linarith)]
    exact hphi1
  have hMi : ‖(ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) * (u : ℂ)‖ ≤ (u : ℝ) := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hM
  exact (norm_sub_le _ _).trans (add_le_add hA hMi)

lemma decay_le {c c' : ℝ} (h : c ≤ c') (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-c' * t) ≤ Real.exp (-c * t) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) ht)

lemma absorb (u L q E F X C : ℝ) (hu : 0 ≤ u) (hL : 0 ≤ L) (hq0 : 0 ≤ q) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (hX : 1 ≤ X) (hC : 0 ≤ C) (hq : q ≤ X) (hsmall : X * X * L ≤ u / X)
    (hEb : E ≤ u / (X * X)) (hFb : F ≤ C * (u / (X * X))) :
    q * (E + q * L + F + q * L) ≤ (C + 3) * (u / X) := by
  have hX0 : 0 < X := by linarith
  have hY : 0 ≤ u / (X * X) := by positivity
  have h1 : q * (E + q * L + F + q * L) ≤ X * (u / (X * X) + X * L + C * (u / (X * X)) + X * L) := by
    gcongr
  refine h1.trans ?_
  have e : X * (u / (X * X)) = u / X := by field_simp
  calc _ = (1 + C) * (X * (u / (X * X))) + 2 * (X * X * L) := by ring
    _ ≤ (1 + C) * (u / X) + 2 * (u / X) := by rw [e]; linarith
    _ = _ := by ring

lemma exp_split (c t : ℝ) : Real.exp (-(2 * c) * t) = 1 / (Real.exp (c * t) * Real.exp (c * t)) := by
  rw [← Real.exp_add, one_div, ← Real.exp_neg]; congr 1; ring

lemma exp_one_split (c t : ℝ) : Real.exp (-c * t) = 1 / Real.exp (c * t) := by
  rw [one_div, ← Real.exp_neg]; congr 1; ring

lemma ev_small (B : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop, Real.exp (c * Real.sqrt (Real.log Y)) *
      Real.exp (c * Real.sqrt (Real.log Y)) * Real.log Y ≤
        Y / Real.exp (c * Real.sqrt (Real.log Y)) := by
  have htend : Tendsto (fun Y : ℝ => Real.sqrt (Real.log Y)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [SubLP.pow_log_le_exp_const_sqrt 1 hc, htend.eventually (eventually_ge_atTop (4 * c)),
    eventually_gt_atTop (1 : ℝ)] with Y h1 h2 hY
  rw [pow_one] at h1
  have hL : 0 ≤ Real.log Y := (Real.log_pos hY).le
  set t := Real.sqrt (Real.log Y)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t * t = Real.log Y := Real.mul_self_sqrt hL
  rw [le_div_iff₀ (Real.exp_pos _)]
  calc _ ≤ Real.exp (c * t) * Real.exp (c * t) * Real.exp (c * t) * Real.exp (c * t) := by gcongr
    _ = Real.exp (4 * c * t) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (t * t) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 ht)
    _ = Y := by rw [htt, Real.exp_log (by linarith)]

def PNT : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))

def Target : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (u q : ℕ) (a : ℤ), 2 ≤ u → 1 ≤ q → (q : ℝ) ≤ (Real.log (u : ℝ)) ^ B →
      Nat.Coprime (Int.natAbs a) q → err u q a
      ≤ C * (u : ℝ) * Real.exp (-c * Real.sqrt (Real.log (u : ℝ)))

theorem of_inputs (hsw : PrimitiveSW) (hpnt : PNT) : Target := by
  intro B hB
  set K := ⌈B⌉₊ with hK
  obtain ⟨c₂, hc₂, hsw⟩ := hsw K
  obtain ⟨c₃, hc₃, C₃, hC₃, hpnt⟩ := hpnt
  obtain ⟨c, hc, hc2, hc3⟩ : ∃ c : ℝ, 0 < c ∧ 2 * c ≤ c₂ ∧ 2 * c ≤ c₃ :=
    ⟨min c₂ c₃ / 2, by positivity, by linarith [min_le_left c₂ c₃], by linarith [min_le_right c₂ c₃]⟩
  have hev : ∀ᶠ u : ℕ in atTop, ∀ (q : ℕ) (a : ℤ), 2 ≤ u → 1 ≤ q →
      (q : ℝ) ≤ (Real.log (u : ℝ)) ^ B → Nat.Coprime (Int.natAbs a) q →
      err u q a ≤ (C₃ + 3) * (u : ℝ) * Real.exp (-c * Real.sqrt (Real.log (u : ℝ))) := by
    have hall := (hsw.and ((SubLP.pow_log_le_exp_const_sqrt K hc).and
      ((ev_small K hc).and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))))))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hall] with u ⟨h1, h2, h3, h4⟩
    intro q a hu hq hqB hcop
    have : NeZero q := ⟨by omega⟩
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    have hqK : (q : ℝ) ≤ Real.log u ^ K := by
      refine hqB.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h4 (Nat.le_ceil B)
    set t := Real.sqrt (Real.log (u : ℝ)) with ht
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    set X := Real.exp (c * t) with hX
    have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
    have hsplit : (u : ℝ) * Real.exp (-(2 * c) * t) = u / (X * X) := by
      rw [exp_split, hX]; ring
    have hE : (u : ℝ) * Real.exp (-c₂ * t) ≤ u / (X * X) := by
      rw [← hsplit]; exact mul_le_mul_of_nonneg_left (decay_le hc2 t ht0) hu0
    have hF : C₃ * u * Real.exp (-c₃ * t) ≤ C₃ * (u / (X * X)) := by
      rw [← hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (decay_le hc3 t ht0) hu0) hC₃.le
    have hch := char_le u q (by omega) (E := (u : ℝ) * Real.exp (-c₂ * t)) (by
      intro d hd hd1 hdq χ hχ
      have := h1 d hd hd1 ((Nat.cast_le.mpr hdq).trans hqK) χ hχ
      rwa [Nat.floor_natCast] at this)
    have hL0 : 0 ≤ Real.log (u : ℝ) := by linarith
    have herr := err_le u q a (by omega) hcop (by positivity) hch (hpnt u (by exact_mod_cast hu))
    refine herr.trans ((absorb u _ q _ _ X C₃ hu0 hL0 (Nat.cast_nonneg _) (by positivity)
      (by positivity) hX1 hC₃.le (hqK.trans h2) h3 hE hF).trans (le_of_eq ?_))
    rw [exp_one_split, hX]; ring
  obtain ⟨U, hU⟩ := eventually_atTop.mp hev
  set G := ((U : ℝ) + 1) * Real.exp (c * Real.sqrt U) with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨C₃ + 3 + G, c, by positivity, hc, ?_⟩
  intro u q a hu hq hqB hcop
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  by_cases hUu : U ≤ u
  · refine (hU u hUu q a hu hq hqB hcop).trans ?_
    have hle : C₃ + 3 ≤ C₃ + 3 + G := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hu0) (Real.exp_pos _).le
  · refine (err_triv u q a hq).trans ?_
    have huU : (u : ℝ) ≤ U := by exact_mod_cast (show u ≤ U by omega)
    have hLu : Real.log u ≤ u := Real.log_le_self hu0
    have ht : Real.sqrt (Real.log u) ≤ Real.sqrt U := Real.sqrt_le_sqrt (hLu.trans huU)
    have h1 : (u : ℝ) + 1 ≤ G * Real.exp (-c * Real.sqrt (Real.log u)) := by
      rw [exp_one_split, mul_one_div, le_div_iff₀ (Real.exp_pos _)]
      exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hc.le))
        (by positivity) (by positivity)
    calc (u : ℝ) * Real.log u + u ≤ u * (u + 1) := by
          have := mul_le_mul_of_nonneg_left hLu hu0; linarith
      _ ≤ u * (G * Real.exp (-c * Real.sqrt (Real.log u))) := mul_le_mul_of_nonneg_left h1 hu0
      _ ≤ u * ((C₃ + 3 + G) * Real.exp (-c * Real.sqrt (Real.log u))) := by
          gcongr; linarith
      _ = _ := by ring

theorem main : OMA.R_mo_227809_R1.H2 :=
  of_inputs (SubLP.primitive_sw_of_lp_siegel_ef landau_page siegel_thm explicit_formula)
    RHDirect.Stage6EffectivePNT.effective_pnt_psi

end MajorArc227809
end

theorem OMA.solution : OMA.R_mo_227809_R1.H2 :=
  MajorArc227809.main
