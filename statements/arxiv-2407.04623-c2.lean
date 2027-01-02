-- corrects: arxiv-2407.04623
import Mathlib

/-!
# Two special classes of Hermitian metrics on a compact complex manifold

Source: https://arxiv.org/abs/2407.04623 (version 2.0 of 7 August 2024), L. Ornea and M. Verbitsky,
Balanced metrics and Gauduchon cone of locally conformally Kähler manifolds, Conjecture 1.9: "Let M be a compact complex manifold which
admits Hermitian forms ω₁ and ω₂ which belong to two classes in the set {B, LCK, SKT}. Then M
admits a Kähler metric."

**What was wrong.** The first statement was only the linear algebra behind a claim of Section 4:
positive (n-1,n-1)-forms are powers of positive (1,1)-forms. No conjecture of the paper was stated.

**What changed.** Conjecture 1.9 is stated, for complex dimension n ≥ 3.

Notes.
* In dimension 2 each compact complex surface has an SKT metric (Remark 1.4 of the paper), and the
  Hopf surfaces are LCK and not Kähler. So the conjecture is meant for n ≥ 3.
* A Hermitian metric is given in each chart by a smooth function H with positive definite values,
  with the usual change of coordinates, and ω = i ∑ H_{jk} dz_k ∧ dz̄_j. The row is the
  antiholomorphic index.
* Kähler is dω = 0, that is ∂_l H_{jk} = ∂_k H_{jl}.
* SKT is dd^c ω = 0, that is: ∂_l ∂̄_m H_{jk} is zero after antisymmetrization in (l, k) and in
  (m, j).
* LCK is dω = θ ∧ ω with θ closed. By the Poincaré lemma this is: near each point the product of
  ω and a positive smooth function is closed.
* Balanced is d(ω^{n-1}) = 0. For n ≥ 2 this is the vanishing of the trace with respect to ω of
  ∂ω, that is ∑_{j,k} (H⁻¹)_{kj} (∂_l H_{jk} - ∂_k H_{jl}) = 0 for all l.
* The two metrics can be different. The pair {B, SKT} is the conjecture of A. Fino and L. Vezzoni.
-/

namespace OMA.S_arxiv_2407_04623_c2

open scoped Manifold ContDiff ComplexOrder Matrix

/-- The space `ℂⁿ`. -/
abbrev Coordinates (n : ℕ) : Type := Fin n → ℂ

/-- The derivative `∂f/∂z_l`. -/
noncomputable def dz {n : ℕ} (l : Fin n) (f : Coordinates n → ℂ) (z : Coordinates n) : ℂ :=
  (fderiv ℝ f z (Pi.single l 1) - Complex.I * fderiv ℝ f z (Pi.single l Complex.I)) / 2

/-- The derivative `∂f/∂z̄_l`. -/
noncomputable def dzbar {n : ℕ} (l : Fin n) (f : Coordinates n → ℂ) (z : Coordinates n) : ℂ :=
  (fderiv ℝ f z (Pi.single l 1) + Complex.I * fderiv ℝ f z (Pi.single l Complex.I)) / 2

/-- A matrix for each point of a part of `ℂⁿ`. -/
abbrev LocalForm (n : ℕ) : Type := Coordinates n → Matrix (Fin n) (Fin n) ℂ

/-- The form is closed on `U`. -/
def IsKahlerOn {n : ℕ} (U : Set (Coordinates n)) (h : LocalForm n) : Prop :=
  ∀ z ∈ U, ∀ j k l : Fin n, dz l (fun w => h w j k) z = dz k (fun w => h w j l) z

/-- The form is pluriclosed on `U`. -/
def IsSKTOn {n : ℕ} (U : Set (Coordinates n)) (h : LocalForm n) : Prop :=
  ∀ z ∈ U, ∀ j k l m : Fin n,
    dz l (dzbar m fun w => h w j k) z - dz k (dzbar m fun w => h w j l) z -
      dz l (dzbar j fun w => h w m k) z + dz k (dzbar j fun w => h w m l) z = 0

/-- The form is balanced on `U`. -/
def IsBalancedOn {n : ℕ} (U : Set (Coordinates n)) (h : LocalForm n) : Prop :=
  ∀ z ∈ U, ∀ l : Fin n,
    ∑ j : Fin n, ∑ k : Fin n,
      (h z)⁻¹ k j * (dz l (fun w => h w j k) z - dz k (fun w => h w j l) z) = 0

/-- The form is locally conformally Kähler on `U`. -/
def IsLCKOn {n : ℕ} (U : Set (Coordinates n)) (h : LocalForm n) : Prop :=
  ∀ z ∈ U, ∃ V : Set (Coordinates n), IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
    ∃ f : Coordinates n → ℝ, ContDiffOn ℝ ∞ f V ∧ (∀ w ∈ V, 0 < f w) ∧
      IsKahlerOn V (fun w => ((f w : ℝ) : ℂ) • h w)

/-- The derivative at `x` of the change from the chart of `a` to the chart of `b`. -/
noncomputable def transition {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] (a b x : X) : Coordinates n →L[ℂ] Coordinates n :=
  fderiv ℂ (fun z => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm z))
    (chartAt (Coordinates n) a x)

/-- A smooth Hermitian metric, given in the chart of each point. -/
def IsHermitianMetric {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
    (H : X → LocalForm n) : Prop :=
  (∀ a : X, ∀ z ∈ (chartAt (Coordinates n) a).target, (H a z).PosDef) ∧
  (∀ (a : X) (j k : Fin n),
    ContDiffOn ℝ ∞ (fun z => H a z j k) (chartAt (Coordinates n) a).target) ∧
  ∀ a b x : X, x ∈ (chartAt (Coordinates n) a).source → x ∈ (chartAt (Coordinates n) b).source →
    ∀ v w : Coordinates n,
      star v ⬝ᵥ (H a (chartAt (Coordinates n) a x)).mulVec w =
        star (transition a b x v) ⬝ᵥ
          (H b (chartAt (Coordinates n) b x)).mulVec (transition a b x w)

/-- The manifold has a Hermitian metric with the local property `P`. -/
def HasMetric (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
    (P : Set (Coordinates n) → LocalForm n → Prop) : Prop :=
  ∃ H : X → LocalForm n, IsHermitianMetric H ∧
    ∀ a : X, P (chartAt (Coordinates n) a).target (H a)

/-- Conjecture 1.9 of the paper, in complex dimension at least 3. -/
theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Coordinates n) X]
      [IsManifold 𝓘(ℂ, Coordinates n) ω X],
      3 ≤ n →
        (HasMetric n X IsBalancedOn ∧ HasMetric n X IsLCKOn) ∨
          (HasMetric n X IsBalancedOn ∧ HasMetric n X IsSKTOn) ∨
          (HasMetric n X IsLCKOn ∧ HasMetric n X IsSKTOn) →
        HasMetric n X IsKahlerOn := by sorry

end OMA.S_arxiv_2407_04623_c2
