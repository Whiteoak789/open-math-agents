-- corrects: arxiv-2609.31910-c2
import Mathlib

/-!
# Integrality of the leading coefficient of the L-function over function fields

Source: https://arxiv.org/abs/2609.31910 (version 1), Introduction, Conjecture 1.5: "Let k be a
finite field, let K be the function field of a smooth projective geometrically irreducible curve of
genus g over k, and let E/K be a non-isotrivial elliptic curve. Then" q^(h+g-1) L^*(E) / Reg(E) is
in ℤ[1/6].

**What was wrong.** The statement was Lemma 2.5 of the source, a short fact on the valuation of a
quotient of polynomials at a pole. There was no elliptic curve and no L-function. The first
correction (c2) is again about valuations of polynomials, and says that it does not address
Conjecture 1.5.

**What changed.** Conjecture 1.5 is stated, with the L-function, the height h, the genus g and the
regulator.

Notes.
* q is the number of elements of k. K is a finite extension of k(x) for some transcendental x, and
  every element of K that is algebraic over k is in k: these are the function fields of the curves
  in the source.
* A place is a discrete valuation ring of K that contains k and has the fraction field K. Its
  residue field has q^(deg v) elements.
* The genus is the largest value of deg D + 1 - ℓ(D) over all divisors D (Riemann's theorem). The
  Riemann-Roch space of D is finite, and ℓ(D) is the logarithm to the base q of the number of its
  elements.
* The height h is the degree of the line bundle ω, so 12h is the degree of the minimal
  discriminant.
* The L-function is a polynomial L(T) in T = q^(-s), since E is not isotrivial. It is the inverse of
  the product of the factors 1 - a_v T^(deg v) + ε_v q_v T^(2 deg v), where q_v is the number of
  elements of the residue field, ε_v is 1 if the reduction is good and 0 if not, and q_v + 1 - a_v
  is the number of projective points of the reduced minimal equation, with the singular point if
  there is one. So a_v is 1, -1, 0 for split multiplicative, non-split multiplicative and additive
  reduction. The product is described modulo each power of T.
* If L = (1 - qT)^r M with M(1/q) ≠ 0, then r is the order of vanishing at s = 1 and
  L^*(E) = M(1/q): this is the normalisation of the source, with the factor 1 / ((log q)^r r!).
* The canonical height is the limit of h(x(2ⁿP)) / 4ⁿ, where h(x) is the degree of the poles of x;
  this is the height divided by log q. The regulator is the determinant of the height pairing on a
  basis of E(K) modulo torsion, and is 1 if the rank is 0. Other normalisations of the pairing
  change it by a power of 2, which is a unit in ℤ[1/6].
* E is not isotrivial means that its j-invariant is not in k.
* The source introduces the conjecture with the words: Assuming that the Tate-Shafarevich group is
  finite. Its text has no such hypothesis, and the statement here has none either.
* The regulator is not 0. So to be in ℤ[1/6] means that 6ⁿ q^(h+g-1) L^*(E) = a Reg(E) for some
  integer a and some n.
-/

namespace OMA.S_arxiv_2609_31910_c3

open Filter Topology Polynomial

/-- The places of K over k: discrete valuation rings of K that contain k. -/
structure Place (k K : Type) [Field k] [Field K] [Algebra k K] where
  /-- The valuation ring of the place. -/
  valRing : ValuationSubring K
  const_mem : ∀ c : k, algebraMap k K c ∈ valRing
  dvr : IsDiscreteValuationRing valRing

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

instance (v : Place k K) : IsDiscreteValuationRing v.valRing := v.dvr

/-- The number of elements of the residue field. -/
noncomputable def Place.norm (v : Place k K) : ℕ :=
  Nat.card (IsLocalRing.ResidueField v.valRing)

/-- The degree of a place. -/
noncomputable def Place.deg (v : Place k K) : ℕ := Nat.log (Nat.card k) v.norm

/-- The normalised additive valuation of a place (with the value 0 at 0). -/
noncomputable def Place.ord (v : Place k K) (x : K) : ℤ :=
  -WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
    (IsDiscreteValuationRing.maximalIdeal v.valRing) x)

/-- The degree of a divisor. -/
noncomputable def divisorDeg (D : Place k K →₀ ℤ) : ℤ := D.sum fun v n => n * (v.deg : ℤ)

/-- The Riemann-Roch space of a divisor. -/
def riemannRoch (D : Place k K →₀ ℤ) : Set K := {f | f = 0 ∨ ∀ v : Place k K, 0 ≤ v.ord f + D v}

/-- The dimension over k of the Riemann-Roch space. -/
noncomputable def ell (D : Place k K →₀ ℤ) : ℕ := Nat.log (Nat.card k) (Nat.card (riemannRoch D))

variable (k K) in
/-- The genus of K over k is g. -/
def IsGenus (g : ℤ) : Prop :=
  IsGreatest (Set.range fun D : Place k K →₀ ℤ => divisorDeg D + 1 - (ell D : ℤ)) g

/-- The reduction at v of a minimal Weierstrass equation. -/
noncomputable def reductionAt (E : WeierstrassCurve K) (v : Place k K) :
    WeierstrassCurve (IsLocalRing.ResidueField v.valRing) :=
  (E.minimal v.valRing).reduction v.valRing

/-- The number a_v: the norm of v minus the number of affine points of the reduced equation. -/
noncomputable def traceAt (E : WeierstrassCurve K) (v : Place k K) : ℤ :=
  (v.norm : ℤ) -
    (Nat.card {p : IsLocalRing.ResidueField v.valRing × IsLocalRing.ResidueField v.valRing //
      (reductionAt E v).toAffine.Equation p.1 p.2} : ℤ)

open scoped Classical in
/-- The Euler factor at v, as a polynomial in T. -/
noncomputable def eulerFactor (E : WeierstrassCurve K) (v : Place k K) : ℤ[X] :=
  1 - C (traceAt E v) * X ^ v.deg +
    (if (reductionAt E v).Δ = 0 then 0 else C (v.norm : ℤ) * X ^ (2 * v.deg))

variable (k) in
/-- L is the L-function of E as a polynomial in T: modulo T^(N+1) it is the inverse of the product
of the Euler factors at the places of degree at most N. -/
def IsLFunction (E : WeierstrassCurve K) (L : ℤ[X]) : Prop :=
  ∀ N : ℕ, X ^ (N + 1) ∣
    L * (∏ᶠ (v : Place k K) (_ : v.deg ≤ N), eulerFactor E v) - 1

variable (k) in
/-- The height of E is h: the degree of the minimal discriminant is 12h. -/
def IsHeight (E : WeierstrassCurve K) (h : ℤ) : Prop :=
  12 * h = ∑ᶠ v : Place k K, (v.deg : ℤ) * v.ord (E.minimal v.valRing).Δ

variable (k) in
/-- The height of the x-coordinate of a point: the degree of its poles. -/
noncomputable def xHeight {E : WeierstrassCurve K} : E.toAffine.Point → ℤ
  | .zero => 0
  | .some x _ _ => ∑ᶠ v : Place k K, (v.deg : ℤ) * max 0 (-v.ord x)

variable (k) in
/-- The canonical height of a point. -/
noncomputable def canonicalHeight [DecidableEq K] {E : WeierstrassCurve K}
    (P : E.toAffine.Point) : ℝ :=
  limUnder atTop fun n : ℕ => (xHeight k ((2 ^ n : ℕ) • P) : ℝ) / 4 ^ n

variable (k) in
/-- The height pairing. -/
noncomputable def pairing [DecidableEq K] {E : WeierstrassCurve K} (P Q : E.toAffine.Point) : ℝ :=
  (canonicalHeight k (P + Q) - canonicalHeight k P - canonicalHeight k Q) / 2

variable (k) in
/-- The regulator of a family of points. -/
noncomputable def regulator [DecidableEq K] {E : WeierstrassCurve K} {n : ℕ}
    (P : Fin n → E.toAffine.Point) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => pairing k (P i) (P j))

/-- The points P₁, ..., P_n give a basis of E(K) modulo torsion. -/
def IsBasisModTorsion [DecidableEq K] {E : WeierstrassCurve K} {n : ℕ}
    (P : Fin n → E.toAffine.Point) : Prop :=
  (∀ Q : E.toAffine.Point, ∃ c : Fin n → ℤ, IsOfFinAddOrder (Q - ∑ i, c i • P i)) ∧
    ∀ c : Fin n → ℤ, IsOfFinAddOrder (∑ i, c i • P i) → c = 0

end

/-- For a non-isotrivial elliptic curve E over a global function field, q^(h+g-1) L^*(E) / Reg(E)
is in ℤ[1/6]. -/
theorem main : ∀ (k K : Type) [Field k] [Finite k] [Field K] [DecidableEq K] [Algebra k K],
    (∃ x : K, Transcendental k x ∧
      FiniteDimensional (IntermediateField.adjoin k ({x} : Set K)) K) →
    (∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K)) →
    ∀ (E : WeierstrassCurve K) [E.IsElliptic], E.j ∉ Set.range (algebraMap k K) →
      ∀ (g h : ℤ), IsGenus k K g → IsHeight k E h →
        ∀ (L M : ℤ[X]) (r : ℕ), IsLFunction k E L →
          L = (1 - C (Nat.card k : ℤ) * X) ^ r * M → aeval ((Nat.card k : ℚ)⁻¹) M ≠ 0 →
            ∀ (n : ℕ) (P : Fin n → E.toAffine.Point), IsBasisModTorsion P →
              ∃ (a : ℤ) (m : ℕ),
                (6 : ℝ) ^ m * (Nat.card k : ℝ) ^ (h + g - 1) *
                    ((aeval ((Nat.card k : ℚ)⁻¹) M : ℚ) : ℝ) = (a : ℝ) * regulator k P := by
  sorry

end OMA.S_arxiv_2609_31910_c3
