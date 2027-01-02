-- corrects: arxiv-2106.11141
import Mathlib

/-!
# Exceptional j-invariants of prime power level

Source: https://arxiv.org/abs/2106.11141 (Forum Math. Sigma 10 (2022), e62), J. Rouse, A. V.
Sutherland, D. Zureick-Brown, ℓ-adic images of Galois for elliptic curves over ℚ, Conjecture 1.5
(1.1.5 in arXiv): "Table 1 lists all rational exceptional j-invariants of prime power
level." Abstract: "We conjecture that this list of 22 exceptional images is complete".

**What was wrong.** The first statement was the count of the points over the field with 37 elements
of one curve of genus 2, from an example in Section 4. It is a finite computation and is not the
conjecture.

**What changed.** The conjecture is stated: every exceptional j-invariant is one of the 20 numbers
of Table 1.

Notes.
* Definition 1.2 of the source: for a subgroup H of level a power of a prime ℓ, a point P of X_H(ℚ)
  is exceptional if X_H(ℚ) is finite and P corresponds to an elliptic curve E over ℚ without complex
  multiplication. A rational number is exceptional if it is the j-invariant of an exceptional point.
* The rational points of X_H that are not cusps classify the elliptic curves E over ℚ for which the
  image of Galois is in H, up to conjugacy. There are finitely many cusps and finitely many points
  over each j. So X_H(ℚ) is finite if and only if these E have finitely many j-invariants.
* H is given by its level N = ℓ^n and a subgroup of GL₂(ℤ/N). `ImageIn E N H` says that, for some
  isomorphism e of (ℤ/N)² with the N-torsion E[N] over the algebraic closure, each automorphism acts
  on E[N] as an element of H. As E[N] has N² elements, an injective e has image E[N]. H is any
  subgroup, so the choice of rows or columns has no effect.
* A curve over ℚ has complex multiplication if and only if its j-invariant is one of the 13 integers
  in `cmInvariants` (a classical theorem).
* `table` has 20 numbers. The curves of Table 1 that are given by an equation (levels 7 and 11) have
  the j-invariants 3³·5·7⁵/2⁷, -11·131³ and -11² of other lines of the table; this was computed.
* That the 20 numbers are exceptional is proved in the source, and it is not part of the statement.
* The conjecture is open. It contains the statement that X_ns⁺(ℓ) has no rational point without
  complex multiplication (cusps do not occur) for each prime ℓ ≥ 19.
-/

namespace OMA.S_arxiv_2106_11141_c2

/-- The points of `E` over the algebraic closure of `ℚ`. -/
abbrev GeometricPoint (E : WeierstrassCurve ℚ) : Type :=
  (WeierstrassCurve.Affine.baseChange E (AlgebraicClosure ℚ)).Point

open scoped Classical in
/-- The image of Galois on the `N`-torsion of `E` is contained in `H`, for some basis. -/
def ImageIn (E : WeierstrassCurve ℚ) (N : ℕ) (H : Subgroup (GL (Fin 2) (ZMod N))) : Prop :=
  ∃ e : (Fin 2 → ZMod N) →+ GeometricPoint E, Function.Injective e ∧
    ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∃ h ∈ H, ∀ v : Fin 2 → ZMod N,
      WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (e v) =
        e ((h : Matrix (Fin 2) (Fin 2) (ZMod N)).mulVec v)

/-- The j-invariants of the elliptic curves over `ℚ` whose image is contained in `H`. -/
def invariantsOf (N : ℕ) (H : Subgroup (GL (Fin 2) (ZMod N))) : Set ℚ :=
  {x | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic), ImageIn E N H ∧ E.j = x}

/-- The 13 rational j-invariants with complex multiplication. -/
def cmInvariants : Set ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375, -884736000,
    -147197952000, -262537412640768000}

/-- `x` is an exceptional j-invariant of prime power level. -/
def IsExceptional (x : ℚ) : Prop :=
  x ∉ cmInvariants ∧ ∃ (l n : ℕ) (H : Subgroup (GL (Fin 2) (ZMod (l ^ n)))),
    l.Prime ∧ (invariantsOf (l ^ n) H).Finite ∧ x ∈ invariantsOf (l ^ n) H

/-- The j-invariants of Table 1. -/
def table : Set ℚ :=
  {-2 ^ 18 * 3 * 5 ^ 3 * 13 ^ 3 * 41 ^ 3 * 107 ^ 3 / 17 ^ 16,
    -2 ^ 21 * 3 ^ 3 * 5 ^ 3 * 7 * 13 ^ 3 * 23 ^ 3 * 41 ^ 3 * 179 ^ 3 * 409 ^ 3 / 79 ^ 16,
    257 ^ 3 / 2 ^ 8,
    2 ^ 11,
    17 ^ 3 * 241 ^ 3 / 2 ^ 4,
    2 ^ 4 * 17 ^ 3,
    3 ^ 3 * 5 ^ 6 * 13 ^ 3 * 23 ^ 3 * 41 ^ 3 / (2 ^ 16 * 31 ^ 4),
    -3 ^ 3 * 5 ^ 3 * 47 ^ 3 * 1217 ^ 3 / (2 ^ 8 * 31 ^ 8),
    2 ^ 4 * 3 ^ 2 * 5 ^ 7 * 23 ^ 3,
    2 ^ 12 * 3 ^ 3 * 5 ^ 7 * 29 ^ 3 / 7 ^ 5,
    3 ^ 3 * 5 * 7 ^ 5 / 2 ^ 7,
    -11 * 131 ^ 3,
    -11 ^ 2,
    2 ^ 4 * 5 * 13 ^ 4 * 17 ^ 3 / 3 ^ 13,
    -2 ^ 12 * 5 ^ 3 * 11 * 13 ^ 4 / 3 ^ 13,
    2 ^ 18 * 3 ^ 3 * 13 ^ 4 * 127 ^ 3 * 139 ^ 3 * 157 ^ 3 * 283 ^ 3 * 929 / (5 ^ 13 * 61 ^ 13),
    -17 * 373 ^ 3 / 2 ^ 17,
    -17 ^ 2 * 101 ^ 3 / 2,
    -7 * 11 ^ 3,
    -7 * 137 ^ 3 * 2083 ^ 3}

theorem main : ∀ x : ℚ, IsExceptional x → x ∈ table := by
  sorry

end OMA.S_arxiv_2106_11141_c2
