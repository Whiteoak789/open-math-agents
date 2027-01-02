-- corrects: arxiv-2610.04103
import Mathlib

/-!
# The face matrix of a geometric ordered triangulation of a knot complement has determinant ±1

Source: https://arxiv.org/abs/2610.04103 (Integral face-edge duality for knot triangulations).
Abstract: "The determinant-one assertion and the full Andersen-Kashaev volume conjecture remain open
here." Section 13.2: "Theorem 1.4 reduces the remaining determinant assertion in Conjecture 4.1 of
[1] to |det C| = 1 in its nonsingular geometric knot setting." That conjecture is in
https://arxiv.org/abs/2512.17437, Conjecture 4.1: "Let T be an ordered and geometric triangulation
of a knot complement. Then we have: [...] (2) When they are invertible, then det(A) = ±1 and
det(B) = ±2", where the face matrix A is the matrix C of the source.

**What was wrong.** The statement was Proposition 9.1 of the source, a parametrisation of the lifted
gluing solutions, which is proved there.

**What changed.** The determinant-one assertion is stated: |det C| = 1 if det C is not zero. By
Theorem 1.4 of the source (|det B| = 2 |det C|^2) it contains the assertion on det B.

Notes.
* N tetrahedra with the ordered vertices 0, 1, 2, 3; the face (t, k) is opposite to the vertex k of
  the tetrahedron t. The faces are paired by glue, without fixed face, and each pairing respects
  the order of the three vertices. The triangulated space is the quotient of the N tetrahedra
  without their vertices, and it is homeomorphic to the complement of a smooth knot in S^3.
* C has the rows X_0 - X_1 + X_2 and X_2 - X_3, where X_k(t, j) = 1 if the face (t, k) is the
  quotient face j, and 0 otherwise. The 2N quotient faces are numbered in any way; this changes the
  sign of the determinant only.
* Geometric: the tetrahedra are positively oriented hyperbolic ideal tetrahedra that give the
  complete hyperbolic structure. In the code: dihedral angles in (0, π), equal at opposite edges,
  with sum π at each vertex and sum 2π around each edge of the quotient, and horospherical triangles
  at the vertices (side lengths, in the ratio of the sines of the opposite angles) that fit
  together along all faces. The lengths fit together exactly when the gluing equations hold also
  for the moduli and the structure is complete.
* For 2 tetrahedra a program found one gluing into an oriented space with one vertex, all edges of
  degree 6 and H_1 = Z (the figure-eight knot), and |det C| = 1 there.
-/

namespace OMA.S_arxiv_2610_04103_c2

/-- The pairing of the faces is an involution without fixed face. -/
def IsPairing {N : ℕ} (glue : Fin N × Fin 4 → Fin N × Fin 4) : Prop :=
  ∀ a, glue (glue a) = a ∧ glue a ≠ a

/-- The N tetrahedra without their vertices, in barycentric coordinates. -/
abbrev Points (N : ℕ) : Type :=
  {x : Fin N × (Fin 4 → ℝ) // x.2 ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, x.2 i ≠ 1}

/-- Two points of paired faces are identified by the map that respects the order of vertices. -/
def Identified {N : ℕ} (glue : Fin N × Fin 4 → Fin N × Fin 4) (x y : Points N) : Prop :=
  ∃ k : Fin 4, x.1.2 k = 0 ∧ y.1.1 = (glue (x.1.1, k)).1 ∧ y.1.2 (glue (x.1.1, k)).2 = 0 ∧
    ∀ i : Fin 3, y.1.2 ((glue (x.1.1, k)).2.succAbove i) = x.1.2 (k.succAbove i)

/-- The quotient space is homeomorphic to the complement of a smooth knot in the 3-sphere. -/
def IsKnotComplement {N : ℕ} (glue : Fin N × Fin 4 → Fin N × Fin 4) : Prop :=
  ∃ c : ℝ → EuclideanSpace ℝ (Fin 4), (∀ m : ℕ, ContDiff ℝ m c) ∧ (∀ s, c (s + 1) = c s) ∧
    (∀ s, ‖c s‖ = 1) ∧ (∀ s, deriv c s ≠ 0) ∧ Set.InjOn c (Set.Ico 0 1) ∧
    Nonempty (Quot (Identified glue) ≃ₜ
      {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1 ∧ x ∉ Set.range c})

/-- Two edges (t, a, b) of the tetrahedra, with a < b, are identified by a pair of faces. -/
def EdgeStep {N : ℕ} (glue : Fin N × Fin 4 → Fin N × Fin 4) (p q : Fin N × Fin 4 × Fin 4) : Prop :=
  ∃ (k : Fin 4) (i j : Fin 3), i < j ∧
    p = (p.1, k.succAbove i, k.succAbove j) ∧
    q = ((glue (p.1, k)).1, (glue (p.1, k)).2.succAbove i, (glue (p.1, k)).2.succAbove j)

open Classical in
/-- The triangulation is geometric. Here angle t a b is the dihedral angle at the edge ab of the
tetrahedron t, and side t a k is the length of the side, in the face opposite to k, of the
horospherical triangle at the vertex a. -/
def IsGeometric {N : ℕ} (glue : Fin N × Fin 4 → Fin N × Fin 4) : Prop :=
  ∃ angle side : Fin N → Fin 4 → Fin 4 → ℝ,
    (∀ t a b, a ≠ b → 0 < angle t a b ∧ angle t a b = angle t b a ∧ 0 < side t a b) ∧
    (∀ t a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → angle t a b = angle t c d) ∧
    (∀ t, angle t 0 1 + angle t 0 2 + angle t 0 3 = Real.pi) ∧
    (∀ p : Fin N × Fin 4 × Fin 4, p.2.1 < p.2.2 →
      ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin 4 × Fin 4 =>
        Relation.EqvGen (EdgeStep glue) p q), angle q.1 q.2.1 q.2.2 = 2 * Real.pi) ∧
    (∀ t a k l, a ≠ k → a ≠ l →
      side t a k * Real.sin (angle t a l) = side t a l * Real.sin (angle t a k)) ∧
    ∀ (t : Fin N) (k : Fin 4) (i : Fin 3), side t (k.succAbove i) k =
      side (glue (t, k)).1 ((glue (t, k)).2.succAbove i) (glue (t, k)).2

/-- The matrix X_k of the source, for a numbering of the quotient faces. -/
def X {N : ℕ} (face : Fin N × Fin 4 → Fin N ⊕ Fin N) (k : Fin 4) (t : Fin N)
    (j : Fin N ⊕ Fin N) : ℤ := if face (t, k) = j then 1 else 0

/-- The face matrix C of the source. -/
def C {N : ℕ} (face : Fin N × Fin 4 → Fin N ⊕ Fin N) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℤ :=
  Matrix.of fun r j => Sum.elim (fun t => X face 0 t j - X face 1 t j + X face 2 t j)
    (fun t => X face 2 t j - X face 3 t j) r

/-- The determinant-one assertion. -/
theorem main : ∀ (N : ℕ) (glue : Fin N × Fin 4 → Fin N × Fin 4)
    (face : Fin N × Fin 4 → Fin N ⊕ Fin N),
    IsPairing glue → IsKnotComplement glue → IsGeometric glue →
    (∀ a b, face a = face b ↔ a = b ∨ b = glue a) →
    (C face).det ≠ 0 → |(C face).det| = 1 := by
  sorry

end OMA.S_arxiv_2610_04103_c2
