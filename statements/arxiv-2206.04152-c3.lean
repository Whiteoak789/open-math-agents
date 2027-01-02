-- corrects: arxiv-2206.04152-c2
import Mathlib

/-!
# Every finitely presented group has semistable fundamental group at infinity

Source: Michael Mihalik, *Near Ascending HNN-Extensions and a Combination Result for Semistability
at Infinity*, https://arxiv.org/abs/2206.04152, abstract and introduction: whether all finitely
presented groups have semistable fundamental group at infinity is the open problem behind the paper.

**What was wrong.** The earlier edition is a partial answer: the theorem of the paper on near
ascending HNN-extensions. The open problem was not stated.

**What changed.** `main` is the open problem, in the positive form, for every finite presentation.

Notes.
* Definition. Let `X` be the universal cover of a finite complex with fundamental group `G`. Then
  `G` has semistable fundamental group at infinity when two proper rays of `X` which converge to the
  same end are always properly homotopic. This does not depend on the complex. Here `X` is the
  Cayley complex of a finite presentation, and every finitely presented group has one.
* The vertices of `X` are the elements of `G`. An edge path is given by its first vertex and by a
  word in the generators and their inverses. There is one 2-cell at each vertex for each relator.
* Two edge paths with the same ends are homotopic outside a finite set `C` of vertices when one
  passes from one to the other by inserting or deleting words `x x⁻¹` and relators, all paths on the
  way being outside `C`. Every cyclic rotation of a relator and its inverse can then be inserted or
  deleted as well, because one can go back along the boundary of the 2-cell.
* Each proper ray of `X` is properly homotopic to an infinite edge path, so only these are used. A
  ray is proper when it leaves every finite set of vertices for good.
* Two such rays are properly homotopic exactly when they can be joined by a ladder: paths `c i` from
  a vertex of the first one to a vertex of the second one, further and further along both, such that
  for each finite set `C` all but finitely many of the closed paths around the squares of the ladder
  are null-homotopic outside `C`.
* A finite group has no proper ray, and then the statement holds trivially.
-/

namespace OMA.S_arxiv_2206_04152_c3

open Filter

/-- Words in the generators (`true`) and their inverses (`false`). -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

section

variable {n : ℕ} (R : Finset (FreeGroup (Fin n)))

/-- The group with generators `Fin n` and the finite set `R` of relators. -/
abbrev Gp : Type := PresentedGroup (R : Set (FreeGroup (Fin n)))

/-- The element of the group given by a word. -/
noncomputable def val (w : Word n) : Gp R := PresentedGroup.mk (R : Set (FreeGroup (Fin n))) (FreeGroup.mk w)

/-- The edge path from `g` with the word `w` meets no vertex of `C`. -/
def Avoids (C : Finset (Gp R)) (g : Gp R) (w : Word n) : Prop :=
  ∀ p : Word n, p <+: w → g * val R p ∉ C

/-- One elementary homotopy of edge paths from `g`, outside `C`: delete `x x⁻¹` or a relator. -/
inductive Step (C : Finset (Gp R)) (g : Gp R) : Word n → Word n → Prop
  | cancel (u v : Word n) (i : Fin n) (b : Bool) :
      Avoids R C g (u ++ (i, b) :: (i, !b) :: v) → Step C g (u ++ (i, b) :: (i, !b) :: v) (u ++ v)
  | relator (u v : Word n) (r : FreeGroup (Fin n)) :
      r ∈ R → Avoids R C g (u ++ r.toWord ++ v) → Step C g (u ++ r.toWord ++ v) (u ++ v)

/-- The closed edge path from `g` with the word `w` is null-homotopic outside `C`. -/
def NullHomotopic (C : Finset (Gp R)) (g : Gp R) (w : Word n) : Prop :=
  Avoids R C g w ∧ Relation.EqvGen (Step R C g) w []

/-- An infinite edge path: its first vertex and its letters. -/
structure Ray where
  /-- the first vertex -/
  start : Gp R
  /-- the letters -/
  letter : ℕ → Fin n × Bool

variable {R}

/-- The word of the ray between its vertices with the numbers `a ≤ b`. -/
def Ray.between (r : Ray R) (a b : ℕ) : Word n := (List.range' a (b - a)).map r.letter

/-- The vertex of the ray with the number `k`. -/
noncomputable def Ray.vertex (r : Ray R) (k : ℕ) : Gp R := r.start * val R (r.between 0 k)

/-- The ray leaves every finite set of vertices for good. -/
def Ray.IsProper (r : Ray R) : Prop := ∀ C : Finset (Gp R), ∀ᶠ k in atTop, r.vertex k ∉ C

/-- The rays converge to the same end: outside any finite set, far vertices are joined. -/
def SameEnd (r s : Ray R) : Prop :=
  ∀ C : Finset (Gp R), ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
    ∃ w : Word n, Avoids R C (r.vertex k) w ∧ r.vertex k * val R w = s.vertex l

/-- The rays are properly homotopic: they are joined by a ladder whose squares are null-homotopic
further and further away. -/
def ProperlyHomotopic (r s : Ray R) : Prop :=
  ∃ (a b : ℕ → ℕ) (c : ℕ → Word n), StrictMono a ∧ StrictMono b ∧
    (∀ i, r.vertex (a i) * val R (c i) = s.vertex (b i)) ∧
    ∀ C : Finset (Gp R), ∀ᶠ i in atTop, NullHomotopic R C (r.vertex (a i))
      (r.between (a i) (a (i + 1)) ++ c (i + 1) ++
        FreeGroup.invRev (s.between (b i) (b (i + 1))) ++ FreeGroup.invRev (c i))

end

/-- **Open problem.** Every finitely presented group has semistable fundamental group at infinity:
proper rays of the Cayley complex with the same end are properly homotopic. -/
theorem main : ∀ (n : ℕ) (R : Finset (FreeGroup (Fin n))) (r s : Ray R),
    r.IsProper → s.IsProper → SameEnd r s → ProperlyHomotopic r s := by sorry

end OMA.S_arxiv_2206_04152_c3
