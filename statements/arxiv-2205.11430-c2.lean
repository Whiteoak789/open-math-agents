-- corrects: arxiv-2205.11430
import Mathlib

/-!
# Khovanov homology detects every torus knot

Source: https://arxiv.org/abs/2205.11430 (v7, April 2026), V. Chernov and R. Maguire, *Conjectures on
the Khovanov homology of torus knots, twist knots, and Legendrian simple knots*, Section 3,
Conjecture 1: "If K is a torus knot, K = T(p, q) for co-prime p and q, then the Khovanov homology of
K distinguishes K. That is, if K' is another knot and Kh(K) = Kh(K'), then K and K' are equivalent."

**What was wrong.** The statement compared closed formulas for the Jones polynomials of torus knots
and twist knots with each other. It had no Khovanov homology in it, and it did not compare these
knots with all the other knots.

**What changed.** Conjecture 1 is stated, with the integral bigraded Khovanov homology and for all
knots K'.

Notes.
* A knot is given as the closure of a braid word (Alexander's theorem), and two words give the same
  oriented knot when Markov's moves relate them (Markov's theorem). Torus knots are invertible and
  Khovanov homology does not see the orientation of a knot, so orientations do not matter.
* T(p, q) is the closure of (σ_1 ⋯ σ_{p-1})^q with p = n + 1 ≥ 2 and q ≥ 2. The sign `b` gives both
  mirror images. The unknot, whose detection is a theorem of Kronheimer and Mrowka, is left out.
* The chain complex has the usual basis: a resolution of the crossings, and a sign on each of its
  circles. The differential is given by the merge and split maps in Viro's form: the signs of the
  circles that do not touch the crossing are kept, and (number of +) - (number of -) goes down by 1.
* A program using these definitions found the known integral homology for the unknot, both trefoils
  and the figure eight knot, and no change under a cancellation and both stabilizations.
* Known cases: the trefoils, and T(2, 5) up to mirror image. Conjecture 3 of the source (Legendrian
  simple knots) was refuted in arXiv:2608.24353; that note leaves Conjecture 1 open.
-/

namespace OMA.S_arxiv_2205_11430_c2

/-- A braid word on `n + 1` strands. The letter `(i, true)` is the positive generator that crosses
the strands `i` and `i + 1`, and `(i, false)` is its inverse. -/
abbrev Braid := Σ n : ℕ, List (Fin n × Bool)

/-- The permutation of the strands. -/
def strandPerm (D : Braid) : Equiv.Perm (Fin (D.1 + 1)) :=
  (D.2.map fun l => Equiv.swap l.1.castSucc l.1.succ).prod

/-- The closure of the braid has one component. -/
def IsKnot (D : Braid) : Prop :=
  ∀ a b : Fin (D.1 + 1), ∃ k : ℕ, (strandPerm D ^ k) a = b

/-- The relations of the braid groups, and Markov's two moves. -/
inductive Markov : Braid → Braid → Prop
  | cancel (n : ℕ) (u v : List (Fin n × Bool)) (i : Fin n) (b : Bool) :
      Markov ⟨n, u ++ [(i, b), (i, !b)] ++ v⟩ ⟨n, u ++ v⟩
  | far (n : ℕ) (u v : List (Fin n × Bool)) (i j : Fin n) (b c : Bool) :
      i.val + 2 ≤ j.val →
      Markov ⟨n, u ++ [(i, b), (j, c)] ++ v⟩ ⟨n, u ++ [(j, c), (i, b)] ++ v⟩
  | braid (n : ℕ) (u v : List (Fin n × Bool)) (i j : Fin n) :
      j.val = i.val + 1 →
      Markov ⟨n, u ++ [(i, true), (j, true), (i, true)] ++ v⟩
        ⟨n, u ++ [(j, true), (i, true), (j, true)] ++ v⟩
  | conj (n : ℕ) (u v : List (Fin n × Bool)) : Markov ⟨n, u ++ v⟩ ⟨n, v ++ u⟩
  | stab (n : ℕ) (w : List (Fin n × Bool)) (b : Bool) :
      Markov ⟨n, w⟩ ⟨n + 1, w.map (fun l => (l.1.castSucc, l.2)) ++ [(Fin.last n, b)]⟩

/-- The points of the closed braid diagram before, between and after the letters. -/
abbrev Point (D : Braid) := Fin (D.2.length + 1) × Fin (D.1 + 1)

/-- A choice of the 0-resolution (`false`) or the 1-resolution (`true`) at each crossing. -/
abbrev Res (D : Braid) := Fin D.2.length → Bool

/-- The arcs of the resolved diagram. The 0-resolution of a positive crossing and the 1-resolution
of a negative crossing follow the orientation. -/
inductive Arc (D : Braid) (v : Res D) : Point D → Point D → Prop
  | close (j : Fin (D.1 + 1)) : Arc D v (Fin.last _, j) (0, j)
  | strand (t : Fin D.2.length) (j : Fin (D.1 + 1)) :
      j ≠ (D.2.get t).1.castSucc → j ≠ (D.2.get t).1.succ →
      Arc D v (t.castSucc, j) (t.succ, j)
  | left (t : Fin D.2.length) : v t ≠ (D.2.get t).2 →
      Arc D v (t.castSucc, (D.2.get t).1.castSucc) (t.succ, (D.2.get t).1.castSucc)
  | right (t : Fin D.2.length) : v t ≠ (D.2.get t).2 →
      Arc D v (t.castSucc, (D.2.get t).1.succ) (t.succ, (D.2.get t).1.succ)
  | before (t : Fin D.2.length) : v t = (D.2.get t).2 →
      Arc D v (t.castSucc, (D.2.get t).1.castSucc) (t.castSucc, (D.2.get t).1.succ)
  | after (t : Fin D.2.length) : v t = (D.2.get t).2 →
      Arc D v (t.succ, (D.2.get t).1.castSucc) (t.succ, (D.2.get t).1.succ)

/-- The circles of a resolution. -/
abbrev Circle (D : Braid) (v : Res D) := Quot (Arc D v)

/-- The basis of the Khovanov complex: a resolution with a sign (`true` is `+`) on each circle. -/
abbrev State (D : Braid) := Σ v : Res D, (Circle D v → Bool)

noncomputable instance (D : Braid) : Fintype (State D) := Fintype.ofFinite _

/-- The number of `+` circles minus the number of `-` circles. -/
noncomputable def circleDeg {D : Braid} (s : State D) : ℤ :=
  (Nat.card {c : Circle D s.1 // s.2 c = true} : ℤ) -
    (Nat.card {c : Circle D s.1 // s.2 c = false} : ℤ)

/-- The number of crossings with the 1-resolution. -/
def ones {D : Braid} (s : State D) : ℕ := (Finset.univ.filter fun t => s.1 t = true).card

/-- The number of crossings with the given sign. -/
def crossings (D : Braid) (b : Bool) : ℕ := D.2.countP fun l => l.2 == b

/-- The homological degree. -/
def hdeg {D : Braid} (s : State D) : ℤ := (ones s : ℤ) - (crossings D false : ℤ)

/-- The quantum degree. -/
noncomputable def qdeg {D : Braid} (s : State D) : ℤ :=
  circleDeg s + (ones s : ℤ) + (crossings D true : ℤ) - 2 * (crossings D false : ℤ)

/-- The four points next to the crossing `t`. -/
def Corner (D : Braid) (t : Fin D.2.length) (p : Point D) : Prop :=
  (p.1 = t.castSucc ∨ p.1 = t.succ) ∧
    (p.2 = (D.2.get t).1.castSucc ∨ p.2 = (D.2.get t).1.succ)

/-- `y` occurs in the image of `x` under the merge or split map at the crossing `t`. -/
def Incident {D : Braid} (t : Fin D.2.length) (x y : State D) : Prop :=
  x.1 t = false ∧ y.1 = Function.update x.1 t true ∧ circleDeg y = circleDeg x - 1 ∧
    ∀ p : Point D,
      (∀ q : Point D, Corner D t q → Quot.mk (Arc D x.1) p ≠ Quot.mk (Arc D x.1) q) →
      x.2 (Quot.mk (Arc D x.1) p) = y.2 (Quot.mk (Arc D y.1) p)

open Classical in
/-- The matrix of the differential. -/
noncomputable def entry (D : Braid) (y x : State D) : ℤ :=
  ∑ t : Fin D.2.length,
    if Incident t x y then
      (-1 : ℤ) ^ (Finset.univ.filter fun k : Fin D.2.length => k < t ∧ x.1 k = true).card
    else 0

/-- The Khovanov differential. -/
noncomputable def d (D : Braid) : (State D → ℤ) →ₗ[ℤ] (State D → ℤ) :=
  Matrix.mulVecLin (Matrix.of (entry D))

/-- The chains of bidegree `(i, j)`. -/
noncomputable def chains (D : Braid) (i j : ℤ) : Submodule ℤ (State D → ℤ) :=
  ⨅ x : {x : State D // ¬ (hdeg x = i ∧ qdeg x = j)},
    LinearMap.ker (LinearMap.proj (R := ℤ) (φ := fun _ : State D => ℤ) x.1)

/-- The cycles of bidegree `(i, j)`. -/
noncomputable def cycles (D : Braid) (i j : ℤ) : Submodule ℤ (State D → ℤ) :=
  LinearMap.ker (d D) ⊓ chains D i j

/-- The boundaries of bidegree `(i, j)`. -/
noncomputable def boundaries (D : Braid) (i j : ℤ) : Submodule ℤ (State D → ℤ) :=
  LinearMap.range (d D) ⊓ chains D i j

/-- The integral Khovanov homology in bidegree `(i, j)`. -/
abbrev Kh (D : Braid) (i j : ℤ) :=
  ↥(cycles D i j) ⧸ (boundaries D i j).submoduleOf (cycles D i j)

/-- The braid word (σ_1 ⋯ σ_n)^q, or its mirror image, whose closure is T(n + 1, ±q). -/
def torus (n q : ℕ) (b : Bool) : Braid :=
  ⟨n, (List.replicate q ((List.finRange n).map fun i => (i, b))).flatten⟩

/-- A knot with the Khovanov homology of a torus knot is that torus knot. -/
theorem main : ∀ (n q : ℕ) (b : Bool), 1 ≤ n → 2 ≤ q → Nat.Coprime (n + 1) q →
    ∀ K : Braid, IsKnot K →
      (∀ i j : ℤ, Nonempty (Kh K i j ≃ₗ[ℤ] Kh (torus n q b) i j)) →
      Relation.EqvGen Markov K (torus n q b) := by sorry

end OMA.S_arxiv_2205_11430_c2
