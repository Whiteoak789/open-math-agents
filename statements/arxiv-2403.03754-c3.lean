-- corrects: arxiv-2403.03754-c2
import Mathlib

/-!
Twisted knots and the perturbed Alexander invariant (Joe Boninger), https://arxiv.org/abs/2403.03754

Source, Conjecture 1.5: "If K ⊂ S³ is a positive knot, then the coefficients of δ₁(K) are all negative or zero."
Here `δ₁` is the perturbed Conway invariant (Definition 1.4): the polynomial with integer coefficients such that
`δ₁(K)(x - x⁻¹) = ρ₁^red(K)(x²)`, where `ρ₁^red = T / (1 - T)² · ρ₁`, and a positive knot is a knot which has a
diagram with only positive crossings.

What was wrong: the earlier edition states the conjecture only for the torus knots `T(2, 2t+1)`, together with a formula
and a growth statement for the same family. This is not the question, which is about every positive knot.

What changed: the statement is about every planar diagram of a long knot all of whose crossings are positive.

Conventions. Every knot diagram on the sphere can be cut open at a point of an edge, put at infinity, and every
crossing can be turned until both of its strands go up. This gives an upright long knot diagram; it has `n` crossings
and `2n + 1` strands, numbered `0, ..., 2n` along the knot (the paper numbers them from 1). Such a diagram is recorded
by the signs, by the number of the incoming over-strand and of the incoming under-strand of each crossing, and by the
number of full counterclockwise turns of each strand. Not every such record comes from a diagram in the plane.
`IsPlanar` says exactly when it does:
* the closed diagram, in which the strands `2n` and `0` are joined through infinity, has `n + 2` faces (Euler's formula
  on the sphere for `n` crossings and `2n` edges; the diagram is connected because it is a knot);
* the tangent turns once counterclockwise along the boundary of each bounded face, and has total turning zero along the
  boundaries of the two regions which reach infinity.
To walk around a face, keep it on the left. A positive crossing has the over-strand coming in from the lower left, a
negative one has it coming in from the lower right. The corner of a face above or below an upright crossing adds
half a turn, and a corner on the left or right of a crossing adds nothing.

`ρ₁` is computed from the diagram by the formula of Bar-Natan and van der Veen used in the paper. It does not depend on
the diagram, so the statement over all positive diagrams is the statement over all positive knots. The paper assumes in
its section 1.2 that `ρ₁` is symmetric and divisible by `(1 - T)²`, which makes `δ₁` exist. Accordingly the
statement is about every integer polynomial `δ` which satisfies the definition of `δ₁`; there is at most one.
The variable `x` is `RatFunc.X` and `T = x²` from the start.
-/

namespace OMA.S_arxiv_2403_03754_c3

open Polynomial

/-- The record of an upright long knot diagram with `n` crossings and strands `0, ..., 2n`. -/
structure LongDiagram (n : ℕ) where
  /-- the sign of a crossing -/
  sign : Fin n → ℤˣ
  /-- `incoming (c, true)` is the over-strand which enters the crossing `c`, `incoming (c, false)` the under-strand.
  Each of the strands `0, ..., 2n - 1` enters exactly one crossing, and leaves it as the next strand. -/
  incoming : Fin n × Bool ≃ Fin (2 * n)
  /-- the number of full counterclockwise turns of a strand -/
  turning : Fin (2 * n + 1) → ℤ

namespace LongDiagram

variable {n : ℕ} (D : LongDiagram n)

/-- The strand `k` enters its crossing from the lower left. -/
def FromLeft (k : Fin (2 * n)) : Prop :=
  (D.incoming.symm k).2 = true ↔ D.sign (D.incoming.symm k).1 = 1

/-- The other strand which enters the crossing that the strand `k` enters. -/
def partner (k : Fin (2 * n)) : Fin (2 * n) :=
  D.incoming ((D.incoming.symm k).1, !(D.incoming.symm k).2)

open Classical in
/-- One step of the walk around a face which is kept on the left. The state `(k, true)` arrives forwards along the edge
`k` at the crossing which `k` enters; the state `(k, false)` arrives at the same crossing backwards along the next edge
`k + 1`. Edges are taken modulo `2n`, that is, in the closed diagram. -/
noncomputable def next (a : Fin (2 * n) × Bool) : Fin (2 * n) × Bool :=
  if (D.FromLeft a.1 ↔ a.2 = true) then (finRotate (2 * n) (D.partner a.1), true)
  else ((finRotate (2 * n)).symm (D.partner a.1), false)

/-- The faces of the closed diagram: the closed walks of `next`. -/
def Face : Type := Quot (fun a b : Fin (2 * n) × Bool => D.next a = b)

/-- The edge along which a state arrives. -/
def edge (a : Fin (2 * n) × Bool) : Fin (2 * n) :=
  if a.2 = true then a.1 else finRotate (2 * n) a.1

/-- The turning of an edge of the closed diagram; the edge `0` consists of the strands `2n` and `0`. -/
def edgeTurning (k : Fin (2 * n)) : ℤ :=
  D.turning k.castSucc + if (k : ℕ) = 0 then D.turning (Fin.last (2 * n)) else 0

open Classical in
/-- Twice the turning of the tangent along the edge of a state and at the corner which follows. -/
noncomputable def halfTurns (a : Fin (2 * n) × Bool) : ℤ :=
  2 * (if a.2 = true then D.edgeTurning (edge a) else -D.edgeTurning (edge a)) + (if D.FromLeft a.1 then 0 else 1)

open Classical in
/-- The record comes from a long knot diagram in the plane. -/
def IsPlanar : Prop :=
  Nat.card D.Face = n + 2 ∧
    ∀ q : D.Face, ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * n) × Bool => (Quot.mk _ a : D.Face) = q), D.halfTurns a =
      if ∃ a : Fin (2 * n) × Bool, (Quot.mk _ a : D.Face) = q ∧ (edge a : ℕ) = 0 then 0 else 2

/-- The variable `T = x²`. -/
noncomputable def T : RatFunc ℚ := RatFunc.X ^ 2

/-- The matrix `A`, the sum over the crossings `(σ, i, j)` of the matrices with entries `T^σ` at `(i, i + 1)`,
`1 - T^σ` at `(i, j + 1)` and `1` at `(j, j + 1)`; `i` is the over-strand. -/
noncomputable def transition : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RatFunc ℚ) :=
  ∑ c : Fin n,
    (Matrix.single (D.incoming (c, true)).castSucc (D.incoming (c, true)).succ (T ^ ((D.sign c : ℤˣ) : ℤ))
      + Matrix.single (D.incoming (c, true)).castSucc (D.incoming (c, false)).succ (1 - T ^ ((D.sign c : ℤˣ) : ℤ))
      + Matrix.single (D.incoming (c, false)).castSucc (D.incoming (c, false)).succ 1)

/-- The matrix `G = (I - A)⁻¹`. -/
noncomputable def green : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RatFunc ℚ) := (1 - D.transition)⁻¹

/-- The symmetrized Alexander polynomial `T^((-φ - w) / 2) · det (I - A)`, where `φ` is the total turning and `w` the
writhe. The division is exact for a planar diagram. -/
noncomputable def alexander : RatFunc ℚ :=
  T ^ ((-(∑ k, D.turning k) - ∑ c, ((D.sign c : ℤˣ) : ℤ)) / 2) * (1 - D.transition).det

/-- The term `σ (g_{ji} (g_{j+1,j} + g_{j,j+1} - g_{ij}) - g_{ii} (g_{j,j+1} - 1) - 1/2)` of a crossing `(σ, i, j)`. -/
noncomputable def crossingTerm (c : Fin n) : RatFunc ℚ :=
  let i := (D.incoming (c, true)).castSucc
  let j := (D.incoming (c, false)).castSucc
  let j' := (D.incoming (c, false)).succ
  (((D.sign c : ℤˣ) : ℤ) : RatFunc ℚ) *
    (D.green j i * (D.green j' j + D.green j j' - D.green i j) - D.green i i * (D.green j j' - 1) - 1 / 2)

/-- The perturbed Alexander invariant `ρ₁`, at `T = x²`. -/
noncomputable def rho1 : RatFunc ℚ :=
  D.alexander ^ 2 * (∑ c, D.crossingTerm c - ∑ k, (D.turning k : RatFunc ℚ) * (D.green k k - 1 / 2))

/-- `δ` is the perturbed Conway invariant: `δ(x - x⁻¹) = T / (1 - T)² · ρ₁` at `T = x²`. -/
def IsPerturbedConway (δ : ℤ[X]) : Prop :=
  Polynomial.aeval ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) δ = T / (1 - T) ^ 2 * D.rho1

end LongDiagram

theorem main : ∀ (n : ℕ) (D : LongDiagram n), D.IsPlanar → (∀ c, D.sign c = 1) →
    ∀ δ : ℤ[X], D.IsPerturbedConway δ → ∀ k : ℕ, δ.coeff k ≤ 0 := by sorry

end OMA.S_arxiv_2403_03754_c3
