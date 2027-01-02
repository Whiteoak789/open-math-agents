-- corrects: arxiv-2609.20071
import Mathlib

/-!
# The signed and the recursive-line Zarankiewicz numbers

Source: https://arxiv.org/abs/2609.20071 (v1), Z. Chen, Y. Chen, L. Qi, Is the Signed Zarankiewicz
Number the Same as the Recursive-line Zarankiewicz Number?, Section 6, Problem 1: "Is it true that
z_SL(m, n) = z_RL(m, n) for all m, n? [...] no general proof is known." The source takes the
definitions from https://arxiv.org/abs/2608.30555 : Section 2.2, Definitions 4.1, 4.2, 4.5, 4.11
(z_RL) and Definitions 7.1, 7.3 (z_SL).

**What was wrong.** The first statement contained only two elementary bounds on 0-1 matrices with
six columns and without rectangles, which the source uses, and not the question of its title.

**What changed.** Both numbers are defined, and the question is stated, as an equality.

Notes.
* A grid has a set E₁ of cells (1-edges) and a set E₂ of unordered pairs of distinct cells
  (2-edges). Condition (S): no cell is used twice. It is limited if |E₁| = z(m, n), the largest
  size of a set of cells without the four corners of a rectangle; E₁ itself has no such rectangle.
* Each occupied cell p has an unknown unit vector v_p, and v_p = 0 for the other cells. The rules
  are consequences of ⟨v_p, v_q⟩ = δ(p, q) for two cells on a line and of ⟨v_p, v_q⟩ + ⟨v_r, v_s⟩
  = δ(p, q) + δ(r, s) for the diagonals {p, q}, {r, s} of a rectangle, where δ = 1 for a 2-edge
  and δ = 0 otherwise.
* `Cert G true p q` is p ~ q and `Cert G false p q` is p ⊥ q in the closure (RW3+). The
  constructors are the line, saturation, rectangle transfer and complementary-pair rules.
* `Signed G` is the closure (RW3±). Put d(p, q) = ⟨v_p, v_q⟩ - δ(p, q). Then `dev b p q r s` means
  that a path of the signed graph joins {p, q} to {r, s}, with an odd number of sign changes if b
  is true; `zero p q` means that d(p, q) is forced to be 0, because its component is grounded, or
  has an odd cycle, or has 2-edges on both sides. A 2-edge is resolved if d = 0. All rules are
  monotone, so the rounds of the source give the least relations closed under them, which are
  defined here.
* In `zero_sign` the two 2-edges may be resolved already; then d = 0 is known and nothing is
  added.
* A program with these rules gives z_RL = z_SL = 1, 3, 4, 5, 6, 8, 10, 10 for (m, n) = (1, 1), (2,
  2), (3, 2), (4, 2), (3, 3), (4, 3), (5, 3), (4, 4), as in the source where it has a value. It
  accepts the 15 × 6 grid of Figure 1 in both closures, and the 15 × 6 incidence grid of
  2608.30555, Theorem 7.5, in the signed closure only, as stated there.
* z_SL ≥ z_RL is proved in 2608.30555, Proposition 7.4. The other inequality is open.
* The source asks a question and names no expected answer. Its Problem 2 asks for a pair (m, n) with
  z_SL(m, n) > z_RL(m, n). The equality stated here is the answer expected in a later paper: C.
  Ouyang, L. Qi, https://arxiv.org/abs/2610.22875 (v1), Section 1, says of z_RL = z_SL = z_2 that it
  is conjectured to hold for every m, n ≥ 2, and that z_SL = z_RL is not known in general.
* If m or n is 0 or 1, no four cells form a rectangle, all cells are 1-edges, and both numbers are
  m n.
* Partial results: https://arxiv.org/abs/2610.05442 proves that z_SL/z_RL tends to 1, and that the
  two are equal if the shorter side is at most 6, except possibly for 14 × 4 and 4 × 14.
-/

namespace OMA.S_arxiv_2609_20071_c2

/-- The cells of an `m × n` grid. -/
abbrev Cell (m n : ℕ) := Fin m × Fin n

/-- No four corners of a rectangle: the bipartite graph has no cycle of length 4. -/
def FourCycleFree {m n : ℕ} (E : Finset (Cell m n)) : Prop :=
  ∀ (i k : Fin m) (j l : Fin n), i ≠ k → j ≠ l →
    ¬((i, j) ∈ E ∧ (i, l) ∈ E ∧ (k, j) ∈ E ∧ (k, l) ∈ E)

/-- The Zarankiewicz number `z(m, n)`. -/
noncomputable def zarankiewicz (m n : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ E : Finset (Cell m n), FourCycleFree E ∧ E.card = N}

/-- An augmented bipartite graph: a set of 1-edges and a set of 2-edges. -/
structure Grid (m n : ℕ) where
  ones : Finset (Cell m n)
  twos : Finset (Sym2 (Cell m n))

/-- The cell `p` is occupied. -/
def Grid.Occ {m n : ℕ} (G : Grid m n) (p : Cell m n) : Prop :=
  p ∈ G.ones ∨ ∃ e ∈ G.twos, p ∈ e

/-- Condition (S): the halves of a 2-edge are distinct and no cell is used by two edges. -/
def Grid.Simple {m n : ℕ} (G : Grid m n) : Prop :=
  (∀ e ∈ G.twos, ¬e.IsDiag) ∧
  (∀ e ∈ G.twos, ∀ p ∈ e, p ∉ G.ones) ∧
  (∀ e ∈ G.twos, ∀ f ∈ G.twos, ∀ p, p ∈ e → p ∈ f → e = f)

/-- The supports of the selected edges. -/
def Grid.supports {m n : ℕ} (G : Grid m n) : Set (Set (Cell m n)) :=
  {S | (∃ p ∈ G.ones, S = {p}) ∨ ∃ e ∈ G.twos, S = {p | p ∈ e}}

/-- `{p, q}` and `{r, s}` are the two diagonals of a genuine rectangle. -/
def Rectangle {m n : ℕ} (p q r s : Cell m n) : Prop :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ r = (p.1, q.2) ∧ s = (q.1, p.2)

/-- The strengthened line-and-rectangle closure: `true` is identification, `false` is certified
orthogonality. -/
inductive Cert {m n : ℕ} (G : Grid m n) : Bool → Cell m n → Cell m n → Prop
  | refl (p : Cell m n) : G.Occ p → Cert G true p p
  | symm (b : Bool) (p q : Cell m n) : Cert G b p q → Cert G b q p
  | trans (p q r : Cell m n) : Cert G true p q → Cert G true q r → Cert G true p r
  | line (b : Bool) (p q : Cell m n) : G.Occ p → G.Occ q → p ≠ q → (p.1 = q.1 ∨ p.2 = q.2) →
      (b = true ↔ s(p, q) ∈ G.twos) → Cert G b p q
  | saturation (p q p' q' : Cell m n) : Cert G true p p' → Cert G true q q' →
      Cert G false p' q' → Cert G false p q
  | rectangle_empty (b : Bool) (p q r s : Cell m n) : Rectangle p q r s → G.Occ p → G.Occ q →
      (¬G.Occ r ∨ ¬G.Occ s) → (b = true ↔ s(p, q) ∈ G.twos) → Cert G b p q
  | rectangle (b c : Bool) (p q r s : Cell m n) : Rectangle p q r s → G.Occ p → G.Occ q →
      Cert G c r s → (c = true ↔ s(r, s) ∈ G.twos) → (b = true ↔ s(p, q) ∈ G.twos) → Cert G b p q
  | pair (p q r s : Cell m n) : Rectangle p q r s → s(p, q) ∈ G.twos → s(r, s) ∈ G.twos →
      Cert G true p q

/-- The facts that the signed closure derives. -/
inductive Judgment (m n : ℕ)
  | same (p q : Cell m n)
  | zero (p q : Cell m n)
  | dev (neg : Bool) (p q r s : Cell m n)

/-- The signed closure. -/
inductive Signed {m n : ℕ} (G : Grid m n) : Judgment m n → Prop
  | same_refl (p : Cell m n) : G.Occ p → Signed G (.same p p)
  | same_symm (p q : Cell m n) : Signed G (.same p q) → Signed G (.same q p)
  | same_trans (p q r : Cell m n) :
      Signed G (.same p q) → Signed G (.same q r) → Signed G (.same p r)
  | resolve (p q : Cell m n) :
      s(p, q) ∈ G.twos → Signed G (.zero p q) → Signed G (.same p q)
  | zero_line (p q : Cell m n) : G.Occ p → G.Occ q → p ≠ q → (p.1 = q.1 ∨ p.2 = q.2) →
      Signed G (.zero p q)
  | zero_rectangle (p q r s : Cell m n) : Rectangle p q r s → G.Occ p → G.Occ q →
      (¬G.Occ r ∨ ¬G.Occ s) → Signed G (.zero p q)
  | dev_rectangle (p q r s : Cell m n) : Rectangle p q r s →
      G.Occ p → G.Occ q → G.Occ r → G.Occ s → Signed G (.dev true p q r s)
  | dev_swap (p q : Cell m n) : G.Occ p → G.Occ q → p ≠ q → Signed G (.dev false p q q p)
  | dev_same (p q p' q' : Cell m n) : p ≠ q → s(p, q) ∉ G.twos →
      Signed G (.same p p') → Signed G (.same q q') → Signed G (.dev false p q p' q')
  | dev_symm (b : Bool) (p q r s : Cell m n) :
      Signed G (.dev b p q r s) → Signed G (.dev b r s p q)
  | dev_trans (b c : Bool) (p q r s t u : Cell m n) : Signed G (.dev b p q r s) →
      Signed G (.dev c r s t u) → Signed G (.dev (Bool.xor b c) p q t u)
  | zero_dev (b : Bool) (p q r s : Cell m n) :
      Signed G (.dev b p q r s) → Signed G (.zero r s) → Signed G (.zero p q)
  | zero_odd (p q : Cell m n) : Signed G (.dev true p q p q) → Signed G (.zero p q)
  | zero_sign (p q r s : Cell m n) : s(p, q) ∈ G.twos → s(r, s) ∈ G.twos →
      Signed G (.dev true p q r s) → Signed G (.zero p q)

/-- The three terminal conditions, for an identification and an orthogonality relation. -/
def Terminal {m n : ℕ} (G : Grid m n) (same orth : Cell m n → Cell m n → Prop) : Prop :=
  (∀ p q, s(p, q) ∈ G.twos → same p q) ∧
  (∀ S ∈ G.supports, ∀ T ∈ G.supports, S ≠ T → ∀ p ∈ S, ∀ q ∈ T, ¬same p q) ∧
  (∀ S ∈ G.supports, ∀ T ∈ G.supports, S ≠ T → ∃ p ∈ S, ∃ q ∈ T, orth p q)

/-- The largest number of edges of a limited simple grid with property `P`. -/
noncomputable def largest (m n : ℕ) (P : Grid m n → Prop) : ℕ :=
  sSup {N : ℕ | ∃ G : Grid m n, G.Simple ∧ FourCycleFree G.ones ∧
    G.ones.card = zarankiewicz m n ∧ P G ∧ G.ones.card + G.twos.card = N}

/-- The recursive-line Zarankiewicz number `z_RL(m, n)`. -/
noncomputable def recursiveLine (m n : ℕ) : ℕ :=
  largest m n fun G => Terminal G (Cert G true) (Cert G false)

/-- The signed Zarankiewicz number `z_SL(m, n)`. -/
noncomputable def signedNumber (m n : ℕ) : ℕ :=
  largest m n fun G => Terminal G (fun p q => Signed G (.same p q)) fun p q => Signed G (.zero p q)

theorem main : ∀ m n : ℕ, signedNumber m n = recursiveLine m n := by
  sorry

end OMA.S_arxiv_2609_20071_c2
