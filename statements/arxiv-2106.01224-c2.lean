-- corrects: arxiv-2106.01224
import Mathlib

/-!
# Decidability of multilevel syllogistic with the Cartesian product

Source: D. Cantone and P. Ursino, Decidability of the satisfiability problem for Boolean set
theory with the unordered Cartesian product operator, https://arxiv.org/abs/2106.01224 (version 2,
27 August 2022). Abstract: the satisfiability problem for MLS× `is a long-standing open problem in
computable set theory`; the authors solve it for a simplified fragment and end the paper with
`we are very confident that the decidability result for BST⊗ can be generalized to MLS×`. MLS× is
the set of the quantifier-free formulas built from x = y ∪ z, x = y ∩ z, x = y \ z, x ⊆ y, x = y,
x ∈ y and x = y × z (Introduction and Section 1).

**What was wrong.** The earlier statement was Lemmas 3, 10 and 11 of the source, which are set
identities for partitions and unordered products. They say nothing about decidability.

**What changed.** The statement is now the open problem with the answer that the source expects:
there is an algorithm which tells whether a formula of MLS× is satisfiable.
* Formulas are the propositional combinations of the atoms, with variables numbered by ℕ.
* A model gives a set to each variable, with no bound on the size of the sets. Sets are the
  elements of `ZFSet`, the product is the one of Kuratowski pairs (x, y) = {{x}, {x, y}}.
* An algorithm is a computable function of a number, the code of the formula.

Notes. The fragments without ∈ are known to be decidable, for the unordered product (the source)
and for the ordered one (D. Cantone and P. Ursino, https://arxiv.org/abs/2611.38720), whose
authors write that extensions with membership require a separate analysis. The source also names
the problem for finite models, which is a different question and is not stated here.
-/

namespace OMA.S_arxiv_2106_01224_c2

/-- The atoms of MLS×; the numbers are the names of the variables. -/
inductive Atom : Type
  /-- x = y -/
  | eq (x y : ℕ)
  /-- x ⊆ y -/
  | sub (x y : ℕ)
  /-- x ∈ y -/
  | mem (x y : ℕ)
  /-- x = y ∪ z -/
  | union (x y z : ℕ)
  /-- x = y ∩ z -/
  | inter (x y z : ℕ)
  /-- x = y \ z -/
  | diff (x y z : ℕ)
  /-- x = y × z -/
  | prod (x y z : ℕ)

/-- The formulas of MLS×: negation and conjunction give all the propositional combinations. -/
inductive Formula : Type
  /-- an atom -/
  | atom (a : Atom)
  /-- the negation -/
  | neg (φ : Formula)
  /-- the conjunction -/
  | and (φ ψ : Formula)

/-- The truth of an atom when the variable x is the set M x. -/
def Atom.Holds (M : ℕ → ZFSet.{0}) : Atom → Prop
  | .eq x y => M x = M y
  | .sub x y => M x ⊆ M y
  | .mem x y => M x ∈ M y
  | .union x y z => M x = M y ∪ M z
  | .inter x y z => M x = M y ∩ M z
  | .diff x y z => M x = M y \ M z
  | .prod x y z => M x = ZFSet.prod (M y) (M z)

/-- The truth of a formula when the variable x is the set M x. -/
def Formula.Holds (M : ℕ → ZFSet.{0}) : Formula → Prop
  | .atom a => a.Holds M
  | .neg φ => ¬ φ.Holds M
  | .and φ ψ => φ.Holds M ∧ ψ.Holds M

/-- A formula is satisfiable if it is true for some choice of the sets. -/
def Formula.Satisfiable (φ : Formula) : Prop :=
  ∃ M : ℕ → ZFSet.{0}, φ.Holds M

/-- The code of an atom: the number of its kind, paired with its variables. -/
def Atom.code : Atom → ℕ
  | .eq x y => Nat.pair 0 (Nat.pair x y)
  | .sub x y => Nat.pair 1 (Nat.pair x y)
  | .mem x y => Nat.pair 2 (Nat.pair x y)
  | .union x y z => Nat.pair 3 (Nat.pair x (Nat.pair y z))
  | .inter x y z => Nat.pair 4 (Nat.pair x (Nat.pair y z))
  | .diff x y z => Nat.pair 5 (Nat.pair x (Nat.pair y z))
  | .prod x y z => Nat.pair 6 (Nat.pair x (Nat.pair y z))

/-- The code of a formula; different formulas have different codes. -/
def Formula.code : Formula → ℕ
  | .atom a => Nat.pair 0 a.code
  | .neg φ => Nat.pair 1 φ.code
  | .and φ ψ => Nat.pair 2 (Nat.pair φ.code ψ.code)

/-- The satisfiability problem for MLS× is decidable: some computable function gives `true` on the
codes of the satisfiable formulas and `false` on the codes of the others. -/
theorem main :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : Formula, f φ.code = true ↔ φ.Satisfiable := by
  sorry

end OMA.S_arxiv_2106_01224_c2
