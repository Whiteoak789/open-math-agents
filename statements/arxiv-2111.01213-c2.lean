-- corrects: arxiv-2111.01213
import Mathlib

/-!
# Finite representation property for the other reducts of the language of relation algebras

Source: https://arxiv.org/abs/2111.01213 (version 1), Conjecture 7: a signature τ has the finite
representation property if and only if τ contains neither {−, ;} nor {·, ;}. Section 6, Problem 17:
"Do signatures τ that are above neither {·, ;} nor {−, ;} have the Finite Representation Property?"

**What was wrong.** The statement was Theorem 12 of the source: the property fails for every
signature that contains complement and composition. The source proves it, and a proof was already
given here.

**What changed.** The open half of Conjecture 7 is stated, with the positive answer to Problem 17.
The other half is known by Theorem 12 and, for meet and composition, by the work of Neuzerling
quoted in the source.

Notes.
* The signature is a subset of the eight operations 0, 1, −, +, ·, 1′, converse and composition of
  Section 2. Operations with fewer than two arguments ignore the other ones.
* Definition 1: the elements of a proper structure are relations on a set X, and the Boolean
  operations are proper. As usual for relation algebras, the unit 1 is the largest relation W. It
  contains all elements, and it can be smaller than X × X. The complement is taken inside W. If the
  signature has neither 1 nor −, then W plays no role.
* Definitions 4 and 5: every finite proper structure must be isomorphic to a proper structure on a
  finite base. Here the finite base is Fin n, the new unit is V, and the isomorphism is a map g that
  is injective on the structure and respects the operations of the signature.
* If composition is not in the signature, the claim is easy: one restricts all relations to a
  finite set of points. So the real cases contain composition but neither − nor ·. Of these, the
  source gives {;} and {1′, ;} as known.
-/

namespace OMA.S_arxiv_2111_01213_c2

/-- The eight operations of the language of relation algebras. -/
inductive Op
  | zero | one | neg | join | meet | ident | conv | comp

/-- Binary relations on X. -/
abbrev BinRel (X : Type) := Set (X × X)

/-- The value of an operation on relations, if the unit is W. -/
def interp {X : Type} (W : BinRel X) (o : Op) (R S : BinRel X) : BinRel X :=
  match o with
  | .zero => ∅
  | .one => W
  | .neg => W \ R
  | .join => R ∪ S
  | .meet => R ∩ S
  | .ident => {p | p.1 = p.2}
  | .conv => {p | (p.2, p.1) ∈ R}
  | .comp => {p | ∃ y : X, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}

/-- A is a proper structure with unit W for the signature τ: all its elements lie in W, and it is
closed under the operations of τ. -/
def IsProper {X : Type} (τ : Set Op) (W : BinRel X) (A : Set (BinRel X)) : Prop :=
  (∀ R ∈ A, R ⊆ W) ∧ ∀ o ∈ τ, ∀ R ∈ A, ∀ S ∈ A, interp W o R S ∈ A

/-- The finite representation property: every finite proper structure is isomorphic to a proper
structure on a finite base. -/
def FiniteRepresentationProperty (τ : Set Op) : Prop :=
  ∀ (X : Type) (W : BinRel X) (A : Set (BinRel X)), A.Finite → IsProper τ W A →
    ∃ (n : ℕ) (V : BinRel (Fin n)) (g : BinRel X → BinRel (Fin n)),
      Set.InjOn g A ∧ (∀ R ∈ A, g R ⊆ V) ∧
        ∀ o ∈ τ, ∀ R ∈ A, ∀ S ∈ A, g (interp W o R S) = interp V o (g R) (g S)

/-- A signature that contains neither complement and composition, nor meet and composition, has the
finite representation property. -/
theorem main : ∀ τ : Set Op, ¬ (Op.neg ∈ τ ∧ Op.comp ∈ τ) → ¬ (Op.meet ∈ τ ∧ Op.comp ∈ τ) →
    FiniteRepresentationProperty τ := by
  sorry

end OMA.S_arxiv_2111_01213_c2
