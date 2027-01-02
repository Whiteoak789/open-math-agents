-- corrects: mo-320844
import Mathlib

/-!
# A Baire space with meager projections

Source: https://mathoverflow.net/questions/320844 (Taras Banakh, CC BY-SA 4.0).

The question asks whether a product of copies of a separable metrizable space has a
Baire subspace whose projection onto every nonempty countable set of coordinates is meager
in its own subspace topology. The post separately asks about the case of countable
spread.

This corrects the earlier statement by requiring the Baire subspace to be nonempty.
The empty subspace is Baire and all its projections are empty, hence meager.
We require a nonempty index type and test nonempty countable coordinate sets. The
empty coordinate set would give a one-point projection, which is Baire and cannot
be meager.
-/

namespace OMA.S_mo_320844_c2

universe u

/-- A space is meager if countably many closed sets with empty interior cover it. -/
def MeagerSp (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∃ F : ℕ → Set Y, (∀ n, IsClosed (F n) ∧ interior (F n) = ∅) ∧ (⋃ n, F n) = Set.univ

/-- In a Baire space, no nonempty open subspace is meager. -/
def BaireSp (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ U : Set Y, IsOpen U → U.Nonempty → ¬ MeagerSp U

/-- The image under coordinate restriction, with the subspace topology of the product. -/
def proj {M κ : Type} (X : Set (κ → M)) (A : Set κ) : Set (A → M) :=
  (fun (x : κ → M) (a : A) => x a) '' X

theorem main :
    ∃ (M : Type) (_ : TopologicalSpace M) (κ : Type) (X : Set (κ → M)),
      TopologicalSpace.SeparableSpace M ∧ TopologicalSpace.MetrizableSpace M ∧
      Nonempty κ ∧ X.Nonempty ∧ BaireSp X ∧
      ∀ A : Set κ, A.Nonempty → A.Countable → MeagerSp (proj X A) := by
  sorry

end OMA.S_mo_320844_c2
