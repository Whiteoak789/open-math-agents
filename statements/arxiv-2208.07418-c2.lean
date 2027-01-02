-- corrects: arxiv-2208.07418
import Mathlib

/-!
# Words with coefficients in simple compact Lie groups

Source: Michael Larsen and Aner Shalev, *Identities with coefficients in simple compact Lie groups*,
https://arxiv.org/abs/2208.07418, Conjecture 1: "Let G be a (connected) simple compact Lie group with
trivial center. Then every non-constant word defines a non-constant word map."

**What was wrong.** The statement was restricted to one family, the groups SO(2r) modulo the center
with r ≥ 4 (type D). The conjecture is about all simple compact Lie groups with trivial center. The
source proves the types A, B, E₆ and G₂, so the types C, D, E₇, E₈ and F₄ were open there.

**What changed.** The conjecture is stated for every connected simple compact Lie group with trivial
center.

Notes.
* A word with coefficients in G in d variables is an element of the free product G * F_d. It is
  non-constant when it is not in G. Its word map G^d → G evaluates the variables.
* Every compact Lie group is isomorphic to a closed subgroup of a unitary group U(n), and every closed
  subgroup of U(n) is a compact Lie group. So G is a closed subgroup of U(n).
* A connected compact Lie group is simple as a Lie group with trivial center if and only if it is
  simple as an abstract group, which is the condition used here.
-/

namespace OMA.S_arxiv_2208_07418_c2

/-- The word map of the word `w` with coefficients in `G`. -/
def wordMap {G : Type} [Group G] {d : ℕ} (w : Monoid.Coprod G (FreeGroup (Fin d)))
    (x : Fin d → G) : G :=
  Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w

/-- Every non-constant word with coefficients in `G` defines a non-constant word map. -/
def NoIdentities (G : Type) [Group G] : Prop :=
  ∀ (d : ℕ) (w : Monoid.Coprod G (FreeGroup (Fin d))),
    w ∉ Set.range (Monoid.Coprod.inl : G →* Monoid.Coprod G (FreeGroup (Fin d))) →
    ∃ x y : Fin d → G, wordMap w x ≠ wordMap w y

/-- Conjecture 1. -/
theorem main : ∀ (n : ℕ) (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)),
    IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)) →
    IsConnected (G : Set (Matrix.unitaryGroup (Fin n) ℂ)) →
    IsSimpleGroup G → NoIdentities G := by sorry

end OMA.S_arxiv_2208_07418_c2
