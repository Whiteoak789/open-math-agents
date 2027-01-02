-- corrects: arxiv-2002.10323
import Mathlib

/-!
# Cup products of bounded classes of degree 2 on free groups

Source: https://arxiv.org/abs/2002.10323 (v1), Question 6.1 (also Question 1.14), F.
Fournier-Facio, Infinite sums of Brooks quasimorphisms and cup products in bounded cohomology:
"the general question of triviality of the cup product remains open: Is the cup product H²_b(F) ×
H²_b(F) → H⁴_b(F) trivial?" There F is a non-abelian free group of finite rank and the
coefficients are the real numbers. The question was first asked by N. Heuer,
https://arxiv.org/abs/1710.03193 , Question 1.1.

**What was wrong.** The first statement contained only the elementary bounds of Lemmas 2.13 and
2.17 and Corollary 2.18 for quasimorphisms, which are proved in a few lines, and not the open
question.

**What changed.** The question is stated, in the direction that the cup product is trivial. The
source only asks. S. Amontova and M. Bucher, https://arxiv.org/abs/2102.06394 (v4), Section 1, ask
it again as an open problem and say that they expect Hⁿ_b(F; ℝ) to vanish for n ≥ 4, which would
make the cup product trivial.

Notes.
* Every class of H²_b(F) is the class of δ¹φ for a quasimorphism φ, because H²(F; ℝ) = 0. So the
  cup product is trivial if and only if, for all quasimorphisms φ and ψ, the cocycle δ¹φ ⌣ δ¹ψ is
  the coboundary of a bounded function of three variables. This is the statement.
* Lemma 2.8 of the source: in the bar resolution (δ¹φ ⌣ δ¹ψ)(g, h, i, j) = δ¹φ(g, h) δ¹ψ(i, j).
  Here δ¹φ(g, h) = φ(h) - φ(gh) + φ(g), and `coboundaryThree` is δ³ of the bar resolution.
* Without the word bounded the statement would be trivial, as H⁴(F; ℝ) = 0.
* Known cases: Brooks quasimorphisms (Bucher and Monod; Heuer), and decomposable or Brooks φ with
  any ψ (Amontova and Bucher, https://arxiv.org/abs/2102.06394 ), which answers Question 6.2.
* It is not known whether H⁴_b(F) is zero. A proof that it is not zero,
  https://arxiv.org/abs/2503.22511 , was withdrawn in September 2026 because of a mistake.
-/

namespace OMA.S_arxiv_2002_10323_c2

/-- The coboundary `δ¹φ (g, h) = φ h - φ (g h) + φ g`. -/
def coboundaryOne {G : Type} [Group G] (φ : G → ℝ) (g h : G) : ℝ :=
  φ h - φ (g * h) + φ g

/-- `φ` is a quasimorphism: `δ¹φ` is bounded. -/
def IsQuasimorphism {G : Type} [Group G] (φ : G → ℝ) : Prop :=
  ∃ D : ℝ, ∀ g h : G, |coboundaryOne φ g h| ≤ D

/-- The coboundary `δ³β` of a function of three variables, in the bar resolution. -/
def coboundaryThree {G : Type} [Group G] (β : G → G → G → ℝ) (g h i j : G) : ℝ :=
  β h i j - β (g * h) i j + β g (h * i) j - β g h (i * j) + β g h i

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ φ ψ : FreeGroup (Fin n) → ℝ,
    IsQuasimorphism φ → IsQuasimorphism ψ →
      ∃ β : FreeGroup (Fin n) → FreeGroup (Fin n) → FreeGroup (Fin n) → ℝ,
        (∃ K : ℝ, ∀ g h i, |β g h i| ≤ K) ∧
        ∀ g h i j, coboundaryOne φ g h * coboundaryOne ψ i j = coboundaryThree β g h i j := by
  sorry

end OMA.S_arxiv_2002_10323_c2
