-- corrects: arxiv-2311.17734-c2
import Mathlib

/-!
# The modularity conjecture for uniacute spherical codes

Source: Saba Lepsveridze, Aleksandre Saatashvili and Yufei Zhao, *Uniacute Spherical Codes*,
https://arxiv.org/abs/2311.17734, abstract and Conjecture 2.6 (Definitions 2.4 and 2.5): let
`0 < α, β < 1` and let `L ⊆ [-1, -β] ∪ {α}` contain `α`. Then `N_L(d) = N_L^mod(d) + o(d)`.

**What was wrong.** The earlier edition is a partial answer: the codes with the one inner product
`α`, those with negative inner products only, and a lower bound. The conjecture on the largest
size of the codes was not stated.

**What changed.** `main` is the modularity conjecture, for all `α`, `β` and `L`.

Notes.
* A spherical `L`-code of size `n` in dimension `d` is a family of `n` unit vectors whose inner
  products in pairs are in `L`. They are distinct, because `1` is not in `L`. `N_L(d)` is the largest
  size, and `N_L^mod(d)` is the largest size of a modular code.
* A template is a positive semidefinite matrix in block form, with the value `α` inside each
  diagonal block, and one value of `L` other than `α` on each other block. The blocks are given here
  by a colouring of the indices, so that no reordering is needed.
* A code is modular when its Gram matrix minus some template is positive semidefinite.
* As `N_L^mod(d) ≤ N_L(d)`, the conjecture says that for each `ε > 0` and all large `d`, each code of
  size `n` comes with a modular code in the same dimension of size at least `n - ε d`. It is stated
  in this form, which does not use that the two maxima are finite.
* The source proves the conjecture for `L = [-1, -β] ∪ {α}` when the uniform bound is tight, and says
  that it is known for `L = {-α, α}` and for some sets `L = {-β, α}`.
-/

namespace OMA.S_arxiv_2311_17734_c3

/-- A spherical `L`-code of size `n` in dimension `d`. -/
def IsCode (L : Set ℝ) {d n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ ∀ i j, i ≠ j → inner ℝ (v i) (v j) ∈ L

/-- A template with respect to `L` and `α`; the blocks are the classes of the colouring `c`. -/
def IsTemplate (L : Set ℝ) (α : ℝ) {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  T.PosSemidef ∧ ∃ (c : Fin n → ℕ) (γ : ℕ → ℕ → ℝ),
    (∀ i j, c i = c j → T i j = α) ∧
    ∀ i j, c i ≠ c j → T i j = γ (c i) (c j) ∧ T i j ∈ L ∧ T i j ≠ α

/-- A modular `L`-code. -/
def IsModular (L : Set ℝ) (α : ℝ) {d n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsCode L v ∧ ∃ T : Matrix (Fin n) (Fin n) ℝ, IsTemplate L α T ∧
    (Matrix.of (fun i j => inner ℝ (v i) (v j)) - T).PosSemidef

/-- **Conjecture 2.6 (Modularity).** The largest size of a spherical `L`-code in dimension `d` is the
largest size of a modular one, up to an error `o(d)`. -/
theorem main : ∀ (α β : ℝ) (L : Set ℝ), 0 < α → α < 1 → 0 < β → β < 1 →
    L ⊆ Set.Icc (-1) (-β) ∪ {α} → α ∈ L →
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      ∀ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)), IsCode L v →
        ∃ (m : ℕ) (w : Fin m → EuclideanSpace ℝ (Fin d)),
          IsModular L α w ∧ (n : ℝ) ≤ (m : ℝ) + ε * (d : ℝ) := by sorry

end OMA.S_arxiv_2311_17734_c3
