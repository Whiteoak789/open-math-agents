-- corrects: arxiv-1903.01420-c2
import Mathlib

/-!
# The fibers of the maps to totally nonnegative spaces are regular CW complexes

Source: James F. Davis, Patricia Hersh and Ezra Miller, *Fibers of maps to totally nonnegative
spaces*, https://arxiv.org/abs/1903.01420, abstract and Section 1.5, Conjecture D: for each word
`Q = (i_1, ..., i_d)` and each `p` in `U(δ(Q))`, the cell stratification of the fiber of `f_Q` over
`p`, in the nonnegative orthant, is a regular CW complex.

**What was wrong.** The earlier edition is a partial answer: the words in type A in which
neighbouring letters are not interleaved. The conjecture was not stated.

**What changed.** `main` is Conjecture D, for every word and in every finite type.

Notes.
* `f_Q(t_1, ..., t_d)` is the product of the `x_i(t) = exp(t e_i)`, where `e_i` are the Chevalley
  generators of the unipotent radical `U` of a Borel subgroup of a split reductive group over `ℝ`.
  The Weyl group is finite, as the source assumes.
* `U` depends on the Cartan matrix only. It is realized here by real matrices: `e_i`, `f_i`, `h_i` are
  any matrices with the relations of Chevalley for a Cartan matrix of finite type, and no `e_i` is
  zero. Then they give a faithful representation of the semisimple Lie algebra, and the matrices
  `exp(t e_i)` generate a copy of `U`. For the type A, the usual choice is `e_i = E_{i,i+1}`.
* The matrices `e_i` are nilpotent, so the exponential is a finite sum.
* The cell with support `S` is the set of the points of the fiber whose positive coordinates are
  exactly those in `S`. The source proves that the cells which are not empty form a cell
  stratification (Theorem A).
* Regular CW complex: each cell is the image of an open ball under a map which is continuous and
  injective on the closed ball, with the closure of the cell as image of the closed ball; and the
  rest of the closure is covered by cells of smaller dimension. There are finitely many cells.
* The fiber is not empty exactly when `p` is in `U(δ(Q))`, as the source recalls. When it is empty
  there is nothing to prove, so `p` is arbitrary here.
-/

namespace OMA.S_arxiv_1903_01420_c3

/-- Cartan matrices of finite type. -/
def IsFiniteCartan {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧
  ∃ D : Fin n → ℝ, (∀ i, 0 < D i) ∧ (Matrix.of fun i j => D i * (A i j : ℝ)).PosDef

/-- Chevalley generators with Cartan matrix `A`, as real matrices of size `N`, no `e i` being
zero. -/
def IsChevalley {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (e f h : Fin n → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i, e i ≠ 0) ∧
  (∀ i j, h i * h j = h j * h i) ∧
  (∀ i, e i * f i - f i * e i = h i) ∧
  (∀ i j, i ≠ j → e i * f j = f j * e i) ∧
  (∀ i j, h i * e j - e j * h i = (A i j : ℝ) • e j) ∧
  ∀ i j, h i * f j - f j * h i = -(A i j : ℝ) • f j

/-- The exponential of `t e` for a nilpotent matrix `e` of size `N`. -/
noncomputable def expo {N : ℕ} (e : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ k ∈ Finset.range (N + 1), (t ^ k / (k.factorial : ℝ)) • e ^ k

/-- The map `f_Q`. -/
noncomputable def chevalleyMap {n N d : ℕ} (e : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (Q : Fin d → Fin n) (t : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (List.ofFn fun k => expo (e (Q k)) (t k)).prod

/-- The cell with support `S` in the fiber over `p`. -/
def cell {n N d : ℕ} (e : Fin n → Matrix (Fin N) (Fin N) ℝ) (Q : Fin d → Fin n)
    (p : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin d)) : Set (Fin d → ℝ) :=
  {t | (∀ k, 0 ≤ t k) ∧ chevalleyMap e Q t = p ∧ ∀ k, 0 < t k ↔ k ∈ S}

/-- **Conjecture D.** The cells of each fiber form a regular CW complex. The function `dim` gives the
dimensions of the cells. -/
theorem main : ∀ (n N d : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (e f h : Fin n → Matrix (Fin N) (Fin N) ℝ), IsFiniteCartan A → IsChevalley A e f h →
    ∀ (Q : Fin d → Fin n) (p : Matrix (Fin N) (Fin N) ℝ),
      ∃ dim : Finset (Fin d) → ℕ, ∀ S : Finset (Fin d), (cell e Q p S).Nonempty →
        (∃ φ : EuclideanSpace ℝ (Fin (dim S)) → (Fin d → ℝ),
          ContinuousOn φ (Metric.closedBall 0 1) ∧ Set.InjOn φ (Metric.closedBall 0 1) ∧
          φ '' Metric.ball 0 1 = cell e Q p S ∧
          φ '' Metric.closedBall 0 1 = closure (cell e Q p S)) ∧
        ∀ t ∈ closure (cell e Q p S), t ∉ cell e Q p S →
          ∃ T : Finset (Fin d), dim T < dim S ∧ t ∈ cell e Q p T := by sorry

end OMA.S_arxiv_1903_01420_c3
