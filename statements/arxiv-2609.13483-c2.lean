-- corrects: arxiv-2609.13483
import Mathlib

/-!
# Donkin's Tilting Module Conjecture for the special linear groups

Source: https://arxiv.org/abs/2609.13483 (Bendel, Nakano, Pillen and Sobaje, On Donkin's Tilting
Module Conjecture IV: new frontiers), Conjecture 1.1.1 and Conjecture 4.2.1: "the Tilting Module
Conjecture holds for all p if and only if (a) Φ = A_n; (b) Φ = B_2. [...] As we have seen, the TMC
holds for Φ = B_2 for all primes. So in order to prove the conjecture, one needs to verify the
conjecture when Φ = A_n for all primes p."

**What was wrong.** The statement was a computation with characters for a Levi subgroup, a step of
Section 5.2 that the source proves.

**What changed.** The Tilting Module Conjecture is stated for SL_(m+1), m ≥ 1, and all primes p.

Notes.
* The conjecture says that the tilting module T(2(p^r - 1)ρ + w_0 λ) is the injective hull of the
  simple module of highest weight λ over the r-th Frobenius kernel G_r, for every p^r-restricted
  weight λ. The source recalls that the case r = 1 is enough. The weights 2(p - 1)ρ + w_0 λ are the
  weights μ whose coordinates in the fundamental weights lie between p - 1 and 2(p - 1).
  For such μ the module T(μ) is injective over G_1 and the hull is a direct summand of it, so the
  conjecture is that T(μ) is indecomposable over G_1.
* Modules over G_1 are restricted modules over the Lie algebra, so the submodules over G_1 are the
  subspaces that are stable under the matrices of trace 0.
* The exterior algebra of the (m+1) by N matrices, with SL_(m+1) acting on the left, is the direct
  sum of the tensor products of N exterior powers of the natural module. Such products are tilting
  modules. T(μ) is the indecomposable direct summand that contains the product of the matrix units
  over the cells of the Young diagram of μ, which is a highest weight vector of weight μ.
* A weight of SL_(m+1) is given by a partition μ with last part 0; here N is the first part.
-/

namespace OMA.S_arxiv_2609_13483_c2

/-- The exterior algebra of the n by N matrices. -/
abbrev Ext (k : Type) [Field k] (n N : ℕ) := ExteriorAlgebra k (Matrix (Fin n) (Fin N) k)

/-- Multiplication on the left by a square matrix. -/
def leftMul {k : Type} [Field k] {n : ℕ} (N : ℕ) (X : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin N) k →ₗ[k] Matrix (Fin n) (Fin N) k where
  toFun M := X * M
  map_add' A B := Matrix.mul_add X A B
  map_smul' c A := by simp

/-- U is stable under the special linear group. -/
def GroupStable {k : Type} [Field k] {n N : ℕ} (U : Submodule k (Ext k n N)) : Prop :=
  ∀ g : Matrix.SpecialLinearGroup (Fin n) k, ∀ x ∈ U,
    ExteriorAlgebra.map (leftMul N (g : Matrix (Fin n) (Fin n) k)) x ∈ U

/-- U is stable under the matrices of trace 0, which act as derivations of the exterior algebra. -/
def LieStable {k : Type} [Field k] {n N : ℕ} (U : Submodule k (Ext k n N)) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) k, X.trace = 0 → ∀ D : Ext k n N →ₗ[k] Ext k n N,
    (∀ M, D (ExteriorAlgebra.ι k M) = ExteriorAlgebra.ι k (leftMul N X M)) →
    (∀ a b, D (a * b) = D a * b + a * D b) → ∀ x ∈ U, D x ∈ U

/-- U is not zero and is not the direct sum of two nonzero stable subspaces. -/
def Indecomposable {k : Type} [Field k] {n N : ℕ} (Stable : Submodule k (Ext k n N) → Prop)
    (U : Submodule k (Ext k n N)) : Prop :=
  U ≠ ⊥ ∧ ∀ A B : Submodule k (Ext k n N), Stable A → Stable B → A ⊔ B = U → Disjoint A B →
    A = ⊥ ∨ B = ⊥

/-- The matrix with one entry 1 in row i and column j. -/
def unit (k : Type) [Field k] {n N : ℕ} (i : Fin n) (j : Fin N) : Matrix (Fin n) (Fin N) k :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

/-- The product of the matrix units over the cells of the diagram of μ, column after column. -/
noncomputable def highest (k : Type) [Field k] {n : ℕ} (N : ℕ) (μ : Fin n → ℕ) : Ext k n N :=
  (List.ofFn fun j : Fin N => (List.ofFn fun i : Fin n =>
    if j.val < μ i then ExteriorAlgebra.ι k (unit k i j) else 1).prod).prod

/-- T is the indecomposable tilting module of highest weight μ. -/
def IsTilting {k : Type} [Field k] {n N : ℕ} (μ : Fin n → ℕ) (T : Submodule k (Ext k n N)) : Prop :=
  GroupStable T ∧ (∃ C : Submodule k (Ext k n N), GroupStable C ∧ IsCompl T C) ∧
    Indecomposable GroupStable T ∧ highest k N μ ∈ T

/-- The Tilting Module Conjecture in type A: for all primes p and the weights μ of the conjecture,
T(μ) stays indecomposable over the first Frobenius kernel. -/
theorem main : ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (m : ℕ),
    1 ≤ m → ∀ μ : Fin (m + 1) → ℕ, μ (Fin.last m) = 0 →
      (∀ i : Fin m, μ i.succ + (p - 1) ≤ μ i.castSucc ∧
        μ i.castSucc ≤ μ i.succ + 2 * (p - 1)) →
      ∀ T : Submodule k (Ext k (m + 1) (μ 0)), IsTilting μ T → Indecomposable LieStable T := by sorry

end OMA.S_arxiv_2609_13483_c2
