-- corrects: arxiv-1812.02032
import Mathlib

/-!
# The structure of Drinfeld cusp forms of level t: three conjectures on the Atkin operator

Source: https://arxiv.org/abs/1812.02032 (v3), A. Bandini and M. Valentino, On the structure and
slopes of Drinfeld cusp forms, Conjectures 1.1 (= Conjectures 2.6), in the matrix form that the
paper gives them in Conjectures 4.1: "1. Ker(T_t) = 0; 2. U_t is diagonalizable when q is odd and,
when q is even, it is diagonalizable if and only if the dimension of S^{1,new}_{k,m}(Γ₀(t)) is 1;
3. S¹_{k,m}(Γ₀(t)) = S^{1,old}_{k,m}(Γ₀(t)) ⊕ S^{1,new}_{k,m}(Γ₀(t))".

**What was wrong.** The first statement was only Theorem 5.5 of the paper: for n ≤ j + 1 the
coefficient matrix M is antidiagonal. None of the three conjectures was stated.

**What changed.** The three conjectures are stated, for all j, n and q.

Notes.
* q = p ^ r. The space S¹_{k,m}(Γ₀(t)) has the basis c_j, c_{j+(q-1)}, …, c_{j+(n-1)(q-1)} with
  0 ≤ j ≤ q - 2 and k = 2j + 2 + (n - 1)(q - 1). All operators are matrices in this basis. The Lean
  index `a : Fin n` is the paper's index a + 1.
* `M` is (11), `D` is the diagonal matrix of (12), so U_t is `M * D`. `F` is the matrix of (14) and
  `A` the antidiagonal matrix with `A * F = D`. The trace is `1 + M * A`, which is (15).
* As in Section 4.3 of the paper, the image of δ₁ is Ker(M A), the image of δ_t is Ker(M D), the
  oldforms are their sum, and the newforms are Ker(I + M A) ∩ F(Ker(I + M A)).
* The first conjecture is Ker(M A) ∩ Ker(F + M D) = 0, which is Conjectures 4.1, part 1.
* In even characteristic the condition is "dimension at most 1", as in Conjectures 4.1, part 2.
* The matrices have entries in 𝔽_p(t). The field is an algebraic closure of 𝔽_p(t); kernels and
  the existence of a basis of eigenvectors do not change in the larger field C_∞.
* Known: n ≤ j + 1, n ≤ 4 and some other ranges (Section 5 of the paper); the spaces with
  dim S_{k,l}(GL₂(A)) ≤ 1, and a part for dimension 2 (T. Dalal and N. Kumar,
  https://arxiv.org/abs/2112.10340).
-/

namespace OMA.S_arxiv_1812_02032_c2

/-- An algebraic closure of `𝔽_p(t)`. -/
abbrev K (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (RatFunc (ZMod p))

/-- The variable `t`. -/
noncomputable def t (p : ℕ) [Fact p.Prime] : K p :=
  algebraMap (RatFunc (ZMod p)) (K p) RatFunc.X

/-- The exponents `s_{a+1} = j + 1 + a (q - 1)`. -/
def s (q j a : ℕ) : ℕ := j + 1 + a * (q - 1)

/-- The coefficient matrix (11) of the operator `U_t`. -/
noncomputable def M (p : ℕ) [Fact p.Prime] (q j n : ℕ) : Matrix (Fin n) (Fin n) (K p) :=
  Matrix.of fun a b =>
    if a = b then
      (-1) ^ j * (((j + (n - (a + 1)) * (q - 1)).choose (j + a * (q - 1)) : ℕ) : K p)
    else
      -((((j + (n - (a + 1)) * (q - 1)).choose (j + (n - (b + 1)) * (q - 1)) : ℕ) : K p) +
        (-1) ^ (j + 1) * (((j + (n - (a + 1)) * (q - 1)).choose (j + b * (q - 1)) : ℕ) : K p))

/-- The diagonal matrix with the entries `t ^ s_i`. -/
noncomputable def D (p : ℕ) [Fact p.Prime] (q j n : ℕ) : Matrix (Fin n) (Fin n) (K p) :=
  Matrix.diagonal fun a => t p ^ s q j a

/-- The Fricke matrix (14), without the factor `t ^ (m - k)`. -/
noncomputable def F (p : ℕ) [Fact p.Prime] (q j n : ℕ) : Matrix (Fin n) (Fin n) (K p) :=
  Matrix.of fun a b => if (a : ℕ) + b + 1 = n then (-t p) ^ s q j b else 0

/-- The antidiagonal matrix with the entries `(-1) ^ (j + 1)`. -/
noncomputable def A (p : ℕ) [Fact p.Prime] (j n : ℕ) : Matrix (Fin n) (Fin n) (K p) :=
  Matrix.of fun a b => if (a : ℕ) + b + 1 = n then (-1) ^ (j + 1) else 0

/-- The kernel of a matrix acting on column vectors. -/
noncomputable def ker {k : Type*} [Field k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k) :
    Submodule k (Fin n → k) := LinearMap.ker X.mulVecLin

/-- The oldforms: the sum of the images of `δ₁` and `δ_t`. -/
noncomputable def oldforms (p : ℕ) [Fact p.Prime] (q j n : ℕ) : Submodule (K p) (Fin n → K p) :=
  ker (M p q j n * A p j n) ⊔ ker (M p q j n * D p q j n)

/-- The newforms: the common kernel of the two traces. -/
noncomputable def newforms (p : ℕ) [Fact p.Prime] (q j n : ℕ) : Submodule (K p) (Fin n → K p) :=
  ker (1 + M p q j n * A p j n) ⊓
    (ker (1 + M p q j n * A p j n)).map (F p q j n).mulVecLin

/-- The matrix `X` is diagonalizable. -/
def IsDiagonalizable {k : Type*} [Field k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) k) (d : Fin n → k), IsUnit P.det ∧ X * P = P * Matrix.diagonal d

theorem main : ∀ (p r j n : ℕ) [Fact p.Prime], 1 ≤ r → j ≤ p ^ r - 2 → 1 ≤ n →
    ker (M p (p ^ r) j n * A p j n) ⊓ ker (F p (p ^ r) j n + M p (p ^ r) j n * D p (p ^ r) j n) = ⊥ ∧
    (Odd p → IsDiagonalizable (M p (p ^ r) j n * D p (p ^ r) j n)) ∧
    (p = 2 → (IsDiagonalizable (M p (p ^ r) j n * D p (p ^ r) j n) ↔
      Module.finrank (K p) (newforms p (p ^ r) j n) ≤ 1)) ∧
    IsCompl (oldforms p (p ^ r) j n) (newforms p (p ^ r) j n) := by sorry

end OMA.S_arxiv_1812_02032_c2
