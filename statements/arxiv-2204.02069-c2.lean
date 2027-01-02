-- corrects: arxiv-2204.02069
import Mathlib

/-!
# Mirror symmetry on levels for the orbifold Euler characteristic

Source: https://arxiv.org/abs/2204.02069 (v2), W. Ebeling and S. M. Gusein-Zade, *Mirror symmetry on
levels of non-abelian Landau-Ginzburg orbifolds*, Section 3, Conjecture 1, equation (9): if S
satisfies the parity condition, then
χ^{orb,[σ]}(V_f, G ⋊ S) = (-1)^n χ^{orb,[σ]}(V_{f~}, G~ ⋊ S) (reduced Euler characteristics).

**What was wrong.** The statement was a remark of the source on permutation groups in which the
centralizer of each element other than 1 is cyclic. It is elementary group theory, with no
polynomial, no Milnor fibre and no dual pair.

**What changed.** Conjecture 1 is stated for all Berglund-Hübsch-Henningson-Takahashi dual pairs.

Notes.
* f is the sum over i of the monomials ∏_j x_j^(E i j), with E invertible, positive weights and an
  isolated critical point at 0. The dual polynomial f~ has the transposed matrix, and the same
  conditions are asked for it (they can fail for it only when f has a term x y). The monomials are
  numbered so that S preserves both (E (σ i) (σ j) = E i j), as the source uses.
* The dual group G~ is the set of the symmetries of f~ that pair trivially with G. For
  g = exp(2πi a) and h = exp(2πi b) the pairing is exp(2πi ∑ b_i E_ij a_j).
* The part of the level [σ] is the sum over the classes [g] in G × [σ] of χ(V_f^g / C(g)). This is
  1/|G ⋊ S| times the sum over the commuting pairs (g, h) with g in G × [σ] of χ(V_f^(g,h)).
* On the common fixed space, of dimension k, the restriction of f has an isolated critical point, and
  the reduced Euler characteristic of its Milnor fibre is (-1)^(k-1) μ, with μ the dimension of the
  Jacobian algebra. By invariance this algebra is the quotient of ℂ[x] by the partial derivatives of f
  and the linear equations of the fixed space. For k = 0 the fibre is empty and the value is -1.
* The equality is for the reduced characteristic, as in the symmetry (3) of the source that it
  extends. A program with these definitions found it on all levels for Fermat, loop and chain
  examples with the parity condition, and found that it fails for the characteristic that is not
  reduced, and for two exchanged variables, where the parity condition does not hold.
* The source proves the case where the centralizer of σ in S is cyclic. A preprint of December 2026
  (doi 10.5281/zenodo.25626338) claims the case of Fermat polynomials. No general proof was found.
-/

namespace OMA.S_arxiv_2204_02069_c2

open MvPolynomial

/-- The polynomial with the exponent matrix `E`. -/
noncomputable def poly {n : ℕ} (E : Matrix (Fin n) (Fin n) ℕ) : MvPolynomial (Fin n) ℂ :=
  ∑ i, ∏ j, X j ^ E i j

/-- The ideal of the partial derivatives. -/
noncomputable def jacobian {n : ℕ} (E : Matrix (Fin n) (Fin n) ℕ) :
    Ideal (MvPolynomial (Fin n) ℂ) :=
  Ideal.span (Set.range fun i => pderiv i (poly E))

/-- Invertible polynomials: invertible exponent matrix, positive weights, and an isolated critical
point at the origin. -/
def IsInvertible {n : ℕ} (E : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (E.map (fun a : ℕ => (a : ℚ))).det ≠ 0 ∧
    (∃ q : Fin n → ℚ, (∀ j, 0 < q j) ∧ ∀ i, ∑ j, (E i j : ℚ) * q j = 1) ∧
    jacobian E ≠ ⊤ ∧ Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ jacobian E)

/-- The diagonal symmetries of the polynomial. -/
def IsSymmetry {n : ℕ} (E : Matrix (Fin n) (Fin n) ℕ) (g : Fin n → ℂˣ) : Prop :=
  ∀ i, ∏ j, g j ^ E i j = 1

/-- The vector with the coordinates `exp (2 π i a_j)` is `g`. -/
def IsExp {n : ℕ} (a : Fin n → ℚ) (g : Fin n → ℂˣ) : Prop :=
  ∀ j, (g j : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ))

/-- The dual group: the symmetries of the dual polynomial that pair trivially with `G`. -/
def dualGroup {n : ℕ} (E : Matrix (Fin n) (Fin n) ℕ) (G : Set (Fin n → ℂˣ)) :
    Set (Fin n → ℂˣ) :=
  {h | IsSymmetry E.transpose h ∧ ∀ g ∈ G, ∀ a b : Fin n → ℚ, IsExp a g → IsExp b h →
    ∃ z : ℤ, ∑ i, ∑ j, b i * (E i j : ℚ) * a j = (z : ℚ)}

/-- The action on `ℂ^n` of a diagonal matrix times a permutation matrix. -/
noncomputable def act {n : ℕ} (p : (Fin n → ℂˣ) × Equiv.Perm (Fin n)) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (p.1 i : ℂ) * x (p.2.symm i)

/-- The common fixed space of two elements. -/
noncomputable def fixedSpace {n : ℕ} (p q : (Fin n → ℂˣ) × Equiv.Perm (Fin n)) :
    Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ {x | act p x = x ∧ act q x = x}

/-- The ideal of the critical points of the restriction to the common fixed space. -/
noncomputable def fixedJacobian {n : ℕ} (E : Matrix (Fin n) (Fin n) ℕ)
    (p q : (Fin n → ℂˣ) × Equiv.Perm (Fin n)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  jacobian E ⊔
    Ideal.span (Set.range fun i : Fin n => X i - C ((p.1 i : ℂ)) * X (p.2.symm i)) ⊔
    Ideal.span (Set.range fun i : Fin n => X i - C ((q.1 i : ℂ)) * X (q.2.symm i))

/-- The reduced Euler characteristic of the Milnor fibre of this restriction. -/
noncomputable def reducedEuler {n : ℕ} (E : Matrix (Fin n) (Fin n) ℕ)
    (p q : (Fin n → ℂˣ) × Equiv.Perm (Fin n)) : ℚ :=
  (-1) ^ (Module.finrank ℂ (fixedSpace p q) + 1) *
    (Module.finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ fixedJacobian E p q) : ℚ)

/-- The commuting pairs of elements of `G ⋊ S` whose first element has the level of `σ`. -/
def levelPairs {n : ℕ} (G : Set (Fin n → ℂˣ)) (S : Subgroup (Equiv.Perm (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    Set (((Fin n → ℂˣ) × Equiv.Perm (Fin n)) × ((Fin n → ℂˣ) × Equiv.Perm (Fin n))) :=
  {r | r.1.1 ∈ G ∧ (∃ τ ∈ S, r.1.2 = τ * σ * τ⁻¹) ∧ r.2.1 ∈ G ∧ r.2.2 ∈ S ∧
    ∀ x : Fin n → ℂ, act r.1 (act r.2 x) = act r.2 (act r.1 x)}

/-- The part of the reduced orbifold Euler characteristic on the level of `σ`. -/
noncomputable def levelEuler {n : ℕ} (E : Matrix (Fin n) (Fin n) ℕ) (G : Set (Fin n → ℂˣ))
    (S : Subgroup (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) : ℚ :=
  (∑ᶠ r ∈ levelPairs G S σ, reducedEuler E r.1 r.2) / ((Nat.card G : ℚ) * (Nat.card S : ℚ))

/-- The parity condition: each subgroup has a fixed space of dimension congruent to `n` modulo 2.
This dimension is the number of orbits. -/
def ParityCondition {n : ℕ} (S : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ T : Subgroup (Equiv.Perm (Fin n)), T ≤ S →
    Nat.card (MulAction.orbitRel.Quotient T (Fin n)) % 2 = n % 2

/-- The reduced orbifold Euler characteristics of a dual pair agree up to sign on each level. -/
theorem main : ∀ (n : ℕ) (E : Matrix (Fin n) (Fin n) ℕ) (G : Subgroup (Fin n → ℂˣ))
    (S : Subgroup (Equiv.Perm (Fin n))),
    IsInvertible E → IsInvertible E.transpose → (∀ g ∈ G, IsSymmetry E g) →
    (∀ σ ∈ S, ∀ i j, E (σ i) (σ j) = E i j) →
    (∀ σ ∈ S, ∀ g ∈ G, (fun i => g (σ i)) ∈ G) →
    ParityCondition S →
    ∀ σ ∈ S, levelEuler E (G : Set (Fin n → ℂˣ)) S σ =
      (-1) ^ n * levelEuler E.transpose (dualGroup E (G : Set (Fin n → ℂˣ))) S σ := by sorry

end OMA.S_arxiv_2204_02069_c2
