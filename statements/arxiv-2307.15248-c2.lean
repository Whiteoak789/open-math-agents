-- corrects: arxiv-2307.15248
import Mathlib

/-!
# Swan exponents of symmetric and exterior squares in residue characteristic 2

Source: https://arxiv.org/abs/2307.15248 (version 1; Henniart and Oi), Introduction,
Conjecture 1.8 (again as Conjecture 3.1): "Assume p = 2. For any Galois representation ρ, we have
Sw(Sym² ρ) - Sw(∧² ρ) ≤ Sw(ρ)."

**What was wrong.** The statement was Lemma A.4 of the source, a classical fact on the centre of a
p-group with a faithful irreducible representation. Swan exponents did not occur.

**What changed.** The conjecture itself is stated.

Notes.
* A Galois representation is a continuous finite-dimensional complex representation of the absolute
  Galois group of a non-archimedean local field F with residue field of characteristic 2. It is a
  representation of a finite quotient G = Gal(E/F).
* O is the ring of integers of E: a complete discrete valuation ring with finite residue field. G
  acts faithfully on O. Every finite Galois extension of local fields gives such an action, and for
  every such action O^G is the ring of integers of a local field F with Gal(E/F) = G. So E/F is
  given here by O and G. F may have characteristic 0 or 2.
* G_i is the group of all σ that act trivially on O modulo the power i + 1 of the maximal ideal.
* Sw(ρ) is the sum over i ≥ 1 of (|G_i| / |G_0|) dim(V / V^(G_i)). Almost all G_i are trivial, so
  the sum is finite.
* Sym² and ∧² are the symmetric and the antisymmetric tensors in V ⊗ V. In characteristic 0 these
  are isomorphic to the usual quotients. The Swan exponent is written for a subspace W of a
  representation that is stable under G.
* The source proves the bound with 2 Sw(ρ) on the right (Theorem 1.7), and the conjecture in
  dimension 2. In dimension 1 the left side is Sw(ρ²), which is at most Sw(ρ).
-/

namespace OMA.S_arxiv_2307_15248_c2

open scoped TensorProduct

/-- The ramification group G_i in the lower numbering. -/
def ramificationGroup (O G : Type) [CommRing O] [IsLocalRing O] [Group G] [MulSemiringAction G O]
    (i : ℕ) : Set G :=
  {σ | ∀ x : O, σ • x - x ∈ IsLocalRing.maximalIdeal O ^ (i + 1)}

/-- The vectors fixed by all elements of the set H. -/
def fixedBy {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (H : Set G) : Submodule ℂ V :=
  ⨅ σ ∈ H, LinearMap.ker (ρ σ - LinearMap.id)

/-- The Swan exponent of the subrepresentation W of ρ. -/
noncomputable def swan (O : Type) {G V : Type} [CommRing O] [IsLocalRing O] [Group G]
    [MulSemiringAction G O] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (W : Submodule ℂ V) : ℝ :=
  ∑ᶠ i : ℕ,
    (Nat.card (ramificationGroup O G (i + 1)) : ℝ) / (Nat.card (ramificationGroup O G 0) : ℝ) *
      ((Module.finrank ℂ W : ℝ) -
        (Module.finrank ℂ (W ⊓ fixedBy ρ (ramificationGroup O G (i + 1)) : Submodule ℂ V) : ℝ))

/-- The symmetric tensors in V ⊗ V. -/
noncomputable def symSquare (V : Type) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (V ⊗[ℂ] V) :=
  LinearMap.ker ((TensorProduct.comm ℂ V V).toLinearMap - LinearMap.id)

/-- The antisymmetric tensors in V ⊗ V. -/
noncomputable def extSquare (V : Type) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (V ⊗[ℂ] V) :=
  LinearMap.ker ((TensorProduct.comm ℂ V V).toLinearMap + LinearMap.id)

/-- In residue characteristic 2, Sw(Sym² ρ) - Sw(∧² ρ) ≤ Sw(ρ) for every Galois representation. -/
theorem main : ∀ (O G V : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [CharP (IsLocalRing.ResidueField O) 2] [Group G] [Finite G] [MulSemiringAction G O]
    [FaithfulSMul G O] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V),
    swan O (ρ.tprod ρ) (symSquare V) - swan O (ρ.tprod ρ) (extSquare V) ≤ swan O ρ ⊤ := by
  sorry

end OMA.S_arxiv_2307_15248_c2
