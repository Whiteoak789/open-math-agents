import OMAStatements.S_mo_330654_c2
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Preorder.Finite
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.Group

open scoped BigOperators Classical
open Module CategoryTheory CategoryTheory.MonoidalCategory

open OMA.S_mo_330654_c2

namespace OMA.P_mo_330654_c2


/-- Turn a matrix representation over a field `E` into a `Representation E G (Fin d → E)`. -/
noncomputable def matToRep {E G : Type} [Field E] [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) E) : Representation E G (Fin d → E) :=
  ((LinearMap.toMatrixAlgEquiv (Pi.basisFun E (Fin d))).symm.toRingHom.toMonoidHom).comp ρ

lemma matToRep_character {E G : Type} [Field E] [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) E) (g : G) :
    (matToRep ρ).character g = (ρ g).trace := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace E (Pi.basisFun E (Fin d))]
  change (LinearMap.toMatrixAlgEquiv (Pi.basisFun E (Fin d))
    ((LinearMap.toMatrixAlgEquiv (Pi.basisFun E (Fin d))).symm (ρ g))).trace = _
  simp

/-- Scalar extension of a matrix representation over `E ⊆ ℂ` to `FDRep ℂ G`. -/
noncomputable def matToFDRepℂ {E : IntermediateField ℚ ℂ} {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) E) : FDRep ℂ G :=
  FDRep.of (matToRep (((algebraMap E ℂ).mapMatrix).toMonoidHom.comp ρ))

lemma matToFDRepℂ_character {E : IntermediateField ℚ ℂ} {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) E) (g : G) :
    (matToFDRepℂ ρ).character g = ((ρ g).trace : ℂ) := by
  have h := matToRep_character (((algebraMap E ℂ).mapMatrix).toMonoidHom.comp ρ) g
  change (matToRep (((algebraMap E ℂ).mapMatrix).toMonoidHom.comp ρ)).character g = _
  rw [h]
  simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, RingHom.coe_coe,
    RingHom.mapMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.map_apply]
  push_cast
  rfl

/-- Turn any finite-dimensional `E`-representation into a matrix representation with the same character. -/
noncomputable def repToMat {E G W : Type} [Field E] [Group G] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] (ρ : Representation E G W) :
    G →* Matrix (Fin (finrank E W)) (Fin (finrank E W)) E :=
  let b := Module.finBasis E W
  (LinearMap.toMatrixAlgEquiv b).toRingHom.toMonoidHom.comp ρ

lemma repToMat_trace {E G W : Type} [Field E] [Group G] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] (ρ : Representation E G W) (g : G) :
    (repToMat ρ g).trace = ρ.character g := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace E (Module.finBasis E W)]
  rfl

/-- Character inner product of a matrix representation over `E` with `V` equals `finrank ℂ (V ⟶ matToFDRepℂ ρ)`. -/
lemma mat_char_inner_eq_finrank {E : IntermediateField ℚ ℂ} {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) E) :
    ∑ g : G, ((ρ g).trace : ℂ) * V.character g⁻¹ =
      ((finrank ℂ (V ⟶ matToFDRepℂ ρ) * Fintype.card G : ℕ) : ℂ) := by
  haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h := FDRep.scalar_product_char_eq_finrank_equivariant V (matToFDRepℂ ρ)
  simp_rw [matToFDRepℂ_character] at h
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h' := congrArg (fun x => (Nat.card G : ℂ) * x) h
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul] at h'
  rw [h', Nat.card_eq_fintype_card]
  push_cast
  ring

/-- The multiplicity of `V` in an `E`-representation `ρ`. -/
noncomputable def repMult (E : IntermediateField ℚ ℂ) {G W : Type} [Group G] [Fintype G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (V : FDRep ℂ G) (ρ : Representation E G W) : ℕ :=
  finrank ℂ (V ⟶ matToFDRepℂ (repToMat ρ))

lemma repMult_spec (E : IntermediateField ℚ ℂ) {G W : Type} [Group G] [Fintype G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (V : FDRep ℂ G) (ρ : Representation E G W) :
    ∑ g : G, ((ρ.character g : E) : ℂ) * V.character g⁻¹ =
      ((repMult E V ρ * Fintype.card G : ℕ) : ℂ) := by
  have h := mat_char_inner_eq_finrank V (repToMat ρ)
  simp_rw [repToMat_trace] at h
  exact h

lemma repMult_unique (E : IntermediateField ℚ ℂ) {G W : Type} [Group G] [Fintype G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (V : FDRep ℂ G) (ρ : Representation E G W) {k : ℕ}
    (hk : ∑ g : G, ((ρ.character g : E) : ℂ) * V.character g⁻¹ = ((k * Fintype.card G : ℕ) : ℂ)) :
    repMult E V ρ = k := by
  have h := (repMult_spec E V ρ).symm.trans hk
  have hnat : repMult E V ρ * Fintype.card G = k * Fintype.card G := Nat.cast_injective h
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hnat

lemma repMult_congr_iso (E : IntermediateField ℚ ℂ) {G W₁ W₂ : Type} [Group G] [Fintype G]
    [AddCommGroup W₁] [Module E W₁] [FiniteDimensional E W₁]
    [AddCommGroup W₂] [Module E W₂] [FiniteDimensional E W₂]
    (V : FDRep ℂ G) {ρ₁ : Representation E G W₁} {ρ₂ : Representation E G W₂}
    (e : ρ₁.Equiv ρ₂) :
    repMult E V ρ₁ = repMult E V ρ₂ := by
  apply repMult_unique
  rw [Representation.char_iso e]
  exact repMult_spec E V ρ₂

lemma mem_realizableMult_of_rep (E : IntermediateField ℚ ℂ) {G W : Type} [Group G] [Fintype G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (V : FDRep ℂ G) (ρ : Representation E G W) (hpos : 0 < repMult E V ρ) :
    repMult E V ρ ∈ RealizableMult E V := by
  refine ⟨hpos, finrank E W, repToMat ρ, ?_⟩
  simp_rw [repToMat_trace]
  exact repMult_spec E V ρ

/-- Regular representation shows `finrank ℂ V ∈ RealizableMult E V`. -/
lemma finrank_mem_realizableMult (E : IntermediateField ℚ ℂ) {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] :
    finrank ℂ V ∈ RealizableMult E V := by
  classical
  have hpos : 0 < finrank ℂ V := by
    by_contra h
    have h0 : finrank ℂ V = 0 := Nat.eq_zero_of_not_pos h
    have hsub : Subsingleton V := finrank_zero_iff.mp h0
    have h1 := (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
    have hzero : ∀ g : G, V.character g = 0 := fun g => by
      haveI : Subsingleton V := hsub
      have : V.ρ g = 0 := Subsingleton.elim _ _
      simp [FDRep.character, this]
    simp [hzero] at h1
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero h1.symm
  let e := Fintype.equivFin G
  let ρ : G →* Matrix (Fin (Fintype.card G)) (Fin (Fintype.card G)) E :=
    { toFun := fun g => Matrix.of fun i j => if e.symm i = g * e.symm j then (1 : E) else 0
      map_one' := by
        ext i j; simp [Matrix.one_apply, e.symm.injective.eq_iff]
      map_mul' := fun g₁ g₂ => by
        ext i k
        simp only [Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (e (g₂ * e.symm k))]
        · simp [mul_assoc]
        · intro j _ hj
          have : e.symm j ≠ g₂ * e.symm k := fun h => hj (by rw [← h, e.apply_symm_apply])
          simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _)) }
  refine ⟨hpos, Fintype.card G, ρ, ?_⟩
  have htr : ∀ g : G, (ρ g).trace = if g = 1 then (Fintype.card G : E) else 0 := by
    intro g
    simp only [Matrix.trace, Matrix.diag, ρ]
    by_cases hg : g = 1
    · subst hg; simp
    · have : ∀ i : Fin (Fintype.card G), e.symm i ≠ g * e.symm i := fun i h =>
        hg (mul_right_cancel (b := e.symm i) (by simpa using h.symm))
      simp [hg, this]
  simp_rw [htr]
  rw [Finset.sum_eq_single (1 : G)]
  · simp [FDRep.char_one, mul_comm]
  · intro g _ hg; simp [hg]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma realizableMult_nonempty (E : IntermediateField ℚ ℂ) {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] :
    (RealizableMult E V).Nonempty :=
  ⟨finrank ℂ V, finrank_mem_realizableMult E V⟩

/-- Two irreducible `E`-representations that both contain `V` are isomorphic over `E`. -/
lemma irred_equiv_of_pos_mult (E : IntermediateField ℚ ℂ) {G W₁ W₂ : Type} [Group G] [Fintype G]
    [AddCommGroup W₁] [Module E W₁] [FiniteDimensional E W₁]
    [AddCommGroup W₂] [Module E W₂] [FiniteDimensional E W₂]
    (V : FDRep ℂ G) [Simple V]
    (ρ₁ : Representation E G W₁) [ρ₁.IsIrreducible]
    (ρ₂ : Representation E G W₂) [ρ₂.IsIrreducible]
    (h₁ : 0 < repMult E V ρ₁) (h₂ : 0 < repMult E V ρ₂) :
    Nonempty (ρ₁.Equiv ρ₂) := by
  classical
  let d₁ := finrank E W₁
  let d₂ := finrank E W₂
  let M₁ := repToMat ρ₁
  let M₂ := repToMat ρ₂
  let F₁ := matToFDRepℂ M₁
  let F₂ := matToFDRepℂ M₂
  obtain ⟨f, hf⟩ : ∃ f : V ⟶ F₁, f ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp h₁
  obtain ⟨g, hg⟩ : ∃ g : V ⟶ F₂, g ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp h₂
  have : Mono f := mono_of_nonzero_from_simple hf
  haveI : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  let r : F₁ ⟶ V := Injective.factorThru (𝟙 V) f
  have hfr : f ≫ r = 𝟙 V := Injective.comp_factorThru (𝟙 V) f
  let ψ : F₁ ⟶ F₂ := r ≫ g
  have hψ : ψ ≠ 0 := by
    intro h0
    have : f ≫ ψ = 0 := by rw [h0]; simp
    rw [← Category.assoc, hfr, Category.id_comp] at this
    exact hg this
  let Lψ : (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₂ → ℂ) := ψ.hom.hom.hom
  let A : Matrix (Fin d₂) (Fin d₁) ℂ :=
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₁)) (Pi.basisFun ℂ (Fin d₂)) Lψ
  have hA : A ≠ 0 := by
    intro h0
    apply hψ
    have hlin : Lψ = 0 := by
      rw [← (LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₁)) (Pi.basisFun ℂ (Fin d₂))).map_eq_zero_iff]
      exact h0
    ext v
    exact congrArg (fun L => L v) hlin
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext fun i j => h i j)
  let bC := Module.Basis.ofVectorSpace E ℂ
  have hrepr : bC.repr (A i₀ j₀) ≠ 0 := fun h0 => hij (bC.repr.map_eq_zero_iff.mp h0)
  obtain ⟨idx, hidx⟩ : ∃ idx, bC.repr (A i₀ j₀) idx ≠ 0 := by
    by_contra h; push Not at h; exact hrepr (Finsupp.ext h)
  let φ : ℂ →ₗ[E] E := bC.coord idx
  have hφ0 : φ (A i₀ j₀) ≠ 0 := hidx
  let A₀ : Matrix (Fin d₂) (Fin d₁) E := A.map φ
  have hA₀ : A₀ ≠ 0 := fun h0 => hφ0 (by simpa [A₀] using congrFun (congrFun h0 i₀) j₀)
  have hcommℂ : ∀ x : G, A * (M₁ x).map (algebraMap E ℂ) = (M₂ x).map (algebraMap E ℂ) * A := by
    intro x
    have hhom := ψ.comm x
    let T₁ : (Fin d₁ → ℂ) →ₗ[ℂ] (Fin d₁ → ℂ) := F₁.ρ x
    let T₂ : (Fin d₂ → ℂ) →ₗ[ℂ] (Fin d₂ → ℂ) := F₂.ρ x
    have hlin : Lψ.comp T₁ = T₂.comp Lψ := by
      apply LinearMap.ext; intro v
      have h1 := congrArg (fun m : F₁.V ⟶ F₂.V => m.hom.hom v) hhom
      exact h1
    have hF₁ : LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₁)) (Pi.basisFun ℂ (Fin d₁)) T₁ =
        (M₁ x).map (algebraMap E ℂ) := by
      change LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d₁))
        ((LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d₁))).symm ((M₁ x).map (algebraMap E ℂ))) = _
      simp
    have hF₂ : LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₂)) (Pi.basisFun ℂ (Fin d₂)) T₂ =
        (M₂ x).map (algebraMap E ℂ) := by
      change LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d₂))
        ((LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d₂))).symm ((M₂ x).map (algebraMap E ℂ))) = _
      simp
    calc A * (M₁ x).map (algebraMap E ℂ)
        = LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₁)) (Pi.basisFun ℂ (Fin d₂)) Lψ *
            LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₁)) (Pi.basisFun ℂ (Fin d₁)) T₁ := by rw [hF₁]
      _ = LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₁)) (Pi.basisFun ℂ (Fin d₂)) (Lψ.comp T₁) :=
            (LinearMap.toMatrix_comp _ _ _ Lψ T₁).symm
      _ = LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₁)) (Pi.basisFun ℂ (Fin d₂)) (T₂.comp Lψ) := by
            rw [hlin]
      _ = LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₂)) (Pi.basisFun ℂ (Fin d₂)) T₂ *
            LinearMap.toMatrix (Pi.basisFun ℂ (Fin d₁)) (Pi.basisFun ℂ (Fin d₂)) Lψ :=
            LinearMap.toMatrix_comp _ _ _ T₂ Lψ
      _ = (M₂ x).map (algebraMap E ℂ) * A := by rw [hF₂]
  have hcommE : ∀ x : G, A₀ * M₁ x = M₂ x * A₀ := by
    intro x
    apply Matrix.ext; intro i j
    have h := congrArg φ (congrFun (congrFun (hcommℂ x) i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum] at h
    simp only [A₀, Matrix.mul_apply, Matrix.map_apply]
    have hL : ∑ k : Fin d₁, φ (A i k) * M₁ x k j =
        ∑ k : Fin d₁, φ (A i k * (algebraMap E ℂ) (M₁ x k j)) := by
      apply Finset.sum_congr rfl; intro k _
      rw [mul_comm (A i k), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have hR : ∑ k : Fin d₂, M₂ x i k * φ (A k j) =
        ∑ k : Fin d₂, φ ((algebraMap E ℂ) (M₂ x i k) * A k j) := by
      apply Finset.sum_congr rfl; intro k _
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    rw [hL, hR]
    exact h
  let b₁ := Module.finBasis E W₁
  let b₂ := Module.finBasis E W₂
  let L : W₁ →ₗ[E] W₂ := (LinearMap.toMatrix b₁ b₂).symm A₀
  have hL_ne : L ≠ 0 := fun h0 => hA₀ (by
    have := congrArg (LinearMap.toMatrix b₁ b₂) h0
    simpa [L] using this)
  let I : Representation.IntertwiningMap ρ₁ ρ₂ :=
    { toLinearMap := L
      isIntertwining' := fun x => by
        apply (LinearMap.toMatrix b₁ b₂).injective
        rw [LinearMap.toMatrix_comp b₁ b₂ b₂ (ρ₂ x) L, LinearMap.toMatrix_comp b₁ b₁ b₂ L (ρ₁ x)]
        have hL' : LinearMap.toMatrix b₁ b₂ L = A₀ := LinearEquiv.apply_symm_apply _ _
        have h1 : LinearMap.toMatrix b₁ b₁ (ρ₁ x) = M₁ x := rfl
        have h2 : LinearMap.toMatrix b₂ b₂ (ρ₂ x) = M₂ x := rfl
        rw [hL', h1, h2]
        exact hcommE x }
  have hI_ne : I ≠ 0 := fun h0 => hL_ne (congrArg Representation.IntertwiningMap.toLinearMap h0)
  have hbij := (Representation.IsIrreducible.bijective_or_eq_zero I).resolve_right hI_ne
  exact ⟨Representation.IntertwiningMap.ofBijective I hbij⟩

/-- For complementary subrepresentations, `repMult` is additive. -/
lemma repMult_add_of_isCompl (E : IntermediateField ℚ ℂ) {G W : Type} [Group G] [Fintype G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (V : FDRep ℂ G) {ρ : Representation E G W}
    {S T : Subrepresentation ρ} (hST : IsCompl S.toSubmodule T.toSubmodule) :
    repMult E V ρ = repMult E V S.toRepresentation + repMult E V T.toRepresentation := by
  apply repMult_unique
  have hchar : ∀ g : G, ρ.character g =
      S.toRepresentation.character g + T.toRepresentation.character g := by
    intro g
    let e : (S.toSubmodule × T.toSubmodule) ≃ₗ[E] W := Submodule.prodEquivOfIsCompl _ _ hST
    let f : (S.toSubmodule × T.toSubmodule) →ₗ[E] (S.toSubmodule × T.toSubmodule) :=
      LinearMap.prodMap (S.toRepresentation g) (T.toRepresentation g)
    have hconj : e.toLinearMap.comp (f.comp e.symm.toLinearMap) = ρ g := by
      apply LinearMap.ext; intro w
      obtain ⟨⟨s, t⟩, rfl⟩ := e.surjective w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      change ρ g s.1 + ρ g t.1 = ρ g (s.1 + t.1)
      exact (map_add (ρ g) s.1 t.1).symm
    have htr : LinearMap.trace E W (ρ g) = LinearMap.trace E (S.toSubmodule × T.toSubmodule) f := by
      rw [← hconj]
      exact LinearMap.trace_conj' f e
    rw [Representation.character, htr]
    exact LinearMap.trace_prodMap' (S.toRepresentation g) (T.toRepresentation g)
  have hadd : ∀ g : G, ((ρ.character g : E) : ℂ) =
      ((S.toRepresentation.character g : E) : ℂ) + ((T.toRepresentation.character g : E) : ℂ) := by
    intro g; rw [hchar g]; push_cast; rfl
  simp_rw [hadd, add_mul, Finset.sum_add_distrib]
  rw [repMult_spec E V S.toRepresentation, repMult_spec E V T.toRepresentation]
  push_cast
  ring

/-- Helper: splitting a reducible representation using Maschke's theorem. -/
lemma exists_isCompl_of_not_irreducible {E G W : Type} [Field E] [CharZero E] [Group G] [Fintype G]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (ρ : Representation E G W) (hnt : Nontrivial W) (hnot : ¬ ρ.IsIrreducible) :
    ∃ S T : Subrepresentation ρ,
      IsCompl S.toSubmodule T.toSubmodule ∧
      0 < finrank E S.toSubmodule ∧ 0 < finrank E T.toSubmodule ∧
      finrank E S.toSubmodule + finrank E T.toSubmodule = finrank E W := by
  have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro heq
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    have : x ∈ (⊥ : Subrepresentation ρ).toSubmodule := by rw [heq]; trivial
    exact hx this
  obtain ⟨S, hS_ne_bot, hS_ne_top⟩ : ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ S ≠ ⊤ := by
    by_contra h
    push Not at h
    have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
    have : IsSimpleOrder (Subrepresentation ρ) := ⟨fun S => by
      by_cases h1 : S = ⊥
      · exact Or.inl h1
      · exact Or.inr (h S h1)⟩
    exact hnot this
  have : NeZero (Nat.card G : E) := ⟨by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  have hss : ρ.IsSemisimpleRepresentation :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr inferInstance
  obtain ⟨T, hST⟩ := hss.exists_isCompl S
  have hST_sub : IsCompl S.toSubmodule T.toSubmodule := by
    constructor
    · rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, hST.disjoint.eq_bot]; rfl
    · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, hST.codisjoint.eq_top]; rfl
  have hS_pos : 0 < finrank E S.toSubmodule := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    by_contra h
    push Not at h
    apply hS_ne_bot
    apply Subrepresentation.toSubmodule_injective
    ext x
    change x ∈ S.toSubmodule ↔ x = 0
    exact ⟨fun hx => by simpa using congrArg Subtype.val (h ⟨x, hx⟩), fun hx => hx ▸ S.toSubmodule.zero_mem⟩
  have hT_ne_bot : T ≠ ⊥ := by
    intro hT
    apply hS_ne_top
    have := hST.codisjoint.eq_top
    rwa [hT, sup_bot_eq] at this
  have hT_pos : 0 < finrank E T.toSubmodule := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    by_contra h
    push Not at h
    apply hT_ne_bot
    apply Subrepresentation.toSubmodule_injective
    ext x
    change x ∈ T.toSubmodule ↔ x = 0
    exact ⟨fun hx => by simpa using congrArg Subtype.val (h ⟨x, hx⟩), fun hx => hx ▸ T.toSubmodule.zero_mem⟩
  exact ⟨S, T, hST_sub, hS_pos, hT_pos, Submodule.finrank_add_eq_of_isCompl hST_sub⟩

/-- Transfer `IsIrreducible` across a `Representation.Equiv`. -/
lemma isIrreducible_of_equiv {E G W₁ W₂ : Type} [Field E] [Group G]
    [AddCommGroup W₁] [Module E W₁] [AddCommGroup W₂] [Module E W₂]
    {ρ₁ : Representation E G W₁} {ρ₂ : Representation E G W₂}
    (iso : ρ₁.Equiv ρ₂) [h : ρ₁.IsIrreducible] : ρ₂.IsIrreducible := by
  let e : Subrepresentation ρ₁ ≃o Subrepresentation ρ₂ :=
    { toFun := fun S => ⟨S.toSubmodule.map iso.toLinearEquiv.toLinearMap, fun g v hv => by
        rcases hv with ⟨w, hw, rfl⟩
        refine ⟨ρ₁ g w, S.apply_mem_toSubmodule g hw, ?_⟩
        exact congrArg (fun L => L w) (iso.isIntertwining' g)⟩
      invFun := fun T => ⟨T.toSubmodule.comap iso.toLinearEquiv.toLinearMap, fun g v hv => by
        change iso.toLinearEquiv (ρ₁ g v) ∈ T.toSubmodule
        have h1 : iso.toLinearEquiv (ρ₁ g v) = ρ₂ g (iso.toLinearEquiv v) :=
          congrArg (fun L => L v) (iso.isIntertwining' g)
        rw [h1]
        exact T.apply_mem_toSubmodule g hv⟩
      left_inv := fun S => by
        apply Subrepresentation.toSubmodule_injective
        ext x
        simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨fun ⟨y, hy, hyx⟩ => iso.toLinearEquiv.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      right_inv := fun T => by
        apply Subrepresentation.toSubmodule_injective
        ext y
        simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
        exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy =>
          ⟨iso.toLinearEquiv.symm y, by
            change iso.toLinearEquiv (iso.toLinearEquiv.symm y) ∈ T.toSubmodule
            rwa [iso.toLinearEquiv.apply_symm_apply],
            iso.toLinearEquiv.apply_symm_apply y⟩⟩
      map_rel_iff' := fun {S₁ S₂} => by
        change S₁.toSubmodule.map iso.toLinearEquiv.toLinearMap ≤ S₂.toSubmodule.map iso.toLinearEquiv.toLinearMap ↔
          S₁.toSubmodule ≤ S₂.toSubmodule
        exact Submodule.map_le_map_iff_of_injective iso.toLinearEquiv.injective _ _ }
  exact e.isSimpleOrder_iff.mp h

/-- Existence of an irreducible `E`-representation with positive multiplicity of `V`. -/
lemma exists_irred_pos_mult (E : IntermediateField ℚ ℂ) {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] :
    ∃ (d : ℕ) (ρ : Representation E G (Fin d → E)),
      ρ.IsIrreducible ∧ 0 < repMult E V ρ := by
  suffices h : ∀ (n : ℕ) (W : Type) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (ρ : Representation E G W), finrank E W = n → 0 < repMult E V ρ →
      ∃ (d : ℕ) (σ : Representation E G (Fin d → E)), σ.IsIrreducible ∧ 0 < repMult E V σ by
    obtain ⟨k, hk, d, ρ, hρ⟩ := realizableMult_nonempty E V
    have hmult : repMult E V (matToRep ρ) = k := by
      apply repMult_unique; simp_rw [matToRep_character]; exact hρ
    exact h (finrank E (Fin d → E)) (Fin d → E) (matToRep ρ) rfl (hmult ▸ hk)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ ρ hdim hpos
    by_cases hirr : ρ.IsIrreducible
    · let d := finrank E W
      let e : W ≃ₗ[E] (Fin d → E) := (Module.finBasis E W).equivFun
      let σ : Representation E G (Fin d → E) :=
        { toFun := fun g => e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
          map_one' := by ext v; simp
          map_mul' := fun g₁ g₂ => by ext v; simp }
      let iso : ρ.Equiv σ :=
        { toLinearEquiv := e
          isIntertwining' := fun g => by ext v; simp [σ] }
      have : σ.IsIrreducible := isIrreducible_of_equiv iso
      exact ⟨d, σ, this, (repMult_congr_iso E V iso) ▸ hpos⟩
    · have hnt : Nontrivial W := by
        by_contra h
        have : Subsingleton W := not_nontrivial_iff_subsingleton.mp h
        have hzero : repMult E V ρ = 0 := by
          apply repMult_unique
          have : ∀ g : G, ρ.character g = 0 := fun g => by
            simp [Representation.character, Subsingleton.elim (ρ g) 0]
          simp [this]
        omega
      obtain ⟨S, T, hST_sub, hS_pos, hT_pos, hsum_dim⟩ :=
        exists_isCompl_of_not_irreducible ρ hnt hirr
      have hsum_mult := repMult_add_of_isCompl E V hST_sub
      by_cases hSm : 0 < repMult E V S.toRepresentation
      · exact ih (finrank E S.toSubmodule) (by omega) S.toSubmodule S.toRepresentation rfl hSm
      · have hTm : 0 < repMult E V T.toRepresentation := by omega
        exact ih (finrank E T.toSubmodule) (by omega) T.toSubmodule T.toRepresentation rfl hTm

/-- Every `E`-representation has `repMult` divisible by the multiplicity of any irreducible `E`-rep containing `V`. -/
lemma repMult_dvd_of_irred (E : IntermediateField ℚ ℂ) {G W₀ : Type} [Group G] [Fintype G]
    [AddCommGroup W₀] [Module E W₀] [FiniteDimensional E W₀]
    (V : FDRep ℂ G) [Simple V]
    (ρ₀ : Representation E G W₀) [ρ₀.IsIrreducible] (h₀ : 0 < repMult E V ρ₀) :
    ∀ (W : Type) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (ρ : Representation E G W), repMult E V ρ₀ ∣ repMult E V ρ := by
  suffices h : ∀ (n : ℕ) (W : Type) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (ρ : Representation E G W), finrank E W = n → repMult E V ρ₀ ∣ repMult E V ρ by
    intro W _ _ _ ρ
    exact h (finrank E W) W ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ ρ hdim
    by_cases hpos : repMult E V ρ = 0
    · rw [hpos]; exact dvd_zero _
    · have hpos' : 0 < repMult E V ρ := Nat.pos_of_ne_zero hpos
      by_cases hirr : ρ.IsIrreducible
      · obtain ⟨iso⟩ := irred_equiv_of_pos_mult E V ρ₀ ρ h₀ hpos'
        rw [repMult_congr_iso E V iso]
      · have hnt : Nontrivial W := by
          by_contra h
          have : Subsingleton W := not_nontrivial_iff_subsingleton.mp h
          have hzero : repMult E V ρ = 0 := by
            apply repMult_unique
            have : ∀ g : G, ρ.character g = 0 := fun g => by
              simp [Representation.character, Subsingleton.elim (ρ g) 0]
            simp [this]
          omega
        obtain ⟨S, T, hST_sub, hS_pos, hT_pos, hsum_dim⟩ :=
          exists_isCompl_of_not_irreducible ρ hnt hirr
        rw [repMult_add_of_isCompl E V hST_sub]
        exact dvd_add
          (ih (finrank E S.toSubmodule) (by omega) S.toSubmodule S.toRepresentation rfl)
          (ih (finrank E T.toSubmodule) (by omega) T.toSubmodule T.toRepresentation rfl)

/-- Direct sum of `r` copies of a matrix representation multiplies multiplicity by `r`. -/
lemma mul_mem_realizableMult (E : IntermediateField ℚ ℂ) {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) {k r : ℕ} (hk : k ∈ RealizableMult E V) (hr : 0 < r) :
    r * k ∈ RealizableMult E V := by
  classical
  rcases hk with ⟨hkpos, d, ρ, hρ⟩
  let e := finProdFinEquiv (m := r) (n := d)
  let σ : G →* Matrix (Fin (r * d)) (Fin (r * d)) E :=
    { toFun := fun g => Matrix.of fun i j =>
        if (e.symm i).1 = (e.symm j).1 then ρ g (e.symm i).2 (e.symm j).2 else 0
      map_one' := by
        ext i j
        simp only [Matrix.of_apply, Matrix.one_apply, map_one]
        by_cases h1 : (e.symm i).1 = (e.symm j).1
        · simp only [h1, ite_true]
          by_cases h2 : (e.symm i).2 = (e.symm j).2
          · have hij : i = j := e.symm.injective (Prod.ext h1 h2)
            simp [h2, hij]
          · have hij : i ≠ j := fun h => h2 (by rw [h])
            simp [h2, hij]
        · have hij : i ≠ j := fun h => h1 (by rw [h])
          simp [h1, hij]
      map_mul' := fun g₁ g₂ => by
        apply Matrix.ext; intro i k
        simp only [Matrix.mul_apply, Matrix.of_apply, map_mul]
        rw [← e.sum_comp]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
        by_cases h1 : (e.symm i).1 = (e.symm k).1
        · simp only [h1, ite_true]
          rw [Finset.sum_eq_single (e.symm k).1]
          · simp
          · intro a _ ha
            apply Finset.sum_eq_zero; intro b _; simp [ha]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [h1, ite_false]
          symm
          apply Finset.sum_eq_zero
          intro a _
          apply Finset.sum_eq_zero
          intro b _
          by_cases ha : (e.symm i).1 = a
          · have hak : a ≠ (e.symm k).1 := fun h => h1 (ha.trans h)
            simp [ha, hak]
          · simp [ha] }
  refine ⟨Nat.mul_pos hr hkpos, r * d, σ, ?_⟩
  have htr : ∀ g : G, (σ g).trace = (r : E) * (ρ g).trace := by
    intro g
    change ∑ i : Fin (r * d), (if (e.symm i).1 = (e.symm i).1 then ρ g (e.symm i).2 (e.symm i).2 else 0) = _
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, ite_true, Fintype.sum_prod_type, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have htrℂ : ∀ g : G, ((σ g).trace : ℂ) = (r : ℂ) * ((ρ g).trace : ℂ) := by
    intro g; rw [htr g]; push_cast; rfl
  simp_rw [htrℂ, mul_assoc, ← Finset.mul_sum, hρ]
  push_cast
  ring

/-- Complete characterization of `RealizableMult E V`: positive multiples of `schurIndex E V`. -/
lemma realizableMult_iff (E : IntermediateField ℚ ℂ) {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] :
    0 < schurIndex E V ∧ ∀ k : ℕ, k ∈ RealizableMult E V ↔ 0 < k ∧ schurIndex E V ∣ k := by
  obtain ⟨d₀, ρ₀, hρ₀_irr, hρ₀_pos⟩ := exists_irred_pos_mult E V
  haveI : ρ₀.IsIrreducible := hρ₀_irr
  set m₀ := repMult E V ρ₀
  have hm₀_mem : m₀ ∈ RealizableMult E V := mem_realizableMult_of_rep E V ρ₀ hρ₀_pos
  have hm₀_dvd : ∀ k ∈ RealizableMult E V, m₀ ∣ k := by
    rintro k ⟨hkpos, d, ρ, hρ⟩
    have hmult : repMult E V (matToRep ρ) = k := by
      apply repMult_unique; simp_rw [matToRep_character]; exact hρ
    rw [← hmult]
    exact repMult_dvd_of_irred E V ρ₀ hρ₀_pos (Fin d → E) (matToRep ρ)
  have hschur_eq : schurIndex E V = m₀ := by
    apply le_antisymm
    · exact Nat.sInf_le hm₀_mem
    · have hmem : schurIndex E V ∈ RealizableMult E V :=
        Nat.sInf_mem (realizableMult_nonempty E V)
      exact Nat.le_of_dvd hmem.1 (hm₀_dvd _ hmem)
  rw [hschur_eq]
  refine ⟨hρ₀_pos, fun k => ⟨fun hk => ⟨hk.1, hm₀_dvd k hk⟩, ?_⟩⟩
  rintro ⟨hkpos, r, rfl⟩
  have hr : 0 < r := Nat.pos_of_mul_pos_left hkpos
  simpa [mul_comm] using mul_mem_realizableMult E V hm₀_mem hr

lemma schurIndex_pos (E : IntermediateField ℚ ℂ) {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] : 0 < schurIndex E V :=
  (realizableMult_iff E V).1

lemma schurIndex_dvd_of_rep (E : IntermediateField ℚ ℂ) {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) E) :
    schurIndex E V ∣ finrank ℂ (V ⟶ matToFDRepℂ ρ) := by
  by_cases h0 : finrank ℂ (V ⟶ matToFDRepℂ ρ) = 0
  · rw [h0]; exact dvd_zero _
  · have hmem : finrank ℂ (V ⟶ matToFDRepℂ ρ) ∈ RealizableMult E V :=
      ⟨Nat.pos_of_ne_zero h0, d, ρ, mat_char_inner_eq_finrank V ρ⟩
    exact ((realizableMult_iff E V).2 _).mp hmem |>.2

/-- Scalar extension preserves `RealizableMult`. -/
lemma extend_mult {E₁ E₂ : IntermediateField ℚ ℂ} (hle : E₁ ≤ E₂)
    {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) :
    RealizableMult E₁ V ⊆ RealizableMult E₂ V := by
  rintro k ⟨hk, d, ρ, hρ⟩
  let ι : E₁ →+* E₂ := (IntermediateField.inclusion hle).toRingHom
  refine ⟨hk, d, (ι.mapMatrix).toMonoidHom.comp ρ, ?_⟩
  have htr : ∀ g : G, ((((ι.mapMatrix (ρ g)).trace : E₂) : ℂ)) = ((ρ g).trace : ℂ) := by
    intro g
    simp only [RingHom.mapMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.map_apply]
    push_cast
    rfl
  convert hρ using 1
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  exact htr g

lemma schurIndex_dvd_of_le {E₁ E₂ : IntermediateField ℚ ℂ} (hle : E₁ ≤ E₂)
    {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) [Simple V] :
    schurIndex E₂ V ∣ schurIndex E₁ V := by
  have hmem₁ : schurIndex E₁ V ∈ RealizableMult E₁ V :=
    ((realizableMult_iff E₁ V).2 _).mpr ⟨schurIndex_pos E₁ V, dvd_rfl⟩
  exact (((realizableMult_iff E₂ V).2 _).mp (extend_mult hle V hmem₁)).2

/-- Scalar restriction multiplies multiplicity by `[E₂ : E₁]` when `V.character` takes values in `E₁`. -/
lemma restrict_mult {E₁ E₂ : IntermediateField ℚ ℂ} (hle : E₁ ≤ E₂)
    [Algebra E₁ E₂] [IsScalarTower E₁ E₂ ℂ] [FiniteDimensional E₁ E₂]
    {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G)
    (hχ : ∀ g : G, V.character g ∈ E₁)
    {k : ℕ} (hk : k ∈ RealizableMult E₂ V) :
    finrank E₁ E₂ * k ∈ RealizableMult E₁ V := by
  classical
  obtain ⟨hkpos, d, ρ, hρ⟩ := hk
  let n := finrank E₁ E₂
  let b := Module.finBasis E₁ E₂
  let e := finProdFinEquiv (m := d) (n := n)
  let φ : Matrix (Fin d) (Fin d) E₂ →+* Matrix (Fin (d * n)) (Fin (d * n)) E₁ :=
    (Matrix.reindexRingEquiv E₁ e).toRingHom.comp
      ((Matrix.compRingEquiv (Fin d) (Fin n) E₁).toRingHom.comp
        (Algebra.leftMulMatrix b).toRingHom.mapMatrix)
  refine ⟨Nat.mul_pos finrank_pos hkpos, d * n, φ.toMonoidHom.comp ρ, ?_⟩
  have htrace : ∀ M : Matrix (Fin d) (Fin d) E₂,
      (φ M).trace = Algebra.trace E₁ E₂ M.trace := by
    intro M
    change (∑ i : Fin (d * n), (Algebra.leftMulMatrix b (M (e.symm i).1 (e.symm i).1))
        (e.symm i).2 (e.symm i).2) = Algebra.trace E₁ E₂ (∑ i : Fin d, M i i)
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, map_sum]
    exact Finset.sum_congr rfl fun i _ => (Algebra.trace_eq_matrix_trace b (M i i)).symm
  let χ₁ : G → E₁ := fun g => ⟨V.character g, hχ g⟩
  have hρ₂ : ∑ g : G, (ρ g).trace * algebraMap E₁ E₂ (χ₁ g⁻¹) = ((k * Fintype.card G : ℕ) : E₂) := by
    apply Subtype.ext
    push_cast at hρ ⊢
    rw [← hρ]
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    exact (IsScalarTower.algebraMap_apply E₁ E₂ ℂ (χ₁ g⁻¹)).symm
  have h := congrArg (Algebra.trace E₁ E₂) hρ₂
  simp only [map_sum, LinearMap.map_mul_algebraMap, Algebra.algebraMap_self,
    RingHom.id_apply, ← htrace] at h
  rw [← map_natCast (algebraMap E₁ E₂) (k * Fintype.card G), Algebra.trace_algebraMap] at h
  simp only [Nat.cast_mul, nsmul_eq_mul] at h
  have hℂ := congrArg (algebraMap E₁ ℂ) h
  simp only [map_sum, map_mul, map_natCast] at hℂ
  change ∑ g : G, ((φ (ρ g)).trace : ℂ) * V.character g⁻¹ = _
  convert hℂ using 1
  · apply Finset.sum_congr rfl
    intro g _
    rfl
  · push_cast; ring

/-- Induced character formula for any subgroup `H ≤ G`. -/
noncomputable def indChar {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then ψ ⟨x⁻¹ * g * x, h⟩ else 0

lemma indChar_add {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (ψ₁ ψ₂ : H → ℂ) :
    indChar H (ψ₁ + ψ₂) = indChar H ψ₁ + indChar H ψ₂ := by
  ext g
  simp only [indChar, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

lemma indChar_smul {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (c : ℂ) (ψ : H → ℂ) :
    indChar H (fun h => c * ψ h) = fun g => c * indChar H ψ g := by
  ext g
  simp only [indChar]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

lemma indChar_mul_classFun {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H → ℂ) (θ : G → ℂ)
    (hθ : ∀ g x : G, θ (x⁻¹ * g * x) = θ g) :
    (fun g => indChar H ψ g * θ g) = indChar H (fun h => ψ h * θ h) := by
  ext g
  simp only [indChar, mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hx
  · congr 1; have := hθ g x; simpa [mul_assoc] using this.symm
  · simp

/-- Explicit block-monomial matrix construction of the induced representation over a field `F ⊆ ℂ`. -/
noncomputable def indMat {F : IntermediateField ℚ ℂ} {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) F) :
    G →* Matrix (Fin (Fintype.card ((G ⧸ H) × Fin d))) (Fin (Fintype.card ((G ⧸ H) × Fin d))) F := by
  classical
  let rep : G ⧸ H → G := Quotient.out
  have hrep : ∀ q : G ⧸ H, (rep q : G ⧸ H) = q := fun q => Quotient.out_eq q
  have hmem : ∀ (g : G) (q : G ⧸ H), (rep (g • q))⁻¹ * g * rep q ∈ H := by
    intro g q
    have hq : ((g * rep q : G) : G ⧸ H) = ((rep (g • q) : G) : G ⧸ H) := by
      rw [hrep (g • q)]
      change g • (rep q : G ⧸ H) = g • q
      rw [hrep q]
    have hrel := QuotientGroup.eq.mp hq.symm
    simpa [mul_assoc] using hrel
  let coc : G → G ⧸ H → H := fun g q => ⟨(rep (g • q))⁻¹ * g * rep q, hmem g q⟩
  have hcoc_one : ∀ q : G ⧸ H, coc 1 q = 1 := fun q => by
    apply Subtype.ext; simp [coc]
  have hcoc_mul : ∀ (g₁ g₂ : G) (q : G ⧸ H), coc (g₁ * g₂) q = coc g₁ (g₂ • q) * coc g₂ q := by
    intro g₁ g₂ q
    apply Subtype.ext
    simp [coc, mul_smul, mul_assoc]
  let e := Fintype.equivFin ((G ⧸ H) × Fin d)
  let M : G →* Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) F :=
    { toFun := fun g => Matrix.of fun p₁ p₂ =>
        if p₁.1 = g • p₂.1 then ρ (coc g p₂.1) p₁.2 p₂.2 else 0
      map_one' := by
        ext ⟨q₁, i⟩ ⟨q₂, j⟩
        simp only [Matrix.of_apply, Matrix.one_apply, one_smul, hcoc_one, map_one]
        by_cases hq : q₁ = q₂
        · subst hq; simp
        · simp [hq]
      map_mul' := fun g₁ g₂ => by
        apply Matrix.ext; rintro ⟨q₁, i⟩ ⟨q₃, k⟩
        simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (g₂ • q₃)]
        · by_cases hq : q₁ = g₁ • (g₂ • q₃)
          · simp only [hq, ite_true, mul_smul, hcoc_mul, map_mul, Matrix.mul_apply]
          · have hq' : q₁ ≠ (g₁ * g₂) • q₃ := by simpa [mul_smul] using hq
            simp [hq, hq']
        · intro q₂ _ hq₂
          apply Finset.sum_eq_zero; intro j _; simp [hq₂]
        · intro h; exact False.elim (h (Finset.mem_univ _)) }
  exact (Matrix.reindexRingEquiv F e).toRingHom.toMonoidHom.comp M

lemma indMat_trace {F : IntermediateField ℚ ℂ} {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) F) (g : G) :
    ((indMat H ρ g).trace : ℂ) = indChar H (fun h => ((ρ h).trace : ℂ)) g := by
  classical
  let rep : G ⧸ H → G := Quotient.out
  have hrep : ∀ q : G ⧸ H, (rep q : G ⧸ H) = q := fun q => Quotient.out_eq q
  have hmem : ∀ (q : G ⧸ H), (rep (g • q))⁻¹ * g * rep q ∈ H := by
    intro q
    have hq : ((g * rep q : G) : G ⧸ H) = ((rep (g • q) : G) : G ⧸ H) := by
      rw [hrep (g • q)]
      change g • (rep q : G ⧸ H) = g • q
      rw [hrep q]
    simpa [mul_assoc] using QuotientGroup.eq.mp hq.symm
  have htr_reidx : (indMat H ρ g).trace =
      ∑ q : G ⧸ H, if q = g • q then (ρ ⟨(rep (g • q))⁻¹ * g * rep q, hmem q⟩).trace else 0 := by
    let e := Fintype.equivFin ((G ⧸ H) × Fin d)
    change ∑ i : Fin (Fintype.card ((G ⧸ H) × Fin d)),
      (if (e.symm i).1 = g • (e.symm i).1 then
        ρ ⟨(rep (g • (e.symm i).1))⁻¹ * g * rep (e.symm i).1, hmem (e.symm i).1⟩ (e.symm i).2 (e.symm i).2
       else 0) = _
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q = g • q
    · rw [if_pos hq]
      change ∑ i : Fin d, (if q = g • q then _ else 0) = _
      simp_rw [if_pos hq]; rfl
    · rw [if_neg hq]
      apply Finset.sum_eq_zero; intro i _; exact if_neg hq
  rw [htr_reidx, indChar]
  have hcardH : (Nat.card H : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ hcardH]
  let φ : (G ⧸ H) × H ≃ G :=
    { toFun := fun p => rep p.1 * p.2
      invFun := fun x => ⟨(x : G ⧸ H), ⟨(rep (x : G ⧸ H))⁻¹ * x, by
        have hq : ((x : G) : G ⧸ H) = ((rep (x : G ⧸ H) : G) : G ⧸ H) := (hrep _).symm
        exact QuotientGroup.eq.mp hq.symm⟩⟩
      left_inv := fun ⟨q, h⟩ => by
        have h1 : ((rep q * h : G) : G ⧸ H) = q := by
          trans ((rep q : G) : G ⧸ H)
          · apply QuotientGroup.eq.mpr
            rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
            exact H.inv_mem h.2
          · exact hrep q
        apply Prod.ext
        · exact h1
        · apply Subtype.ext
          simp [h1]
      right_inv := fun x => by simp }
  rw [← φ.sum_comp, Fintype.sum_prod_type]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hfix : (q = g • q) ↔ (rep q)⁻¹ * g * rep q ∈ H := by
    constructor
    · intro hq
      have h1 : ((g * rep q : G) : G ⧸ H) = ((rep q : G) : G ⧸ H) := by
        change g • (rep q : G ⧸ H) = (rep q : G ⧸ H)
        rw [hrep q, ← hq]
      simpa [mul_assoc] using QuotientGroup.eq.mp h1.symm
    · intro hmem0
      have h1 : ((rep q : G) : G ⧸ H) = ((g * rep q : G) : G ⧸ H) :=
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using hmem0)
      change q = g • q
      rw [← hrep q]
      exact h1
  by_cases hq : q = g • q
  · have hmem0 : (rep q)⁻¹ * g * rep q ∈ H := hfix.mp hq
    rw [if_pos hq]
    have hsum : ∀ h : H,
        (if h' : (φ (q, h))⁻¹ * g * (φ (q, h)) ∈ H
          then ((ρ ⟨(φ (q, h))⁻¹ * g * (φ (q, h)), h'⟩).trace : ℂ) else 0) =
        ((ρ ⟨(rep (g • q))⁻¹ * g * rep q, hmem q⟩).trace : ℂ) := by
      intro h
      have hφ : φ (q, h) = rep q * h := rfl
      rw [hφ]
      have hconj : (rep q * h)⁻¹ * g * (rep q * h) = (h : G)⁻¹ * ((rep q)⁻¹ * g * rep q) * h := by
        group
      have hmem' : (rep q * h)⁻¹ * g * (rep q * h) ∈ H := by
        rw [hconj]
        exact H.mul_mem (H.mul_mem (H.inv_mem h.2) hmem0) h.2
      rw [dif_pos hmem']
      congr 1
      have heq_elem : (⟨(rep q * h)⁻¹ * g * (rep q * h), hmem'⟩ : H) =
          h⁻¹ * ⟨(rep q)⁻¹ * g * rep q, hmem0⟩ * h := by
        apply Subtype.ext; exact hconj
      have heq_elem2 : (⟨(rep (g • q))⁻¹ * g * rep q, hmem q⟩ : H) =
          ⟨(rep q)⁻¹ * g * rep q, hmem0⟩ := by
        apply Subtype.ext; change (rep (g • q))⁻¹ * g * rep q = (rep q)⁻¹ * g * rep q; rw [← hq]
      rw [heq_elem, heq_elem2, map_mul, map_mul, Matrix.trace_mul_cycle,
        ← map_mul, mul_inv_cancel, map_one, one_mul]
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  · rw [if_neg hq]
    simp only [ZeroMemClass.coe_zero, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro h _
    have hφ : φ (q, h) = rep q * h := rfl
    rw [hφ]
    have hnot : ¬ ((rep q * h)⁻¹ * g * (rep q * h) ∈ H) := by
      intro hmem'
      have hconj : (rep q)⁻¹ * g * rep q = (h : G) * ((rep q * h)⁻¹ * g * (rep q * h)) * (h : G)⁻¹ := by
        group
      have hmem0 : (rep q)⁻¹ * g * rep q ∈ H := by
        rw [hconj]
        exact H.mul_mem (H.mul_mem h.2 hmem') (H.inv_mem h.2)
      exact hq (hfix.mpr hmem0)
    rw [dif_neg hnot]



/-- Transitivity of `indChar`. -/
lemma indChar_trans {G : Type} [Group G] [Fintype G]
    (T : Subgroup G) (S : Subgroup T) (ψ : S → ℂ) :
    indChar T (indChar S ψ) =
      indChar (S.map T.subtype) (fun y => ψ ⟨⟨y.1, by
        rcases y.2 with ⟨t, _, hEq⟩; exact hEq ▸ t.2⟩, by
        rcases y.2 with ⟨t, ht, hEq⟩
        have : (⟨y.1, hEq ▸ t.2⟩ : T) = t := Subtype.ext hEq.symm
        rwa [this]⟩) := by
  classical
  ext g
  simp only [indChar]
  have hcardS : Nat.card (S.map T.subtype) = Nat.card S :=
    Subgroup.card_map_of_injective T.subtype_injective
  rw [hcardS]
  have hsum :
      (∑ x : G, if hx : x⁻¹ * g * x ∈ T then
        (Nat.card S : ℂ)⁻¹ * ∑ t : T,
          if ht : t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t ∈ S then ψ ⟨t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t, ht⟩ else 0
        else 0) =
      (Nat.card S : ℂ)⁻¹ * ∑ t : T, ∑ x : G,
        if hx : x⁻¹ * g * x ∈ T then
          if ht : t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t ∈ S then ψ ⟨t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t, ht⟩ else 0
        else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  rw [hsum, ← mul_assoc, mul_comm ((Nat.card T : ℂ)⁻¹), mul_assoc]
  congr 1
  have hinner : ∀ t : T,
      (∑ x : G, if hx : x⁻¹ * g * x ∈ T then
        if ht : t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t ∈ S then ψ ⟨t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t, ht⟩ else 0
        else 0) =
      ∑ y : G, if hy : y⁻¹ * g * y ∈ S.map T.subtype then
        ψ ⟨⟨y⁻¹ * g * y, by rcases hy with ⟨u, _, hu⟩; exact hu ▸ u.2⟩, by
          rcases hy with ⟨u, hu, hEq⟩
          have : (⟨y⁻¹ * g * y, hEq ▸ u.2⟩ : T) = u := Subtype.ext hEq.symm
          rwa [this]⟩
        else 0 := by
    intro t
    refine Fintype.sum_equiv (Equiv.mulRight (t : G)) _ _ (fun x => ?_)
    have hconj : ((x * (t : G))⁻¹ * g * (x * (t : G))) = (t : G)⁻¹ * (x⁻¹ * g * x) * (t : G) := by
      group
    have hiff : (∃ (hx : x⁻¹ * g * x ∈ T), t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t ∈ S) ↔
        (x * (t : G))⁻¹ * g * (x * (t : G)) ∈ S.map T.subtype := by
      constructor
      · rintro ⟨hx, ht⟩
        refine ⟨t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t, ht, ?_⟩
        change (t : G)⁻¹ * (x⁻¹ * g * x) * (t : G) = (x * (t : G))⁻¹ * g * (x * (t : G))
        exact hconj.symm
      · rintro ⟨u, hu, hEq⟩
        have hx : x⁻¹ * g * x ∈ T := by
          have h1 : x⁻¹ * g * x = (t : G) * (u : G) * (t : G)⁻¹ := by
            have : (u : G) = (t : G)⁻¹ * (x⁻¹ * g * x) * (t : G) := by
              rw [← hconj]; exact hEq
            rw [this]; group
          rw [h1]
          exact T.mul_mem (T.mul_mem t.2 u.2) (T.inv_mem t.2)
        refine ⟨hx, ?_⟩
        have h2 : t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t = u := by
          apply Subtype.ext
          change (t : G)⁻¹ * (x⁻¹ * g * x) * (t : G) = (u : G)
          rw [← hconj]; exact hEq.symm
        rwa [h2]
    change (if hx : x⁻¹ * g * x ∈ T then
        if ht : t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t ∈ S then ψ ⟨t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t, ht⟩ else 0
      else 0) =
      (if hy : (x * (t : G))⁻¹ * g * (x * (t : G)) ∈ S.map T.subtype then _ else 0)
    by_cases hmem : (x * (t : G))⁻¹ * g * (x * (t : G)) ∈ S.map T.subtype
    · obtain ⟨hx, ht⟩ := hiff.mpr hmem
      rw [dif_pos hmem, dif_pos hx, dif_pos ht]
      congr 1; apply Subtype.ext; apply Subtype.ext
      exact hconj.symm
    · rw [dif_neg hmem]
      by_cases hx : x⁻¹ * g * x ∈ T
      · have hnt : ¬ (t⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * t ∈ S) := fun ht => hmem (hiff.mp ⟨hx, ht⟩)
        rw [dif_pos hx, dif_neg hnt]
      · rw [dif_neg hx]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hTne : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hTne, one_mul]

/-- Eigenspace of a 1-dimensional character of `A`. -/
def eigenspace {A W : Type} [Group A] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ A W) (μ : A →* ℂˣ) : Submodule ℂ W where
  carrier := { v : W | ∀ a : A, ρ a v = (μ a : ℂ) • v }
  add_mem' := fun {x y} hx hy a => by simp [map_add, hx a, hy a, smul_add]
  zero_mem' := fun a => by simp
  smul_mem' := fun c {x} hx a => by rw [map_smul, hx a, smul_comm]

/-- Eigenspaces of distinct 1-dimensional characters are linearly independent. -/
lemma eigenspaces_iSupIndep {A W ι : Type} [Group A] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ A W) (μ : ι → (A →* ℂˣ)) (hμ : Function.Injective μ) :
    iSupIndep (fun i : ι => eigenspace ρ (μ i)) := by
  classical
  have hlin : ∀ (s : Finset ι) (f : ι → W),
      (∀ j ∈ s, f j ∈ eigenspace ρ (μ j)) → (∑ j ∈ s, f j = 0) →
      ∀ j ∈ s, f j = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro f _ _ j hj; exact False.elim (Finset.notMem_empty j hj)
    | @insert k t hk ih =>
      intro f hf hsum
      have hsub : ∀ a : A, ∑ j ∈ t, ((μ j a : ℂ) - (μ k a : ℂ)) • f j = 0 := by
        intro a
        have h1 : ρ a (∑ j ∈ insert k t, f j) - (μ k a : ℂ) • (∑ j ∈ insert k t, f j) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_self]
        rw [Finset.sum_insert hk, map_add, map_sum, smul_add, Finset.smul_sum,
          hf k (Finset.mem_insert_self k t) a] at h1
        have h2 : ∑ j ∈ t, ρ a (f j) - ∑ j ∈ t, (μ k a : ℂ) • f j = 0 := by
          calc ∑ j ∈ t, ρ a (f j) - ∑ j ∈ t, (μ k a : ℂ) • f j
              = ((μ k a : ℂ) • f k + ∑ j ∈ t, ρ a (f j)) -
                  ((μ k a : ℂ) • f k + ∑ j ∈ t, (μ k a : ℂ) • f j) := by abel
            _ = 0 := h1
        rw [← Finset.sum_sub_distrib] at h2
        convert h2 using 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [hf j (Finset.mem_insert_of_mem hj) a, sub_smul]
      have ht0 : ∀ j ∈ t, f j = 0 := by
        intro j hj
        have hne : μ j ≠ μ k := fun h => hk (hμ h ▸ hj)
        obtain ⟨a, ha⟩ : ∃ a : A, μ j a ≠ μ k a := by
          by_contra h; push Not at h; exact hne (MonoidHom.ext h)
        have hmem_t : ∀ r ∈ t, ((μ r a : ℂ) - (μ k a : ℂ)) • f r ∈ eigenspace ρ (μ r) := fun r hr =>
          (eigenspace ρ (μ r)).smul_mem _ (hf r (Finset.mem_insert_of_mem hr))
        have h0 := ih (fun r => ((μ r a : ℂ) - (μ k a : ℂ)) • f r) hmem_t (hsub a) j hj
        have hcoeff : (μ j a : ℂ) - (μ k a : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (fun h => ha (Units.ext h))
        exact (smul_eq_zero.mp h0).resolve_left hcoeff
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjt
      · rw [Finset.sum_insert hk, Finset.sum_eq_zero ht0, add_zero] at hsum
        exact hsum
      · exact ht0 j hjt
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr hlin

/-- Trace of a linear map permuting an internal direct sum of submodules. -/
lemma trace_of_iSupIndep_perm {W ι : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Fintype ι] [DecidableEq ι]
    (U : ι → Submodule ℂ W) (hind : iSupIndep U) (htop : ⨆ i, U i = ⊤)
    (f : W →ₗ[ℂ] W) (σ : Equiv.Perm ι) (hmap : ∀ i, ∀ v ∈ U i, f v ∈ U (σ i)) :
    LinearMap.trace ℂ W f =
      ∑ i : ι, if h : σ i = i then
        LinearMap.trace ℂ (U i) (f.restrict (fun v hv => h ▸ hmap i v hv))
      else 0 := by
  have hint : DirectSum.IsInternal U :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top U).mpr ⟨hind, htop⟩
  let e1 : (DirectSum ι fun i => U i) ≃ₗ[ℂ] W := LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hint
  let e2 : (Π i : ι, U i) ≃ₗ[ℂ] (DirectSum ι fun i => U i) :=
    (DirectSum.linearEquivFunOnFintype ℂ ι (fun i => U i)).symm
  let e : (Π i : ι, U i) ≃ₗ[ℂ] W := e2.trans e1
  let f' : (Π i : ι, U i) →ₗ[ℂ] (Π i : ι, U i) := e.symm.toLinearMap.comp (f.comp e.toLinearMap)
  have htr : LinearMap.trace ℂ W f = LinearMap.trace ℂ (Π i : ι, U i) f' := by
    have hconj : e.toLinearMap.comp (f'.comp e.symm.toLinearMap) = f := by
      ext w; simp [f']
    rw [← hconj]
    exact LinearMap.trace_conj' f' e
  rw [htr]
  let b : ∀ i : ι, Basis (Fin (finrank ℂ (U i))) ℂ (U i) := fun i => Module.finBasis ℂ (U i)
  let B : Basis (Σ i : ι, Fin (finrank ℂ (U i))) ℂ (Π i : ι, U i) := Pi.basis b
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have hcomp : ∀ (k : Fin (finrank ℂ (U i))),
      e (B ⟨i, k⟩) = ((b i k : U i) : W) := by
    intro k
    have hB : B ⟨i, k⟩ = Pi.single i (b i k) := by
      simp [B, Pi.basis_apply]
    rw [hB]
    change DirectSum.coeLinearMap U ((DirectSum.linearEquivFunOnFintype ℂ ι (fun i => U i)).symm
      (Pi.single i (b i k))) = _
    rw [DirectSum.linearEquivFunOnFintype_symm_single]
    simp [DirectSum.coeLinearMap_of]
  have hfe : ∀ (k : Fin (finrank ℂ (U i))),
      f' (B ⟨i, k⟩) = Pi.single (σ i) ⟨f ((b i k : U i) : W), hmap i _ (b i k).2⟩ := by
    intro k
    apply e.injective
    simp only [f', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hcomp]
    change _ = DirectSum.coeLinearMap U ((DirectSum.linearEquivFunOnFintype ℂ ι (fun i => U i)).symm
      (Pi.single (σ i) ⟨f ((b i k : U i) : W), hmap i _ (b i k).2⟩))
    rw [DirectSum.linearEquivFunOnFintype_symm_single]
    simp [DirectSum.coeLinearMap_of]
  by_cases hσ : σ i = i
  · rw [dif_pos hσ]
    rw [LinearMap.trace_eq_matrix_trace ℂ (b i), Matrix.trace]
    simp only [Matrix.diag_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [LinearMap.toMatrix_apply, hfe k, B, Pi.basis_repr]
    have hsing : ∀ (j : ι) (hj : j = i) (v : U j),
        (Pi.single j v : Π t, U t) i = ⟨v.1, hj ▸ v.2⟩ := by
      rintro _ rfl v; simp
    rw [hsing (σ i) hσ ⟨f ((b i k : U i) : W), hmap i _ (b i k).2⟩]
    rfl
  · rw [dif_neg hσ]
    apply Finset.sum_eq_zero
    intro k _
    simp only [LinearMap.toMatrix_apply, hfe k, B, Pi.basis_repr]
    rw [Pi.single_eq_of_ne (Ne.symm hσ)]
    simp

/-- Every nontrivial finite-dimensional complex representation has an irreducible subrepresentation. -/
lemma exists_irred_subrep {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) (hnt : Nontrivial W) :
    ∃ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible := by
  suffices h : ∀ (n : ℕ) (U : Subrepresentation ρ), finrank ℂ U.toSubmodule = n →
      0 < n → ∃ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible by
    exact h (finrank ℂ (⊤ : Subrepresentation ρ).toSubmodule) ⊤ rfl (by
      change 0 < finrank ℂ (⊤ : Submodule ℂ W)
      rw [finrank_top]; exact Module.finrank_pos)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hdim hpos
    by_cases hirr : U.toRepresentation.IsIrreducible
    · exact ⟨U, hirr⟩
    · have hntU : Nontrivial U.toSubmodule := Module.nontrivial_of_finrank_pos (hdim ▸ hpos)
      have hbot_ne_top : (⊥ : Subrepresentation U.toRepresentation) ≠ ⊤ := by
        intro heq
        obtain ⟨x, hx⟩ := exists_ne (0 : U.toSubmodule)
        have : x ∈ (⊥ : Subrepresentation U.toRepresentation).toSubmodule := by rw [heq]; trivial
        exact hx this
      obtain ⟨T, hT_ne_bot, hT_ne_top⟩ :
          ∃ T : Subrepresentation U.toRepresentation, T ≠ ⊥ ∧ T ≠ ⊤ := by
        by_contra h; push Not at h
        have : Nontrivial (Subrepresentation U.toRepresentation) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
        have : IsSimpleOrder (Subrepresentation U.toRepresentation) := ⟨fun T => by
          by_cases h1 : T = ⊥
          · exact Or.inl h1
          · exact Or.inr (h T h1)⟩
        exact hirr this
      let S : Subrepresentation ρ :=
        ⟨T.toSubmodule.map U.toSubmodule.subtype, fun g v hv => by
          rcases hv with ⟨u, hu, rfl⟩
          exact ⟨U.toRepresentation g u, T.apply_mem_toSubmodule g hu, rfl⟩⟩
      have hS_pos : 0 < finrank ℂ S.toSubmodule := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        by_contra h; push Not at h
        apply hT_ne_bot
        apply Subrepresentation.toSubmodule_injective
        ext x
        change x ∈ T.toSubmodule ↔ x = 0
        exact ⟨fun hx => Subtype.ext (by
          simpa using congrArg Subtype.val (h ⟨x.1, ⟨x, hx, rfl⟩⟩)),
          fun hx => hx ▸ T.toSubmodule.zero_mem⟩
      have hS_lt : finrank ℂ S.toSubmodule < n := by
        rw [← hdim]
        have hlt_sub : T.toSubmodule < ⊤ := lt_top_iff_ne_top.mpr (fun h => hT_ne_top (by
          apply Subrepresentation.toSubmodule_injective; exact h))
        have hlt : finrank ℂ T.toSubmodule < finrank ℂ U.toSubmodule := by
          simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt_sub
        have heq : finrank ℂ S.toSubmodule = finrank ℂ T.toSubmodule :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.toSubmodule.subtype
            (Submodule.subtype_injective U.toSubmodule) T.toSubmodule).symm
        omega
      exact ih (finrank ℂ S.toSubmodule) hS_lt S rfl hS_pos

/-- Every irreducible complex representation of a finite nilpotent group is monomial (M-group theorem). -/
lemma nilpotent_irred_monomial :
    ∀ (n : ℕ) (H : Type) [Group H] [Fintype H] [Group.IsNilpotent H],
      Nat.card H = n →
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ρ : Representation ℂ H W) [ρ.IsIrreducible],
        ∃ (S : Subgroup H) (μ : S →* ℂˣ),
          ρ.character = indChar S (fun s => (μ s : ℂ)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H _ _ _ hcard W _ _ _ ρ hIrr
    -- Case 1: H is commutative -> dim W = 1
    by_cases hcomm : ∀ a b : H, a * b = b * a
    · haveI : IsMulCommutative H := ⟨⟨hcomm⟩⟩
      have hdim1 : finrank ℂ W = 1 :=
        Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
      have hdim1_pos : 0 < finrank ℂ W := by omega
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hdim1_pos
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      have hspan : ∀ w : W, ∃ c : ℂ, c • v = w := by
        intro w
        have h1 : Submodule.span ℂ {v} = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [hdim1, finrank_span_singleton hv]
        have hw : w ∈ Submodule.span ℂ {v} := h1 ▸ Submodule.mem_top
        exact Submodule.mem_span_singleton.mp hw
      choose lam hlam using fun h : H => hspan (ρ h v)
      have hlam_all : ∀ (h : H) (w : W), ρ h w = lam h • w := by
        intro h w
        obtain ⟨c, rfl⟩ := hspan w
        rw [map_smul, ← hlam h, smul_comm]
      have hlam_one : lam 1 = 1 := by
        have h1 := hlam 1
        simp only [map_one, Module.End.one_apply] at h1
        exact smul_left_injective ℂ hv (by simpa using h1)
      have hlam_mul : ∀ a b : H, lam (a * b) = lam a * lam b := by
        intro a b
        have h1 : lam (a * b) • v = (lam a * lam b) • v := by
          rw [hlam (a * b), map_mul, Module.End.mul_apply, ← hlam b, map_smul, ← hlam a, smul_smul, mul_comm]
        exact smul_left_injective ℂ hv h1
      have hlam_ne : ∀ h : H, lam h ≠ 0 := by
        intro h h0
        have := hlam_mul h h⁻¹
        rw [mul_inv_cancel, hlam_one, h0, zero_mul] at this
        exact one_ne_zero this
      let μ : (⊤ : Subgroup H) →* ℂˣ :=
        { toFun := fun h => Units.mk0 (lam h.1) (hlam_ne h.1)
          map_one' := Units.ext hlam_one
          map_mul' := fun a b => Units.ext (hlam_mul a.1 b.1) }
      refine ⟨⊤, μ, ?_⟩
      ext h
      have hchar : ρ.character h = lam h := by
        have hlin : ρ h = lam h • LinearMap.id := LinearMap.ext (hlam_all h)
        rw [Representation.character, hlin, map_smul, LinearMap.trace_id, hdim1]
        simp
      rw [hchar, indChar]
      have htop_card : Nat.card (⊤ : Subgroup H) = Fintype.card H := by
        rw [Subgroup.card_top, Nat.card_eq_fintype_card]
      rw [htop_card]
      simp only [Subgroup.mem_top, dif_pos, μ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
      have hconj : ∀ x : H, lam (x⁻¹ * h * x) = lam h := fun x => by
        rw [hlam_mul, hlam_mul, mul_comm (lam x⁻¹), mul_assoc, ← hlam_mul, inv_mul_cancel, hlam_one, mul_one]
      simp_rw [hconj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    -- Case 2: ρ.ker ≠ ⊥ -> pass to H ⧸ ρ.ker
    by_cases hker : ρ.ker ≠ ⊥
    · let N := ρ.ker
      have hN_card : 1 < Nat.card N := by
        by_contra h
        have hle : Nat.card N ≤ 1 := Nat.le_of_not_lt h
        apply hker
        rw [eq_bot_iff]
        intro x hx
        have hsub : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp hle
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨x, hx⟩ 1)
      have hQ_lt : Nat.card (H ⧸ N) < n := by
        rw [← hcard]
        have hmul := Subgroup.card_mul_index N
        rw [Subgroup.index_eq_card] at hmul
        have hQpos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        nlinarith
      let ρQ : Representation ℂ (H ⧸ N) W :=
        QuotientGroup.lift N ρ (fun x hx => by simpa [N] using hx)
      have hρQ_apply : ∀ h : H, ρQ (h : H ⧸ N) = ρ h := fun _ => rfl
      have hρQ_irr : ρQ.IsIrreducible := by
        let e : Subrepresentation ρ ≃o Subrepresentation ρQ :=
          { toFun := fun S => ⟨S.toSubmodule, fun q v hv => by
              obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
              exact S.apply_mem_toSubmodule h hv⟩
            invFun := fun T => ⟨T.toSubmodule, fun h v hv => T.apply_mem_toSubmodule (h : H ⧸ N) hv⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact e.isSimpleOrder_iff.mp hIrr
      haveI : ρQ.IsIrreducible := hρQ_irr
      obtain ⟨SQ, μQ, hSQ⟩ := ih (Nat.card (H ⧸ N)) hQ_lt (H ⧸ N) rfl W ρQ
      let S : Subgroup H := SQ.comap (QuotientGroup.mk' N)
      let μ' : S →* ℂˣ :=
        { toFun := fun s => μQ ⟨(s.1 : H ⧸ N), s.2⟩
          map_one' := by
            have : (⟨((1 : S).1 : H ⧸ N), (1 : S).2⟩ : SQ) = 1 := Subtype.ext (by simp)
            rw [this, map_one]
          map_mul' := fun a b => by
            rw [← map_mul]; congr 1 }
      refine ⟨S, μ', ?_⟩
      ext h
      have hchar : ρ.character h = ρQ.character (h : H ⧸ N) := rfl
      rw [hchar, hSQ, indChar, indChar]
      have hN_le_S : N ≤ S := fun x hx => by
        change (x : H ⧸ N) ∈ SQ
        rw [(QuotientGroup.eq_one_iff x).mpr hx]
        exact SQ.one_mem
      have hcardS : Nat.card S = Nat.card SQ * Nat.card N := by
        have hsurj : Function.Surjective (fun s : S => (⟨(s.1 : H ⧸ N), s.2⟩ : SQ)) := by
          rintro ⟨q, hq⟩
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          exact ⟨⟨x, hq⟩, rfl⟩
        let f : S →* SQ :=
          { toFun := fun s => ⟨(s.1 : H ⧸ N), s.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        have hker_f : Nat.card f.ker = Nat.card N := by
          refine Nat.card_congr
            { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
              invFun := fun x => ⟨⟨x.1, hN_le_S x.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr x.2)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have h1 := Subgroup.card_mul_index f.ker
        rw [Subgroup.index_eq_card, hker_f,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv, mul_comm] at h1
        exact h1.symm
      rw [hcardS]
      let rep : H ⧸ N → H := Quotient.out
      have hrep : ∀ q : H ⧸ N, (rep q : H ⧸ N) = q := fun q => Quotient.out_eq q
      let φ : (H ⧸ N) × N ≃ H :=
        { toFun := fun p => rep p.1 * p.2
          invFun := fun x => ⟨(x : H ⧸ N), ⟨(rep (x : H ⧸ N))⁻¹ * x,
            QuotientGroup.eq.mp (by rw [hrep])⟩⟩
          left_inv := fun ⟨q, u⟩ => by
            have h1 : ((rep q * u : H) : H ⧸ N) = q := by
              rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u.1).mpr u.2, mul_one, hrep q]
            exact Prod.ext h1 (Subtype.ext (by simp [h1]))
          right_inv := fun x => by simp }
      rw [← φ.sum_comp, Fintype.sum_prod_type]
      have hfiber : ∀ (q : H ⧸ N) (u : N),
          (if hx : (rep q * u)⁻¹ * h * (rep q * u) ∈ S
            then (μ' ⟨(rep q * u)⁻¹ * h * (rep q * u), hx⟩ : ℂ) else 0) =
          (if hq : q⁻¹ * (h : H ⧸ N) * q ∈ SQ
            then (μQ ⟨q⁻¹ * (h : H ⧸ N) * q, hq⟩ : ℂ) else 0) := by
        intro q u
        have hqeq : (((rep q * u)⁻¹ * h * (rep q * u) : H) : H ⧸ N) = q⁻¹ * (h : H ⧸ N) * q := by
          have hu1 : ((u : H) : H ⧸ N) = 1 := (QuotientGroup.eq_one_iff u.1).mpr u.2
          have h1 : ((rep q * u : H) : H ⧸ N) = q := by
            rw [QuotientGroup.mk_mul, hu1, mul_one, hrep q]
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1]
        by_cases hq : q⁻¹ * (h : H ⧸ N) * q ∈ SQ
        · have hx : (rep q * u)⁻¹ * h * (rep q * u) ∈ S := by
            change (((rep q * u)⁻¹ * h * (rep q * u) : H) : H ⧸ N) ∈ SQ
            rwa [hqeq]
          rw [dif_pos hx, dif_pos hq]
          simp only [μ', MonoidHom.coe_mk, OneHom.coe_mk]
          congr 2
          exact Subtype.ext hqeq
        · have hx : ¬ ((rep q * u)⁻¹ * h * (rep q * u) ∈ S) := by
            intro hmem
            apply hq
            rw [← hqeq]
            exact hmem
          rw [dif_neg hx, dif_neg hq]
      have hφ : ∀ (q : H ⧸ N) (u : N), φ (q, u) = rep q * u := fun _ _ => rfl
      simp_rw [hφ, hfiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        Nat.card_eq_fintype_card]
      have hNne : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      push_cast
      field_simp [hNne]
    -- Case 3: H non-abelian, ρ faithful!
    · push Not at hker
      let Z := Subgroup.center H
      have hZ_ne_top : Z ≠ ⊤ := by
        intro htop
        apply hcomm
        intro a b
        have ha : a ∈ Z := htop ▸ Subgroup.mem_top a
        exact (Subgroup.mem_center_iff.mp ha b).symm
      haveI : Nontrivial (H ⧸ Z) := by
        obtain ⟨x, hx⟩ : ∃ x : H, x ∉ Z := by
          by_contra h; push Not at h
          exact hZ_ne_top (eq_top_iff.mpr fun x _ => h x)
        exact ⟨⟨(x : H ⧸ Z), 1, fun heq => hx ((QuotientGroup.eq_one_iff x).mp heq)⟩⟩
      have hCZ_ne : Subgroup.center (H ⧸ Z) ≠ ⊥ := Group.IsNilpotent.center_ne_bot (H ⧸ Z)
      obtain ⟨zQ, hzQ_mem, hzQ_ne⟩ : ∃ zQ ∈ Subgroup.center (H ⧸ Z), zQ ≠ 1 := by
        by_contra h; push Not at h
        exact hCZ_ne (eq_bot_iff.mpr fun x hx => h x hx)
      obtain ⟨a, ha_eq⟩ := QuotientGroup.mk_surjective zQ
      have ha_notZ : a ∉ Z := fun haZ => hzQ_ne (ha_eq ▸ (QuotientGroup.eq_one_iff a).mpr haZ)
      let A : Subgroup H := Z ⊔ Subgroup.zpowers a
      have hA_notZ : ¬ A ≤ Z := fun hle => ha_notZ (hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers a)))
      have hA_comm : ∀ x y : A, x * y = y * x := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        apply Subtype.ext
        change x * y = y * x
        -- Every element of Z ⊔ zpowers a has form z * a^k since Z is central
        have hmem_form : ∀ u ∈ A, ∃ z ∈ Z, ∃ k : ℤ, u = z * a ^ k := by
          intro u hu
          have hset : A ≤ { carrier := { u | ∃ z ∈ Z, ∃ k : ℤ, u = z * a ^ k }
                            mul_mem' := by
                              rintro _ _ ⟨z₁, hz₁, k₁, rfl⟩ ⟨z₂, hz₂, k₂, rfl⟩
                              refine ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, k₁ + k₂, ?_⟩
                              have hc : a ^ k₁ * z₂ = z₂ * a ^ k₁ := Subgroup.mem_center_iff.mp hz₂ (a ^ k₁)
                              rw [zpow_add, mul_assoc, ← mul_assoc (a ^ k₁), hc, mul_assoc, mul_assoc]
                            one_mem' := ⟨1, Z.one_mem, 0, by simp⟩
                            inv_mem' := by
                              rintro _ ⟨z, hz, k, rfl⟩
                              refine ⟨z⁻¹, Z.inv_mem hz, -k, ?_⟩
                              rw [mul_inv_rev, zpow_neg]
                              exact Subgroup.mem_center_iff.mp (Z.inv_mem hz) (a ^ k)⁻¹ } := by
            refine sup_le ?_ ?_
            · intro z hz; exact ⟨z, hz, 0, by simp⟩
            · rintro _ ⟨k, rfl⟩; exact ⟨1, Z.one_mem, k, by simp⟩
          exact hset hu
        obtain ⟨z₁, hz₁, k₁, rfl⟩ := hmem_form x hx
        obtain ⟨z₂, hz₂, k₂, rfl⟩ := hmem_form y hy
        have h1 : a ^ k₁ * z₂ = z₂ * a ^ k₁ := Subgroup.mem_center_iff.mp hz₂ _
        have h2 : a ^ k₂ * z₁ = z₁ * a ^ k₂ := Subgroup.mem_center_iff.mp hz₁ _
        have h3 : z₁ * z₂ = z₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ z₂).symm
        calc (z₁ * a ^ k₁) * (z₂ * a ^ k₂)
            = z₁ * (a ^ k₁ * z₂) * a ^ k₂ := by group
          _ = z₁ * (z₂ * a ^ k₁) * a ^ k₂ := by rw [h1]
          _ = (z₁ * z₂) * (a ^ k₁ * a ^ k₂) := by group
          _ = (z₂ * z₁) * (a ^ k₂ * a ^ k₁) := by rw [h3, ← zpow_add, ← zpow_add, add_comm]
          _ = z₂ * (z₁ * a ^ k₂) * a ^ k₁ := by group
          _ = z₂ * (a ^ k₂ * z₁) * a ^ k₁ := by rw [← h2]
          _ = (z₂ * a ^ k₂) * (z₁ * a ^ k₁) := by group
      have hA_norm : A.Normal := by
        constructor
        intro u hu g
        have hmem_form : ∀ v ∈ A, ∃ z ∈ Z, ∃ k : ℤ, v = z * a ^ k := by
          intro v hv
          have hset : A ≤ { carrier := { v | ∃ z ∈ Z, ∃ k : ℤ, v = z * a ^ k }
                            mul_mem' := by
                              rintro _ _ ⟨z₁, hz₁, k₁, rfl⟩ ⟨z₂, hz₂, k₂, rfl⟩
                              refine ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, k₁ + k₂, ?_⟩
                              have hc : a ^ k₁ * z₂ = z₂ * a ^ k₁ := Subgroup.mem_center_iff.mp hz₂ (a ^ k₁)
                              rw [zpow_add, mul_assoc, ← mul_assoc (a ^ k₁), hc, mul_assoc, mul_assoc]
                            one_mem' := ⟨1, Z.one_mem, 0, by simp⟩
                            inv_mem' := by
                              rintro _ ⟨z, hz, k, rfl⟩
                              refine ⟨z⁻¹, Z.inv_mem hz, -k, ?_⟩
                              rw [mul_inv_rev, zpow_neg]
                              exact Subgroup.mem_center_iff.mp (Z.inv_mem hz) (a ^ k)⁻¹ } := by
            refine sup_le ?_ ?_
            · intro z hz; exact ⟨z, hz, 0, by simp⟩
            · rintro _ ⟨k, rfl⟩; exact ⟨1, Z.one_mem, k, by simp⟩
          exact hset hv
        obtain ⟨z, hz, k, rfl⟩ := hmem_form u hu
        have hgag : g * a * g⁻¹ ∈ A := by
          have hcommQ : ((g * a * g⁻¹ * a⁻¹ : H) : H ⧸ Z) = 1 := by
            simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ha_eq]
            have hc := Subgroup.mem_center_iff.mp hzQ_mem (g : H ⧸ Z)
            rw [hc]
            group
          have hmemZ : g * a * g⁻¹ * a⁻¹ ∈ Z := (QuotientGroup.eq_one_iff _).mp hcommQ
          have heq : g * a * g⁻¹ = (g * a * g⁻¹ * a⁻¹) * a := by group
          rw [heq]
          exact A.mul_mem (Subgroup.mem_sup_left hmemZ) (Subgroup.mem_sup_right (Subgroup.mem_zpowers a))
        have hgzg : g * z * g⁻¹ = z := by
          rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
        have hconj : g * (z * a ^ k) * g⁻¹ = (g * z * g⁻¹) * (g * a * g⁻¹) ^ k := by
          rw [conj_zpow]; group
        rw [hconj, hgzg]
        exact A.mul_mem (Subgroup.mem_sup_left hz) (A.zpow_mem hgag k)
      -- Restrict ρ to A, find an irreducible A-subrep -> 1-dim -> eigenspace V_μ ≠ ⊥
      let ρA : Representation ℂ A W := ρ.comp A.subtype
      have hntW : Nontrivial W := by
        by_contra h
        have : Subsingleton W := not_nontrivial_iff_subsingleton.mp h
        have : Subsingleton (Subrepresentation ρ) := ⟨fun S₁ S₂ => by
          apply Subrepresentation.toSubmodule_injective
          ext x; simp [Subsingleton.elim x 0]⟩
        exact false_of_nontrivial_of_subsingleton (Subrepresentation ρ)
      obtain ⟨SA, hSA_irr⟩ := exists_irred_subrep ρA hntW
      haveI : IsMulCommutative A := ⟨⟨hA_comm⟩⟩
      have hSA_dim1 : finrank ℂ SA.toSubmodule = 1 :=
        Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative SA.toRepresentation
      have hSA_dim1_pos : 0 < finrank ℂ SA.toSubmodule := by omega
      have : Nontrivial SA.toSubmodule := Module.nontrivial_of_finrank_pos hSA_dim1_pos
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : SA.toSubmodule)
      have hSA_span : ∀ w : SA.toSubmodule, ∃ c : ℂ, c • v₀ = w := by
        intro w
        have h1 : Submodule.span ℂ {v₀} = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [hSA_dim1, finrank_span_singleton hv₀]
        exact Submodule.mem_span_singleton.mp (h1 ▸ Submodule.mem_top)
      choose μf hμf using fun x : A => hSA_span (SA.toRepresentation x v₀)
      have hμf_one : μf 1 = 1 :=
        smul_left_injective ℂ hv₀ (by simpa using hμf 1)
      have hμf_mul : ∀ x y : A, μf (x * y) = μf x * μf y := fun x y =>
        smul_left_injective ℂ hv₀ (by
          change μf (x * y) • v₀ = (μf x * μf y) • v₀
          rw [hμf (x * y), map_mul, Module.End.mul_apply, ← hμf y, map_smul, ← hμf x, smul_smul, mul_comm])
      have hμf_ne : ∀ x : A, μf x ≠ 0 := fun x h0 => by
        have := hμf_mul x x⁻¹
        rw [mul_inv_cancel, hμf_one, h0, zero_mul] at this
        exact one_ne_zero this
      let μ : A →* ℂˣ :=
        { toFun := fun x => Units.mk0 (μf x) (hμf_ne x)
          map_one' := Units.ext hμf_one
          map_mul' := fun x y => Units.ext (hμf_mul x y) }
      have hv₀_mem : v₀.1 ∈ eigenspace ρA μ := fun x => by
        have h1 := congrArg Subtype.val (hμf x)
        exact h1.symm
      have hVμ_ne_bot : eigenspace ρA μ ≠ ⊥ := fun hbot => by
        have : v₀.1 = 0 := by
          have := hv₀_mem; rw [hbot] at this; exact this
        exact hv₀ (Subtype.ext this)
      -- Conjugate character `μ^g`
      let conjChar : H → (A →* ℂˣ) := fun g =>
        { toFun := fun x => μ ⟨g⁻¹ * x.1 * g, by
            have := hA_norm.conj_mem x.1 x.2 g⁻¹; simpa [inv_inv] using this⟩
          map_one' := by
            have : (⟨g⁻¹ * (1 : A).1 * g, by
              have := hA_norm.conj_mem (1 : A).1 (1 : A).2 g⁻¹; simpa using this⟩ : A) = 1 := by
              apply Subtype.ext; simp
            rw [this, map_one]
          map_mul' := fun x y => by
            rw [← map_mul]; congr 1; apply Subtype.ext
            change g⁻¹ * (x.1 * y.1) * g = (g⁻¹ * x.1 * g) * (g⁻¹ * y.1 * g)
            group }
      -- Inertia subgroup T = { g : H | conjChar g = μ }
      let T : Subgroup H :=
        { carrier := { g : H | conjChar g = μ }
          one_mem' := by ext x; simp [conjChar]
          mul_mem' := fun {g₁ g₂} h₁ h₂ => by
            apply MonoidHom.ext; intro x
            change μ ⟨(g₁ * g₂)⁻¹ * x.1 * (g₁ * g₂), _⟩ = μ x
            have heq : (⟨(g₁ * g₂)⁻¹ * x.1 * (g₁ * g₂), by
                have := hA_norm.conj_mem x.1 x.2 (g₁ * g₂)⁻¹; simpa using this⟩ : A) =
              ⟨g₂⁻¹ * (g₁⁻¹ * x.1 * g₁) * g₂, by
                have h1 := hA_norm.conj_mem x.1 x.2 g₁⁻¹
                have h2 := hA_norm.conj_mem _ h1 g₂⁻¹
                simpa using h2⟩ := by apply Subtype.ext; group
            rw [heq]
            have h2' := congrArg (fun f : A →* ℂˣ => f ⟨g₁⁻¹ * x.1 * g₁, by
              have := hA_norm.conj_mem x.1 x.2 g₁⁻¹; simpa using this⟩) h₂
            have h1' := congrArg (fun f : A →* ℂˣ => f x) h₁
            exact h2'.trans h1'
          inv_mem' := fun {g} hg => by
            apply MonoidHom.ext; intro x
            have h1 := congrArg (fun f : A →* ℂˣ => f ⟨g * x.1 * g⁻¹, hA_norm.conj_mem x.1 x.2 g⟩) hg
            have heq : (⟨g⁻¹ * (g * x.1 * g⁻¹) * g, by
              have := hA_norm.conj_mem _ (hA_norm.conj_mem x.1 x.2 g) g⁻¹; simpa using this⟩ : A) = x := by
              apply Subtype.ext; group
            change μ ⟨g⁻¹⁻¹ * x.1 * g⁻¹, _⟩ = μ x
            have heq2 : (⟨g⁻¹⁻¹ * x.1 * g⁻¹, by
              have := hA_norm.conj_mem x.1 x.2 g⁻¹⁻¹; simpa using this⟩ : A) =
              ⟨g * x.1 * g⁻¹, hA_norm.conj_mem x.1 x.2 g⟩ := by apply Subtype.ext; simp
            rw [heq2, ← h1]
            change μ ⟨g⁻¹ * (g * x.1 * g⁻¹) * g, _⟩ = μ x
            congr 1 }
      have hmap_eig : ∀ (g h : H) (v : W), v ∈ eigenspace ρA (conjChar h) →
          ρ g v ∈ eigenspace ρA (conjChar (g * h)) := by
        intro g h v hv x
        change ρ x.1 (ρ g v) = (conjChar (g * h) x : ℂ) • ρ g v
        have h1 : x.1 * g = g * (g⁻¹ * x.1 * g) := by group
        have hmem : g⁻¹ * x.1 * g ∈ A := by
          have := hA_norm.conj_mem x.1 x.2 g⁻¹; simpa using this
        have hv' : ρ (g⁻¹ * x.1 * g) v = (conjChar h ⟨g⁻¹ * x.1 * g, hmem⟩ : ℂ) • v :=
          hv ⟨g⁻¹ * x.1 * g, hmem⟩
        calc ρ x.1 (ρ g v)
            = (ρ (x.1 * g)) v := by rw [map_mul]; rfl
          _ = (ρ (g * (g⁻¹ * x.1 * g))) v := by rw [h1]
          _ = ρ g (ρ (g⁻¹ * x.1 * g) v) := by rw [map_mul]; rfl
          _ = ρ g ((conjChar h ⟨g⁻¹ * x.1 * g, hmem⟩ : ℂ) • v) := by rw [hv']
          _ = (conjChar h ⟨g⁻¹ * x.1 * g, hmem⟩ : ℂ) • ρ g v := map_smul _ _ _
          _ = (conjChar (g * h) x : ℂ) • ρ g v := by
            congr 2
            change μ ⟨h⁻¹ * (g⁻¹ * x.1 * g) * h, _⟩ = μ ⟨(g * h)⁻¹ * x.1 * (g * h), _⟩
            congr 1; apply Subtype.ext; group
      have hT_ne_top : T ≠ ⊤ := by
        intro hTtop
        have hinv : ∀ g : H, ∀ v ∈ eigenspace ρA μ, ρ g v ∈ eigenspace ρA μ := by
          intro g v hv
          have hgT_mem : g ∈ T := hTtop ▸ Subgroup.mem_top g
          have hgT : conjChar g = μ := hgT_mem
          have h1 : eigenspace ρA μ = eigenspace ρA (conjChar 1) := by
            congr 1; apply MonoidHom.ext; intro x; simp [conjChar]
          have h2 : conjChar (g * 1) = μ := by simpa using hgT
          rw [← h2]
          exact hmap_eig g 1 v (h1 ▸ hv)
        let Sμ : Subrepresentation ρ := ⟨eigenspace ρA μ, hinv⟩
        have hSμ_ne_bot : Sμ ≠ ⊥ := fun h => hVμ_ne_bot (congrArg Subrepresentation.toSubmodule h)
        have hSμ_top : Sμ = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top Sμ).resolve_left hSμ_ne_bot
        apply hA_notZ
        intro x hx
        rw [Subgroup.mem_center_iff]
        intro g
        have hscalar : ∀ w : W, ρ x w = (μ ⟨x, hx⟩ : ℂ) • w := fun w => by
          have hw : w ∈ eigenspace ρA μ := by
            change w ∈ Sμ.toSubmodule; rw [hSμ_top]; trivial
          exact hw ⟨x, hx⟩
        have hcomm_ρ : ρ (g * x * g⁻¹ * x⁻¹) = 1 := by
          apply LinearMap.ext; intro w
          have hinv_s : ∀ u : W, ρ x⁻¹ u = ((μ ⟨x, hx⟩ : ℂ)⁻¹) • u := fun u => by
            have := hscalar (ρ x⁻¹ u)
            rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at this
            calc ρ x⁻¹ u = ((μ ⟨x, hx⟩ : ℂ)⁻¹) • ((μ ⟨x, hx⟩ : ℂ) • ρ x⁻¹ u) := by
                  rw [smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
              _ = ((μ ⟨x, hx⟩ : ℂ)⁻¹) • u := by rw [← this]
          calc ρ (g * x * g⁻¹ * x⁻¹) w
              = ρ g (ρ x (ρ g⁻¹ (ρ x⁻¹ w))) := by simp only [map_mul, Module.End.mul_apply]
            _ = ρ g (ρ x (ρ g⁻¹ (((μ ⟨x, hx⟩ : ℂ)⁻¹) • w))) := by rw [hinv_s]
            _ = ((μ ⟨x, hx⟩ : ℂ)⁻¹) • ((μ ⟨x, hx⟩ : ℂ) • ρ g (ρ g⁻¹ w)) := by
                  rw [map_smul, map_smul, hscalar, map_smul, map_smul]
            _ = w := by
                  rw [smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul,
                    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        have hker_mem : g * x * g⁻¹ * x⁻¹ ∈ ρ.ker := hcomm_ρ
        rw [hker] at hker_mem
        have h1 : g * x * g⁻¹ * x⁻¹ = 1 := hker_mem
        calc g * x = (g * x * g⁻¹ * x⁻¹) * x * g := by group
          _ = 1 * x * g := by rw [h1]
          _ = x * g := by group
      have hT_lt : Nat.card T < n := by
        rw [← hcard]
        have hidx_pos : 0 < T.index := by
          rw [Subgroup.index_eq_card]; exact Nat.card_pos
        have hidx : 1 < T.index := by
          by_contra h
          have hle : T.index ≤ 1 := Nat.le_of_not_lt h
          have h1 : T.index = 1 := le_antisymm hle hidx_pos
          exact hT_ne_top (Subgroup.index_eq_one.mp h1)
        have hmul := Subgroup.card_mul_index T
        have hTpos : 0 < Nat.card T := Nat.card_pos
        nlinarith
      -- Quotient-indexed characters `μQ : H ⧸ T → (A →* ℂˣ)`
      have hconj_eq : ∀ g₁ g₂ : H, conjChar g₁ = conjChar g₂ ↔ (g₁ : H ⧸ T) = (g₂ : H ⧸ T) := by
        intro g₁ g₂
        rw [QuotientGroup.eq]
        constructor
        · intro heq
          show conjChar (g₁⁻¹ * g₂) = μ
          ext x
          have h1 := congrArg (fun f : A →* ℂˣ => f ⟨g₁ * x.1 * g₁⁻¹, hA_norm.conj_mem x.1 x.2 g₁⟩) heq
          have hl : conjChar g₁ ⟨g₁ * x.1 * g₁⁻¹, hA_norm.conj_mem x.1 x.2 g₁⟩ = μ x := by
            change μ ⟨g₁⁻¹ * (g₁ * x.1 * g₁⁻¹) * g₁, _⟩ = μ x
            congr 1; apply Subtype.ext; group
          have hr : conjChar g₂ ⟨g₁ * x.1 * g₁⁻¹, hA_norm.conj_mem x.1 x.2 g₁⟩ =
              conjChar (g₁⁻¹ * g₂) x := by
            change μ ⟨g₂⁻¹ * (g₁ * x.1 * g₁⁻¹) * g₂, _⟩ = μ ⟨(g₁⁻¹ * g₂)⁻¹ * x.1 * (g₁⁻¹ * g₂), _⟩
            congr 1; apply Subtype.ext; group
          rw [← hr, ← h1, hl]
        · intro hmem
          have hmem' : conjChar (g₁⁻¹ * g₂) = μ := hmem
          ext x
          have h1 := congrArg (fun f : A →* ℂˣ => f ⟨g₁⁻¹ * x.1 * g₁, by
            have := hA_norm.conj_mem x.1 x.2 g₁⁻¹; simpa using this⟩) hmem'
          have hl : conjChar (g₁⁻¹ * g₂) ⟨g₁⁻¹ * x.1 * g₁, by
              have := hA_norm.conj_mem x.1 x.2 g₁⁻¹; simpa using this⟩ = conjChar g₂ x := by
            change μ ⟨(g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x.1 * g₁) * (g₁⁻¹ * g₂), _⟩ = μ ⟨g₂⁻¹ * x.1 * g₂, _⟩
            congr 1; apply Subtype.ext; group
          rw [← hl, h1]; rfl
      let rep : H ⧸ T → H := Quotient.out
      have hrep : ∀ q : H ⧸ T, (rep q : H ⧸ T) = q := fun q => Quotient.out_eq q
      let μq : H ⧸ T → (A →* ℂˣ) := fun q => conjChar (rep q)
      have hμq_inj : Function.Injective μq := fun q₁ q₂ h => by
        rw [← hrep q₁, ← hrep q₂]
        exact (hconj_eq (rep q₁) (rep q₂)).mp h
      have hμq_mk : ∀ g : H, μq (g : H ⧸ T) = conjChar g := fun g =>
        (hconj_eq (rep (g : H ⧸ T)) g).mpr (hrep _)
      let U : H ⧸ T → Submodule ℂ W := fun q => eigenspace ρA (μq q)
      have hU_ind : iSupIndep U := eigenspaces_iSupIndep ρA μq hμq_inj
      have hU_map : ∀ (g : H) (q : H ⧸ T) (v : W), v ∈ U q → ρ g v ∈ U (g • q) := by
        intro g q v hv
        have h1 : g • q = ((g * rep q : H) : H ⧸ T) := by
          change g • q = g • (rep q : H ⧸ T); rw [hrep q]
        rw [h1]
        change ρ g v ∈ eigenspace ρA (μq ((g * rep q : H) : H ⧸ T))
        rw [hμq_mk]
        exact hmap_eig g (rep q) v hv
      let q1 : H ⧸ T := ((1 : H) : H ⧸ T)
      have hU_top : ⨆ q : H ⧸ T, U q = ⊤ := by
        let Ssup : Subrepresentation ρ :=
          ⟨⨆ q : H ⧸ T, U q, fun g v hv => by
            induction hv using Submodule.iSup_induction' with
            | mem q x hx => exact Submodule.mem_iSup_of_mem (g • q) (hU_map g q x hx)
            | zero => simp
            | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy⟩
        have hSsup_ne_bot : Ssup ≠ ⊥ := by
          intro hbot
          apply hVμ_ne_bot
          rw [eq_bot_iff]
          intro v hv
          have h1 : v ∈ U q1 := by
            change v ∈ eigenspace ρA (μq ((1 : H) : H ⧸ T))
            rw [hμq_mk]
            have hconj1 : conjChar 1 = μ := by apply MonoidHom.ext; intro x; simp [conjChar]
            rwa [hconj1]
          have h2 : v ∈ Ssup.toSubmodule := Submodule.mem_iSup_of_mem q1 h1
          rw [hbot] at h2
          exact h2
        have htop := (IsSimpleOrder.eq_bot_or_eq_top Ssup).resolve_left hSsup_ne_bot
        exact congrArg Subrepresentation.toSubmodule htop
      have hU1_eq : U q1 = eigenspace ρA μ := by
        change eigenspace ρA (μq ((1 : H) : H ⧸ T)) = eigenspace ρA μ
        rw [hμq_mk]; congr 1; apply MonoidHom.ext; intro x; simp [conjChar]
      let ρT : Representation ℂ T (U q1) :=
        { toFun := fun t => (ρ t.1).restrict (fun v hv => by
            have hfix : t.1 • q1 = q1 := by
              change ((t.1 * 1 : H) : H ⧸ T) = ((1 : H) : H ⧸ T)
              exact QuotientGroup.eq.mpr (by simpa using T.inv_mem t.2)
            exact hfix ▸ hU_map t.1 q1 v hv)
          map_one' := by ext ⟨v, hv⟩; simp
          map_mul' := fun t₁ t₂ => by ext ⟨v, hv⟩; simp }
      have hρT_irr : ρT.IsIrreducible := by
        have hntU1 : Nontrivial (U q1) := by
          rw [hU1_eq]
          exact ⟨⟨⟨v₀.1, hv₀_mem⟩, 0, fun h => hv₀ (Subtype.ext (by simpa using congrArg Subtype.val h))⟩⟩
        have hbot_ne_top : (⊥ : Subrepresentation ρT) ≠ ⊤ := by
          intro h
          obtain ⟨x, hx⟩ := exists_ne (0 : U q1)
          have : x ∈ (⊥ : Subrepresentation ρT).toSubmodule := by rw [h]; trivial
          exact hx this
        haveI : Nontrivial (Subrepresentation ρT) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
        refine ⟨fun ST => ?_⟩
        by_cases hST_bot : ST = ⊥
        · exact Or.inl hST_bot
        · right
          let S0 : Submodule ℂ W := ST.toSubmodule.map (U q1).subtype
          have hS0_le : S0 ≤ U q1 := Submodule.map_subtype_le _ _
          have hS0_T : ∀ t : T, ∀ v ∈ S0, ρ t.1 v ∈ S0 := by
            intro t v hv
            rcases hv with ⟨u, hu, rfl⟩
            exact ⟨ρT t u, ST.apply_mem_toSubmodule t hu, rfl⟩
          have hS0_rep : ∀ g : H, S0.map (ρ g) = S0.map (ρ (rep (g : H ⧸ T))) := by
            intro g
            have ht : (rep (g : H ⧸ T))⁻¹ * g ∈ T := QuotientGroup.eq.mp (hrep _)
            ext w
            simp only [Submodule.mem_map]
            constructor
            · rintro ⟨v, hv, rfl⟩
              refine ⟨ρ ((rep (g : H ⧸ T))⁻¹ * g) v, hS0_T ⟨_, ht⟩ v hv, ?_⟩
              rw [← Module.End.mul_apply, ← map_mul]
              simp
            · rintro ⟨v, hv, rfl⟩
              refine ⟨ρ (g⁻¹ * rep (g : H ⧸ T)) v, hS0_T ⟨_, T.inv_mem ht |> fun h => by simpa [mul_inv_rev] using h⟩ v hv, ?_⟩
              rw [← Module.End.mul_apply, ← map_mul]
              simp
          let Wsub : Subrepresentation ρ :=
            ⟨⨆ q : H ⧸ T, S0.map (ρ (rep q)), fun g v hv => by
              induction hv using Submodule.iSup_induction' with
              | mem q x hx =>
                rcases hx with ⟨y, hy, rfl⟩
                have h1 : ρ g (ρ (rep q) y) ∈ S0.map (ρ (g * rep q)) :=
                  ⟨y, hy, by rw [map_mul]; rfl⟩
                rw [hS0_rep (g * rep q)] at h1
                exact Submodule.mem_iSup_of_mem ((g * rep q : H) : H ⧸ T) h1
              | zero => simp
              | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy⟩
          have hWsub_ne_bot : Wsub ≠ ⊥ := by
            intro hbot
            apply hST_bot
            apply Subrepresentation.toSubmodule_injective
            ext ⟨x, hx⟩
            change ⟨x, hx⟩ ∈ ST.toSubmodule ↔ (⟨x, hx⟩ : U q1) = 0
            constructor
            · intro hxST
              have hxS0 : x ∈ S0 := ⟨⟨x, hx⟩, hxST, rfl⟩
              have hx1 : x ∈ S0.map (ρ 1) := ⟨x, hxS0, by simp⟩
              rw [hS0_rep 1] at hx1
              have hxW : x ∈ Wsub.toSubmodule := Submodule.mem_iSup_of_mem q1 hx1
              rw [hbot] at hxW
              exact Subtype.ext hxW
            · intro h0; rw [h0]; exact ST.toSubmodule.zero_mem
          have hWsub_top : Wsub = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top Wsub).resolve_left hWsub_ne_bot
          apply Subrepresentation.toSubmodule_injective
          change ST.toSubmodule = ⊤
          rw [eq_top_iff]
          intro ⟨x, hx⟩ _
          have hxW : x ∈ ⨆ q : H ⧸ T, S0.map (ρ (rep q)) := by
            have htop_sub : Wsub.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hWsub_top
            change x ∈ Wsub.toSubmodule
            rw [htop_sub]
            trivial
          have hle_U : ∀ q : H ⧸ T, S0.map (ρ (rep q)) ≤ U q := fun q => by
            rintro _ ⟨y, hy, rfl⟩
            have h1 : rep q • q1 = q := by
              change ((rep q * 1 : H) : H ⧸ T) = q; rw [mul_one, hrep q]
            have hm := hU_map (rep q) q1 y (hS0_le hy)
            rwa [h1] at hm
          have hsplit : (⨆ q : H ⧸ T, S0.map (ρ (rep q))) =
              S0.map (ρ (rep q1)) ⊔ ⨆ (q : H ⧸ T) (_ : q ≠ q1), S0.map (ρ (rep q)) := by
            apply le_antisymm
            · refine iSup_le fun q => ?_
              by_cases hq : q = q1
              · subst hq; exact le_sup_left
              · exact le_trans (le_iSup₂ (f := fun q (_ : q ≠ q1) => S0.map (ρ (rep q))) q hq) le_sup_right
            · refine sup_le (le_iSup (fun q => S0.map (ρ (rep q))) q1)
                (iSup₂_le fun q _ => le_iSup (fun q => S0.map (ρ (rep q))) q)
          rw [hsplit] at hxW
          rcases Submodule.mem_sup.mp hxW with ⟨y, hy, z, hz, rfl⟩
          have hz_U : z ∈ ⨆ (q : H ⧸ T) (_ : q ≠ q1), U q := by
            have hle : (⨆ (q : H ⧸ T) (_ : q ≠ q1), S0.map (ρ (rep q))) ≤
                ⨆ (q : H ⧸ T) (_ : q ≠ q1), U q :=
              iSup₂_mono fun q _ => hle_U q
            exact hle hz
          have hy_U : y ∈ U q1 := hle_U q1 hy
          have hz_U1 : z ∈ U q1 := by
            have : y + z - y ∈ U q1 := (U q1).sub_mem hx hy_U
            simpa using this
          have hdisj := (iSupIndep_def.mp hU_ind) q1
          have hz0 : z = 0 := Submodule.disjoint_def.mp hdisj z hz_U1 hz_U
          have hyS0 : y ∈ S0 := by
            have h1 : S0.map (ρ (rep q1)) = S0.map (ρ 1) := (hS0_rep 1).symm
            rw [h1] at hy
            rcases hy with ⟨w, hw, rfl⟩
            simpa using hw
          rcases hyS0 with ⟨u, hu, huv⟩
          have : (⟨y + z, hx⟩ : U q1) = u := Subtype.ext (show y + z = u.1 by rw [hz0, add_zero]; exact huv.symm)
          rwa [this]
      have hchar_ind : ρ.character = indChar T ρT.character := by
        ext h
        let σ : Equiv.Perm (H ⧸ T) := MulAction.toPerm h
        have htr := trace_of_iSupIndep_perm U hU_ind hU_top (ρ h) σ (fun q v hv => hU_map h q v hv)
        change LinearMap.trace ℂ W (ρ h) = _
        rw [htr, indChar]
        have hcardT : (Nat.card T : ℂ) ≠ 0 := by
          rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [eq_inv_mul_iff_mul_eq₀ hcardT]
        let φ : (H ⧸ T) × T ≃ H :=
          { toFun := fun p => rep p.1 * p.2
            invFun := fun x => ⟨(x : H ⧸ T), ⟨(rep (x : H ⧸ T))⁻¹ * x,
              QuotientGroup.eq.mp (by rw [hrep])⟩⟩
            left_inv := fun ⟨q, t⟩ => by
              have h1 : ((rep q * t : H) : H ⧸ T) = q := by
                trans ((rep q : H) : H ⧸ T)
                · apply QuotientGroup.eq.mpr
                  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
                  exact T.inv_mem t.2
                · exact hrep q
              exact Prod.ext h1 (Subtype.ext (by simp [h1]))
            right_inv := fun x => by simp }
        rw [← φ.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        have hfix : (σ q = q) ↔ (rep q)⁻¹ * h * rep q ∈ T := by
          change h • q = q ↔ _
          constructor
          · intro hq
            have h1 : ((h * rep q : H) : H ⧸ T) = ((rep q : H) : H ⧸ T) := by
              change h • (rep q : H ⧸ T) = (rep q : H ⧸ T); rw [hrep q, hq]
            simpa [mul_assoc] using QuotientGroup.eq.mp h1.symm
          · intro hmem
            have h1 : ((rep q : H) : H ⧸ T) = ((h * rep q : H) : H ⧸ T) :=
              QuotientGroup.eq.mpr (by simpa [mul_assoc] using hmem)
            change h • q = q
            rw [← hrep q]
            exact h1.symm
        by_cases hq : σ q = q
        · rw [dif_pos hq]
          have hmem0 : (rep q)⁻¹ * h * rep q ∈ T := hfix.mp hq
          let eQ : U q1 ≃ₗ[ℂ] U q :=
            { toFun := fun v => ⟨ρ (rep q) v.1, by
                have h1 : rep q • q1 = q := by
                  change ((rep q * 1 : H) : H ⧸ T) = q; rw [mul_one, hrep q]
                have hm := hU_map (rep q) q1 v.1 v.2
                rwa [h1] at hm⟩
              invFun := fun v => ⟨ρ (rep q)⁻¹ v.1, by
                have h1 : (rep q)⁻¹ • q = q1 := by
                  calc (rep q)⁻¹ • q = (rep q)⁻¹ • ((rep q : H) : H ⧸ T) := by rw [hrep q]
                    _ = (((rep q)⁻¹ * rep q : H) : H ⧸ T) := rfl
                    _ = q1 := by simp [q1]
                have hm := hU_map (rep q)⁻¹ q v.1 v.2
                rwa [h1] at hm⟩
              map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
              map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
              left_inv := fun v => Subtype.ext (by
                change ρ (rep q)⁻¹ (ρ (rep q) v.1) = v.1
                rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])
              right_inv := fun v => Subtype.ext (by
                change ρ (rep q) (ρ (rep q)⁻¹ v.1) = v.1
                rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]) }
          have htr_conj : LinearMap.trace ℂ (U q) ((ρ h).restrict (fun v hv => hq ▸ hU_map h q v hv)) =
              ρT.character ⟨(rep q)⁻¹ * h * rep q, hmem0⟩ := by
            have hconj : eQ.toLinearMap.comp ((ρT ⟨(rep q)⁻¹ * h * rep q, hmem0⟩).comp eQ.symm.toLinearMap) =
                (ρ h).restrict (fun v hv => hq ▸ hU_map h q v hv) := by
              ext ⟨v, hv⟩
              change ρ (rep q) (ρ ((rep q)⁻¹ * h * rep q) (ρ (rep q)⁻¹ v)) = ρ h v
              rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
              have : rep q * ((rep q)⁻¹ * h * rep q) * (rep q)⁻¹ = h := by group
              rw [this]
            rw [← hconj]
            exact LinearMap.trace_conj' (ρT ⟨(rep q)⁻¹ * h * rep q, hmem0⟩) eQ
          rw [htr_conj]
          have hφ : ∀ t : T, φ (q, t) = rep q * t := fun _ => rfl
          simp_rw [hφ]
          have hsum_t : ∀ t : T,
              (if ht : (rep q * t)⁻¹ * h * (rep q * t) ∈ T
                then ρT.character ⟨(rep q * t)⁻¹ * h * (rep q * t), ht⟩ else 0) =
              ρT.character ⟨(rep q)⁻¹ * h * rep q, hmem0⟩ := by
            intro t
            have hconj : (rep q * t)⁻¹ * h * (rep q * t) = (t : H)⁻¹ * ((rep q)⁻¹ * h * rep q) * t := by
              group
            have ht : (rep q * t)⁻¹ * h * (rep q * t) ∈ T := by
              rw [hconj]; exact T.mul_mem (T.mul_mem (T.inv_mem t.2) hmem0) t.2
            rw [dif_pos ht]
            have heq : (⟨(rep q * t)⁻¹ * h * (rep q * t), ht⟩ : T) =
                t⁻¹ * ⟨(rep q)⁻¹ * h * rep q, hmem0⟩ * t := Subtype.ext hconj
            rw [heq]
            simpa using Representation.char_conj ρT ⟨(rep q)⁻¹ * h * rep q, hmem0⟩ t⁻¹
          simp_rw [hsum_t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
        · rw [dif_neg hq, mul_zero]
          symm
          apply Finset.sum_eq_zero
          intro t _
          have hφ : φ (q, t) = rep q * t := rfl
          rw [hφ]
          have hnot : ¬ ((rep q * t)⁻¹ * h * (rep q * t) ∈ T) := by
            intro ht
            have hconj : (rep q)⁻¹ * h * rep q = (t : H) * ((rep q * t)⁻¹ * h * (rep q * t)) * (t : H)⁻¹ := by
              group
            have hmem0 : (rep q)⁻¹ * h * rep q ∈ T := by
              rw [hconj]; exact T.mul_mem (T.mul_mem t.2 ht) (T.inv_mem t.2)
            exact hq (hfix.mpr hmem0)
          rw [dif_neg hnot]
      haveI : ρT.IsIrreducible := hρT_irr
      obtain ⟨ST, μST, hST⟩ := ih (Nat.card T) hT_lt T rfl (U q1) ρT
      refine ⟨ST.map T.subtype,
        { toFun := fun y => μST ⟨⟨y.1, by rcases y.2 with ⟨t, _, hEq⟩; exact hEq ▸ t.2⟩, by
            rcases y.2 with ⟨t, ht, hEq⟩
            have : (⟨y.1, hEq ▸ t.2⟩ : T) = t := Subtype.ext hEq.symm
            rwa [this]⟩
          map_one' := by
            have h1 : (⟨⟨(1 : ST.map T.subtype).1, _⟩, _⟩ : ST) = 1 := Subtype.ext (Subtype.ext rfl)
            rw [h1, map_one]
          map_mul' := fun a b => by
            rw [← map_mul]; congr 1 }, ?_⟩
      rw [hchar_ind, hST, indChar_trans]
      rfl



/-- Unique `p`-regular / `p`-singular decomposition of an element in a finite group. -/
lemma p_decomp {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime) (g : G) :
    ∃ (g_reg g_p : G),
      g = g_reg * g_p ∧ g_reg * g_p = g_p * g_reg ∧
      ¬ p ∣ orderOf g_reg ∧ ∃ k : ℕ, orderOf g_p = p ^ k ∧
      g_reg ∈ Subgroup.zpowers g ∧ g_p ∈ Subgroup.zpowers g := by
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have hord_ne : orderOf g ≠ 0 := hord_pos.ne'
  let k := (orderOf g).factorization p
  let m := ordCompl[p] (orderOf g)
  have hfac : p ^ k * m = orderOf g := Nat.ordProj_mul_ordCompl_eq_self (orderOf g) p
  have hcop : Nat.Coprime (p ^ k) m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hord_ne)).pow_left k
  let a : ℤ := Nat.gcdA (p ^ k) m
  let b : ℤ := Nat.gcdB (p ^ k) m
  have hbez : (p ^ k : ℤ) * a + (m : ℤ) * b = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab (p ^ k) m
    rw [hcop.gcd_eq_one] at h1
    simpa [a, b] using h1.symm
  let g_reg : G := g ^ ((p ^ k : ℤ) * a)
  let g_p : G := g ^ ((m : ℤ) * b)
  have hmul : g = g_reg * g_p := by
    dsimp only [g_reg, g_p]
    rw [← zpow_add, hbez, zpow_one]
  have hcomm : g_reg * g_p = g_p * g_reg := by
    dsimp only [g_reg, g_p]
    rw [← zpow_add, ← zpow_add, add_comm]
  have hreg_pow : g_reg ^ m = 1 := by
    dsimp only [g_reg]
    rw [← zpow_natCast, ← zpow_mul]
    have h1 : (p ^ k : ℤ) * a * (m : ℤ) = (orderOf g : ℤ) * a := by
      rw [← hfac]; push_cast; ring
    rw [h1, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hp_pow : g_p ^ (p ^ k) = 1 := by
    dsimp only [g_p]
    rw [← zpow_natCast, ← zpow_mul]
    have h1 : (m : ℤ) * b * ((p ^ k : ℕ) : ℤ) = (orderOf g : ℤ) * b := by
      rw [← hfac]; push_cast; ring
    rw [h1, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hreg_dvd : orderOf g_reg ∣ m := orderOf_dvd_of_pow_eq_one hreg_pow
  have hp_dvd : orderOf g_p ∣ p ^ k := orderOf_dvd_of_pow_eq_one hp_pow
  have hnotp : ¬ p ∣ orderOf g_reg := fun hd =>
    Nat.not_dvd_ordCompl hp hord_ne (dvd_trans hd hreg_dvd)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hp_dvd
  exact ⟨g_reg, g_p, hmul, hcomm, hnotp, ⟨j, hj, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩

/-- Uniqueness of `p`-regular / `p`-singular decomposition. -/
lemma p_decomp_unique {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    {r₁ s₁ r₂ s₂ : G}
    (heq : r₁ * s₁ = r₂ * s₂)
    (hc₁ : r₁ * s₁ = s₁ * r₁) (hc₂ : r₂ * s₂ = s₂ * r₂)
    (hr₁ : ¬ p ∣ orderOf r₁) (hr₂ : ¬ p ∣ orderOf r₂)
    (hs₁ : ∃ k₁, orderOf s₁ = p ^ k₁) (hs₂ : ∃ k₂, orderOf s₂ = p ^ k₂) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  -- Note r₁, s₁, r₂, s₂ all lie in the subgroup generated by g := r₁ * s₁!
  -- Actually prove directly: g = r₁ * s₁, and r₁ is a power of g (since gcd(ord r₁, ord s₁) = 1)!
  have hpow_g : ∀ (r s : G), r * s = s * r → ¬ p ∣ orderOf r → (∃ k, orderOf s = p ^ k) →
      r ∈ Subgroup.zpowers (r * s) ∧ s ∈ Subgroup.zpowers (r * s) := by
    intro r s hcs hr ⟨k, hk⟩
    have hcop : Nat.Coprime (orderOf r) (p ^ k) :=
      ((hp.coprime_iff_not_dvd.mpr hr).symm).pow_right k
    let a : ℤ := Nat.gcdA (orderOf r) (p ^ k)
    let b : ℤ := Nat.gcdB (orderOf r) (p ^ k)
    have hbez : (orderOf r : ℤ) * a + ((p ^ k : ℕ) : ℤ) * b = 1 := by
      have h1 := Nat.gcd_eq_gcd_ab (orderOf r) (p ^ k)
      rw [hcop.gcd_eq_one] at h1
      simpa [a, b] using h1.symm
    have hcomm_rs : Commute r s := hcs
    have h1 : (r * s) ^ (((p ^ k : ℕ) : ℤ) * b) = r := by
      rw [hcomm_rs.mul_zpow]
      have hs1 : s ^ (((p ^ k : ℕ) : ℤ) * b) = 1 := by
        rw [zpow_mul, zpow_natCast, ← hk, pow_orderOf_eq_one, one_zpow]
      have hr1 : r ^ (((p ^ k : ℕ) : ℤ) * b) = r := by
        have hsub : ((p ^ k : ℕ) : ℤ) * b = 1 - (orderOf r : ℤ) * a := by linarith
        rw [hsub, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]
      rw [hs1, hr1, mul_one]
    have h2 : (r * s) ^ ((orderOf r : ℤ) * a) = s := by
      rw [hcomm_rs.mul_zpow]
      have hr1 : r ^ ((orderOf r : ℤ) * a) = 1 := by
        rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      have hs1 : s ^ ((orderOf r : ℤ) * a) = s := by
        have hsub : (orderOf r : ℤ) * a = 1 - ((p ^ k : ℕ) : ℤ) * b := by linarith
        rw [hsub, zpow_sub, zpow_one, zpow_mul, zpow_natCast, ← hk, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]
      rw [hr1, hs1, one_mul]
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  obtain ⟨hr₁g, hs₁g⟩ := hpow_g r₁ s₁ hc₁ hr₁ hs₁
  obtain ⟨hr₂g, hs₂g⟩ := hpow_g r₂ s₂ hc₂ hr₂ hs₂
  rw [← heq] at hr₂g hs₂g
  -- All four elements lie in the cyclic (hence commutative) subgroup `zpowers (r₁ * s₁)`!
  rcases hr₁g with ⟨a₁, ha₁⟩
  rcases hr₂g with ⟨a₂, ha₂⟩
  rcases hs₁g with ⟨b₁, hb₁⟩
  rcases hs₂g with ⟨b₂, hb₂⟩
  have hcomm_r : Commute r₁ r₂⁻¹ := by
    change r₁ * r₂⁻¹ = r₂⁻¹ * r₁
    rw [← ha₁, ← ha₂, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
  have hcomm_s : Commute s₂ s₁⁻¹ := by
    change s₂ * s₁⁻¹ = s₁⁻¹ * s₂
    rw [← hb₁, ← hb₂, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
  have heq' : r₁ * r₂⁻¹ = s₂ * s₁⁻¹ := by
    have h1 : r₁ * s₁ * s₁⁻¹ = r₂ * s₂ * s₁⁻¹ := congrArg (· * s₁⁻¹) heq
    have h2 : r₁ = r₂ * (s₂ * s₁⁻¹) := by simpa [mul_assoc] using h1
    have hcomm_r2 : Commute r₂ (s₂ * s₁⁻¹) := by
      change r₂ * (s₂ * s₁⁻¹) = (s₂ * s₁⁻¹) * r₂
      set g := r₁ * s₁
      have hr₂' : r₂ = g ^ a₂ := ha₂.symm
      have hs₁' : s₁ = g ^ b₁ := hb₁.symm
      have hs₂' : s₂ = g ^ b₂ := hb₂.symm
      rw [hr₂', hs₁', hs₂', ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add]
      congr 1; ring
    calc r₁ * r₂⁻¹ = (r₂ * (s₂ * s₁⁻¹)) * r₂⁻¹ := by rw [h2]
      _ = ((s₂ * s₁⁻¹) * r₂) * r₂⁻¹ := by rw [hcomm_r2.eq]
      _ = s₂ * s₁⁻¹ := by simp [mul_assoc]
  have hord_r : (r₁ * r₂⁻¹) ^ (orderOf r₁ * orderOf r₂) = 1 := by
    rw [hcomm_r.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
      inv_pow, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow, inv_one]
  rcases hs₁ with ⟨k₁, hk₁⟩
  rcases hs₂ with ⟨k₂, hk₂⟩
  have hord_s : (s₂ * s₁⁻¹) ^ (p ^ (k₁ + k₂)) = 1 := by
    rw [hcomm_s.mul_pow, pow_add]
    have h2 : s₂ ^ (p ^ k₁ * p ^ k₂) = 1 := by
      rw [mul_comm, pow_mul, ← hk₂, pow_orderOf_eq_one, one_pow]
    have h1 : s₁⁻¹ ^ (p ^ k₁ * p ^ k₂) = 1 := by
      rw [inv_pow, pow_mul, ← hk₁, pow_orderOf_eq_one, one_pow, inv_one]
    rw [h2, h1, mul_one]
  have hd1 : orderOf (r₁ * r₂⁻¹) ∣ orderOf r₁ * orderOf r₂ := orderOf_dvd_of_pow_eq_one hord_r
  have hd2 : orderOf (r₁ * r₂⁻¹) ∣ p ^ (k₁ + k₂) := by
    rw [heq']; exact orderOf_dvd_of_pow_eq_one hord_s
  have hcop : Nat.Coprime (orderOf r₁ * orderOf r₂) (p ^ (k₁ + k₂)) :=
    (((hp.coprime_iff_not_dvd.mpr hr₁).symm).mul_left ((hp.coprime_iff_not_dvd.mpr hr₂).symm)).pow_right _
  have hord1 : orderOf (r₁ * r₂⁻¹) = 1 := by
    have hd := Nat.dvd_gcd hd1 hd2
    rw [hcop.gcd_eq_one] at hd
    exact Nat.dvd_one.mp hd
  have hr_eq : r₁ = r₂ := mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hord1)
  have hs_eq : s₁ = s₂ := by
    rw [hr_eq] at heq
    exact mul_left_cancel heq
  exact ⟨hr_eq, hs_eq⟩

/-- Lifting the exponent: if `a ≡ 1 [ZMOD p]` then `a ^ (p ^ r) ≡ 1 [ZMOD p ^ (r + 1)]`. -/
lemma int_pow_prime_pow_modEq {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≡ 1 [ZMOD p]) :
    ∀ r : ℕ, a ^ (p ^ r) ≡ 1 [ZMOD (p ^ (r + 1) : ℕ)] := by
  intro r
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    have hpow_r : a ^ (p ^ (r + 1)) = (a ^ (p ^ r)) ^ p := by rw [pow_succ, pow_mul]
    rw [hpow_r]
    obtain ⟨t, ht⟩ : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (a ^ (p ^ r) - 1) :=
      Int.modEq_iff_dvd.mp ih.symm
    have hval : a ^ (p ^ r) = 1 + (p ^ (r + 1) : ℤ) * t := by
      push_cast at ht; linarith
    rw [hval, add_pow]
    rw [Int.modEq_iff_dvd]
    have hsplit : ∑ m ∈ Finset.range (p + 1),
        1 ^ m * ((p ^ (r + 1) : ℤ) * t) ^ (p - m) * (p.choose m : ℤ) - 1 =
        ∑ m ∈ Finset.range p, ((p ^ (r + 1) : ℤ) * t) ^ (p - m) * (p.choose m : ℤ) := by
      rw [Finset.sum_range_succ]
      simp
    rw [← dvd_neg, neg_sub, hsplit]
    apply Finset.dvd_sum
    intro m hm
    have hmlt : m < p := Finset.mem_range.mp hm
    have hpm : 1 ≤ p - m := by omega
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_pow]
      have hge : r + 2 ≤ (r + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hdvd : (p : ℤ) ^ (r + 2) ∣ (p : ℤ) ^ ((r + 1) * p) := pow_dvd_pow (p : ℤ) hge
      rw [← pow_mul]
      push_cast
      exact dvd_mul_of_dvd_left hdvd _
    · have hchoose : (p : ℤ) ∣ (p.choose m : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (Nat.pos_of_ne_zero hm0).ne' hmlt)
      have hpow_ge : 1 ≤ p - m := hpm
      have hdvd1 : (p : ℤ) ^ (r + 1) ∣ ((p ^ (r + 1) : ℤ) * t) ^ (p - m) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (Nat.le_mul_of_pos_right _ hpm)) _
      have hdvd2 : (p : ℤ) ^ (r + 1) * (p : ℤ) ∣ ((p ^ (r + 1) : ℤ) * t) ^ (p - m) * (p.choose m : ℤ) :=
        mul_dvd_mul hdvd1 hchoose
      push_cast
      rwa [pow_succ]

/-- Cyclic group character delta sum: for a finite cyclic group `C = zpowers x`,
`∑_{j < ord x} ζ_x^(-j) * (x^k ↦ ζ_x^(j*k))` equals `|C|` at `x` and `0` elsewhere! -/
lemma cyclic_delta_char {G : Type} [Group G] [Fintype G] (x : G) :
    ∃ (n : ℕ) (_ : n = Fintype.card (Subgroup.zpowers x))
      (ζ : ℂ) (_ : ζ ^ Fintype.card G = 1)
      (μ : Fin n → (Subgroup.zpowers x →* ℂˣ)),
      (∀ (j : Fin n) (y : Subgroup.zpowers x), (μ j y : ℂ) ∈ Algebra.adjoin ℤ {Complex.exp (2 * Real.pi * Complex.I / Fintype.card G)}) ∧
      (∀ y : Subgroup.zpowers x,
        ∑ j : Fin n, (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ * (μ j y : ℂ) =
          if y.1 = x then (Nat.card (Subgroup.zpowers x) : ℂ) else 0) := by
  let N := Fintype.card G
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  let ζG := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζG : IsPrimitiveRoot ζG N := Complex.isPrimitiveRoot_exp N hN_ne
  let m := orderOf x
  have hm_pos : 0 < m := orderOf_pos x
  have hm_dvd : m ∣ N := orderOf_dvd_card
  obtain ⟨q, hq⟩ := hm_dvd
  let ζm := ζG ^ q
  have hζm : IsPrimitiveRoot ζm m := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl => ?_⟩
    · rw [← pow_mul, mul_comm q m, ← hq]; exact hζG.pow_eq_one
    · rw [← pow_mul] at hl
      have hNdvd : N ∣ q * l := hζG.dvd_of_pow_eq_one _ hl
      rw [hq] at hNdvd
      have hqpos : 0 < q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq; exact hN_ne hq
      exact (Nat.mul_dvd_mul_iff_left hqpos).mp (by simpa [mul_comm] using hNdvd)
  have hcard_eq : Fintype.card (Subgroup.zpowers x) = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
  have hpow_well : ∀ (j : Fin m) (k₁ k₂ : ℤ), x ^ k₁ = x ^ k₂ →
      (ζm ^ (j.1 : ℕ)) ^ k₁ = (ζm ^ (j.1 : ℕ)) ^ k₂ := by
    intro j k₁ k₂ h12
    have hdvd : (m : ℤ) ∣ (k₁ - k₂) := by
      have hsub : x ^ (k₁ - k₂) = 1 := by rw [zpow_sub, h12, mul_inv_cancel]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hsub
    obtain ⟨t, ht⟩ := hdvd
    have h1 : k₁ = k₂ + m * t := by linarith
    have hne : ζm ^ (j.1 : ℕ) ≠ 0 := pow_ne_zero _ (hζm.ne_zero hm_pos.ne')
    have hmt : (ζm ^ (j.1 : ℕ)) ^ ((m : ℤ) * t) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm (j.1 : ℤ), mul_assoc, zpow_mul,
        zpow_natCast, hζm.pow_eq_one, one_zpow]
    rw [h1, zpow_add₀ hne, hmt, mul_one]
  have hζm_ne : ζm ≠ 0 := hζm.ne_zero hm_pos.ne'
  let μ : Fin m → (Subgroup.zpowers x →* ℂˣ) := fun j =>
    { toFun := fun y =>
        let k := Classical.choose y.2
        Units.mk0 ((ζm ^ (j.1 : ℕ)) ^ k) (zpow_ne_zero _ (pow_ne_zero _ hζm_ne))
      map_one' := by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_one]
        have hk : x ^ Classical.choose (1 : Subgroup.zpowers x).2 = (1 : Subgroup.zpowers x).1 :=
          Classical.choose_spec (1 : Subgroup.zpowers x).2
        have h0 : x ^ (0 : ℤ) = (1 : Subgroup.zpowers x).1 := by simp
        rw [hpow_well j _ 0 (hk.trans h0.symm), zpow_zero]
      map_mul' := fun y₁ y₂ => by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_mul]
        have hk1 : x ^ Classical.choose y₁.2 = y₁.1 := Classical.choose_spec y₁.2
        have hk2 : x ^ Classical.choose y₂.2 = y₂.1 := Classical.choose_spec y₂.2
        have hk12 : x ^ Classical.choose (y₁ * y₂).2 = (y₁ * y₂).1 := Classical.choose_spec (y₁ * y₂).2
        have hsum : x ^ (Classical.choose y₁.2 + Classical.choose y₂.2) = (y₁ * y₂).1 := by
          rw [zpow_add, hk1, hk2]; rfl
        rw [hpow_well j _ _ (hk12.trans hsum.symm), zpow_add₀ (pow_ne_zero _ hζm_ne)] }
  have hμ_pow : ∀ (j : Fin m) (k : ℤ),
      (μ j ⟨x ^ k, ⟨k, rfl⟩⟩ : ℂ) = (ζm ^ (j.1 : ℕ)) ^ k := fun j k => by
    simp only [μ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
    exact hpow_well j _ k (Classical.choose_spec (⟨x ^ k, ⟨k, rfl⟩⟩ : Subgroup.zpowers x).2)
  have hζmN : ζm ^ N = 1 := by
    dsimp only [ζm]
    rw [← pow_mul, mul_comm q N, pow_mul, hζG.pow_eq_one, one_pow]
  refine ⟨m, hcard_eq.symm, ζm, hζmN, μ, ?_, ?_⟩
  · intro j y
    rcases y with ⟨_, k, rfl⟩
    rw [hμ_pow j k]
    have hζG_ne : ζG ≠ 0 := hζG.ne_zero hN_ne
    have hmem : ∀ z : ℤ, ζG ^ z ∈ Algebra.adjoin ℤ ({ζG} : Set ℂ) := by
      intro z
      have hmod : ζG ^ z = ζG ^ (z % (N : ℤ)).toNat := by
        have hdiv : z = (N : ℤ) * (z / N) + z % N := (Int.mul_ediv_add_emod z N).symm
        have hnn : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hN_ne)
        calc ζG ^ z = ζG ^ ((N : ℤ) * (z / N) + z % N) := by rw [← hdiv]
          _ = ζG ^ ((N : ℤ) * (z / N)) * ζG ^ (z % N) := zpow_add₀ hζG_ne _ _
          _ = (ζG ^ N) ^ (z / N) * ζG ^ (z % N) := by rw [zpow_mul, zpow_natCast]
          _ = ζG ^ (z % N) := by rw [hζG.pow_eq_one, one_zpow, one_mul]
          _ = ζG ^ (z % (N : ℤ)).toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      rw [hmod]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζG)) _
    have heq : (ζm ^ (j.1 : ℕ)) ^ k = ζG ^ ((q : ℤ) * (j.1 : ℤ) * k) := by
      dsimp only [ζm]
      rw [← pow_mul, ← zpow_natCast, ← zpow_mul]
      push_cast; rfl
    rw [heq]
    exact hmem _
  · intro y
    rcases y with ⟨y, k, rfl⟩
    have hx1 : (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) = ⟨x ^ (1 : ℤ), ⟨1, by simp⟩⟩ :=
      Subtype.ext (by simp)
    have hterm : ∀ j : Fin m,
        (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ * (μ j ⟨x ^ k, ⟨k, rfl⟩⟩ : ℂ) =
          (ζm ^ (k - 1)) ^ (j.1 : ℕ) := by
      intro j
      rw [hx1, hμ_pow j 1, hμ_pow j k, zpow_one, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul,
        ← zpow_mul, ← zpow_add₀ hζm_ne, ← zpow_natCast (ζm ^ (k - 1)), ← zpow_mul]
      congr 1; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j => (ζm ^ (k - 1)) ^ j)]
    by_cases hyx : x ^ k = x
    · rw [if_pos hyx]
      have hdvd : (m : ℤ) ∣ (k - 1) := by
        have hsub : x ^ (k - 1) = 1 := by rw [zpow_sub, zpow_one, hyx, mul_inv_cancel]
        exact orderOf_dvd_iff_zpow_eq_one.mpr hsub
      obtain ⟨t, ht⟩ := hdvd
      have h1 : ζm ^ (k - 1) = 1 := by
        rw [ht, zpow_mul, zpow_natCast, hζm.pow_eq_one, one_zpow]
      have hsum1 : ∑ j ∈ Finset.range m, (ζm ^ (k - 1)) ^ j = (m : ℂ) := by
        simp [h1]
      rw [hsum1, Nat.card_zpowers]
    · rw [if_neg hyx]
      have hne1 : ζm ^ (k - 1) ≠ 1 := by
        intro h1
        have hmod : (m : ℤ) ∣ (k - 1) := by
          have hnn : 0 ≤ (k - 1) % (m : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm_pos.ne')
          have hpow1 : ζm ^ ((k - 1) % (m : ℤ)).toNat = 1 := by
            have hdiv : k - 1 = (m : ℤ) * ((k - 1) / m) + (k - 1) % m := (Int.mul_ediv_add_emod _ _).symm
            calc ζm ^ ((k - 1) % (m : ℤ)).toNat
                = ζm ^ ((k - 1) % (m : ℤ)) := by rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
              _ = (ζm ^ m) ^ ((k - 1) / m) * ζm ^ ((k - 1) % (m : ℤ)) := by
                    rw [hζm.pow_eq_one, one_zpow, one_mul]
              _ = ζm ^ ((m : ℤ) * ((k - 1) / m) + (k - 1) % (m : ℤ)) := by
                    rw [zpow_add₀ hζm_ne, zpow_mul, zpow_natCast]
              _ = ζm ^ (k - 1) := by rw [← hdiv]
              _ = 1 := h1
          have hd := hζm.dvd_of_pow_eq_one _ hpow1
          have hlt : ((k - 1) % (m : ℤ)).toNat < m := by
            have hlt' := Int.emod_lt_of_pos (k - 1) (Int.natCast_pos.mpr hm_pos)
            omega
          have h0 : ((k - 1) % (m : ℤ)).toNat = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
          have h0' : (k - 1) % (m : ℤ) = 0 := by omega
          exact Int.dvd_of_emod_eq_zero h0'
        have hxpow : x ^ (k - 1) = 1 := orderOf_dvd_iff_zpow_eq_one.mp hmod
        apply hyx
        calc x ^ k = x ^ (k - 1) * x := by rw [← zpow_add_one, sub_add_cancel]
          _ = x := by rw [hxpow, one_mul]
      have hgeom := geom_sum_mul (ζm ^ (k - 1)) m
      have hm1 : (ζm ^ (k - 1)) ^ m = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζm.pow_eq_one, one_zpow]
      rw [hm1, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)



/-- Section 5 helpers: `char_mem_cyclotomic` and `isGalois_cyclotomic` and `gal_cyclotomic_comm`. -/
lemma char_mem_cyclotomic {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / Fintype.card G)
    let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
    ∀ g : G, V.character g ∈ F := by
  intro ζ F g
  let N := Fintype.card G
  have hN_ne : N ≠ 0 := Fintype.card_ne_zero
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN_ne
  let d := finrank ℂ V
  let b := Module.finBasis ℂ V
  let M : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b (V.ρ g)
  have htr : V.character g = M.trace := by
    rw [FDRep.character, LinearMap.trace_eq_matrix_trace ℂ b]
  rw [htr, Matrix.trace_eq_sum_roots_charpoly]
  -- Every root of `M.charpoly` is an `N`-th root of unity, hence a power of `ζ`, hence in `F`!
  have hMN : M ^ N = 1 := by
    have h1 : (V.ρ g) ^ N = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    have h2 : M = LinearMap.toMatrixAlgEquiv b (V.ρ g) := rfl
    rw [h2, ← map_pow, h1, map_one]
  have hroot_mem : ∀ r ∈ M.charpoly.roots, r ∈ F := by
    intro r hr
    have hroot : M.charpoly.IsRoot r := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hr
    have hdet : (Matrix.scalar (Fin d) r - M).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact hroot
    -- So `Matrix.toLin' (r • 1 - M)` has nontrivial kernel -> eigenvector `v ≠ 0` with `M *ᵥ v = r • v`
    have hker : ∃ v : Fin d → ℂ, v ≠ 0 ∧ M.mulVec v = r • v := by
      obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      refine ⟨v, hv_ne, ?_⟩
      have h1 : (Matrix.scalar (Fin d) r).mulVec v - M.mulVec v = 0 := by
        rwa [← Matrix.sub_mulVec]
      have h2 : (Matrix.scalar (Fin d) r).mulVec v = r • v := by
        ext i; simp [Matrix.mulVec, Matrix.scalar_apply]
      rw [h2, sub_eq_zero] at h1
      exact h1.symm
    obtain ⟨v, hv_ne, hv_eig⟩ := hker
    have hpow : ∀ k : ℕ, (M ^ k).mulVec v = (r ^ k) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    have hrN : r ^ N = 1 := by
      have h1 := hpow N
      rw [hMN, Matrix.one_mulVec] at h1
      exact smul_left_injective ℂ hv_ne (by simpa using h1.symm)
    obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hrN
    rw [← hk]
    exact F.pow_mem (IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)) k
  -- Sum of elements of `F` is in `F`
  have hsum_mem : ∀ s : Multiset ℂ, (∀ r ∈ s, r ∈ F) → s.sum ∈ F := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simpa using F.zero_mem
    | @cons a t ih =>
      intro h
      rw [Multiset.sum_cons]
      exact F.add_mem (h a (Multiset.mem_cons_self a t)) (ih fun r hr => h r (Multiset.mem_cons_of_mem hr))
  exact hsum_mem M.charpoly.roots hroot_mem

/-- `F = ℚ(ζ_N)` is a finite abelian Galois extension of `ℚ` (hence of any subfield `K ≤ F`). -/
lemma cyclotomic_galois_abelian (N : ℕ) (hN : N ≠ 0) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
    FiniteDimensional ℚ F ∧ IsGalois ℚ F ∧ ∀ σ τ : F ≃ₐ[ℚ] F, σ * τ = τ * σ := by
  intro ζ F
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  -- `F` is a splitting field of `X ^ N - 1 : ℚ[X]`!
  haveI : NeZero N := ⟨hN⟩
  let ζF : F := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hsplit : Polynomial.IsSplittingField ℚ F (Polynomial.X ^ N - 1 : Polynomial ℚ) := by
    constructor
    · have hprod : (Polynomial.X ^ N - 1 : Polynomial F) =
          ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζF ^ k)) := by
        apply Polynomial.map_injective (algebraMap F ℂ) (algebraMap F ℂ).injective
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
          Polynomial.map_prod, Polynomial.map_C]
        have hcoe : ∀ k : ℕ, (algebraMap F ℂ) (ζF ^ k) = ζ ^ k := fun k => by
          rw [map_pow]; rfl
        simp_rw [hcoe]
        -- Both monic of degree `N` and `∏ (X - C (ζ^k))` divides `X^N - 1` because `ζ^k` are distinct roots!
        let P : Polynomial ℂ := ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ k))
        have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
        have hQ_monic : (Polynomial.X ^ N - 1 : Polynomial ℂ).Monic := by
          have := Polynomial.monic_X_pow_sub_C (1 : ℂ) hN
          simpa only [map_one] using this
        have hP_deg : P.natDegree = N := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
          simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have hQ_deg : (Polynomial.X ^ N - 1 : Polynomial ℂ).natDegree = N := by
          have h1 : (Polynomial.X ^ N - Polynomial.C (1 : ℂ)).natDegree = N :=
            Polynomial.natDegree_X_pow_sub_C
          rwa [map_one] at h1
        have hP_dvd : P ∣ (Polynomial.X ^ N - 1 : Polynomial ℂ) := by
          apply Finset.prod_dvd_of_coprime
          · intro a ha b hb hab
            apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hab ?_)
            have ha' : a < N := Finset.mem_range.mp (Finset.mem_coe.mp ha)
            have hb' : b < N := Finset.mem_range.mp (Finset.mem_coe.mp hb)
            exact hζ.pow_inj ha' hb' h
          · intro k _
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
            rw [← pow_mul, mul_comm k N, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
        obtain ⟨R, hR⟩ := hP_dvd
        have hR_ne : R ≠ 0 := fun h0 => hQ_monic.ne_zero (by simpa [h0] using hR)
        have hR_deg : R.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hR
          rw [hQ_deg, Polynomial.natDegree_mul hP_monic.ne_zero hR_ne, hP_deg] at this
          omega
        have hR_lead : R.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hR
          rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at this
          exact this.symm
        have hR1 : R = 1 := by
          have h0 : R.coeff 0 = 1 := by
            rw [← hR_deg]; exact hR_lead
          rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, h0, map_one]
        simpa [P, hR1] using hR
      have hmap : (Polynomial.X ^ N - 1 : Polynomial ℚ).map (algebraMap ℚ F) = Polynomial.X ^ N - 1 := by
        simp
      rw [hmap, hprod]
      exact Polynomial.Splits.prod fun k _ => Polynomial.Splits.X_sub_C _
    · apply eq_top_iff.mpr
      intro x _
      have hζF_mem : ζF ∈ (Polynomial.X ^ N - 1 : Polynomial ℚ).rootSet F := by
        rw [Polynomial.mem_rootSet_of_ne]
        · apply Subtype.ext
          have h1 : (Polynomial.aeval ζF (Polynomial.X ^ N - 1 : Polynomial ℚ) : ℂ) = ζ ^ N - 1 := by
            simp [ζF]
          rw [h1, hζ.pow_eq_one, sub_self]; rfl
        · exact Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN) 1
      have hζ_int : IsIntegral ℚ ζ :=
        ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN, by simp [hζ.pow_eq_one]⟩
      have hsub : (F.toSubalgebra : Subalgebra ℚ ℂ) = Algebra.adjoin ℚ ({ζ} : Set ℂ) :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic
      have hx_mem : (x : ℂ) ∈ Algebra.adjoin ℚ ({ζ} : Set ℂ) := hsub ▸ x.2
      have hmap_eq : Algebra.adjoin ℚ ({ζ} : Set ℂ) ≤
          (Algebra.adjoin ℚ ((Polynomial.X ^ N - 1 : Polynomial ℚ).rootSet F)).map F.val := by
        rw [Algebra.adjoin_le_iff]
        rintro y rfl
        exact ⟨ζF, Algebra.subset_adjoin hζF_mem, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hmap_eq hx_mem
      have : y = x := Subtype.ext hyx
      exact this ▸ hy
  have hfd : FiniteDimensional ℚ F := Polynomial.IsSplittingField.finiteDimensional F (Polynomial.X ^ N - 1 : Polynomial ℚ)
  have hnorm : Normal ℚ F := Normal.of_isSplittingField (Polynomial.X ^ N - 1 : Polynomial ℚ)
  have hgal : IsGalois ℚ F := {}
  refine ⟨hfd, hgal, fun σ τ => ?_⟩
  have hσ_pow : ∀ f : F ≃ₐ[ℚ] F, ∃ k : ℕ, f ζF = ζF ^ k := by
    intro f
    have h1 : (f ζF : ℂ) ^ N = 1 := by
      have : f ζF ^ N = 1 := by
        rw [← map_pow]
        have hζN : ζF ^ N = 1 := Subtype.ext (by simpa [ζF] using hζ.pow_eq_one)
        rw [hζN, map_one]
      exact congrArg Subtype.val this
    obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨k, Subtype.ext (by simpa [ζF] using hk.symm)⟩
  obtain ⟨a, ha⟩ := hσ_pow σ
  obtain ⟨b, hb⟩ := hσ_pow τ
  have hgen : ∀ x : F, σ (τ x) = τ (σ x) := by
    let E : IntermediateField ℚ F :=
      { carrier := { x : F | σ (τ x) = τ (σ x) }
        add_mem' := fun {x y} hx hy => by
          change σ (τ (x + y)) = τ (σ (x + y))
          have hx' : σ (τ x) = τ (σ x) := hx
          have hy' : σ (τ y) = τ (σ y) := hy
          rw [map_add, map_add, map_add, map_add, hx', hy']
        zero_mem' := by change σ (τ 0) = τ (σ 0); simp
        mul_mem' := fun {x y} hx hy => by
          change σ (τ (x * y)) = τ (σ (x * y))
          have hx' : σ (τ x) = τ (σ x) := hx
          have hy' : σ (τ y) = τ (σ y) := hy
          rw [map_mul, map_mul, map_mul, map_mul, hx', hy']
        one_mem' := by change σ (τ 1) = τ (σ 1); simp
        inv_mem' := fun {x} hx => by
          change σ (τ x⁻¹) = τ (σ x⁻¹)
          have hx' : σ (τ x) = τ (σ x) := hx
          rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀, hx']
        algebraMap_mem' := fun q => by change σ (τ _) = τ (σ _); simp }
    have hζE : ζF ∈ E := by
      change σ (τ ζF) = τ (σ ζF)
      rw [ha, hb, map_pow, map_pow, ha, hb, ← pow_mul, ← pow_mul, mul_comm]
    have hF_le : F ≤ E.map F.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y rfl
      exact ⟨ζF, hζE, rfl⟩
    intro x
    obtain ⟨y, hy, hyx⟩ := hF_le x.2
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  exact AlgEquiv.ext hgen

/-- Integral closure trick: if `(m : ℂ) * α = 1` with `α ∈ Algebra.adjoin ℤ {ζ}` and `ζ^N = 1`, then `m = 1`! -/
lemma nat_eq_one_of_mul_mem_adjoin_root {m N : ℕ} (hN : N ≠ 0) (hm : 0 < m)
    {ζ α : ℂ} (hζ : ζ ^ N = 1) (hα : α ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ))
    (hmul : (m : ℂ) * α = 1) : m = 1 := by
  have hint_ζ : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C (1 : ℤ) hN, by simp [hζ]⟩
  have hint_α : IsIntegral ℤ α := by
    have hle : Algebra.adjoin ℤ ({ζ} : Set ℂ) ≤ integralClosure ℤ ℂ := by
      rw [Algebra.adjoin_le_iff]
      rintro x rfl
      exact hint_ζ
    exact hle hα
  have hα_eq : α = algebraMap ℚ ℂ ((m : ℚ)⁻¹) := by
    have hmℂ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have h1 : α = (m : ℂ)⁻¹ := by
      calc α = (m : ℂ)⁻¹ * ((m : ℂ) * α) := by rw [← mul_assoc, inv_mul_cancel₀ hmℂ, one_mul]
        _ = (m : ℂ)⁻¹ := by rw [hmul, mul_one]
    rw [h1]
    simp
  have hint_q : IsIntegral ℤ ((m : ℚ)⁻¹) := by
    rw [hα_eq] at hint_α
    exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hint_α
  obtain ⟨p, hp_monic, hp_eval⟩ := hint_q
  let d := p.natDegree
  have hmul_zero : (m : ℚ) ^ d * Polynomial.eval₂ (algebraMap ℤ ℚ) ((m : ℚ)⁻¹) p = 0 := by
    rw [hp_eval, mul_zero]
  rw [Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ ℚ) (x := (m : ℚ)⁻¹) (n := d + 1) (Nat.lt_succ_self d),
    Finset.mul_sum] at hmul_zero
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ i ∈ Finset.range (d + 1),
      (m : ℚ) ^ d * (algebraMap ℤ ℚ (p.coeff i) * ((m : ℚ)⁻¹) ^ i) =
      ((p.coeff i * (m : ℤ) ^ (d - i) : ℤ) : ℚ) := by
    intro i hi
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [eq_intCast]
    push_cast
    rw [inv_pow, mul_left_comm, ← mul_assoc, ← div_eq_mul_inv,
      pow_sub₀ (m : ℚ) hm_ne hile, div_eq_mul_inv]
    ring
  have hsum_eq : ∑ i ∈ Finset.range (d + 1),
      (m : ℚ) ^ d * (algebraMap ℤ ℚ (p.coeff i) * ((m : ℚ)⁻¹) ^ i) =
      ∑ i ∈ Finset.range (d + 1), ((p.coeff i * (m : ℤ) ^ (d - i) : ℤ) : ℚ) :=
    Finset.sum_congr rfl hterm
  rw [hsum_eq] at hmul_zero
  have hint_zero : ∑ i ∈ Finset.range (d + 1), p.coeff i * (m : ℤ) ^ (d - i) = 0 := by
    exact_mod_cast hmul_zero
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hp_monic.coeff_natDegree] at hint_zero
  have hsum_dvd : (m : ℤ) ∣ ∑ i ∈ Finset.range d, p.coeff i * (m : ℤ) ^ (d - i) := by
    apply Finset.dvd_sum
    intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    have hpos : 1 ≤ d - i := by omega
    exact dvd_mul_of_dvd_right (dvd_pow_self (m : ℤ) (by omega)) _
  have hdvd1 : (m : ℤ) ∣ 1 := by
    have : (1 : ℤ) = -(∑ i ∈ Finset.range d, p.coeff i * (m : ℤ) ^ (d - i)) := by linarith
    rw [this]
    exact dvd_neg.mpr hsum_dvd
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd1)

/-- Direct sum of two matrix representations over a field `F`. -/
def matSum {F H : Type} [Field F] [Group H] {d₁ d₂ : ℕ}
    (ρ₁ : H →* Matrix (Fin d₁) (Fin d₁) F) (ρ₂ : H →* Matrix (Fin d₂) (Fin d₂) F) :
    H →* Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) F :=
  let e := finSumFinEquiv (m := d₁) (n := d₂)
  { toFun := fun h => Matrix.reindexRingEquiv F e (Matrix.fromBlocks (ρ₁ h) 0 0 (ρ₂ h))
    map_one' := by
      rw [map_one, map_one, Matrix.fromBlocks_one, map_one]
    map_mul' := fun h₁ h₂ => by
      simp only [← map_mul (Matrix.reindexRingEquiv F e), Matrix.fromBlocks_multiply,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, map_mul] }

lemma matSum_trace {F H : Type} [Field F] [Group H] {d₁ d₂ : ℕ}
    (ρ₁ : H →* Matrix (Fin d₁) (Fin d₁) F) (ρ₂ : H →* Matrix (Fin d₂) (Fin d₂) F) (h : H) :
    (matSum ρ₁ ρ₂ h).trace = (ρ₁ h).trace + (ρ₂ h).trace := by
  let e := finSumFinEquiv (m := d₁) (n := d₂)
  change ∑ i : Fin (d₁ + d₂),
    (Matrix.fromBlocks (ρ₁ h) 0 0 (ρ₂ h)) (e.symm i) (e.symm i) = _
  rw [← e.sum_comp]
  simp [Fintype.sum_sum_type, Matrix.trace, Matrix.diag_apply]

/-- Every complex representation of a nilpotent subgroup `H ≤ G` has its character realized
by a matrix representation over `F = ℚ(ζ_|G|)`. -/
lemma nilpotent_char_realizable_over_F {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) [Group.IsNilpotent H] :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / Fintype.card G)
    let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρW : Representation ℂ H W),
      ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) F),
        ∀ h : H, ρW.character h = ((ρ h).trace : ℂ) := by
  intro ζ F
  let N := Fintype.card G
  have hN_ne : N ≠ 0 := Fintype.card_ne_zero
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN_ne
  suffices h : ∀ (n : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρW : Representation ℂ H W), finrank ℂ W = n →
      ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) F),
        ∀ h : H, ρW.character h = ((ρ h).trace : ℂ) by
    intro W _ _ _ ρW
    exact h (finrank ℂ W) W ρW rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ ρW hdim
    by_cases h0 : n = 0
    · subst h0
      haveI : Subsingleton W := finrank_zero_iff.mp hdim
      refine ⟨0, { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => by simp }, fun h => ?_⟩
      have htr0 : ρW.character h = 0 := by
        simp [Representation.character, Subsingleton.elim (ρW h) 0]
      simp [htr0]
    · by_cases hirr : ρW.IsIrreducible
      · obtain ⟨S, μ, hS⟩ := nilpotent_irred_monomial (Nat.card H) H rfl W ρW
        have hμ_mem : ∀ s : S, (μ s : ℂ) ∈ F := by
          intro s
          have hsN : s ^ N = 1 := by
            apply Subtype.ext; apply Subtype.ext
            change (s.1.1 : G) ^ N = 1
            exact pow_card_eq_one
          have hpow1 : (μ s : ℂ) ^ N = 1 := by
            have := congrArg (fun u : ℂˣ => (u : ℂ)) (by rw [← map_pow, hsN, map_one] : (μ s) ^ N = 1)
            simpa using this
          obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hpow1
          rw [← hk]
          exact F.pow_mem (IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)) k
        let μF : S →* Matrix (Fin 1) (Fin 1) F :=
          { toFun := fun s => Matrix.of fun _ _ => ⟨(μ s : ℂ), hμ_mem s⟩
            map_one' := by
              apply Matrix.ext; intro i j
              have hi : i = 0 := Subsingleton.elim i 0
              have hj : j = 0 := Subsingleton.elim j 0
              subst hi; subst hj
              apply Subtype.ext; simp
            map_mul' := fun a b => by
              apply Matrix.ext; intro i j
              apply Subtype.ext
              simp [Matrix.mul_apply] }
        refine ⟨Fintype.card ((H ⧸ S) × Fin 1), indMat S μF, fun h => ?_⟩
        rw [indMat_trace, hS]
        congr 1; ext s
        simp [μF, Matrix.trace, Matrix.diag_apply]
      · have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos (hdim.symm ▸ Nat.pos_of_ne_zero h0)
        obtain ⟨S, T, hST, hS_pos, hT_pos, hsum_dim⟩ :=
          exists_isCompl_of_not_irreducible ρW hnt hirr
        obtain ⟨d₁, ρ₁, hρ₁⟩ := ih (finrank ℂ S.toSubmodule) (by omega) S.toSubmodule S.toRepresentation rfl
        obtain ⟨d₂, ρ₂, hρ₂⟩ := ih (finrank ℂ T.toSubmodule) (by omega) T.toSubmodule T.toRepresentation rfl
        refine ⟨d₁ + d₂, matSum ρ₁ ρ₂, fun h => ?_⟩
        have hchar_add : ρW.character h = S.toRepresentation.character h + T.toRepresentation.character h := by
          let e : (S.toSubmodule × T.toSubmodule) ≃ₗ[ℂ] W := Submodule.prodEquivOfIsCompl _ _ hST
          let f : (S.toSubmodule × T.toSubmodule) →ₗ[ℂ] (S.toSubmodule × T.toSubmodule) :=
            LinearMap.prodMap (S.toRepresentation h) (T.toRepresentation h)
          have hconj : e.toLinearMap.comp (f.comp e.symm.toLinearMap) = ρW h := by
            apply LinearMap.ext; intro w
            obtain ⟨⟨s, t⟩, rfl⟩ := e.surjective w
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
            change ρW h s.1 + ρW h t.1 = ρW h (s.1 + t.1)
            exact (map_add (ρW h) s.1 t.1).symm
          have htr : LinearMap.trace ℂ W (ρW h) = LinearMap.trace ℂ (S.toSubmodule × T.toSubmodule) f := by
            rw [← hconj]; exact LinearMap.trace_conj' f e
          rw [Representation.character, htr]
          exact LinearMap.trace_prodMap' (S.toRepresentation h) (T.toRepresentation h)
        rw [hchar_add, hρ₁ h, hρ₂ h, matSum_trace]
        push_cast; rfl

/-- Helper: 1-dimensional `FDRep ℂ H` from a homomorphism `μ : H →* ℂˣ`. -/
noncomputable def fdRepOfChar1 {H : Type} [Group H] (μ : H →* ℂˣ) : FDRep ℂ H :=
  FDRep.of
    { toFun := fun h => (μ h : ℂ) • LinearMap.id (R := ℂ) (M := ℂ)
      map_one' := by apply LinearMap.ext; intro x; simp
      map_mul' := fun a b => by
        apply LinearMap.ext; intro x
        change ((μ (a * b) : ℂˣ) : ℂ) • x = ((μ a : ℂˣ) : ℂ) • ((μ b : ℂˣ) : ℂ) • x
        rw [map_mul, Units.val_mul, mul_smul] }

lemma orderOf_conj_eq {G : Type*} [Group G] (a x : G) : orderOf (a * x * a⁻¹) = orderOf x :=
  MulEquiv.orderOf_eq (MulAut.conj a) x

lemma isPGroup_orderOf_eq_pow {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hP : IsPGroup p G) (g : G) : ∃ k : ℕ, orderOf g = p ^ k := by
  obtain ⟨k, hk⟩ := hP g
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨j, hj⟩

lemma zpowers_isNilpotent {G : Type*} [Group G] (x : G) : Group.IsNilpotent (Subgroup.zpowers x) := by
  letI : CommGroup (Subgroup.zpowers x) :=
    { (inferInstance : Group (Subgroup.zpowers x)) with
      mul_comm := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        rcases ha with ⟨m, rfl⟩
        rcases hb with ⟨n, rfl⟩
        apply Subtype.ext
        change x ^ m * x ^ n = x ^ n * x ^ m
        rw [← zpow_add, ← zpow_add, add_comm] }
  exact CommGroup.isNilpotent

lemma fdRepOfChar1_character {H : Type} [Group H] (μ : H →* ℂˣ) (h : H) :
    (fdRepOfChar1 μ).character h = (μ h : ℂ) := by
  change LinearMap.trace ℂ ℂ ((μ h : ℂ) • LinearMap.id) = (μ h : ℂ)
  rw [map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

/-- Brauer's cyclotomic splitting theorem: `schurIndex (ℚ(ζ_|G|)) V = 1`. -/
lemma brauer_schurIndex_one {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / Fintype.card G)
    let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
    schurIndex F V = 1 := by
  intro ζ F
  let N := Fintype.card G
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN_ne
  let O : Subalgebra ℤ ℂ := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let Gen : Set (G → ℂ) :=
    { f | ∃ (H : Subgroup G) (_ : Group.IsNilpotent H) (W : FDRep ℂ H), f = indChar H W.character }
  let B : Submodule O (G → ℂ) := Submodule.span O Gen
  have hgen_real : ∀ f ∈ Gen, ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) F),
      ∀ g : G, f g = ((ρ g).trace : ℂ) := by
    rintro f ⟨H, hHnil, W, rfl⟩
    obtain ⟨d, ρH, hρH⟩ := nilpotent_char_realizable_over_F H W W.ρ
    refine ⟨Fintype.card ((G ⧸ H) × Fin d), indMat H ρH, fun g => ?_⟩
    rw [indMat_trace]
    congr 1; ext h; exact hρH h
  have hgen_mul_char : ∀ f ∈ Gen, ∀ U : FDRep ℂ G, (fun g => f g * U.character g) ∈ Gen := by
    rintro f ⟨H, hHnil, W, rfl⟩ U
    let Ures : FDRep ℂ H := FDRep.of (U.ρ.comp H.subtype)
    have hres_char : ∀ h : H, Ures.character h = U.character h.1 := fun _ => rfl
    refine ⟨H, hHnil, W ⊗ Ures, ?_⟩
    rw [indChar_mul_classFun H W.character U.character (fun g x => by
      simpa using FDRep.char_conj U g x⁻¹)]
    congr 1; ext h
    rw [FDRep.char_tensor, Pi.mul_apply, hres_char]
  have hB_mul_char : ∀ f ∈ B, ∀ U : FDRep ℂ G, (fun g => f g * U.character g) ∈ B := by
    intro f hf U
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro x hx; exact Submodule.subset_span (hgen_mul_char x hx U)
    · have : (fun g : G => (0 : G → ℂ) g * U.character g) = 0 := by ext g; simp
      rw [this]; exact B.zero_mem
    · intro x y _ _ hx hy
      have : (fun g : G => (x + y) g * U.character g) = (fun g => x g * U.character g) + (fun g => y g * U.character g) := by
        ext g; simp [add_mul]
      rw [this]; exact B.add_mem hx hy
    · intro c x _ hx
      have : (fun g : G => (c • x) g * U.character g) = c • (fun g => x g * U.character g) := by
        ext g; change (c : ℂ) * x g * U.character g = (c : ℂ) * (x g * U.character g); ring
      rw [this]; exact B.smul_mem c hx
  have hB_mul_B : ∀ f ∈ B, ∀ h ∈ B, (fun g => f g * h g) ∈ B := by
    intro f hf h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · intro x hx
      obtain ⟨d, ρ, hρ⟩ := hgen_real x hx
      have hchar : x = (matToFDRepℂ ρ).character := by
        ext g; rw [hρ g, matToFDRepℂ_character]
      rw [hchar]
      exact hB_mul_char f hf (matToFDRepℂ ρ)
    · have : (fun g : G => f g * (0 : G → ℂ) g) = 0 := by ext g; simp
      rw [this]; exact B.zero_mem
    · intro x y _ _ hx hy
      have : (fun g : G => f g * (x + y) g) = (fun g => f g * x g) + (fun g => f g * y g) := by
        ext g; simp [mul_add]
      rw [this]; exact B.add_mem hx hy
    · intro c x _ hx
      have : (fun g : G => f g * (c • x) g) = c • (fun g => f g * x g) := by
        ext g; change f g * ((c : ℂ) * x g) = (c : ℂ) * (f g * x g); ring
      rw [this]; exact B.smul_mem c hx
  have hB_pow : ∀ f ∈ B, ∀ k : ℕ, 1 ≤ k → (fun g => (f g) ^ k) ∈ B := by
    intro f hf k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simpa using hf
      · have h1 : (fun g : G => f g ^ (k + 1)) = fun g => f g ^ k * f g := by
          ext g; rw [pow_succ]
        rw [h1]
        exact hB_mul_B _ (ih (Nat.pos_of_ne_zero hk0)) f hf
  have hO_root : ∀ z : ℂ, z ^ N = 1 → z ∈ O := by
    intro z hz
    obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [← hk]
    exact Subalgebra.pow_mem O (Algebra.subset_adjoin (Set.mem_singleton ζ)) k
  have hcyclic_delta : ∀ x : G,
      (fun g : G => ((Finset.univ.filter fun t : G => t⁻¹ * g * t = x).card : ℂ)) ∈ B := by
    intro x
    obtain ⟨m, hm_card, ζm, _, μ, hμ_O, hμ_sum⟩ := cyclic_delta_char x
    have hcoeff_O : ∀ j : Fin m, (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ ∈ O := by
      intro j
      apply hO_root
      have hxN : (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) ^ N = 1 := by
        apply Subtype.ext; exact pow_card_eq_one
      have h1 : (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ) ^ N = 1 := by
        have := congrArg (fun u : ℂˣ => (u : ℂ))
          (by rw [← map_pow, hxN, map_one] : (μ j ⟨x, Subgroup.mem_zpowers x⟩) ^ N = 1)
        simpa using this
      rw [inv_pow, h1, inv_one]
    have hsum_mem : (∑ j : Fin m, (⟨(μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹, hcoeff_O j⟩ : O) •
        indChar (Subgroup.zpowers x) (fdRepOfChar1 (μ j)).character) ∈ B := by
      refine B.sum_mem fun j _ => B.smul_mem _ (Submodule.subset_span ?_)
      exact ⟨Subgroup.zpowers x, zpowers_isNilpotent x, fdRepOfChar1 (μ j), rfl⟩
    convert hsum_mem using 1
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply]
    have hterm : ∀ j : Fin m,
        ((⟨(μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹, hcoeff_O j⟩ : O) •
          indChar (Subgroup.zpowers x) (fdRepOfChar1 (μ j)).character g) =
        (Nat.card (Subgroup.zpowers x) : ℂ)⁻¹ * ∑ t : G,
          if ht : t⁻¹ * g * t ∈ Subgroup.zpowers x then
            (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ * (μ j ⟨t⁻¹ * g * t, ht⟩ : ℂ) else 0 := by
      intro j
      change (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ *
        ((Nat.card (Subgroup.zpowers x) : ℂ)⁻¹ *
          ∑ t : G, if ht : t⁻¹ * g * t ∈ Subgroup.zpowers x then (fdRepOfChar1 (μ j)).character ⟨t⁻¹ * g * t, ht⟩ else 0) = _
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro t _
      split_ifs with ht
      · rw [fdRepOfChar1_character]
      · simp
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ t : G,
        (∑ j : Fin m, if ht : t⁻¹ * g * t ∈ Subgroup.zpowers x then
          (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ * (μ j ⟨t⁻¹ * g * t, ht⟩ : ℂ) else 0) =
        if t⁻¹ * g * t = x then (Nat.card (Subgroup.zpowers x) : ℂ) else 0 := by
      intro t
      by_cases ht : t⁻¹ * g * t ∈ Subgroup.zpowers x
      · simp_rw [dif_pos ht]
        exact hμ_sum ⟨t⁻¹ * g * t, ht⟩
      · have hne : t⁻¹ * g * t ≠ x := fun h => ht (h ▸ Subgroup.mem_zpowers x)
        rw [Finset.sum_eq_zero (fun j _ => dif_neg ht), if_neg hne]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (Nat.card (Subgroup.zpowers x) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := Subgroup.zpowers x)).ne'
    symm
    rw [mul_comm ((Finset.univ.filter _).card : ℂ), ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  have hcard_classFun : ∀ (γ : G → ℤ), (∀ g t : G, γ (t⁻¹ * g * t) = γ g) →
      (fun g : G => (N : ℂ) * (γ g : ℂ)) ∈ B := by
    intro γ hγ
    have hmem : (∑ x : G, (⟨(γ x : ℂ), by exact_mod_cast O.intCast_mem (γ x)⟩ : O) •
        (fun g : G => ((Finset.univ.filter fun t : G => t⁻¹ * g * t = x).card : ℂ))) ∈ B :=
      B.sum_mem fun x _ => B.smul_mem _ (hcyclic_delta x)
    convert hmem using 1
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply]
    change (N : ℂ) * (γ g : ℂ) = ∑ x : G, (γ x : ℂ) * ((Finset.univ.filter fun t : G => t⁻¹ * g * t = x).card : ℂ)
    have h1 : ∑ x : G, (γ x : ℂ) * ((Finset.univ.filter fun t : G => t⁻¹ * g * t = x).card : ℂ) =
        ∑ t : G, (γ (t⁻¹ * g * t) : ℂ) := by
      have h2 : ∀ x : G, (γ x : ℂ) * ((Finset.univ.filter fun t : G => t⁻¹ * g * t = x).card : ℂ) =
          ∑ t : G, if t⁻¹ * g * t = x then (γ x : ℂ) else 0 := fun x => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [h2]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_eq_single (t⁻¹ * g * t)]
      · rw [if_pos rfl]
      · intro x _ hx; exact if_neg hx.symm
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h1]
    simp_rw [hγ g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hp_theta : ∀ {p : ℕ} (hp : p.Prime) (x : G), ¬ p ∣ orderOf x →
      ∃ (θ : G → ℤ) (m_x : ℕ), ¬ p ∣ m_x ∧
        (fun g : G => (θ g : ℂ)) ∈ B ∧
        (∀ g t : G, θ (t⁻¹ * g * t) = θ g) ∧
        (∀ (g g_reg g_p : G), g = g_reg * g_p → g_reg * g_p = g_p * g_reg →
          ¬ p ∣ orderOf g_reg → (∃ k, orderOf g_p = p ^ k) →
          (¬ IsConj g_reg x → θ g = 0) ∧
          (IsConj g_reg x → θ g ≡ (m_x : ℤ) [ZMOD p])) := by
    intro p hp x hx_reg
    haveI : Fact p.Prime := ⟨hp⟩
    let C : Subgroup G := Subgroup.centralizer ({x} : Set G)
    let P : Sylow p C := Classical.choice inferInstance
    let PG : Subgroup G := P.toSubgroup.map C.subtype
    let Hx : Subgroup G := Subgroup.zpowers x ⊔ PG
    have hPG_pgroup : IsPGroup p PG :=
      P.isPGroup'.of_surjective (C.subtype.subgroupMap P.toSubgroup) (by
        rintro ⟨y, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩)
    have hcomm_x_PG : ∀ a ∈ Subgroup.zpowers x, ∀ b ∈ PG, a * b = b * a := by
      rintro a ⟨k, rfl⟩ b ⟨c, _, rfl⟩
      have hcx : x * c.1 = c.1 * x := c.2 x rfl
      exact (Commute.zpow_left hcx k).eq
    let φ : Subgroup.zpowers x × PG →* Hx :=
      { toFun := fun ab => ⟨ab.1.1 * ab.2.1, Hx.mul_mem (Subgroup.mem_sup_left ab.1.2) (Subgroup.mem_sup_right ab.2.2)⟩
        map_one' := Subtype.ext (mul_one 1)
        map_mul' := fun ab₁ ab₂ => by
          apply Subtype.ext
          change (ab₁.1.1 * ab₂.1.1) * (ab₁.2.1 * ab₂.2.1) = (ab₁.1.1 * ab₁.2.1) * (ab₂.1.1 * ab₂.2.1)
          have hc := hcomm_x_PG ab₂.1.1 ab₂.1.2 ab₁.2.1 ab₁.2.2
          calc (ab₁.1.1 * ab₂.1.1) * (ab₁.2.1 * ab₂.2.1)
              = ab₁.1.1 * (ab₂.1.1 * ab₁.2.1) * ab₂.2.1 := by group
            _ = ab₁.1.1 * (ab₁.2.1 * ab₂.1.1) * ab₂.2.1 := by rw [hc]
            _ = (ab₁.1.1 * ab₁.2.1) * (ab₂.1.1 * ab₂.2.1) := by group }
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨y, hy⟩
      have hle : Hx ≤ { carrier := { z | ∃ a ∈ Subgroup.zpowers x, ∃ b ∈ PG, z = a * b }
                        mul_mem' := by
                          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
                          refine ⟨a₁ * a₂, (Subgroup.zpowers x).mul_mem ha₁ ha₂, b₁ * b₂, PG.mul_mem hb₁ hb₂, ?_⟩
                          have hc := hcomm_x_PG a₂ ha₂ b₁ hb₁
                          calc (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by group
                            _ = a₁ * (a₂ * b₁) * b₂ := by rw [← hc]
                            _ = (a₁ * a₂) * (b₁ * b₂) := by group
                        one_mem' := ⟨1, (Subgroup.zpowers x).one_mem, 1, PG.one_mem, by simp⟩
                        inv_mem' := by
                          rintro _ ⟨a, ha, b, hb, rfl⟩
                          refine ⟨a⁻¹, (Subgroup.zpowers x).inv_mem ha, b⁻¹, PG.inv_mem hb, ?_⟩
                          rw [mul_inv_rev]
                          exact (hcomm_x_PG a⁻¹ ((Subgroup.zpowers x).inv_mem ha) b⁻¹ (PG.inv_mem hb)).symm } := by
        refine sup_le ?_ ?_
        · intro a ha; exact ⟨a, ha, 1, PG.one_mem, by simp⟩
        · intro b hb; exact ⟨1, (Subgroup.zpowers x).one_mem, b, hb, by simp⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hle hy
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      rintro ⟨a, b⟩ hab
      have h1 : a.1 * b.1 = 1 := congrArg Subtype.val hab
      have hab_eq : a.1 = b.1⁻¹ := eq_inv_of_mul_eq_one_left h1
      have hord_a : orderOf a.1 ∣ orderOf x := by
        rcases a.2 with ⟨k, hk⟩
        rw [← hk]
        exact orderOf_dvd_of_pow_eq_one (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow])
      have hord_b : ∃ k, orderOf b.1 = p ^ k := by
        obtain ⟨k, hk⟩ := isPGroup_orderOf_eq_pow hp hPG_pgroup ⟨b.1, b.2⟩
        exact ⟨k, by rwa [← Subgroup.orderOf_coe] at hk⟩
      rcases hord_b with ⟨k, hk⟩
      have hord_a_p : orderOf a.1 = p ^ k := by rw [hab_eq, orderOf_inv, hk]
      have hcop : Nat.Coprime (orderOf x) (p ^ k) :=
        ((hp.coprime_iff_not_dvd.mpr hx_reg).symm).pow_right k
      have hd1 : p ^ k ∣ orderOf x := hord_a_p ▸ hord_a
      have hpk1 : p ^ k = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 dvd_rfl)
      have ha1 : a.1 = 1 := orderOf_eq_one_iff.mp (hord_a_p.trans hpk1)
      have hb1 : b.1 = 1 := by rw [ha1, one_mul] at h1; exact h1
      exact Prod.ext (Subtype.ext ha1) (Subtype.ext hb1)
    let eHx : (Subgroup.zpowers x × PG) ≃* Hx := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    have hHx_nil : Group.IsNilpotent Hx := by
      haveI : Group.IsNilpotent (Subgroup.zpowers x) := zpowers_isNilpotent x
      haveI : Group.IsNilpotent PG := hPG_pgroup.isNilpotent
      haveI : Group.IsNilpotent (Subgroup.zpowers x × PG) := Group.isNilpotent_prod
      exact (Group.isNilpotent_congr eHx).mp inferInstance
    obtain ⟨m, _, _, _, μ, _, hμ_sum⟩ := cyclic_delta_char x
    let μHx : Fin m → (Hx →* ℂˣ) := fun j =>
      (μ j).comp ((MonoidHom.fst (Subgroup.zpowers x) PG).comp eHx.symm.toMonoidHom)
    have hcoeff_O : ∀ j : Fin m, (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ ∈ O := by
      intro j
      apply hO_root
      have hxN : (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) ^ N = 1 := by
        apply Subtype.ext; exact pow_card_eq_one
      have h1 : (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ) ^ N = 1 := by
        have := congrArg (fun u : ℂˣ => (u : ℂ))
          (by rw [← map_pow, hxN, map_one] : (μ j ⟨x, Subgroup.mem_zpowers x⟩) ^ N = 1)
        simpa using this
      rw [inv_pow, h1, inv_one]
    let Sset : G → Finset G := fun g => Finset.univ.filter fun t : G => ∃ b ∈ PG, t⁻¹ * g * t = x * b
    let θ : G → ℤ := fun g => ((Sset g).card / Fintype.card PG : ℕ)
    have hPG_dvd : ∀ g : G, Fintype.card PG ∣ (Sset g).card := by
      intro g
      let rep : G ⧸ PG → G := Quotient.out
      have hrep : ∀ q : G ⧸ PG, (rep q : G ⧸ PG) = q := fun q => Quotient.out_eq q
      let φG : (G ⧸ PG) × PG ≃ G :=
        { toFun := fun p => rep p.1 * p.2
          invFun := fun t => ⟨(t : G ⧸ PG), ⟨(rep (t : G ⧸ PG))⁻¹ * t, QuotientGroup.eq.mp (by rw [hrep])⟩⟩
          left_inv := fun ⟨q, b⟩ => by
            have h1 : ((rep q * b : G) : G ⧸ PG) = q := by
              trans ((rep q : G) : G ⧸ PG)
              · apply QuotientGroup.eq.mpr
                rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
                exact PG.inv_mem b.2
              · exact hrep q
            exact Prod.ext h1 (Subtype.ext (by simp [h1]))
          right_inv := fun t => by simp }
      have hinv_u : ∀ (q : G ⧸ PG) (u : PG),
          (∃ b ∈ PG, (rep q * u)⁻¹ * g * (rep q * u) = x * b) ↔
          (∃ b ∈ PG, (rep q)⁻¹ * g * rep q = x * b) := by
        intro q u
        have hxu : (u : G)⁻¹ * x * u = x := by
          have := hcomm_x_PG x (Subgroup.mem_zpowers x) u.1 u.2
          calc (u : G)⁻¹ * x * u = (u : G)⁻¹ * (u * x) := by rw [← this]; group
            _ = x := by group
        constructor
        · rintro ⟨b, hb, heq⟩
          refine ⟨u * b * (u : G)⁻¹, PG.mul_mem (PG.mul_mem u.2 hb) (PG.inv_mem u.2), ?_⟩
          have h1 : (rep q)⁻¹ * g * rep q = (u : G) * ((rep q * u)⁻¹ * g * (rep q * u)) * (u : G)⁻¹ := by group
          rw [h1, heq]
          have hux : (u : G) * x = x * u := (hcomm_x_PG x (Subgroup.mem_zpowers x) u.1 u.2).symm
          calc (u : G) * (x * b) * (u : G)⁻¹ = ((u : G) * x) * b * (u : G)⁻¹ := by group
            _ = (x * (u : G)) * b * (u : G)⁻¹ := by rw [hux]
            _ = x * ((u : G) * b * (u : G)⁻¹) := by group
        · rintro ⟨b, hb, heq⟩
          refine ⟨(u : G)⁻¹ * b * u, PG.mul_mem (PG.mul_mem (PG.inv_mem u.2) hb) u.2, ?_⟩
          have h1 : (rep q * u)⁻¹ * g * (rep q * u) = (u : G)⁻¹ * ((rep q)⁻¹ * g * rep q) * u := by group
          rw [h1, heq]
          calc (u : G)⁻¹ * (x * b) * u = ((u : G)⁻¹ * x * u) * ((u : G)⁻¹ * b * u) := by group
            _ = x * ((u : G)⁻¹ * b * u) := by rw [hxu]
      have hcard_eq : (Sset g).card =
          (Finset.univ.filter fun q : G ⧸ PG => ∃ b ∈ PG, (rep q)⁻¹ * g * rep q = x * b).card * Fintype.card PG := by
        have h1 : (Sset g).card = ∑ t : G, if t ∈ Sset g then 1 else 0 := by
          simp [Finset.sum_boole]
        rw [h1, ← φG.sum_comp, Fintype.sum_prod_type]
        have h2 : ∀ q : G ⧸ PG,
            (∑ u : PG, if φG (q, u) ∈ Sset g then (1 : ℕ) else 0) =
            if (∃ b ∈ PG, (rep q)⁻¹ * g * rep q = x * b) then Fintype.card PG else 0 := by
          intro q
          have h3 : ∀ u : PG, (φG (q, u) ∈ Sset g) ↔ (∃ b ∈ PG, (rep q)⁻¹ * g * rep q = x * b) := fun u => by
            simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hinv_u q u
          simp_rw [h3]
          by_cases hq : ∃ b ∈ PG, (rep q)⁻¹ * g * rep q = x * b
          · simp [hq]
          · simp [hq]
        simp_rw [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      exact ⟨_, by rw [hcard_eq, mul_comm]⟩
    have hθ_mem : (fun g : G => (θ g : ℂ)) ∈ B := by
      have hsum_mem : (∑ j : Fin m, (⟨(μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹, hcoeff_O j⟩ : O) •
          indChar Hx (fdRepOfChar1 (μHx j)).character) ∈ B :=
        B.sum_mem fun j _ => B.smul_mem _ (Submodule.subset_span ⟨Hx, hHx_nil, fdRepOfChar1 (μHx j), rfl⟩)
      convert hsum_mem using 1
      ext g
      simp only [Finset.sum_apply, Pi.smul_apply]
      have hterm : ∀ j : Fin m,
          ((⟨(μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹, hcoeff_O j⟩ : O) •
            indChar Hx (fdRepOfChar1 (μHx j)).character g) =
          (Nat.card Hx : ℂ)⁻¹ * ∑ t : G,
            if ht : t⁻¹ * g * t ∈ Hx then
              (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ *
                (μ j (eHx.symm ⟨t⁻¹ * g * t, ht⟩).1 : ℂ) else 0 := by
        intro j
        change (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ *
          ((Nat.card Hx : ℂ)⁻¹ *
            ∑ t : G, if ht : t⁻¹ * g * t ∈ Hx then (fdRepOfChar1 (μHx j)).character ⟨t⁻¹ * g * t, ht⟩ else 0) = _
        rw [mul_left_comm, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro t _
        split_ifs with ht
        · rw [fdRepOfChar1_character]; rfl
        · simp
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ t : G,
          (∑ j : Fin m, if ht : t⁻¹ * g * t ∈ Hx then
            (μ j ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)⁻¹ * (μ j (eHx.symm ⟨t⁻¹ * g * t, ht⟩).1 : ℂ) else 0) =
          if t ∈ Sset g then (Nat.card (Subgroup.zpowers x) : ℂ) else 0 := by
        intro t
        have hmem_iff : t ∈ Sset g ↔ ∃ ht : t⁻¹ * g * t ∈ Hx, (eHx.symm ⟨t⁻¹ * g * t, ht⟩).1.1 = x := by
          simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨b, hb, heq⟩
            have ht : t⁻¹ * g * t ∈ Hx := by
              rw [heq]; exact Hx.mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers x)) (Subgroup.mem_sup_right hb)
            refine ⟨ht, ?_⟩
            have hpre : eHx (⟨x, Subgroup.mem_zpowers x⟩, ⟨b, hb⟩) = ⟨t⁻¹ * g * t, ht⟩ := Subtype.ext heq.symm
            have := eHx.symm_apply_eq.mpr hpre.symm
            exact congrArg (fun p : Subgroup.zpowers x × PG => p.1.1) this
          · rintro ⟨ht, hfst⟩
            let p := eHx.symm ⟨t⁻¹ * g * t, ht⟩
            refine ⟨p.2.1, p.2.2, ?_⟩
            have h1 := congrArg Subtype.val (eHx.apply_symm_apply ⟨t⁻¹ * g * t, ht⟩)
            change p.1.1 * p.2.1 = t⁻¹ * g * t at h1
            rw [← h1, hfst]
        by_cases ht : t⁻¹ * g * t ∈ Hx
        · simp_rw [dif_pos ht]
          rw [hμ_sum (eHx.symm ⟨t⁻¹ * g * t, ht⟩).1]
          by_cases hts : t ∈ Sset g
          · obtain ⟨_, hfst⟩ := hmem_iff.mp hts
            rw [if_pos hfst, if_pos hts]
          · have hnfst : (eHx.symm ⟨t⁻¹ * g * t, ht⟩).1.1 ≠ x := fun h => hts (hmem_iff.mpr ⟨ht, h⟩)
            rw [if_neg hnfst, if_neg hts]
        · have hts : t ∉ Sset g := fun h => ht (hmem_iff.mp h).1
          rw [Finset.sum_eq_zero (fun j _ => dif_neg ht), if_neg hts]
      simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hcardHx : Nat.card Hx = Nat.card (Subgroup.zpowers x) * Fintype.card PG := by
        rw [← Nat.card_congr eHx.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card (α := PG)]
      rw [hcardHx]
      obtain ⟨q, hq⟩ := hPG_dvd g
      have hθ_eq : θ g = (q : ℤ) := by
        dsimp only [θ]
        rw [hq, Nat.mul_div_cancel_left _ Fintype.card_pos]
      rw [hθ_eq, hq]
      have hc1 : (Nat.card (Subgroup.zpowers x) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.card_pos (α := Subgroup.zpowers x)).ne'
      have hc2 : (Fintype.card PG : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      push_cast
      field_simp [hc1, hc2]
    have hθ_conj : ∀ g t : G, θ (t⁻¹ * g * t) = θ g := by
      intro g t
      dsimp only [θ]
      congr 2
      apply Finset.card_bij (fun s _ => t * s)
      · intro s hs
        simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rcases hs with ⟨b, hb, heq⟩
        refine ⟨b, hb, ?_⟩
        have : (t * s)⁻¹ * g * (t * s) = s⁻¹ * (t⁻¹ * g * t) * s := by group
        rwa [this]
      · intro s₁ _ s₂ _ h; exact mul_left_cancel h
      · intro s hs
        refine ⟨t⁻¹ * s, ?_, by group⟩
        simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rcases hs with ⟨b, hb, heq⟩
        refine ⟨b, hb, ?_⟩
        have : (t⁻¹ * s)⁻¹ * (t⁻¹ * g * t) * (t⁻¹ * s) = s⁻¹ * g * s := by group
        rwa [this]
    let m_x : ℕ := P.toSubgroup.index
    have hmx_not_dvd : ¬ p ∣ m_x := by
      have hcardP : Nat.card P.toSubgroup = p ^ (Nat.card C).factorization p :=
        Sylow.card_eq_multiplicity P
      have hmul := Subgroup.card_mul_index P.toSubgroup
      rw [hcardP] at hmul
      have hfac := Nat.ordProj_mul_ordCompl_eq_self (Nat.card C) p
      have hEq : m_x = ordCompl[p] (Nat.card C) :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (hmul.trans hfac.symm)
      rw [hEq]
      exact Nat.not_dvd_ordCompl hp (Nat.card_pos (α := C)).ne'
    refine ⟨θ, m_x, hmx_not_dvd, hθ_mem, hθ_conj, ?_⟩
    intro g g_reg g_p hg hcomm hr ⟨kp, hkp⟩
    have hmem_iff_decomp : ∀ t : G, (∃ b ∈ PG, t⁻¹ * g * t = x * b) ↔
        t⁻¹ * g_reg * t = x ∧ t⁻¹ * g_p * t ∈ PG := by
      intro t
      have hconj_eq : t⁻¹ * g * t = (t⁻¹ * g_reg * t) * (t⁻¹ * g_p * t) := by rw [hg]; group
      have hconj_comm : (t⁻¹ * g_reg * t) * (t⁻¹ * g_p * t) = (t⁻¹ * g_p * t) * (t⁻¹ * g_reg * t) := by
        calc (t⁻¹ * g_reg * t) * (t⁻¹ * g_p * t) = t⁻¹ * (g_reg * g_p) * t := by group
          _ = t⁻¹ * (g_p * g_reg) * t := by rw [hcomm]
          _ = (t⁻¹ * g_p * t) * (t⁻¹ * g_reg * t) := by group
      have hord_reg : orderOf (t⁻¹ * g_reg * t) = orderOf g_reg := by
        simpa [inv_inv] using orderOf_conj_eq t⁻¹ g_reg
      have hord_p : orderOf (t⁻¹ * g_p * t) = p ^ kp := by
        have := orderOf_conj_eq t⁻¹ g_p
        simpa [inv_inv, hkp] using this
      constructor
      · rintro ⟨b, hb, heq⟩
        have hb_p : ∃ kb, orderOf b = p ^ kb := by
          obtain ⟨kb, hkb⟩ := isPGroup_orderOf_eq_pow hp hPG_pgroup ⟨b, hb⟩
          exact ⟨kb, by rwa [← Subgroup.orderOf_coe] at hkb⟩
        have hxb_comm : x * b = b * x := hcomm_x_PG x (Subgroup.mem_zpowers x) b hb
        obtain ⟨h1, h2⟩ := p_decomp_unique hp (hconj_eq.symm.trans heq) hconj_comm hxb_comm
          (hord_reg ▸ hr) hx_reg ⟨kp, hord_p⟩ hb_p
        exact ⟨h1, h2 ▸ hb⟩
      · rintro ⟨h1, h2⟩
        exact ⟨t⁻¹ * g_p * t, h2, by rw [hconj_eq, h1]⟩
    constructor
    · intro hnotconj
      have hempty : Sset g = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨h1, _⟩ := (hmem_iff_decomp t).mp ht
        apply hnotconj
        rw [isConj_iff]
        exact ⟨t⁻¹, by simpa using h1⟩
      simp [θ, hempty]
    · intro hconj
      rw [isConj_iff] at hconj
      obtain ⟨u, hu⟩ := hconj
      let g' := u * g * u⁻¹
      let g_p' := u * g_p * u⁻¹
      have hθ_eq_g' : θ g = θ g' := by
        have := hθ_conj g u⁻¹
        simpa [g'] using this.symm
      rw [hθ_eq_g']
      have hg_p'_C : g_p' ∈ C := by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        have h1 : x * g_p' = u * (g_reg * g_p) * u⁻¹ := by rw [← hu]; dsimp only [g_p']; group
        have h2 : g_p' * x = u * (g_p * g_reg) * u⁻¹ := by rw [← hu]; dsimp only [g_p']; group
        rw [h1, h2, hcomm]
      have hSset_g' : ∀ t : G, t ∈ Sset g' ↔ ∃ (ht : t ∈ C), (⟨t, ht⟩ : C)⁻¹ * ⟨g_p', hg_p'_C⟩ * ⟨t, ht⟩ ∈ P.toSubgroup := by
        intro t
        have h1 : (∃ b ∈ PG, t⁻¹ * g' * t = x * b) ↔ t⁻¹ * x * t = x ∧ t⁻¹ * g_p' * t ∈ PG := by
          have hg'_eq : g' = x * g_p' := by dsimp only [g', g_p']; rw [hg, ← hu]; group
          have hg'_comm : x * g_p' = g_p' * x := hg_p'_C x rfl
          have hord_gp' : orderOf g_p' = p ^ kp := by
            have := orderOf_conj_eq u g_p
            simpa [g_p', hkp] using this
          have hconj_eq : t⁻¹ * g' * t = (t⁻¹ * x * t) * (t⁻¹ * g_p' * t) := by rw [hg'_eq]; group
          have hconj_comm : (t⁻¹ * x * t) * (t⁻¹ * g_p' * t) = (t⁻¹ * g_p' * t) * (t⁻¹ * x * t) := by
            calc (t⁻¹ * x * t) * (t⁻¹ * g_p' * t) = t⁻¹ * (x * g_p') * t := by group
              _ = t⁻¹ * (g_p' * x) * t := by rw [hg'_comm]
              _ = (t⁻¹ * g_p' * t) * (t⁻¹ * x * t) := by group
          have hord1 : orderOf (t⁻¹ * x * t) = orderOf x := by
            simpa [inv_inv] using orderOf_conj_eq t⁻¹ x
          have hord2 : orderOf (t⁻¹ * g_p' * t) = p ^ kp := by
            have := orderOf_conj_eq t⁻¹ g_p'
            simpa [inv_inv, hord_gp'] using this
          constructor
          · rintro ⟨b, hb, heq⟩
            obtain ⟨kb, hkb⟩ := isPGroup_orderOf_eq_pow hp hPG_pgroup ⟨b, hb⟩
            have hkb' : orderOf b = p ^ kb := by rwa [← Subgroup.orderOf_coe] at hkb
            obtain ⟨r1, r2⟩ := p_decomp_unique hp (hconj_eq.symm.trans heq) hconj_comm
              (hcomm_x_PG x (Subgroup.mem_zpowers x) b hb) (hord1 ▸ hx_reg) hx_reg ⟨kp, hord2⟩ ⟨kb, hkb'⟩
            exact ⟨r1, r2 ▸ hb⟩
          · rintro ⟨r1, r2⟩
            exact ⟨t⁻¹ * g_p' * t, r2, by rw [hconj_eq, r1]⟩
        simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [h1]
        constructor
        · rintro ⟨htx, htPG⟩
          have htC : t ∈ C := by
            intro y hy; rw [Set.mem_singleton_iff.mp hy]
            calc x * t = t * (t⁻¹ * x * t) := by group
              _ = t * x := by rw [htx]
          refine ⟨htC, ?_⟩
          rcases htPG with ⟨c, hcP, hc_eq⟩
          have : (⟨t, htC⟩ : C)⁻¹ * ⟨g_p', hg_p'_C⟩ * ⟨t, htC⟩ = c := Subtype.ext hc_eq.symm
          rwa [this]
        · rintro ⟨htC, htP⟩
          refine ⟨?_, ⟨_, htP, rfl⟩⟩
          have hxt : x * t = t * x := htC x rfl
          calc t⁻¹ * x * t = t⁻¹ * (t * x) := by rw [← hxt]; group
            _ = x := by group
      let Q := Subgroup.zpowers (⟨g_p', hg_p'_C⟩ : C)
      have hQ_pgroup : IsPGroup p Q := by
        rw [IsPGroup.iff_card]
        have hord_gp' : orderOf (⟨g_p', hg_p'_C⟩ : C) = p ^ kp := by
          have h1 : orderOf (⟨g_p', hg_p'_C⟩ : C) = orderOf g_p' := (Subgroup.orderOf_coe _).symm
          have h2 : orderOf g_p' = orderOf g_p := by simpa [g_p'] using orderOf_conj_eq u g_p
          rw [h1, h2, hkp]
        exact ⟨kp, by rw [Nat.card_zpowers, hord_gp']⟩
      have hfix_card : (Sset g').card =
          Nat.card (MulAction.fixedPoints Q (C ⧸ P.toSubgroup)) * Fintype.card PG := by
        have hcardPG : Fintype.card PG = Fintype.card P.toSubgroup := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
          exact Subgroup.card_map_of_injective C.subtype_injective
        rw [hcardPG]
        have hS1 : (Sset g').card =
            (Finset.univ.filter fun c : C => c⁻¹ * ⟨g_p', hg_p'_C⟩ * c ∈ P.toSubgroup).card := by
          apply Finset.card_bij (fun t ht => ⟨t, ((hSset_g' t).mp ht).1⟩)
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((hSset_g' t).mp ht).2
          · intro t₁ _ t₂ _ h; exact congrArg Subtype.val h
          · intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            exact ⟨c.1, (hSset_g' c.1).mpr ⟨c.2, hc⟩, rfl⟩
        rw [hS1]
        let repC : C ⧸ P.toSubgroup → C := Quotient.out
        have hrepC : ∀ q : C ⧸ P.toSubgroup, (repC q : C ⧸ P.toSubgroup) = q := fun q => Quotient.out_eq q
        let φC : (C ⧸ P.toSubgroup) × P.toSubgroup ≃ C :=
          { toFun := fun p => repC p.1 * p.2
            invFun := fun c => ⟨(c : C ⧸ P.toSubgroup), ⟨(repC (c : C ⧸ P.toSubgroup))⁻¹ * c,
              QuotientGroup.eq.mp (by rw [hrepC])⟩⟩
            left_inv := fun ⟨q, b⟩ => by
              have h1 : ((repC q * b : C) : C ⧸ P.toSubgroup) = q := by
                trans ((repC q : C) : C ⧸ P.toSubgroup)
                · apply QuotientGroup.eq.mpr
                  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
                  exact P.toSubgroup.inv_mem b.2
                · exact hrepC q
              exact Prod.ext h1 (Subtype.ext (by simp [h1]))
            right_inv := fun c => by simp }
        have hfix_iff : ∀ q : C ⧸ P.toSubgroup,
            q ∈ MulAction.fixedPoints Q (C ⧸ P.toSubgroup) ↔
            (repC q)⁻¹ * ⟨g_p', hg_p'_C⟩ * repC q ∈ P.toSubgroup := by
          intro q
          constructor
          · intro hq
            have h2 : ((⟨g_p', hg_p'_C⟩ * repC q : C) : C ⧸ P.toSubgroup) = ((repC q : C) : C ⧸ P.toSubgroup) := by
              change (⟨g_p', hg_p'_C⟩ : C) • (repC q : C ⧸ P.toSubgroup) = (repC q : C ⧸ P.toSubgroup)
              rw [hrepC q]; exact hq ⟨⟨g_p', hg_p'_C⟩, Subgroup.mem_zpowers _⟩
            simpa [mul_assoc] using QuotientGroup.eq.mp h2.symm
          · intro hmem
            have hgen : (⟨g_p', hg_p'_C⟩ : C) • q = q := by
              have h2 : ((repC q : C) : C ⧸ P.toSubgroup) = ((⟨g_p', hg_p'_C⟩ * repC q : C) : C ⧸ P.toSubgroup) :=
                QuotientGroup.eq.mpr (by simpa [mul_assoc] using hmem)
              rw [← hrepC q]
              exact h2.symm
            rintro ⟨y, k, rfl⟩
            change ((⟨g_p', hg_p'_C⟩ : C) ^ k) • q = q
            induction k using Int.induction_on with
            | zero => simp
            | succ n ih => rw [zpow_add_one, mul_smul, hgen, ih]
            | pred n ih =>
              have hinv : (⟨g_p', hg_p'_C⟩ : C)⁻¹ • q = q := by
                calc (⟨g_p', hg_p'_C⟩ : C)⁻¹ • q = (⟨g_p', hg_p'_C⟩ : C)⁻¹ • ((⟨g_p', hg_p'_C⟩ : C) • q) := by rw [hgen]
                  _ = q := by rw [inv_smul_smul]
              rw [zpow_sub_one, mul_smul, hinv, ih]
        have hsum_c : (Finset.univ.filter fun c : C => c⁻¹ * ⟨g_p', hg_p'_C⟩ * c ∈ P.toSubgroup).card =
            ∑ c : C, if c⁻¹ * ⟨g_p', hg_p'_C⟩ * c ∈ P.toSubgroup then 1 else 0 := by
          simp [Finset.sum_boole]
        rw [hsum_c, ← φC.sum_comp, Fintype.sum_prod_type]
        have hfiber : ∀ q : C ⧸ P.toSubgroup,
            (∑ b : P.toSubgroup, if (φC (q, b))⁻¹ * ⟨g_p', hg_p'_C⟩ * φC (q, b) ∈ P.toSubgroup then (1 : ℕ) else 0) =
            if q ∈ MulAction.fixedPoints Q (C ⧸ P.toSubgroup) then Fintype.card P.toSubgroup else 0 := by
          intro q
          have hb_iff : ∀ b : P.toSubgroup,
              ((φC (q, b))⁻¹ * ⟨g_p', hg_p'_C⟩ * φC (q, b) ∈ P.toSubgroup) ↔
              q ∈ MulAction.fixedPoints Q (C ⧸ P.toSubgroup) := fun b => by
            rw [hfix_iff q]
            have hconj : (repC q * b.1)⁻¹ * ⟨g_p', hg_p'_C⟩ * (repC q * b.1) =
                b.1⁻¹ * ((repC q)⁻¹ * ⟨g_p', hg_p'_C⟩ * repC q) * b.1 := by group
            change (repC q * b.1)⁻¹ * ⟨g_p', hg_p'_C⟩ * (repC q * b.1) ∈ P.toSubgroup ↔ _
            rw [hconj]
            exact ⟨fun h => by
              have : (repC q)⁻¹ * ⟨g_p', hg_p'_C⟩ * repC q =
                  b.1 * (b.1⁻¹ * ((repC q)⁻¹ * ⟨g_p', hg_p'_C⟩ * repC q) * b.1) * b.1⁻¹ := by group
              rw [this]; exact P.toSubgroup.mul_mem (P.toSubgroup.mul_mem b.2 h) (P.toSubgroup.inv_mem b.2),
              fun h => P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem b.2) h) b.2⟩
          simp_rw [hb_iff]
          by_cases hq : q ∈ MulAction.fixedPoints Q (C ⧸ P.toSubgroup)
          · simp [hq]
          · simp [hq]
        simp_rw [hfiber, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        congr 1
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hθ_val : θ g' = (Nat.card (MulAction.fixedPoints Q (C ⧸ P.toSubgroup)) : ℤ) := by
        dsimp only [θ]
        rw [hfix_card, Nat.mul_div_cancel _ Fintype.card_pos]
      rw [hθ_val]
      have hmod := hQ_pgroup.card_modEq_card_fixedPoints (C ⧸ P.toSubgroup)
      rw [← Subgroup.index_eq_card] at hmod
      exact Int.natCast_modEq_iff.mpr hmod.symm
  have hordCompl_mem : ∀ {p : ℕ} (hp : p.Prime), (fun _ : G => ((ordCompl[p] N : ℕ) : ℂ)) ∈ B := by
    intro p hp
    haveI : Finite (ConjClasses G) := Quotient.finite _
    haveI : Fintype (ConjClasses G) := Fintype.ofFinite _
    let repCC : ConjClasses G → G := fun c => Classical.choose c.exists_rep
    have hrepCC : ∀ c : ConjClasses G, ConjClasses.mk (repCC c) = c := fun c =>
      Classical.choose_spec c.exists_rep
    let pRegClasses : Finset (ConjClasses G) :=
      Finset.univ.filter fun c => ¬ p ∣ orderOf (repCC c)
    have hchoose : ∀ c ∈ pRegClasses,
        ∃ (θ : G → ℤ), (fun g : G => (θ g : ℂ)) ∈ B ∧
          (∀ g t : G, θ (t⁻¹ * g * t) = θ g) ∧
          (∀ (g g_reg g_p : G), g = g_reg * g_p → g_reg * g_p = g_p * g_reg →
            ¬ p ∣ orderOf g_reg → (∃ k, orderOf g_p = p ^ k) →
            (ConjClasses.mk g_reg ≠ c → θ g = 0) ∧
            (ConjClasses.mk g_reg = c → θ g ≡ 1 [ZMOD p])) := by
      intro c hc
      have hreg : ¬ p ∣ orderOf (repCC c) := (Finset.mem_filter.mp hc).2
      obtain ⟨θ₀, m_x, hmx, hθ₀_B, hθ₀_conj, hθ₀_spec⟩ := hp_theta hp (repCC c) hreg
      have hcop : Nat.Coprime m_x p := (hp.coprime_iff_not_dvd.mpr hmx).symm
      let coeff : ℤ := Nat.gcdA m_x p
      have hbez : (m_x : ℤ) * coeff + (p : ℤ) * Nat.gcdB m_x p = 1 := by
        have h1 := Nat.gcd_eq_gcd_ab m_x p
        rw [hcop.gcd_eq_one] at h1
        simpa [coeff] using h1.symm
      have hcoeff_mod : coeff * (m_x : ℤ) ≡ 1 [ZMOD p] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨Nat.gcdB m_x p, by linarith⟩
      refine ⟨fun g => coeff * θ₀ g, ?_, fun g t => by dsimp only; rw [hθ₀_conj], ?_⟩
      · have h1 : (fun g : G => ((coeff * θ₀ g : ℤ) : ℂ)) =
            (⟨(coeff : ℂ), by exact_mod_cast O.intCast_mem coeff⟩ : O) • (fun g => (θ₀ g : ℂ)) := by
          ext g; push_cast; rfl
        rw [h1]
        exact B.smul_mem _ hθ₀_B
      · intro g g_reg g_p hg hcomm hr hpk
        obtain ⟨hneq, heq⟩ := hθ₀_spec g g_reg g_p hg hcomm hr hpk
        have hconj_iff : IsConj g_reg (repCC c) ↔ ConjClasses.mk g_reg = c := by
          rw [← ConjClasses.mk_eq_mk_iff_isConj, hrepCC c]
        constructor
        · intro hne; dsimp only; rw [hneq (fun h => hne (hconj_iff.mp h)), mul_zero]
        · intro he
          have hm1 := heq (hconj_iff.mpr he)
          exact (hm1.mul_left coeff).trans hcoeff_mod
    let θc : ConjClasses G → (G → ℤ) := fun c =>
      if hc : c ∈ pRegClasses then Classical.choose (hchoose c hc) else fun _ => 0
    let Θ : G → ℤ := fun g => ∑ c ∈ pRegClasses, θc c g
    have hΘ_B : (fun g : G => (Θ g : ℂ)) ∈ B := by
      have h1 : (fun g : G => (Θ g : ℂ)) = ∑ c ∈ pRegClasses, (fun g => (θc c g : ℂ)) := by
        ext g; simp [Θ]
      rw [h1]
      refine B.sum_mem fun c hc => ?_
      simp only [θc, dif_pos hc]
      exact (Classical.choose_spec (hchoose c hc)).1
    have hΘ_conj : ∀ g t : G, Θ (t⁻¹ * g * t) = Θ g := fun g t => by
      dsimp only [Θ]
      apply Finset.sum_congr rfl; intro c hc
      simp only [θc, dif_pos hc]
      exact (Classical.choose_spec (hchoose c hc)).2.1 g t
    have hΘ_mod : ∀ g : G, Θ g ≡ 1 [ZMOD p] := by
      intro g
      obtain ⟨g_reg, g_p, hg, hcomm, hr, k, hk, _, _⟩ := p_decomp hp g
      let c₀ := ConjClasses.mk g_reg
      have hc₀_mem : c₀ ∈ pRegClasses := by
        simp only [pRegClasses, Finset.mem_filter, Finset.mem_univ, true_and]
        have hconj : IsConj g_reg (repCC c₀) := ConjClasses.mk_eq_mk_iff_isConj.mp (hrepCC c₀).symm
        obtain ⟨u, hu⟩ := isConj_iff.mp hconj
        have hord : orderOf (repCC c₀) = orderOf g_reg := by
          rw [← hu]; exact orderOf_conj_eq u g_reg
        rwa [hord]
      have hsum_single : Θ g = θc c₀ g := by
        dsimp only [Θ]
        rw [Finset.sum_eq_single c₀]
        · intro c hc hne
          simp only [θc, dif_pos hc]
          exact ((Classical.choose_spec (hchoose c hc)).2.2 g g_reg g_p hg hcomm hr ⟨k, hk⟩).1 (Ne.symm hne)
        · intro h; exact False.elim (h hc₀_mem)
      rw [hsum_single]
      simp only [θc, dif_pos hc₀_mem]
      exact ((Classical.choose_spec (hchoose c₀ hc₀_mem)).2.2 g g_reg g_p hg hcomm hr ⟨k, hk⟩).2 rfl
    let r := N.factorization p
    let m_p := ordCompl[p] N
    have hfac : p ^ r * m_p = N := Nat.ordProj_mul_ordCompl_eq_self N p
    have hpow_mod : ∀ g : G, (Θ g) ^ (p ^ r) ≡ 1 [ZMOD (p ^ r : ℕ)] := by
      intro g
      have h1 := int_pow_prime_pow_modEq hp (hΘ_mod g) r
      exact h1.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (Nat.le_succ r)))
    let γ : G → ℤ := fun g => ((Θ g) ^ (p ^ r) - 1) / ((p ^ r : ℕ) : ℤ)
    have hγ_spec : ∀ g : G, ((p ^ r : ℕ) : ℤ) * γ g = (Θ g) ^ (p ^ r) - 1 := by
      intro g
      have hdvd : ((p ^ r : ℕ) : ℤ) ∣ ((Θ g) ^ (p ^ r) - 1) := Int.modEq_iff_dvd.mp (hpow_mod g).symm
      exact Int.mul_ediv_cancel' hdvd
    have hγ_conj : ∀ g t : G, γ (t⁻¹ * g * t) = γ g := fun g t => by
      dsimp only [γ]; rw [hΘ_conj g t]
    have hΘpow_B : (fun g : G => ((Θ g : ℂ) ^ (p ^ r))) ∈ B :=
      hB_pow _ hΘ_B (p ^ r) (pow_pos hp.pos r)
    have h1 : (fun _ : G => (m_p : ℂ)) =
        (⟨(m_p : ℂ), by exact_mod_cast O.natCast_mem m_p⟩ : O) • (fun g => (Θ g : ℂ) ^ (p ^ r)) -
        (fun g => (N : ℂ) * (γ g : ℂ)) := by
      ext g
      change (m_p : ℂ) = (m_p : ℂ) * (Θ g : ℂ) ^ (p ^ r) - (N : ℂ) * (γ g : ℂ)
      have hN_eq : (N : ℂ) = (m_p : ℂ) * ((p ^ r : ℕ) : ℂ) := by
        rw [← hfac]; push_cast; ring
      have hγℂ : ((p ^ r : ℕ) : ℂ) * (γ g : ℂ) = (Θ g : ℂ) ^ (p ^ r) - 1 := by
        have := congrArg (Int.cast (R := ℂ)) (hγ_spec g)
        simpa using this
      rw [hN_eq, mul_assoc, hγℂ]
      ring
    change (fun _ : G => (m_p : ℂ)) ∈ B
    rw [h1]
    exact B.sub_mem (B.smul_mem _ hΘpow_B) (hcard_classFun γ hγ_conj)
  have hone_mem : (fun _ : G => (1 : ℂ)) ∈ B := by
    have hN_mem : (fun _ : G => (N : ℂ)) ∈ B := by
      simpa using hcard_classFun (fun _ => 1) (fun _ _ => rfl)
    suffices h : ∀ d : ℕ, 0 < d → (fun _ : G => (d : ℂ)) ∈ B → (fun _ : G => (1 : ℂ)) ∈ B by
      exact h N hN_pos hN_mem
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd_pos hd_mem
      by_cases hd1 : d = 1
      · subst hd1; simpa using hd_mem
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
        let m := ordCompl[p] N
        have hm_mem : (fun _ : G => (m : ℂ)) ∈ B := hordCompl_mem hp
        let g := Nat.gcd d m
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hd_pos
        have hg_lt : g < d := by
          apply lt_of_le_of_ne (Nat.gcd_le_left m hd_pos)
          intro heq
          have hdm : d ∣ m := heq ▸ Nat.gcd_dvd_right d m
          exact Nat.not_dvd_ordCompl hp hN_ne (dvd_trans hpd hdm)
        have hg_mem : (fun _ : G => (g : ℂ)) ∈ B := by
          have hbez : (g : ℤ) = (d : ℤ) * Nat.gcdA d m + (m : ℤ) * Nat.gcdB d m :=
            Nat.gcd_eq_gcd_ab d m
          have h1 : (fun _ : G => (g : ℂ)) =
              (⟨(Nat.gcdA d m : ℂ), by exact_mod_cast O.intCast_mem _⟩ : O) • (fun _ : G => (d : ℂ)) +
              (⟨(Nat.gcdB d m : ℂ), by exact_mod_cast O.intCast_mem _⟩ : O) • (fun _ : G => (m : ℂ)) := by
            ext x
            have h2 := congrArg (Int.cast (R := ℂ)) hbez
            push_cast at h2
            change (g : ℂ) = (Nat.gcdA d m : ℂ) * (d : ℂ) + (Nat.gcdB d m : ℂ) * (m : ℂ)
            rw [h2]; ring
          rw [h1]
          exact B.add_mem (B.smul_mem _ hd_mem) (B.smul_mem _ hm_mem)
        exact ih g hg_lt hg_pos hg_mem
  have hχ_mem : V.character ∈ B := by
    have h1 : V.character = fun g => (1 : ℂ) * V.character g := by ext g; simp
    rw [h1]
    exact hB_mul_char _ hone_mem V
  have hinner_dvd : ∀ f ∈ B, ∃ α ∈ O,
      (N : ℂ)⁻¹ * ∑ g : G, f g * V.character g⁻¹ = (schurIndex F V : ℂ) * α := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro x hx
      obtain ⟨d, ρ, hρ⟩ := hgen_real x hx
      have h1 : ∑ g : G, x g * V.character g⁻¹ =
          ((finrank ℂ (V ⟶ matToFDRepℂ ρ) * N : ℕ) : ℂ) := by
        simp_rw [hρ]
        exact mat_char_inner_eq_finrank V ρ
      obtain ⟨k, hk⟩ := schurIndex_dvd_of_rep F V ρ
      refine ⟨(k : ℂ), by exact_mod_cast O.natCast_mem k, ?_⟩
      rw [h1, hk]
      have hNneℂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
      push_cast
      field_simp [hNneℂ]
    · refine ⟨0, O.zero_mem, by simp⟩
    · rintro x y _ _ ⟨α₁, hα₁, h1⟩ ⟨α₂, hα₂, h2⟩
      refine ⟨α₁ + α₂, O.add_mem hα₁ hα₂, ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add, h1, h2]
    · rintro c x _ ⟨α, hα, h1⟩
      refine ⟨(c : ℂ) * α, O.mul_mem c.2 hα, ?_⟩
      have hsum : ∑ g : G, (c • x) g * V.character g⁻¹ = (c : ℂ) * ∑ g : G, x g * V.character g⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _
        change (c : ℂ) * x g * V.character g⁻¹ = (c : ℂ) * (x g * V.character g⁻¹); ring
      rw [hsum, mul_left_comm, h1]
      ring
  obtain ⟨α, hα, hα_eq⟩ := hinner_dvd V.character hχ_mem
  have hnorm1 : (N : ℂ)⁻¹ * ∑ g : G, V.character g * V.character g⁻¹ = 1 := by
    have h1 := (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
    rw [Nat.card_eq_fintype_card] at h1
    rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_ne)]
  rw [hnorm1] at hα_eq
  exact nat_eq_one_of_mul_mem_adjoin_root hN_ne (schurIndex_pos F V) hζ.pow_eq_one hα hα_eq.symm

/-- Pillar 2a: For any `E` containing `V.character` and irreducible `E`-rep `ρ₀` containing `V`,
its character is `(repMult E V ρ₀) * V.character`. -/
lemma irred_char_eq_mul_of_mem (E : IntermediateField ℚ ℂ) {G W₀ : Type} [Group G] [Fintype G]
    [AddCommGroup W₀] [Module E W₀] [FiniteDimensional E W₀]
    (V : FDRep ℂ G) [Simple V]
    (hχ : ∀ g : G, V.character g ∈ E)
    (ρ₀ : Representation E G W₀) [ρ₀.IsIrreducible] (hpos : 0 < repMult E V ρ₀) :
    ∀ g : G, ((ρ₀.character g : E) : ℂ) = (repMult E V ρ₀ : ℂ) * V.character g := by
  let d := finrank E W₀
  let M := repToMat ρ₀
  let χE : G → E := fun g => ⟨V.character g, hχ g⟩
  let P_E : Matrix (Fin d) (Fin d) E :=
    ∑ g : G, χE g⁻¹ • M g
  have hPE_comm : ∀ h : G, P_E * M h = M h * P_E := by
    intro h
    dsimp only [P_E]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv ((Equiv.mulRight h).trans (Equiv.mulLeft h⁻¹)) _ _ (fun g => ?_)
    simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft,
      Matrix.smul_mul, Matrix.mul_smul, ← map_mul]
    have hχeq : χE (h⁻¹ * (g * h))⁻¹ = χE g⁻¹ := by
      apply Subtype.ext
      change V.character (h⁻¹ * (g * h))⁻¹ = V.character g⁻¹
      have : (h⁻¹ * (g * h))⁻¹ = h⁻¹ * g⁻¹ * h := by group
      rw [this]
      simpa using FDRep.char_conj V g⁻¹ h⁻¹
    rw [hχeq]
    congr 2
    group
  have hPE_trace : (P_E.trace : ℂ) = ((repMult E V ρ₀ * Fintype.card G : ℕ) : ℂ) := by
    have h1 : P_E.trace = ∑ g : G, χE g⁻¹ * (M g).trace := by
      rw [Matrix.trace]
      simp only [P_E, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.mul_sum]; rfl
    rw [h1]
    have htrC : ((∑ g : G, χE g⁻¹ * (M g).trace : E) : ℂ) = ∑ g : G, V.character g⁻¹ * ((M g).trace : ℂ) := by
      push_cast; rfl
    rw [htrC]
    have h2 : ∑ g : G, V.character g⁻¹ * ((M g).trace : ℂ) =
        ∑ g : G, ((ρ₀.character g : E) : ℂ) * V.character g⁻¹ := by
      apply Finset.sum_congr rfl; intro g _
      rw [repToMat_trace, mul_comm]
    rw [h2, repMult_spec]
  have hPE_ne : P_E ≠ 0 := by
    intro h0
    have htr0 : (P_E.trace : ℂ) = 0 := by rw [h0]; simp
    rw [hPE_trace] at htr0
    have hprod_ne : repMult E V ρ₀ * Fintype.card G ≠ 0 := (Nat.mul_pos hpos Fintype.card_pos).ne'
    exact Nat.cast_ne_zero.mpr hprod_ne htr0
  let b := Module.finBasis E W₀
  let LP : W₀ →ₗ[E] W₀ := (LinearMap.toMatrix b b).symm P_E
  have hLP_ne : LP ≠ 0 := fun h0 => hPE_ne (by
    have := congrArg (LinearMap.toMatrix b b) h0
    simpa [LP] using this)
  let IP : Representation.IntertwiningMap ρ₀ ρ₀ :=
    { toLinearMap := LP
      isIntertwining' := fun h => by
        apply (LinearMap.toMatrix b b).injective
        rw [LinearMap.toMatrix_comp b b b (ρ₀ h) LP, LinearMap.toMatrix_comp b b b LP (ρ₀ h)]
        have hLP' : LinearMap.toMatrix b b LP = P_E := LinearEquiv.apply_symm_apply _ _
        have hM : LinearMap.toMatrix b b (ρ₀ h) = M h := rfl
        rw [hLP', hM]
        exact hPE_comm h }
  have hIP_ne : IP ≠ 0 := fun h0 => hLP_ne (congrArg Representation.IntertwiningMap.toLinearMap h0)
  have hbij := (Representation.IsIrreducible.bijective_or_eq_zero IP).resolve_right hIP_ne
  let eP : W₀ ≃ₗ[E] W₀ := LinearEquiv.ofBijective LP hbij
  let Q_E : Matrix (Fin d) (Fin d) E := LinearMap.toMatrix b b eP.symm.toLinearMap
  have hQP : Q_E * P_E = 1 := by
    have hcomp : eP.symm.toLinearMap.comp LP = LinearMap.id := by ext x; simp [eP]
    have := congrArg (LinearMap.toMatrix b b) hcomp
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_id] at this
    have hLP' : LinearMap.toMatrix b b LP = P_E := LinearEquiv.apply_symm_apply _ _
    rwa [hLP'] at this
  have hkey : ∀ (n : ℕ) (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (σ : Representation ℂ G U), finrank ℂ U = n →
      Function.Injective ((∑ g : G, V.character g⁻¹ • σ g : U →ₗ[ℂ] U)) →
      ∀ g : G, σ.character g = (finrank ℂ (V ⟶ FDRep.of σ) : ℂ) * V.character g := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U _ _ _ σ hdim hinj
      by_cases h0 : n = 0
      · subst h0
        haveI : Subsingleton U := finrank_zero_iff.mp hdim
        have hhom0 : finrank ℂ (V ⟶ FDRep.of σ) = 0 := by
          haveI : Subsingleton (V ⟶ FDRep.of σ) := ⟨fun f g => by
            ext v; exact Subsingleton.elim _ _⟩
          exact finrank_zero_of_subsingleton
        intro g
        simp [hhom0, Representation.character, Subsingleton.elim (σ g) 0]
      · by_cases hirr : σ.IsIrreducible
        · let Pσ : U →ₗ[ℂ] U := ∑ g : G, V.character g⁻¹ • σ g
          have hPσ_comm : ∀ h : G, Pσ ∘ₗ σ h = σ h ∘ₗ Pσ := by
            intro h
            apply LinearMap.ext; intro u
            simp only [Pσ, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
            refine Fintype.sum_equiv ((Equiv.mulRight h).trans (Equiv.mulLeft h⁻¹)) _ _ (fun g => ?_)
            simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft]
            have hχeq : V.character (h⁻¹ * (g * h))⁻¹ = V.character g⁻¹ := by
              have : (h⁻¹ * (g * h))⁻¹ = h⁻¹ * g⁻¹ * h := by group
              rw [this]; simpa using FDRep.char_conj V g⁻¹ h⁻¹
            rw [hχeq]
            congr 1
            change σ g (σ h u) = σ h (σ (h⁻¹ * (g * h)) u)
            rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
            congr 2; group
          let IPσ : Representation.IntertwiningMap σ σ := ⟨Pσ, hPσ_comm⟩
          obtain ⟨c, hc⟩ :=
            (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 IPσ
          have hPσ_eq : Pσ = c • LinearMap.id := by
            have h1 := congrArg Representation.IntertwiningMap.toLinearMap hc
            exact h1.symm
          have hc_ne : c ≠ 0 := by
            intro hc0
            rw [hc0, zero_smul] at hPσ_eq
            have hnt : Nontrivial U := Module.nontrivial_of_finrank_pos (hdim.symm ▸ Nat.pos_of_ne_zero h0)
            obtain ⟨u, hu⟩ := exists_ne (0 : U)
            have : Pσ u = Pσ 0 := by rw [hPσ_eq]; simp
            exact hu (hinj (show (∑ g : G, V.character g⁻¹ • σ g) u = (∑ g : G, V.character g⁻¹ • σ g) 0 from this))
          have htrP : LinearMap.trace ℂ U Pσ = c * (n : ℂ) := by
            rw [hPσ_eq, map_smul, LinearMap.trace_id, hdim]; simp
          have htrP2 : LinearMap.trace ℂ U Pσ = (finrank ℂ (V ⟶ FDRep.of σ) : ℂ) * (Fintype.card G : ℂ) := by
            haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
              rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            have hsp := FDRep.scalar_product_char_eq_finrank_equivariant V (FDRep.of σ)
            have hcard_ne : (Nat.card G : ℂ) ≠ 0 := by
              rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            have hsp' := congrArg (fun z => (Nat.card G : ℂ) * z) hsp
            rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul, Nat.card_eq_fintype_card] at hsp'
            calc LinearMap.trace ℂ U Pσ
                = ∑ g : G, V.character g⁻¹ * σ.character g := by simp [Pσ, map_sum, Representation.character]
              _ = ∑ g : G, (FDRep.of σ).character g * V.character g⁻¹ := by
                    apply Finset.sum_congr rfl; intro g _; rw [mul_comm]; rfl
              _ = (finrank ℂ (V ⟶ FDRep.of σ) : ℂ) * (Fintype.card G : ℂ) := by rw [hsp', mul_comm]
          have hhom_ne : finrank ℂ (V ⟶ FDRep.of σ) ≠ 0 := by
            intro hhom0
            rw [hhom0] at htrP2
            simp only [Nat.cast_zero, zero_mul] at htrP2
            rw [htrP] at htrP2
            exact mul_ne_zero hc_ne (Nat.cast_ne_zero.mpr h0) htrP2
          haveI : Simple (FDRep.of σ) := by
            rw [FDRep.simple_iff_end_is_rank_one]
            have h1 := Representation.IsIrreducible.finrank_intertwiningMap_self σ
            let eEnd : (FDRep.of σ ⟶ FDRep.of σ) ≃ₗ[ℂ] Representation.IntertwiningMap σ σ :=
              { toFun := fun f => ⟨f.hom.hom.hom, fun g => by
                  apply LinearMap.ext; intro u
                  exact congrArg (fun m : (FDRep.of σ).V ⟶ (FDRep.of σ).V => m.hom.hom u) (f.comm g)⟩
                invFun := fun f =>
                  { hom := InducedCategory.homMk (ModuleCat.ofHom f.toLinearMap)
                    comm := fun g => by
                      apply InducedCategory.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
                      exact congrArg (fun L => L u) (f.isIntertwining' g) }
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [LinearEquiv.finrank_eq eEnd, h1]
          obtain ⟨f, hf⟩ : ∃ f : V ⟶ FDRep.of σ, f ≠ 0 :=
            (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (Nat.pos_of_ne_zero hhom_ne)
          have : Mono f := mono_of_nonzero_from_simple hf
          have : IsIso f := isIso_of_mono_of_nonzero hf
          let iso : V ≅ FDRep.of σ := asIso f
          have hdim_hom : finrank ℂ (V ⟶ FDRep.of σ) = 1 := by
            have hss := FDRep.finrank_hom_simple_simple V (FDRep.of σ)
            simpa [Nonempty.intro iso] using hss
          intro g
          rw [hdim_hom, Nat.cast_one, one_mul]
          exact (congrFun (FDRep.char_iso iso) g).symm
        · have hnt : Nontrivial U := Module.nontrivial_of_finrank_pos (hdim.symm ▸ Nat.pos_of_ne_zero h0)
          obtain ⟨S, T, hST, hS_pos, hT_pos, hsum_dim⟩ :=
            exists_isCompl_of_not_irreducible σ hnt hirr
          have hinjS : Function.Injective ((∑ g : G, V.character g⁻¹ • S.toRepresentation g : S.toSubmodule →ₗ[ℂ] S.toSubmodule)) := by
            intro u₁ u₂ heq
            apply Subtype.ext
            apply hinj
            have h1 := congrArg Subtype.val heq
            simpa [LinearMap.sum_apply, LinearMap.smul_apply, Subrepresentation.toRepresentation] using h1
          have hinjT : Function.Injective ((∑ g : G, V.character g⁻¹ • T.toRepresentation g : T.toSubmodule →ₗ[ℂ] T.toSubmodule)) := by
            intro u₁ u₂ heq
            apply Subtype.ext
            apply hinj
            have h1 := congrArg Subtype.val heq
            simpa [LinearMap.sum_apply, LinearMap.smul_apply, Subrepresentation.toRepresentation] using h1
          have hS := ih (finrank ℂ S.toSubmodule) (by omega) S.toSubmodule S.toRepresentation rfl hinjS
          have hT := ih (finrank ℂ T.toSubmodule) (by omega) T.toSubmodule T.toRepresentation rfl hinjT
          have hchar_add : ∀ g : G, σ.character g = S.toRepresentation.character g + T.toRepresentation.character g := by
            intro g
            let e : (S.toSubmodule × T.toSubmodule) ≃ₗ[ℂ] U := Submodule.prodEquivOfIsCompl _ _ hST
            let f : (S.toSubmodule × T.toSubmodule) →ₗ[ℂ] (S.toSubmodule × T.toSubmodule) :=
              LinearMap.prodMap (S.toRepresentation g) (T.toRepresentation g)
            have hconj : e.toLinearMap.comp (f.comp e.symm.toLinearMap) = σ g := by
              apply LinearMap.ext; intro w
              obtain ⟨⟨s, t⟩, rfl⟩ := e.surjective w
              simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
              change σ g s.1 + σ g t.1 = σ g (s.1 + t.1)
              exact (map_add (σ g) s.1 t.1).symm
            have htr : LinearMap.trace ℂ U (σ g) = LinearMap.trace ℂ (S.toSubmodule × T.toSubmodule) f := by
              rw [← hconj]; exact LinearMap.trace_conj' f e
            rw [Representation.character, htr]
            exact LinearMap.trace_prodMap' (S.toRepresentation g) (T.toRepresentation g)
          have hhom_add : finrank ℂ (V ⟶ FDRep.of σ) =
              finrank ℂ (V ⟶ FDRep.of S.toRepresentation) + finrank ℂ (V ⟶ FDRep.of T.toRepresentation) := by
            haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
              rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            have h1 := FDRep.scalar_product_char_eq_finrank_equivariant V (FDRep.of σ)
            have h2 := FDRep.scalar_product_char_eq_finrank_equivariant V (FDRep.of S.toRepresentation)
            have h3 := FDRep.scalar_product_char_eq_finrank_equivariant V (FDRep.of T.toRepresentation)
            have hsum : (finrank ℂ (V ⟶ FDRep.of σ) : ℂ) =
                (finrank ℂ (V ⟶ FDRep.of S.toRepresentation) : ℂ) + (finrank ℂ (V ⟶ FDRep.of T.toRepresentation) : ℂ) := by
              rw [← h1, ← h2, ← h3, ← mul_add, ← Finset.sum_add_distrib]
              congr 1; apply Finset.sum_congr rfl; intro g _
              rw [← add_mul]; congr 1; exact hchar_add g
            exact_mod_cast hsum
          intro g
          rw [hchar_add g, hS g, hT g, hhom_add]
          push_cast; ring
  let σℂ : Representation ℂ G (Fin d → ℂ) :=
    matToRep (((algebraMap E ℂ).mapMatrix).toMonoidHom.comp M)
  have hinjℂ : Function.Injective ((∑ g : G, V.character g⁻¹ • σℂ g : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) := by
    let Qℂ := Q_E.map (algebraMap E ℂ)
    let Pℂ := P_E.map (algebraMap E ℂ)
    have hQPℂ : Qℂ * Pℂ = 1 := by
      have h1 := congrArg ((algebraMap E ℂ).mapMatrix) hQP
      rw [map_mul, map_one] at h1
      exact h1
    have hPeq : (∑ g : G, V.character g⁻¹ • σℂ g : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) =
        (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d))).symm Pℂ := by
      apply (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d))).injective
      rw [AlgEquiv.apply_symm_apply, map_sum]
      apply Matrix.ext; intro i j
      simp only [map_smul, Pℂ, P_E, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]
      have hterm : ∀ g : G,
          LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d)) (σℂ g) =
          (M g).map (algebraMap E ℂ) := fun g => by
        change LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d))
          ((LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d))).symm ((M g).map (algebraMap E ℂ))) = _
        exact AlgEquiv.apply_symm_apply _ _
      simp_rw [hterm, Matrix.map_apply]
      simp only [map_sum, smul_eq_mul, map_mul]
      rfl
    intro v₁ v₂ h12
    rw [hPeq] at h12
    have hQ := congrArg ((LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Fin d))).symm Qℂ) h12
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, hQPℂ, map_one,
      Module.End.one_apply, Module.End.one_apply] at hQ
    exact hQ
  intro g
  have h1 := hkey (finrank ℂ (Fin d → ℂ)) (Fin d → ℂ) σℂ rfl hinjℂ g
  have h2 : σℂ.character g = ((ρ₀.character g : E) : ℂ) := by
    have := matToFDRepℂ_character M g
    rw [repToMat_trace] at this
    exact this
  rw [← h2, h1]
  rfl

/-- Pillar 2b: `schurIndex ⊥ V = schurIndex (ℚ(χ)) V`. -/
lemma schurIndex_bot_eq_charField {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] :
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range V.character)
    schurIndex ⊥ V = schurIndex K V := by
  intro K
  let N := Fintype.card G
  have hN_ne : N ≠ 0 := Fintype.card_ne_zero
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have hKF : K ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    exact char_mem_cyclotomic V g
  have ⟨hfdF, hgalF, _⟩ := cyclotomic_galois_abelian N hN_ne
  haveI : FiniteDimensional ℚ F := hfdF
  haveI : IsGalois ℚ F := hgalF
  haveI : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hKF).toLinearMap
      (IntermediateField.inclusion hKF).injective
  have hschurF : schurIndex F V = 1 := brauer_schurIndex_one V
  obtain ⟨dF, ρF_rep, hρF_irr, hρF_pos⟩ := exists_irred_pos_mult F V
  haveI : ρF_rep.IsIrreducible := hρF_irr
  have hρF_mult : repMult F V ρF_rep = 1 := by
    have h2 : repMult F V ρF_rep ∣ schurIndex F V := by
      obtain ⟨_, d, ρ, hρ⟩ := ((realizableMult_iff F V).2 _).mpr ⟨schurIndex_pos F V, dvd_rfl⟩
      have hm : repMult F V (matToRep ρ) = schurIndex F V := by
        apply repMult_unique; simp_rw [matToRep_character]; exact hρ
      rw [← hm]
      exact repMult_dvd_of_irred F V ρF_rep hρF_pos _ (matToRep ρ)
    rw [hschurF] at h2
    exact Nat.dvd_one.mp h2
  have hρF_char : ∀ g : G, ((ρF_rep.character g : F) : ℂ) = V.character g := fun g => by
    have := irred_char_eq_mul_of_mem F V (char_mem_cyclotomic V) ρF_rep hρF_pos g
    simpa [hρF_mult] using this
  obtain ⟨dK, ρK_rep, hρK_irr, hρK_pos⟩ := exists_irred_pos_mult K V
  haveI : ρK_rep.IsIrreducible := hρK_irr
  have hρK_mult : repMult K V ρK_rep = schurIndex K V := by
    have h1 := ((realizableMult_iff K V).2 _).mp (mem_realizableMult_of_rep K V ρK_rep hρK_pos)
    have h2 : repMult K V ρK_rep ∣ schurIndex K V := by
      obtain ⟨_, d, ρ, hρ⟩ := ((realizableMult_iff K V).2 _).mpr ⟨schurIndex_pos K V, dvd_rfl⟩
      have hm : repMult K V (matToRep ρ) = schurIndex K V := by
        apply repMult_unique; simp_rw [matToRep_character]; exact hρ
      rw [← hm]
      exact repMult_dvd_of_irred K V ρK_rep hρK_pos _ (matToRep ρ)
    exact Nat.dvd_antisymm h2 h1.2
  have hχK : ∀ g : G, V.character g ∈ K := fun g =>
    IntermediateField.subset_adjoin ℚ (Set.range V.character) ⟨g, rfl⟩
  have hρK_char : ∀ g : G, ((ρK_rep.character g : K) : ℂ) = (schurIndex K V : ℂ) * V.character g := fun g => by
    have := irred_char_eq_mul_of_mem K V hχK ρK_rep hρK_pos g
    rwa [hρK_mult] at this
  let M_K := repToMat ρK_rep
  let nK := finrank ℚ K
  let bK := Module.finBasis ℚ K
  let eK := finProdFinEquiv (m := finrank K (Fin dK → K)) (n := nK)
  let φℚ : Matrix (Fin (finrank K (Fin dK → K))) (Fin (finrank K (Fin dK → K))) K →+*
      Matrix (Fin (finrank K (Fin dK → K) * nK)) (Fin (finrank K (Fin dK → K) * nK)) ℚ :=
    (Matrix.reindexRingEquiv ℚ eK).toRingHom.comp
      ((Matrix.compRingEquiv (Fin (finrank K (Fin dK → K))) (Fin nK) ℚ).toRingHom.comp
        (Algebra.leftMulMatrix bK).toRingHom.mapMatrix)
  let ρ_bot : G →* Matrix (Fin (finrank K (Fin dK → K) * nK)) (Fin (finrank K (Fin dK → K) * nK)) (⊥ : IntermediateField ℚ ℂ) :=
    ((algebraMap ℚ (⊥ : IntermediateField ℚ ℂ)).mapMatrix).toMonoidHom.comp (φℚ.toMonoidHom.comp M_K)
  have htr_bot : ∀ g : G, ((ρ_bot g).trace : ℂ) = ((Algebra.trace ℚ K (ρK_rep.character g) : ℚ) : ℂ) := by
    intro g
    have htr1 : (φℚ (M_K g)).trace = Algebra.trace ℚ K (M_K g).trace := by
      change (∑ i : Fin (finrank K (Fin dK → K) * nK),
        (Algebra.leftMulMatrix bK ((M_K g) (eK.symm i).1 (eK.symm i).1)) (eK.symm i).2 (eK.symm i).2) =
        Algebra.trace ℚ K (∑ i : Fin (finrank K (Fin dK → K)), (M_K g) i i)
      rw [← eK.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, map_sum]
      exact Finset.sum_congr rfl fun i _ => (Algebra.trace_eq_matrix_trace bK ((M_K g) i i)).symm
    have htr2 : ((ρ_bot g).trace : ℂ) = ((φℚ (M_K g)).trace : ℂ) := by
      simp only [ρ_bot, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, RingHom.coe_coe,
        RingHom.mapMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.map_apply]
      push_cast; rfl
    rw [htr2, htr1, repToMat_trace]
  have hinner_bot : ∑ g : G, ((ρ_bot g).trace : ℂ) * V.character g⁻¹ =
      ((schurIndex K V * N : ℕ) : ℂ) := by
    simp_rw [htr_bot]
    have htr_emb : ∀ g : G, ((Algebra.trace ℚ K (ρK_rep.character g) : ℚ) : ℂ) =
        ∑ σ : K →ₐ[ℚ] ℂ, σ (ρK_rep.character g) := fun g => by
      simpa only [eq_ratCast] using trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := ρK_rep.character g)
    simp_rw [htr_emb, Finset.sum_mul]
    rw [Finset.sum_comm]
    let M_F := repToMat ρF_rep
    let idK : K →ₐ[ℚ] ℂ :=
      { toRingHom := K.val.toRingHom
        commutes' := fun q => by
          change K.val.toRingHom (algebraMap ℚ K q) = algebraMap ℚ ℂ q
          simp only [eq_ratCast, map_ratCast] }
    have hσ_term : ∀ σ : K →ₐ[ℚ] ℂ,
        ∑ g : G, σ (ρK_rep.character g) * V.character g⁻¹ =
        if σ = idK then ((schurIndex K V * N : ℕ) : ℂ) else 0 := by
      intro σ
      have hρK_elem : ∀ g : G, ρK_rep.character g = (schurIndex K V : K) * ⟨V.character g, hχK g⟩ := fun g => by
        apply Subtype.ext
        simpa using hρK_char g
      simp_rw [hρK_elem, map_mul, map_natCast, mul_assoc, ← Finset.mul_sum]
      by_cases hσid : σ = idK
      · rw [if_pos hσid, hσid]
        have hnorm := (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
        rw [Nat.card_eq_fintype_card] at hnorm
        change (schurIndex K V : ℂ) * ∑ g : G, V.character g * V.character g⁻¹ = _
        rw [hnorm]; push_cast; rfl
      · rw [if_neg hσid]
        letI : Algebra K F := (IntermediateField.inclusion hKF).toRingHom.toAlgebra
        letI : Algebra K ℂ := σ.toRingHom.toAlgebra
        haveI : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
        haveI : FiniteDimensional K F := FiniteDimensional.right ℚ K F
        haveI : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
        let σF_K : F →ₐ[K] ℂ := IsAlgClosed.lift
        let σF : F →+* ℂ := σF_K.toRingHom
        have hσF_ext : ∀ x : K, σF (IntermediateField.inclusion hKF x) = σ x := fun x =>
          σF_K.commutes x
        let Wσ : FDRep ℂ G := FDRep.of (matToRep ((σF.mapMatrix).toMonoidHom.comp M_F))
        have hWσ_char : ∀ g : G, Wσ.character g = σ ⟨V.character g, hχK g⟩ := fun g => by
          have h1 := matToRep_character ((σF.mapMatrix).toMonoidHom.comp M_F) g
          change (matToRep ((σF.mapMatrix).toMonoidHom.comp M_F)).character g = _
          rw [h1]
          change (σF.mapMatrix (M_F g)).trace = _
          have h2 : (σF.mapMatrix (M_F g)).trace = σF (M_F g).trace := by
            simp [Matrix.trace, Matrix.diag_apply, map_sum]
          rw [h2, repToMat_trace]
          have h3 : ρF_rep.character g = IntermediateField.inclusion hKF ⟨V.character g, hχK g⟩ := by
            apply Subtype.ext; exact hρF_char g
          rw [h3, hσF_ext]
        haveI : Simple Wσ := by
          rw [FDRep.simple_iff_char_is_norm_one]
          simp_rw [hWσ_char]
          have h1 : ∑ g : G, σ ⟨V.character g, hχK g⟩ * σ ⟨V.character g⁻¹, hχK g⁻¹⟩ =
              σ (∑ g : G, (⟨V.character g, hχK g⟩ : K) * ⟨V.character g⁻¹, hχK g⁻¹⟩) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun g _ => (map_mul σ _ _).symm
          rw [h1]
          have h2 : (∑ g : G, (⟨V.character g, hχK g⟩ : K) * ⟨V.character g⁻¹, hχK g⁻¹⟩) = (Nat.card G : K) := by
            apply Subtype.ext
            push_cast
            exact (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
          rw [h2, map_natCast]
        have hnotiso : ¬ Nonempty (Wσ ≅ V) := by
          rintro ⟨iso⟩
          apply hσid
          have heq_char : ∀ g : G, σ ⟨V.character g, hχK g⟩ = idK ⟨V.character g, hχK g⟩ := fun g => by
            rw [← hWσ_char g]
            exact congrFun (FDRep.char_iso iso) g
          let Eeq : IntermediateField ℚ K :=
            { carrier := { x : K | σ x = idK x }
              add_mem' := fun {x y} hx hy => by
                change σ (x + y) = idK (x + y)
                have hx' : σ x = idK x := hx; have hy' : σ y = idK y := hy
                rw [map_add, map_add, hx', hy']
              zero_mem' := by change σ 0 = idK 0; simp
              mul_mem' := fun {x y} hx hy => by
                change σ (x * y) = idK (x * y)
                have hx' : σ x = idK x := hx; have hy' : σ y = idK y := hy
                rw [map_mul, map_mul, hx', hy']
              one_mem' := by change σ 1 = idK 1; simp
              inv_mem' := fun {x} hx => by
                change σ x⁻¹ = idK x⁻¹
                have hx' : σ x = idK x := hx
                rw [map_inv₀, map_inv₀, hx']
              algebraMap_mem' := fun q => by
                change σ (algebraMap ℚ K q) = idK (algebraMap ℚ K q)
                simp only [eq_ratCast, map_ratCast] }
          have hK_le : K ≤ Eeq.map K.val := by
            rw [IntermediateField.adjoin_le_iff]
            rintro _ ⟨g, rfl⟩
            exact ⟨⟨V.character g, hχK g⟩, heq_char g, rfl⟩
          ext x
          obtain ⟨y, hy, hyx⟩ := hK_le x.2
          have : y = x := Subtype.ext hyx
          exact this ▸ hy
        haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
          rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr hN_ne)
        have horth := FDRep.char_orthonormal Wσ V
        rw [if_neg hnotiso] at horth
        simp_rw [hWσ_char] at horth
        have hsum0 : ∑ g : G, σ ⟨V.character g, hχK g⟩ * V.character g⁻¹ = 0 := by
          have hcard_ne : (Nat.card G : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by
            rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr hN_ne)
          exact (mul_eq_zero.mp horth).resolve_left hcard_ne
        rw [hsum0, mul_zero]
    simp_rw [hσ_term]
    rw [Finset.sum_eq_single idK]
    · simp
    · intro σ _ hne; exact if_neg hne
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hmem_bot : schurIndex K V ∈ RealizableMult ⊥ V :=
    ⟨schurIndex_pos K V, finrank K (Fin dK → K) * nK, ρ_bot, hinner_bot⟩
  have hdvd1 : schurIndex ⊥ V ∣ schurIndex K V := (((realizableMult_iff ⊥ V).2 _).mp hmem_bot).2
  have hdvd2 : schurIndex K V ∣ schurIndex ⊥ V := schurIndex_dvd_of_le bot_le V
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Abelian finite group has a subgroup of prime index `p` for every prime `p ∣ |A|`. -/
lemma index_prime {A : Type} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card A) :
    ∃ H : Subgroup A, H.index = p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let f : A →* A := powMonoidHom p
  have hproper : f.range ≠ ⊤ := by
    intro he
    have hi := Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp he)
    have hh : f x = f 1 := by
      change x ^ p = 1 ^ p
      rw [← hx, pow_orderOf_eq_one, one_pow]
    exact hp.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr (hi hh)))
  letI : Finite (Subgroup A) := Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  let S : Set (Subgroup A) := {H | f.range ≤ H ∧ H ≠ ⊤}
  obtain ⟨H, hH⟩ := S.toFinite.exists_maximal ⟨f.range, le_rfl, hproper⟩
  have hmem : f.range ≤ H ∧ H ≠ ⊤ := hH.1
  letI : Nontrivial (A ⧸ H) := by
    obtain ⟨x, hx⟩ : ∃ x : A, x ∉ H := by
      by_contra h; push Not at h
      exact hmem.2 (top_unique fun x _ => h x)
    exact ⟨⟨(x : A ⧸ H), 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  letI : IsSimpleGroup (A ⧸ H) := by
    refine ⟨fun B _ => ?_⟩
    let J := B.comap (QuotientGroup.mk' H)
    have hle : H ≤ J := QuotientGroup.le_comap_mk' H B
    have hJ : J = H ∨ J = ⊤ := by
      by_cases ht : J = ⊤
      · exact Or.inr ht
      · exact Or.inl (le_antisymm (hH.2 ⟨hmem.1.trans hle, ht⟩ hle) hle)
    rcases hJ with hJ | hJ
    · left
      have h := congrArg (Subgroup.map (QuotientGroup.mk' H)) hJ
      simpa [J, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H)] using h
    · right
      have h := congrArg (Subgroup.map (QuotientGroup.mk' H)) hJ
      simpa [J, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H),
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H)] using h
  have hq := IsSimpleGroup.prime_card (α := A ⧸ H)
  letI : Fact (Nat.card (A ⧸ H)).Prime := ⟨hq⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := A ⧸ H) _ dvd_rfl
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective H y
  have hpow : (QuotientGroup.mk' H z) ^ p = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hmem.1 ⟨z, rfl⟩)
  refine ⟨H, ?_⟩
  rw [Subgroup.index_eq_card]
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hy ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow)

/-- Divisor realization lemma over a finite abelian Galois extension. -/
lemma realize (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (hc : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ)
    (m : IntermediateField K L → ℕ) (hm : ∀ E, 0 < m E) (ht : m ⊤ = 1)
    (hmono : ∀ E F, E ≤ F → m F ∣ m E)
    (hdeg : ∀ E F, E ≤ F → m E * finrank K E ∣ finrank K F * m F)
    (r : ℕ) (hr : r ∣ m ⊥) : ∃ E, m E = r := by
  classical
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  letI : Finite (Subgroup (L ≃ₐ[K] L)) := Finite.of_injective (fun H : Subgroup (L ≃ₐ[K] L) => (H : Set (L ≃ₐ[K] L))) SetLike.coe_injective
  letI : Finite (IntermediateField K L) := Finite.of_equiv _ IsGalois.intermediateFieldEquivSubgroup.symm.toEquiv
  let S : Set (IntermediateField K L) := {E | r ∣ m E}
  obtain ⟨E, hE⟩ := S.toFinite.exists_maximal ⟨⊥, hr⟩
  obtain ⟨a, ha⟩ : r ∣ m E := hE.1
  by_cases h1 : a = 1
  · exact ⟨E, by simpa [h1] using ha⟩
  obtain ⟨p, hp, u, hu⟩ := Nat.exists_prime_and_dvd h1
  let H := E.fixingSubgroup
  have hd : m E ∣ Nat.card H := by
    have h := hdeg E ⊤ le_top
    rw [ht, mul_one, IntermediateField.finrank_top', ← Module.finrank_mul_finrank K E L,
      ← IsGalois.card_fixingSubgroup_eq_finrank E] at h
    exact (Nat.mul_dvd_mul_iff_right (finrank_pos (R := K) (M := E))).mp
      (by simpa only [mul_comm] using h)
  have hpd : p ∣ Nat.card H := dvd_trans (show p ∣ m E by refine ⟨r*u, ?_⟩; rw [ha, hu]; ac_rfl) hd
  obtain ⟨J, hJ⟩ := index_prime hp hpd
  let H' : Subgroup (L ≃ₐ[K] L) := J.map H.subtype
  let F := IntermediateField.fixedField H'
  have hle : E ≤ F := (IntermediateField.le_iff_le _ _).mpr (by
    rintro z ⟨y, hy, rfl⟩; exact y.property)
  have hcard : p * Nat.card H' = Nat.card H := by
    rw [Subgroup.card_map_of_injective H.subtype_injective, ← hJ]
    exact J.index_mul_card
  have hrank : finrank K F = p * finrank K E := by
    have hE' := Module.finrank_mul_finrank K E L
    have hF' := Module.finrank_mul_finrank K F L
    rw [← IsGalois.card_fixingSubgroup_eq_finrank E, ← hcard] at hE'
    rw [IntermediateField.finrank_fixedField_eq_card] at hF'
    exact Nat.eq_of_mul_eq_mul_left (Finite.card_pos (α := H')) (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hF'.trans hE'.symm)
  have h := hdeg E F hle
  rw [hrank] at h
  have h' : m E ∣ p * m F := (Nat.mul_dvd_mul_iff_right (finrank_pos (R := K) (M := E))).mp
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)
  obtain ⟨v, hv⟩ := hmono E F hle
  have hvp : v ∣ p := by
    rw [hv, mul_comm (m F) v] at h'
    exact (Nat.mul_dvd_mul_iff_right (hm F)).mp h'
  have hrF : r ∣ m F := by
    rcases (Nat.dvd_prime hp).mp hvp with hv1 | hvp
    · rw [hv1, mul_one] at hv
      exact hv ▸ (show r ∣ m E from hE.1)
    · rw [hvp] at hv
      rw [hu] at ha
      have he : m F = r * u := Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [mul_comm, mul_left_comm, mul_assoc] using hv.symm.trans ha)
      exact he ▸ dvd_mul_right r u
  have heq := le_antisymm (hE.2 hrF hle) hle
  rw [heq] at hrank
  have hbad : 1 * finrank K E = p * finrank K E := by simpa only [one_mul] using hrank
  have := Nat.eq_of_mul_eq_mul_right (finrank_pos (R := K) (M := E)) hbad
  exact False.elim (hp.ne_one this.symm)

/-- Main theorem: every divisor of `schurIndex ⊥ V` occurs as `schurIndex E V` for some `E : IntermediateField ℚ ℂ`. -/
theorem main_proof :
    ∀ (G : Type) [Group G] [Fintype G]
      (V : FDRep ℂ G) [Simple V]
      (m' : ℕ),
      m' ∣ schurIndex ⊥ V →
      ∃ E : IntermediateField ℚ ℂ, schurIndex E V = m' := by
  intro G _ _ V _ m' hm'
  let N := Fintype.card G
  have hN_ne : N ≠ 0 := Fintype.card_ne_zero
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range V.character)
  have hKF : K ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    exact char_mem_cyclotomic V g
  have ⟨hfdF, hgalF, hcommF⟩ := cyclotomic_galois_abelian N hN_ne
  haveI : FiniteDimensional ℚ F := hfdF
  haveI : IsGalois ℚ F := hgalF
  letI : Algebra K F := (IntermediateField.inclusion hKF).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional K F := FiniteDimensional.right ℚ K F
  haveI : IsGalois K F := IsGalois.tower_top_of_isGalois ℚ K F
  have hcommKF : ∀ σ τ : F ≃ₐ[K] F, σ * τ = τ * σ := by
    intro σ τ
    have h := hcommF (σ.restrictScalars ℚ) (τ.restrictScalars ℚ)
    exact AlgEquiv.ext fun x => congrArg (fun f : F ≃ₐ[ℚ] F => f x) h
  let liftE : IntermediateField K F → IntermediateField ℚ ℂ := fun E =>
    (E.restrictScalars ℚ).map F.val
  let m : IntermediateField K F → ℕ := fun E => schurIndex (liftE E) V
  have hlift_bot : liftE ⊥ = K := by
    ext z
    simp only [liftE, IntermediateField.mem_map, IntermediateField.mem_restrictScalars,
      IntermediateField.mem_bot]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩; exact y.2
    · intro hz; exact ⟨IntermediateField.inclusion hKF ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  have hlift_top : liftE ⊤ = F := by
    ext z
    simp only [liftE, IntermediateField.mem_map, IntermediateField.mem_restrictScalars,
      IntermediateField.mem_top, true_and]
    exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.2, fun hz => ⟨⟨z, hz⟩, trivial, rfl⟩⟩
  have hlift_mono : ∀ E₁ E₂ : IntermediateField K F, E₁ ≤ E₂ → liftE E₁ ≤ liftE E₂ := by
    intro E₁ E₂ hle z ⟨x, hx, hxz⟩
    exact ⟨x, hle hx, hxz⟩
  have hm_pos : ∀ E : IntermediateField K F, 0 < m E := fun E => schurIndex_pos (liftE E) V
  have hm_top : m ⊤ = 1 := by
    dsimp only [m]; rw [hlift_top]; exact brauer_schurIndex_one V
  have hm_mono : ∀ E₁ E₂ : IntermediateField K F, E₁ ≤ E₂ → m E₂ ∣ m E₁ := fun E₁ E₂ hle =>
    schurIndex_dvd_of_le (hlift_mono E₁ E₂ hle) V
  have hm_deg : ∀ E₁ E₂ : IntermediateField K F, E₁ ≤ E₂ →
      m E₁ * finrank K E₁ ∣ finrank K E₂ * m E₂ := by
    intro E₁ E₂ hle
    have hle' : liftE E₁ ≤ liftE E₂ := hlift_mono E₁ E₂ hle
    have hE₁F : liftE E₁ ≤ F := hlift_top ▸ hlift_mono E₁ ⊤ le_top
    have hE₂F : liftE E₂ ≤ F := hlift_top ▸ hlift_mono E₂ ⊤ le_top
    haveI : FiniteDimensional ℚ (liftE E₁) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hE₁F).toLinearMap
        (IntermediateField.inclusion hE₁F).injective
    haveI : FiniteDimensional ℚ (liftE E₂) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hE₂F).toLinearMap
        (IntermediateField.inclusion hE₂F).injective
    letI : Algebra (liftE E₁) (liftE E₂) := (IntermediateField.inclusion hle').toRingHom.toAlgebra
    haveI : IsScalarTower ℚ (liftE E₁) (liftE E₂) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower (liftE E₁) (liftE E₂) ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : FiniteDimensional (liftE E₁) (liftE E₂) := FiniteDimensional.right ℚ (liftE E₁) (liftE E₂)
    haveI : FiniteDimensional ℚ K :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hKF).toLinearMap
        (IntermediateField.inclusion hKF).injective
    haveI : FiniteDimensional ℚ E₁ :=
      FiniteDimensional.of_injective ((E₁.restrictScalars ℚ).val.toLinearMap) (E₁.restrictScalars ℚ).val.injective
    haveI : FiniteDimensional ℚ E₂ :=
      FiniteDimensional.of_injective ((E₂.restrictScalars ℚ).val.toLinearMap) (E₂.restrictScalars ℚ).val.injective
    have hfr_lift : ∀ E : IntermediateField K F, finrank ℚ (liftE E) = finrank ℚ E := fun E => by
      let eE : E ≃ₗ[ℚ] liftE E :=
        { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨⟨y.1, by rcases y.2 with ⟨x, _, hxz⟩; exact hxz ▸ x.2⟩,
            by rcases y.2 with ⟨x, hx, hxz⟩
               have : (⟨y.1, hxz ▸ x.2⟩ : F) = x := Subtype.ext hxz.symm
               rwa [this]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (LinearEquiv.finrank_eq eE).symm
    have hχE₁ : ∀ g : G, V.character g ∈ liftE E₁ := fun g =>
      (hlift_bot ▸ hlift_mono ⊥ E₁ bot_le) (IntermediateField.subset_adjoin ℚ (Set.range V.character) ⟨g, rfl⟩)
    have hmem₂ : m E₂ ∈ RealizableMult (liftE E₂) V :=
      ((realizableMult_iff (liftE E₂) V).2 _).mpr ⟨hm_pos E₂, dvd_rfl⟩
    have hmem₁ := restrict_mult hle' V hχE₁ hmem₂
    have hdvd_step : m E₁ ∣ finrank (liftE E₁) (liftE E₂) * m E₂ :=
      (((realizableMult_iff (liftE E₁) V).2 _).mp hmem₁).2
    have hmul_lift : finrank ℚ (liftE E₁) * finrank (liftE E₁) (liftE E₂) = finrank ℚ (liftE E₂) :=
      Module.finrank_mul_finrank ℚ (liftE E₁) (liftE E₂)
    have hmul_E₁ : finrank ℚ K * finrank K E₁ = finrank ℚ E₁ :=
      Module.finrank_mul_finrank ℚ K E₁
    have hmul_E₂ : finrank ℚ K * finrank K E₂ = finrank ℚ E₂ :=
      Module.finrank_mul_finrank ℚ K E₂
    have hrank_rel : finrank K E₁ * finrank (liftE E₁) (liftE E₂) = finrank K E₂ := by
      rw [hfr_lift E₁, hfr_lift E₂, ← hmul_E₁, ← hmul_E₂] at hmul_lift
      exact Nat.eq_of_mul_eq_mul_left (finrank_pos (R := ℚ) (M := K)) (by linarith)
    have hfinal := mul_dvd_mul_right hdvd_step (finrank K E₁)
    have hring : finrank (liftE E₁) (liftE E₂) * m E₂ * finrank K E₁ = finrank K E₂ * m E₂ := by
      rw [← hrank_rel]; ring
    rwa [hring] at hfinal
  have hm_bot : m ⊥ = schurIndex ⊥ V := by
    dsimp only [m]; rw [hlift_bot]; exact (schurIndex_bot_eq_charField V).symm
  obtain ⟨E, hE⟩ := realize K F hcommKF m hm_pos hm_top hm_mono hm_deg m' (hm_bot ▸ hm')
  exact ⟨liftE E, hE⟩


end OMA.P_mo_330654_c2

theorem OMA.solution : type_of% @OMA.S_mo_330654_c2.main :=
  OMA.P_mo_330654_c2.main_proof
