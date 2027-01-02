import OMAStatements.S_mo_271067_c2
-- Problem: mo-271067-c2
-- Upstream: open-math-agents statements/mo-271067-c2.lean (declaration OMA.S_mo_271067_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
By Maschke, ℂ[G] is semisimple; Wedderburn–Artin over the algebraically closed field ℂ (IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed) gives ℂ[G] ≃ₐ Π i, M_{d i}(ℂ) with d i > 0. Comparing ℂ-dimensions gives Σ d_i² = |G|. For the number of blocks, compare centers (an algebra equivalence preserves the center and its dimension): the center of ℂ[G] is the space of class functions (x central iff x(g h g⁻¹) = x(h), checked against the basis elements single g 1), of dimension #ConjClasses; the center of Π i, M_{d i}(ℂ) is Π i, ℂ·1 (Set.center_pi, Matrix.center_eq_range), of dimension n. Hence #ConjClasses = n.
-/
namespace OMA.S_mo_271067_c2

open MonoidAlgebra

theorem memCenter {G : Type} [Group G] (x : MonoidAlgebra ℂ G) :
    x ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) ↔
      ∀ g h : G, x.coeff (g * h * g⁻¹) = x.coeff h := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hx g h
    have := congrArg (fun y => y.coeff (g * h)) (hx (single g 1))
    simp only [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
      inv_mul_cancel_left] at this
    exact this.symm
  · intro hx b
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_mul, mul_add, ha, hb]
    | single g r =>
      ext h
      simp only [coeff_single_mul_apply, coeff_mul_single_apply]
      have := hx g (g⁻¹ * h)
      rw [show g * (g⁻¹ * h) * g⁻¹ = h * g⁻¹ by group] at this
      rw [this, mul_comm]

theorem memCenterPi {n : ℕ} (d : Fin n → ℕ) (y : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    y ∈ Subalgebra.center ℂ ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) ↔
      ∀ i, ∃ c : ℂ, c • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) = y i := by
  rw [Subalgebra.center_pi, Subalgebra.mem_pi]
  refine forall_congr' fun i => ?_
  have hc : y i ∈ Subalgebra.center ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) ↔
      y i ∈ Set.center (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    rw [Subalgebra.mem_center_iff, Semigroup.mem_center_iff]
  simp only [Set.mem_univ, true_implies]
  rw [hc, Matrix.center_eq_range, Set.mem_range]
  refine exists_congr fun c => ?_
  rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

theorem centerMap {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) :
    Module.finrank ℂ (Subalgebra.center ℂ A) = Module.finrank ℂ (Subalgebra.center ℂ B) := by
  have hmap : (Subalgebra.toSubmodule (Subalgebra.center ℂ A)).map e.toLinearEquiv.toLinearMap =
      Subalgebra.toSubmodule (Subalgebra.center ℂ B) := by
    ext y
    simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ b
      obtain ⟨b, rfl⟩ := e.surjective b
      simp only [LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply, ← map_mul, hx b]
    · intro hy
      refine ⟨e.symm y, fun b => ?_, by simp⟩
      apply e.injective
      simp [map_mul, hy (e b)]
  exact ((e.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ hmap)).finrank_eq

theorem sol_aux :
    ∀ (G : Type) [Group G] [Fintype G],
      ∃ (n : ℕ) (d : Fin n → ℕ),
        (∀ i, 0 < d i) ∧
        Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ)) ∧
        (∑ i : Fin n, (d i) ^ 2 = Fintype.card G) ∧
        Nonempty (ConjClasses G ≃ Fin n) := by
  intro G _ _
  classical
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, fun i => Nat.pos_of_ne_zero (hd i).out, ⟨e⟩, ?_, ?_⟩
  · have h := e.toLinearEquiv.finrank_eq
    rw [(coeffLinearEquiv ℂ).finrank_eq, Module.finrank_finsupp_self, Module.finrank_pi_fintype] at h
    simp only [Module.finrank_matrix, Fintype.card_fin] at h
    rw [h]
    simp [sq]
  · -- class functions
    let φ : (ConjClasses G → ℂ) →ₗ[ℂ] MonoidAlgebra ℂ G :=
      (coeffLinearEquiv ℂ).symm.toLinearMap ∘ₗ (Finsupp.linearEquivFunOnFinite ℂ ℂ G).symm.toLinearMap ∘ₗ
        LinearMap.funLeft ℂ ℂ ConjClasses.mk
    have hφ : ∀ c h, (φ c).coeff h = c (ConjClasses.mk h) := fun c h => rfl
    have hinj : Function.Injective φ := by
      intro c c' hcc
      funext K
      obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective K
      have h1 := hφ c h
      have h2 := hφ c' h
      rw [← h1, ← h2, hcc]
    have hrange : LinearMap.range φ = Subalgebra.toSubmodule (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) := by
      ext x
      simp only [LinearMap.mem_range, Subalgebra.mem_toSubmodule, memCenter]
      constructor
      · rintro ⟨c, rfl⟩ g h
        rw [hφ, hφ]
        exact congrArg c (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩).symm)
      · intro hx
        refine ⟨fun K => x.coeff (Classical.choose (ConjClasses.mk_surjective K)), ?_⟩
        ext h
        rw [hφ]
        have hr := Classical.choose_spec (ConjClasses.mk_surjective (ConjClasses.mk h))
        obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hr)
        show x.coeff (Classical.choose (ConjClasses.mk_surjective (ConjClasses.mk h))) = x.coeff h
        conv_rhs => rw [← hg]
        rw [hx]
    have hA : Module.finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) =
        Fintype.card (ConjClasses G) := by
      have h := ((LinearEquiv.ofInjective φ hinj).trans (LinearEquiv.ofEq _ _ hrange)).finrank_eq
      rw [Module.finrank_fintype_fun_eq_card] at h
      exact h.symm
    let ψ : (Fin n → ℂ) →ₗ[ℂ] ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
      { toFun := fun c i => c i • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)
        map_add' := fun a b => by funext i; simp [add_smul]
        map_smul' := fun a b => by funext i; simp [mul_smul] }
    have hψinj : Function.Injective ψ := by
      intro c c' hcc
      funext i
      have := congrArg (fun y => y i ⟨0, Nat.pos_of_ne_zero (hd i).out⟩ ⟨0, Nat.pos_of_ne_zero (hd i).out⟩) hcc
      simpa [ψ] using this
    have hψrange : LinearMap.range ψ =
        Subalgebra.toSubmodule (Subalgebra.center ℂ ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ)) := by
      ext y
      simp only [LinearMap.mem_range, Subalgebra.mem_toSubmodule, memCenterPi]
      constructor
      · rintro ⟨c, rfl⟩ i
        exact ⟨c i, rfl⟩
      · intro hy
        choose c hc using hy
        exact ⟨c, funext hc⟩
    have hB : Module.finrank ℂ (Subalgebra.center ℂ ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ)) = n := by
      have h := ((LinearEquiv.ofInjective ψ hψinj).trans (LinearEquiv.ofEq _ _ hψrange)).finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      exact h.symm
    have hcard : Fintype.card (ConjClasses G) = n := by rw [← hA, centerMap e, hB]
    exact ⟨Fintype.equivFinOfCardEq hcard⟩

end OMA.S_mo_271067_c2

theorem OMA.solution : type_of% @OMA.S_mo_271067_c2.main := OMA.S_mo_271067_c2.sol_aux
