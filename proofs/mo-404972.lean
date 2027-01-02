import OMAStatements.S_mo_404972

open OMA.S_mo_404972 Algebra IsLocalRing Polynomial
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_404972.main := by
  rintro A B _ _ _ _ _ _ ⟨e, he, hc⟩ hi hconn
  have : Nontrivial B := hi.nontrivial
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hi
  have : FormallyUnramified A B := FormallyUnramified.iff_comp_injective.2 fun C _ _ I hI f g hfg => by
    let t : B ⊗[A] B →ₐ[A] C := Algebra.TensorProduct.lift f g fun _ _ => Commute.all ..
    let q := Ideal.Quotient.mkₐ A I
    have hq : q.comp t = (q.comp f).comp (Algebra.TensorProduct.lmul' A) := by
      ext b <;> simp [t]; exact (DFunLike.congr_fun hfg b).symm
    have hu : IsUnit (t e) := (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1
      (by change IsUnit (q (t e)); rw [show q (t e) = 1 by simpa [he, q] using DFunLike.congr_fun hq e]; exact isUnit_one)
    ext b; exact hu.mul_right_cancel (by simpa [t] using congrArg t (hc b))
  have : IsLocalRing B := by
    obtain ⟨q, hq⟩ := Ideal.exists_maximal B
    let p := maximalIdeal A
    have hqp : q.LiesOver p := ⟨(IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q)).symm⟩
    obtain ⟨T, _, _, _, P, _, _, e0, he0, Q, _, _, hQq, heQ, hP, _, huniq⟩ :=
      Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq p q
    let E : p.ResidueField ≃ₐ[A] P.ResidueField := AlgEquiv.ofBijective _ hP
    let r : T →ₐ[A] p.ResidueField := E.symm.toAlgHom.comp (IsScalarTower.toAlgHom A T P.ResidueField)
    have hrker : RingHom.ker r.toRingHom = P := Ideal.ext fun z => by
      change E.symm (algebraMap T P.ResidueField z) = 0 ↔ z ∈ P
      rw [← map_zero E.symm, E.symm.injective.eq_iff, Ideal.algebraMap_residueField_eq_zero]
    have hs := p.algebraMap_residueField_surjective
    have : (RingHom.ker r.toRingHom).IsPrime := RingHom.ker_isPrime _
    obtain ⟨x, hx, hstd⟩ := IsEtaleAt.exists_isStandardEtale (R := A) (RingHom.ker r.toRingHom)
    let r' : Localization.Away x →ₐ[A] p.ResidueField := IsLocalization.Away.liftAlgHom x (isUnit_iff_ne_zero.2 hx)
    let D : StandardEtalePresentation A (Localization.Away x) := IsStandardEtale.nonempty_standardEtalePresentation.some
    let t := r'.comp D.equivRing.symm.toAlgHom
    have h := D.P.hasMap_X.map t
    have : IsLocalHom (algebraMap A p.ResidueField) := IsLocalHom.of_surjective _ hs
    obtain ⟨a₀, ha₀⟩ := hs (t D.P.X)
    have h0 : D.f.eval a₀ ∈ maximalIdeal A := by
      rw [← IsLocalRing.ker_eq_maximalIdeal (algebraMap A p.ResidueField) hs, RingHom.mem_ker, ← eval₂_at_apply, ha₀]; exact h.1
    have hd : IsUnit (D.f.derivative.eval a₀) := IsUnit.of_map (algebraMap A p.ResidueField) _ (by rw [← eval₂_at_apply, ha₀]; exact h.isUnit_derivative_f)
    obtain ⟨a, ha, ham⟩ := HenselianLocalRing.is_henselian D.f D.monic_f a₀ h0 hd
    have ha' : algebraMap A p.ResidueField a = t D.P.X := by
      rwa [← IsLocalRing.ker_eq_maximalIdeal (algebraMap A p.ResidueField) hs, RingHom.mem_ker, map_sub, sub_eq_zero, ha₀] at ham
    have hh : D.P.HasMap a := ⟨by simpa [Polynomial.aeval_def] using ha,
      IsUnit.of_map (algebraMap A p.ResidueField) _ (by rw [show algebraMap A p.ResidueField (aeval a D.g) = aeval (t D.P.X) D.g by rw [← ha', aeval_algebraMap_apply]]; exact h.2)⟩
    let s' := D.P.lift a hh
    have hr : (Algebra.ofId A p.ResidueField).comp s' = t := by
      apply D.P.hom_ext
      simpa [s'] using ha'
    let s := (s'.comp D.equivRing.toAlgHom).comp (IsScalarTower.toAlgHom A T (Localization.Away x))
    have hsr : (Algebra.ofId A p.ResidueField).comp s = r := AlgHom.ext fun z => by
      simpa [s, t, r', IsLocalization.Away.liftAlgHom_apply] using DFunLike.congr_fun hr (D.equivRing (algebraMap T (Localization.Away x) z))
    have hsp : p.comap s.toRingHom = P := hrker ▸ Ideal.ext fun z => by
      change s z ∈ p ↔ r z = 0; rw [← DFunLike.congr_fun hsr z]; exact Ideal.algebraMap_residueField_eq_zero.symm
    let f : T ⊗[A] B →ₐ[A] B := Algebra.TensorProduct.lift ((Algebra.ofId A B).comp s) (AlgHom.id A B) fun _ _ => Commute.all ..
    have pull (J : Ideal B) [J.IsMaximal] : (J.comap f.toRingHom).LiesOver P := ⟨by
      symm; change J.comap (f.toRingHom.comp (algebraMap T (T ⊗[A] B))) = P
      rw [show f.toRingHom.comp (algebraMap T (T ⊗[A] B)) = (algebraMap A B).comp s.toRingHom by ext; simp [f],
        ← Ideal.comap_comap, IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal J), hsp]⟩
    have right (J : Ideal B) : (J.comap f.toRingHom).comap Algebra.TensorProduct.includeRight.toRingHom = J := by ext; simp [f]
    have hQ : q.comap f.toRingHom = Q :=
      have := pull q; Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hP _ _ ((right q).trans hQq.symm)
    have he1 : f e0 = 1 := (hconn (f e0) (he0.map f)).resolve_left fun hz => heQ (hQ ▸ (hz.symm ▸ q.zero_mem : f e0 ∈ q))
    exact IsLocalRing.of_unique_max_ideal ⟨q, hq, fun J hJ => by
      have := pull J
      rw [← right J, huniq (J.comap f.toRingHom) inferInstance inferInstance (show f e0 ∉ J by rw [he1]; exact Ideal.one_notMem J), hQq]⟩
  refine ⟨hi, ?_⟩
  change Function.Surjective (Algebra.linearMap A B)
  rw [← LinearMap.range_eq_top, ← top_le_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _)
  rw [Ideal.smul_top_eq_map, FormallyUnramified.map_maximalIdeal]
  rintro b -
  obtain ⟨a, ha⟩ := (IsSepClosed.algebraMap_bijective (ResidueField A) (ResidueField B)).2 (residue B b)
  obtain ⟨a, rfl⟩ := residue_surjective a
  rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B,
    ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at ha
  rw [← sub_sub_self (algebraMap A B a) b]
  exact sub_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ha)
