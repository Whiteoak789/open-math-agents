import OMAStatements.S_mo_337397_c2

open OMA.S_mo_337397_c2 Module

private lemma row_le_col {S : Type} [CommRing S] [Nontrivial S] {n m : ℕ} (A : Matrix (Fin n) (Fin m) S)
    [Module.Free S (colSpace A)] : finrank S (rowSpace A) ≤ finrank S (colSpace A) := by
  have hc j : A.col j ∈ colSpace A := Submodule.subset_span ⟨j, rfl⟩
  have : Module.Finite S (colSpace A) := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
  let F : Module.Dual S (colSpace A) →ₗ[S] (Fin m → S) := LinearMap.pi fun j => LinearMap.applyₗ (⟨A.col j, hc j⟩ : colSpace A)
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun φ hφ => LinearMap.ext fun ⟨x, hx⟩ =>
    Submodule.span_induction (p := fun x hx => φ ⟨x, hx⟩ = 0) (fun _ ⟨j, hj⟩ => hj ▸ congrFun hφ j) (map_zero φ)
      (fun x y hx hy h1 h2 => by have := map_add φ ⟨x, hx⟩ ⟨y, hy⟩; rwa [h1, h2, add_zero] at this)
      (fun a x hx h1 => by have := map_smul φ a ⟨x, hx⟩; rwa [h1, smul_zero] at this) hx
  have hle : rowSpace A ≤ LinearMap.range F := Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ ⟨(LinearMap.proj i).comp (colSpace A).subtype, rfl⟩
  calc finrank S (rowSpace A) ≤ finrank S (LinearMap.range F) := Submodule.finrank_mono hle
    _ = finrank S (Module.Dual S (colSpace A)) := LinearMap.finrank_range_of_inj hF
    _ = finrank S (colSpace A) := by classical exact (LinearEquiv.finrank_eq (Module.Free.chooseBasis S (colSpace A)).toDualEquiv).symm

private lemma row_eq_col {S : Type} [CommRing S] [Nontrivial S] {n m : ℕ} (A : Matrix (Fin n) (Fin m) S)
    (h1 : Module.Free S (rowSpace A)) (h2 : Module.Free S (colSpace A)) : finrank S (rowSpace A) = finrank S (colSpace A) :=
  le_antisymm (row_le_col A) (have : Module.Free S (colSpace A.transpose) := h1; row_le_col A.transpose)

private lemma exists_equiv {R : Type} [CommRing R] (p : Submonoid R) (S : Type) [CommRing S] [Algebra R S]
    [IsLocalization p S] {n m : ℕ} (A : Matrix (Fin n) (Fin m) R)
    {N : Type} [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    (g : rowSpace A →ₗ[R] N) [IsLocalizedModule p g] :
    Nonempty (N ≃ₗ[S] rowSpace (A.map (algebraMap R S))) := by
  let f : (Fin m → R) →ₗ[R] (Fin m → S) := .pi fun i => (Algebra.linearMap R S) ∘ₗ .proj i
  have : IsLocalizedModule p f := inferInstance
  have h : (rowSpace A).localized' S p f = rowSpace (A.map (algebraMap R S)) := by
    unfold rowSpace; rw [Submodule.localized'_span, ← Set.range_comp]; rfl
  exact ⟨((IsLocalizedModule.linearEquiv p g ((rowSpace A).toLocalized' S p f)).extendScalarsOfIsLocalization p S).trans (LinearEquiv.ofEq _ _ h)⟩

open TensorProduct PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_337397_c2.main := by
  refine ⟨fun R _ n m A h1 h2 p => ?_, fun R _ _ n m A => ?_, fun h => ?_⟩
  · let S := Localization.AtPrime p.asIdeal
    obtain ⟨e1⟩ := exists_equiv p.asIdeal.primeCompl S A (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (rowSpace A))
    obtain ⟨e2⟩ := exists_equiv p.asIdeal.primeCompl S A.transpose (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (rowSpace A.transpose))
    haveI : Module.Flat S (LocalizedModule p.asIdeal.primeCompl (rowSpace A)) := inferInstance
    haveI : Module.Flat S (LocalizedModule p.asIdeal.primeCompl (rowSpace A.transpose)) :=
      inferInstanceAs (Module.Flat S (LocalizedModule p.asIdeal.primeCompl (colSpace A)))
    have g3 := Module.Flat.of_linearEquiv e1.symm; have g4 := Module.Flat.of_linearEquiv e2.symm
    have k1 : Module.Finite S (rowSpace (A.map (algebraMap R S))) := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
    have k2 : Module.Finite S (rowSpace (A.transpose.map (algebraMap R S))) := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
    have f1 : Module.Free S (rowSpace (A.map (algebraMap R S))) := Module.free_of_flat_of_isLocalRing
    have f2 : Module.Free S (rowSpace (A.transpose.map (algebraMap R S))) := Module.free_of_flat_of_isLocalRing
    exact e1.finrank_eq.trans ((row_eq_col (A.map (algebraMap R S)) f1 f2).trans e2.finrank_eq.symm)
  · obtain ⟨e1⟩ := exists_equiv (nonZeroDivisors R) (FractionRing R) A (TensorProduct.mk R (FractionRing R) (rowSpace A) 1)
    obtain ⟨e2⟩ := exists_equiv (nonZeroDivisors R) (FractionRing R) A.transpose (TensorProduct.mk R (FractionRing R) (rowSpace A.transpose) 1)
    exact e1.finrank_eq.trans ((row_eq_col (A.map (algebraMap R (FractionRing R))) inferInstance inferInstance).trans e2.finrank_eq.symm)
  · let A : Matrix (Fin 1) (Fin 2) (PowerSeries (PowerSeries ℚ)) := !![C X, X]
    have hA := h (PowerSeries (PowerSeries ℚ)) 1 2 A
    have hr : (rowSpace A).spanFinrank = 1 := by
      rw [show rowSpace A = Submodule.span _ {A.row 0} by unfold rowSpace; rw [Set.range_unique]; rfl]
      exact Submodule.spanFinrank_singleton fun h0 => PowerSeries.X_ne_zero (R := PowerSeries ℚ) (congrFun h0 1)
    obtain ⟨s, hs, hsp⟩ := (Submodule.fg_span (Set.finite_range _) : (colSpace A).FG).exists_span_finset_card_eq_spanFinrank
    change s.card = (colSpace A).spanFinrank at hs
    rw [← hA, hr, Finset.card_eq_one] at hs
    obtain ⟨v, rfl⟩ := hs; rw [Finset.coe_singleton] at hsp
    change Submodule.span _ {v} = colSpace A at hsp
    have h0 : A.col 0 ∈ colSpace A := Submodule.subset_span ⟨0, rfl⟩
    have h1 : A.col 1 ∈ colSpace A := Submodule.subset_span ⟨1, rfl⟩
    rw [← hsp, Submodule.mem_span_singleton] at h0 h1
    obtain ⟨c, hc⟩ := h0; obtain ⟨d, hd⟩ := h1
    have hc0 : c * v 0 = C X := congrFun hc 0; have hd0 : d * v 0 = X := congrFun hd 0
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hsp ▸ Submodule.mem_span_singleton_self v)
    have hw0 : w 0 * C X + w 1 * X = v 0 := by have := congrFun hw 0; rwa [Fin.sum_univ_two] at this
    have e1 := congrArg (coeff 0) hc0; have e2 := congrArg (coeff 0) hd0
    have e3 := congrArg (coeff 1) hd0; have e4 := congrArg (coeff 0) hw0
    simp only [coeff_zero_eq_constantCoeff, map_mul, map_add, constantCoeff_C, constantCoeff_X, mul_zero, add_zero] at e1 e2 e4
    have hdz : constantCoeff d = 0 := (mul_eq_zero.1 e2).resolve_right fun h0 => PowerSeries.X_ne_zero (R := ℚ) (by simpa [h0] using e1.symm)
    rw [coeff_one_mul, coeff_one_X, hdz, mul_zero, add_zero, ← e4] at e3
    simpa using congrArg constantCoeff e3
