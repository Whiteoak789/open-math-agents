import OMAStatements.S_mo_216089

section
open OMA.S_mo_216089 RootPairing

private lemma autAlgHom_linPoly {k ι M N : Type*} [Field k] [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootPairing ι ℤ M N) (g : P.Aut) (m : M) :
    autAlgHom k P g (linPoly k M m) = linPoly k M (g • m) :=
  LinearMap.congr_fun ((Module.Free.chooseBasis ℤ M).ext
    (f₁ := (autAlgHom k P g).toAddMonoidHom.toIntLinearMap ∘ₗ linPoly k M)
    (f₂ := linPoly k M ∘ₗ DistribSMul.toLinearMap ℤ M g)
    fun s => by simp [linPoly, autAlgHom, Finsupp.single_apply]) m

private lemma autAlgHom_closure {k ι M N : Type*} [Field k] [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootPairing ι ℤ M N) (S : Set ι) (f : coordRing k M)
    (hS : ∀ j ∈ S, autAlgHom k P (Equiv.reflection P j) f = f)
    (g : P.Aut) (hg : g ∈ subWeyl P S) : autAlgHom k P g f = f := by
  have hX (x : P.Aut) (s) : autAlgHom k P x (.X s) =
      linPoly k M (x • Module.Free.chooseBasis ℤ M s) := MvPolynomial.aeval_X _ _
  let _ : MulAction P.Aut (coordRing k M) :=
    { smul x := autAlgHom k P x
      one_smul := AlgHom.congr_fun (show autAlgHom k P 1 = AlgHom.id k _ from
        MvPolynomial.algHom_ext fun s => by simp [hX, linPoly, Finsupp.single_apply])
      mul_smul x y := AlgHom.congr_fun
        (show autAlgHom k P (x * y) = (autAlgHom k P x).comp (autAlgHom k P y) from
          MvPolynomial.algHom_ext fun s => by simp [hX, autAlgHom_linPoly]; rfl) }
  exact (Subgroup.closure_le (MulAction.stabilizer P.Aut f)).mpr (Set.image_subset_iff.mpr hS) hg

theorem OMA.solution : type_of% @OMA.S_mo_216089.main := by
  intro k _ ι M N _ _ _ _ _ _ _ P _ b S_H hneg hrefl
  classical
  obtain ⟨_, hn, hneg', hp⟩ : ∃ _ : InvolutiveNeg ι, (∀ i : ι, P.root (-i) = -P.root i) ∧
      (∀ i ∈ S_H, -i ∈ S_H) ∧ ∀ i, b.IsPos (-i) ↔ ¬b.IsPos i :=
    ⟨P.indexNeg, fun _ => P.root_eq_neg_iff.mpr rfl, hneg, Base.IsPos.neg_iff_not b⟩
  let L i := linPoly k M (P.root i)
  let Ψ : Finset ι := Finset.univ.filter (fun i => b.IsPos i ∧ i ∉ S_H)
  have hL (i) : L (-i) = -L i := by simp only [L, hn, map_neg]
  have hm (i) : -i ∈ S_H ↔ i ∈ S_H := ⟨fun h => neg_neg i ▸ hneg' _ h, hneg' i⟩
  have hDG : ∀ g ∈ P.weylGroup, autAlgHom k P g (∏ i, L i) = ∏ i, L i := fun g _ => by
    simp only [L, map_prod, autAlgHom_linPoly, ← Equiv.root_indexEquiv_eq_smul]
    exact g.indexEquiv.prod_comp L
  have hDH : ∀ g ∈ subWeyl P S_H, autAlgHom k P g (∏ i ∈ Finset.univ.filter (· ∈ S_H), L i) =
      ∏ i ∈ Finset.univ.filter (· ∈ S_H), L i := by
    refine autAlgHom_closure P _ _ fun j hj => ?_
    simp only [L, map_prod, autAlgHom_linPoly, Equiv.reflection_smul, ← root_reflectionPerm]
    exact Finset.prod_equiv (P.reflectionPerm j) (fun i => by
      simpa using ⟨hrefl j hj i, fun h => by simpa using hrefl j hj _ h⟩) fun _ _ => rfl
  have hR : ∀ g ∈ subWeyl P S_H, autAlgHom k P g (∏ i ∈ Ψ, L i) = ∏ i ∈ Ψ, L i := by
    refine autAlgHom_closure P _ _ fun j hj => ?_
    simp only [L, map_prod, autAlgHom_linPoly, Equiv.reflection_smul, ← root_reflectionPerm]
    let σ := P.reflectionPerm j
    let π i := if b.IsPos (σ i) then σ i else -σ i
    have hσσ (i) : σ (σ i) = i := P.reflectionPerm_self _ _
    have hπσ (i) : σ (π i) = if b.IsPos (σ i) then i else -i := by
      have hσn : σ (-σ i) = -i := P.root.injective (by simp only [σ, root_reflectionPerm, hn, map_neg, reflection_same])
      simp only [π]; split_ifs <;> simp [hσn, hσσ]
    have hπ : ∀ i ∈ Ψ, π i ∈ Ψ := fun i hi => by
      have : σ i ∉ S_H := fun h => (Finset.mem_filter.mp hi).2.2 (hσσ i ▸ hrefl j hj _ h)
      simp only [π, Ψ, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [h, hp, hm, this]
    have hππ : ∀ i ∈ Ψ, π (π i) = i := fun i hi => by
      have : b.IsPos i := (Finset.mem_filter.mp hi).2.1
      change (if b.IsPos (σ (π i)) then σ (π i) else -σ (π i)) = i
      rw [hπσ]; by_cases h : b.IsPos (σ i) <;> simp [h, hp, this]
    have hs : ∏ i ∈ Ψ, (if b.IsPos (σ i) then 1 else -1 : coordRing k M) = 1 := by
      refine Finset.prod_involution (fun i _ => π i) (fun i hi => ?_) (fun i hi h e => ?_) hπ hππ
      · have : b.IsPos i := (Finset.mem_filter.mp hi).2.1
        rw [hπσ]; by_cases h : b.IsPos (σ i) <;> simp [h, hp, this]
      have hi' : i ∉ S_H := (Finset.mem_filter.mp hi).2.2
      have h1 : π i = -σ i := if_neg fun q => h (if_pos q)
      have h2 := congr_arg P.root (neg_eq_iff_eq_neg.mp (h1.symm.trans e))
      rw [hn, root_reflectionPerm, reflection_apply_root] at h2
      have h3 : ¬LinearIndependent ℤ ![P.root i, P.root j] := by
        rw [LinearIndependent.pair_iff]
        push Not
        exact ⟨2, -P.pairing i j, by linear_combination (norm := module) h2, by simp⟩
      rcases IsReduced.eq_or_eq_neg (P := P) i j h3 with h4 | h4
      · exact hi' (P.root.injective h4 ▸ hj)
      · exact hi' (P.root_eq_neg_iff.mp h4 ▸ hneg j hj)
    calc ∏ i ∈ Ψ, L (σ i) = ∏ i ∈ Ψ, (if b.IsPos (σ i) then 1 else -1) * L (π i) :=
          Finset.prod_congr rfl fun i _ => by simp only [π]; split_ifs <;> simp [hL]
      _ = ∏ i ∈ Ψ, L (π i) := by rw [Finset.prod_mul_distrib, hs, one_mul]
      _ = ∏ i ∈ Ψ, L i := Finset.prod_nbij' π π hπ hπ hππ hππ fun _ _ => rfl
  have hpoly : ∏ i, L i = (-1) ^ Ψ.card *
      ((∏ i ∈ Finset.univ.filter (· ∈ S_H), L i) * (∏ i ∈ Ψ, L i) ^ 2) := by
    have h1 : (Finset.univ.filter (· ∉ S_H)).filter b.IsPos = Ψ := by ext; simp [Ψ, and_comm]
    have h2 : ∏ i ∈ (Finset.univ.filter (· ∉ S_H)).filter (¬b.IsPos ·), L i = ∏ i ∈ Ψ, -L i :=
      Finset.prod_nbij' (- ·) (- ·) (by simp [Ψ, hm, hp, and_comm]) (by simp [Ψ, hm, hp, and_comm])
        (by simp) (by simp) (by simp [hL])
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S_H),
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (· ∉ S_H)) b.IsPos, h1, h2,
      Finset.prod_neg]
    ring
  refine ⟨_, _, _, hDG, hDH, hR, rfl, rfl, rfl, ?_⟩
  intro cH dG dH r
  have ha : Associated dG (dH * r ^ 2) := by
    have h : dG = (-1) ^ Ψ.card * (dH * r ^ 2) := Subtype.ext (by simpa using hpoly)
    rw [h]
    exact associated_unit_mul_left _ _ ((isUnit_neg_one (α := cH)).pow _)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_span_singleton]
  exact ⟨ha, ha⟩

end
