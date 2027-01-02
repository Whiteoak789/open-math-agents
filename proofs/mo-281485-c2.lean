import OMAStatements.S_mo_281485_c2

open OMA.S_mo_281485_c2
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat MvPolynomial

namespace OMA.P_mo_281485_c2

abbrev P := MvPolynomial (Fin 6) (ZMod 2)
noncomputable def d (i : Fin 6) : Fin 6 →₀ ℕ := Finsupp.single i 1
noncomputable def a := d 0 + d 1
noncomputable def b := d 2 + d 3
noncomputable def c := d 4 + d 5
noncomputable def m (s : Fin 6 →₀ ℕ) : P := monomial s 1
noncomputable def rel : P := m a + m b + m c
noncomputable def I : Ideal P := Ideal.span (insert rel (Set.range fun i : Fin 6 => (X i : P)^2))
abbrev A := P ⧸ I
noncomputable def v (i : Fin 6) : A := Ideal.Quotient.mk I (X i)
lemma v_sq (i : Fin 6) : v i ^ 2 = 0 := by
  rw [v, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

lemma m_pair (i j : Fin 6) : m (d i + d j) = (X i : P) * X j := by
  rw [X, X, monomial_mul, one_mul]
  rfl

lemma v_rel : v 0 * v 1 + v 2 * v 3 + v 4 * v 5 = 0 := by
  simp only [v, ← map_mul, ← map_add, ← m_pair]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))

noncomputable def L (p : P) : ZMod 2 := coeff (a+b) p + coeff (a+c) p + coeff (b+c) p

lemma L_add (p q : P) : L (p+q) = L p + L q := by simp only [L, coeff_add]; ring

lemma L_sq (p : P) (i : Fin 6) : L (p * X i ^ 2) = 0 := by
  rw [X_pow_eq_monomial]
  have hab : ¬ Finsupp.single i 2 ≤ a+b := by
    intro h
    have hi := h i
    fin_cases i <;> norm_num [a,b,d,Finsupp.single_apply,Fin.ext_iff] at hi
  have hac : ¬ Finsupp.single i 2 ≤ a+c := by
    intro h
    have hi := h i
    fin_cases i <;> norm_num [a,c,d,Finsupp.single_apply,Fin.ext_iff] at hi
  have hbc : ¬ Finsupp.single i 2 ≤ b+c := by
    intro h
    have hi := h i
    fin_cases i <;> norm_num [b,c,d,Finsupp.single_apply,Fin.ext_iff] at hi
  simp [L, coeff_mul_monomial', hab, hac, hbc]

lemma L_rel (p : P) : L (p * rel) = 0 := by
  have hab : a+b-a = b := by rw [add_comm a b, add_tsub_cancel_right]
  have hac : a+c-a = c := by rw [add_comm a c, add_tsub_cancel_right]
  have hbc : b+c-b = c := by rw [add_comm b c, add_tsub_cancel_right]
  have hn₁ : ¬ a ≤ b+c := fun h => (by norm_num [a,b,c,d,Finsupp.single_apply,Fin.ext_iff] : ¬ a 0 ≤ (b+c) 0) (h 0)
  have hn₂ : ¬ b ≤ a+c := fun h => (by norm_num [a,b,c,d,Finsupp.single_apply,Fin.ext_iff] : ¬ b 2 ≤ (a+c) 2) (h 2)
  have hn₃ : ¬ c ≤ a+b := fun h => (by norm_num [a,b,c,d,Finsupp.single_apply,Fin.ext_iff] : ¬ c 4 ≤ (a+b) 4) (h 4)
  simp only [rel, mul_add, L_add]
  unfold L m
  simp only [coeff_mul_monomial', mul_one, hab, hac, hbc, add_tsub_cancel_right,
    if_pos (show a ≤ a+b from le_self_add), if_pos (show a ≤ a+c from le_self_add),
    if_pos (show b ≤ a+b from le_add_self), if_pos (show b ≤ b+c from le_self_add),
    if_pos (show c ≤ a+c from le_add_self), if_pos (show c ≤ b+c from le_add_self),
    if_neg hn₁, if_neg hn₂, if_neg hn₃, zero_add, add_zero]
  rw [show coeff b p + coeff c p + (coeff a p + coeff c p) + (coeff a p + coeff b p) =
    (coeff a p + coeff b p + coeff c p) + (coeff a p + coeff b p + coeff c p) by ring]
  exact ZModModule.add_self _

lemma v_nonzero : v 0 * v 1 * (v 2 * v 3) ≠ 0 := by
  intro h
  have hm : m (a+b) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [show m (a+b) = m a * m b by simp [m, monomial_mul]]
    rw [map_mul]
    simpa only [a, b, m_pair, map_mul, v] using h
  have allL (f : P) (hf : f ∈ I) : ∀ r : P, L (r * f) = 0 := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with h | ⟨i, rfl⟩
      · subst x; exact L_rel
      · exact fun r => L_sq r i
    | zero => simp [L]
    | add x y _ _ hx hy => intro r; simp [mul_add, L_add, hx r, hy r]
    | smul s x _ hx => intro r; simpa only [smul_eq_mul, mul_assoc] using hx (r*s)
  have hab : a+b ≠ a+c := fun h =>
    (by norm_num [a,b,c,d,Finsupp.single_apply,Fin.ext_iff] : (a+b) 2 ≠ (a+c) 2) (congrArg (fun f : Fin 6 →₀ ℕ => f 2) h)
  have hbc : a+b ≠ b+c := fun h =>
    (by norm_num [a,b,c,d,Finsupp.single_apply,Fin.ext_iff] : (a+b) 0 ≠ (b+c) 0) (congrArg (fun f : Fin 6 →₀ ℕ => f 0) h)
  have hz := allL _ hm 1
  norm_num [L, m, coeff_monomial, hab, hbc] at hz

lemma point (x y : PrimeSpectrum A) : x = y := by
  have aux (z : PrimeSpectrum A) :
      z.asIdeal.comap (Ideal.Quotient.mk I) = RingHom.ker (constantCoeff : P →+* ZMod 2) := by
    let J := z.asIdeal.comap (Ideal.Quotient.mk I)
    have hJ : J.IsPrime := inferInstance
    let q := Ideal.Quotient.mk J
    have hq : q = (q.comp C).comp constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i
        simp only [RingHom.comp_apply, constantCoeff_X, map_zero]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.mem_of_pow_mem 2 ?_)
        change (Ideal.Quotient.mk I) (X i ^ 2) ∈ z.asIdeal
        rw [map_pow]
        change v i ^ 2 ∈ z.asIdeal
        rw [v_sq]
        exact z.asIdeal.zero_mem
    apply Eq.symm
    exact (RingHom.ker_isMaximal_of_surjective (constantCoeff : P →+* ZMod 2) (fun r => ⟨C r, by simp⟩)).eq_of_le
      hJ.ne_top (fun p hp => Ideal.Quotient.eq_zero_iff_mem.mp (by change q p = 0; rw [hq]; simp [RingHom.mem_ker.mp hp]))
  exact PrimeSpectrum.ext ((Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
    ((aux x).trans (aux y).symm))

lemma obstruction {B : Type} [CommRing B] (q : B →+* A) (hq : Function.Surjective q)
    (hk : RingHom.ker q = Ideal.span {(2 : B)}) (h2 : Function.Injective (fun x : B => 2*x)) : False := by
  have dv (x : B) (hx : q x = 0) : ∃ t, x = 2*t := by
    have hh : x ∈ RingHom.ker q := hx
    rw [hk, Ideal.mem_span_singleton] at hh
    exact hh
  choose w hw using fun i => hq (v i)
  have hs (i : Fin 6) : ∃ t, w i ^ 2 = 2*t := dv _ (by rw [map_pow, hw, v_sq])
  obtain ⟨t₀, ht₀⟩ := hs 0
  obtain ⟨t₁, ht₁⟩ := hs 1
  obtain ⟨t₂, ht₂⟩ := hs 2
  obtain ⟨t₃, ht₃⟩ := hs 3
  obtain ⟨t₄, ht₄⟩ := hs 4
  obtain ⟨t₅, ht₅⟩ := hs 5
  let x := w 0*w 1
  let y := w 2*w 3
  let z := w 4*w 5
  obtain ⟨t, ht⟩ := dv (x+y+z) (by simp only [x,y,z,map_add,map_mul,hw]; exact v_rel)
  have he : 2*(x*y+x*z+y*z) = 2*(2*(t^2-t₀*t₁-t₂*t₃-t₄*t₅)) := by
    calc
      _ = (x+y+z)^2 - x^2 - y^2 - z^2 := by ring
      _ = _ := by rw [ht]; simp only [x,y,z,mul_pow,ht₀,ht₁,ht₂,ht₃,ht₄,ht₅]; ring
  have hq2 : q 2 = 0 := by
    rw [map_ofNat, ← map_ofNat (algebraMap (ZMod 2) A)]
    simp [show (2 : ZMod 2) = 0 by decide]
  have hz : q x * q y + q x * q z + q y * q z = 0 := by
    simpa only [map_add, map_mul, hq2, zero_mul] using congrArg q (h2 he)
  have hxy : q x + q y + q z = 0 := by simp only [x,y,z,map_mul,hw]; exact v_rel
  have hx : q x ^ 2 = 0 := by simp [x,hw,mul_pow,v_sq]
  have hy : q y ^ 2 = 0 := by simp [y,hw,mul_pow,v_sq]
  rw [show q z = -(q x+q y) by exact eq_neg_of_add_eq_zero_right hxy] at hz
  apply v_nonzero
  simp only [x,y,map_mul,hw] at *
  linear_combination -hz - hx - hy

end OMA.P_mo_281485_c2

open OMA.P_mo_281485_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281485_c2.main) := by
  intro H
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let s := Spec.map (ofHom (algebraMap (ZMod 2) A))
  obtain ⟨Y,f,g,hf,h⟩ := H 2 (Spec (.of A)) s
  haveI : Nontrivial A := ⟨⟨_,0,v_nonzero⟩⟩
  let x : PrimeSpectrum A := Classical.choice inferInstance
  obtain ⟨B,i,hi,hr,-⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := g x) (by trivial)
  let j := IsOpenImmersion.lift i g (by rintro _ ⟨y,rfl⟩; rwa [point y x])
  have hj : j ≫ i = g := IsOpenImmersion.lift_fac i g _
  have htop : IsPullback j (𝟙 _) i g := IsPullback.of_vert_isIso_mono ⟨by simpa using hj⟩
  have hp : IsPullback j s (i ≫ f) (residue 2) := by simpa using htop.paste_vert h
  let k := (Spec.preimage (i ≫ f)).hom
  have hk : Spec.map (ofHom k) = i ≫ f := Spec.map_preimage _
  have hflat : k.Flat := by
    apply (Flat.SpecMap_iff (f := ofHom k)).mp
    rw [hk]
    infer_instance
  letI : Algebra ℤ_[2] B := k.toAlgebra
  letI : Module.Flat ℤ_[2] B := hflat
  have ht : Function.Injective (fun x : B => 2*x) := by
    have hh := Module.Flat.isSMulRegular_of_nonZeroDivisors (R := ℤ_[2]) (M := B)
        (r := (2 : ℤ_[2])) (mem_nonZeroDivisors_of_ne_zero (by norm_num))
    change Function.Injective (fun x : B => (2 : ℤ_[2]) • x) at hh
    simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_ofNat] using hh
  let J : Ideal B := Ideal.span {(2 : B)}
  let q := Ideal.Quotient.mk J
  let r : ℤ_[2] →+* ZMod 2 := PadicInt.toZMod
  have hr' : Function.Surjective r := ZMod.ringHom_surjective r
  have hker : RingHom.ker r = Ideal.span {(2 : ℤ_[2])} := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    norm_num
  have liftKer {D : Type} [CommRing D] (l : B →+* D) (hl : l 2 = 0) :
      RingHom.ker r ≤ RingHom.ker (l.comp k) := by
    rw [hker, Ideal.span_singleton_le_iff_mem]
    change l (k (2 : ℤ_[2])) = 0
    simpa only [map_ofNat] using hl
  have hq : q 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [J]))
  let u := r.liftOfSurjective hr' ⟨q.comp k, liftKer q hq⟩
  have hu : u.comp r = q.comp k := RingHom.liftOfSurjective_comp _ _ _
  have w : ofHom k ≫ ofHom q = ofHom r ≫ ofHom u := CommRingCat.hom_ext hu.symm
  have hpq : IsPushout (ofHom k) (ofHom r) (ofHom q) (ofHom u) := by
    apply IsPushout.of_isColimit' ⟨w⟩
    refine PushoutCocone.IsColimit.mk w ?_ ?_ ?_ ?_
    · intro t
      exact ofHom (Ideal.Quotient.lift J t.inl.hom (by
        change Ideal.span {(2 : B)} ≤ RingHom.ker t.inl.hom
        rw [Ideal.span_singleton_le_iff_mem]
        change t.inl.hom 2 = 0
        have h := congrArg (fun f => (f : ℤ_[2] →+* t.pt) 2) (congrArg CommRingCat.Hom.hom t.condition)
        change t.inl.hom (k (2 : ℤ_[2])) = t.inr.hom (r 2) at h
        simpa only [map_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero] using h))
    · intro t; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; rfl
    · intro t
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      obtain ⟨x,rfl⟩ := hr' x
      have h := congrArg (fun f => (f : ℤ_[2] →+* t.pt) x) (congrArg CommRingCat.Hom.hom t.condition)
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h ⊢
      rw [show u (r x) = q (k x) from DFunLike.congr_fun hu x]
      exact h
    · intro t l hl _
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) x
  have hpq' := isPullback_SpecMap_of_isPushout _ _ _ _ hpq
  rw [← hk] at hp
  change IsPullback j s (Spec.map (ofHom k)) (Spec.map (ofHom r)) at hp
  let e := hp.isoPullback ≪≫ hpq'.isoPullback.symm
  let E := (Spec.fullyFaithful.preimageIso e).unop.commRingCatIsoToRingEquiv
  exact obstruction ((E : (B ⧸ J) →+* A).comp q)
    (E.surjective.comp Ideal.Quotient.mk_surjective)
    ((RingHom.ker_comp_of_injective q E.injective).trans (Ideal.mk_ker (I := J))) ht
