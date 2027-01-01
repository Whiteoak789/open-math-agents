import OMAStatements.S_mo_80329_c2
import Mathlib

namespace ConeSing
open MvPowerSeries OMA.S_mo_80329_c2

variable {K : Type} [Field K]

/-- A cube root of `x - 1` with constant term `-1`, by Hensel's lemma. -/
private lemma exists_root (h3 : (3 : K) ≠ 0) :
    ∃ u : R K, u ^ 3 = X 0 - 1 ∧ constantCoeff u = -1 := by
  set I : Ideal (R K) := Ideal.span (Set.range X) with hI
  have hI0 : ∀ a ∈ I, constantCoeff a = 0 := by
    have : I ≤ RingHom.ker (constantCoeff (σ := Fin 3) (R := K)) := by
      rw [hI, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]
    exact fun a ha => this ha
  have : IsAdicComplete I (R K) := inferInstance
  have hH : HenselianRing (R K) I := inferInstance
  obtain ⟨u, hu, hu'⟩ := hH.is_henselian (Polynomial.X ^ 3 - Polynomial.C (X 0 - 1))
    (Polynomial.monic_X_pow_sub_C _ (by norm_num)) (-1) (by
      have : Polynomial.eval (-1 : R K) (Polynomial.X ^ 3 - Polynomial.C (X 0 - 1)) = - X 0 := by
        simp; ring
      rw [this]
      exact I.neg_mem (Ideal.subset_span ⟨0, rfl⟩)) (by
      have : Polynomial.eval (-1 : R K) (Polynomial.derivative (Polynomial.X ^ 3 - Polynomial.C (X 0 - 1))) = C (3 : K) := by
        rw [map_ofNat]; simp; norm_num
      rw [this]
      exact ((isUnit_iff_ne_zero.2 h3).map C).map _)
  refine ⟨u, ?_, ?_⟩
  · simpa [Polynomial.IsRoot, sub_eq_zero] using hu
  · have := hI0 _ hu'
    simp only [map_sub, map_neg, map_one] at this
    linear_combination this

/-- The substitution `x ↦ x, y ↦ y, z ↦ v z`. -/
private noncomputable def sub (v : R K) : Fin 3 → R K := ![X 0, X 1, v * X 2]

private lemma hsub (v : R K) : HasSubst (sub v) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [sub]

private lemma root_fixed (h3 : (3 : K) ≠ 0) {u : R K} (hu : u ^ 3 = X 0 - 1) (hc : constantCoeff u = -1) (v : R K) :
    substAlgHom (hsub v) u = u := by
  set w := substAlgHom (hsub v) u with hw
  have hx : substAlgHom (hsub v) (X 0 : R K) = X 0 := by rw [substAlgHom_X]; rfl
  have h1 : w ^ 3 = u ^ 3 := by
    rw [hw, ← map_pow, hu, map_sub, map_one, hx]
  have hcw : constantCoeff w = -1 := by
    have hr : constantCoeff (w - u) = 0 := by
      have h : u + 1 = u - C (-1 : K) := by simp
      have h0 : constantCoeff (u + 1) = 0 := by simp [hc]
      have h2 : constantCoeff (subst (sub v) (u + 1)) = 0 := by
        apply constantCoeff_subst_eq_zero (hsub v) _ h0
        intro i
        fin_cases i <;> simp [sub]
      rw [← substAlgHom_apply (hsub v), map_add, map_one] at h2
      simp only [map_add, map_one] at h2
      rw [map_sub, hc]
      linear_combination h2
    rw [map_sub, hc] at hr
    linear_combination hr
  have h2 : (w - u) * (w ^ 2 + w * u + u ^ 2) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg constantCoeff h
    simp only [map_add, map_mul, map_pow, hc, hcw, map_zero] at this
    exact h3 (by linear_combination this)

private lemma iso (h3 : (3 : K) ≠ 0) :
    ∃ e : (R K ⧸ Ideal.span {f K}) ≃ₐ[K] (R K ⧸ Ideal.span {g K}),
      e (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0) ∧
      e (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1) := by
  obtain ⟨u, hu, hc⟩ := exists_root h3
  have huu : IsUnit u := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hc]; exact isUnit_one.neg
  obtain ⟨v, huv⟩ := huu.exists_right_inv
  let φ := substAlgHom (R := K) (S := K) (hsub u)
  let ψ := substAlgHom (R := K) (S := K) (hsub v)
  have φ0 : φ (X 0) = X 0 := by simp only [φ]; rw [substAlgHom_X]; rfl
  have φ1 : φ (X 1) = X 1 := by simp only [φ]; rw [substAlgHom_X]; rfl
  have φ2 : φ (X 2) = u * X 2 := by simp only [φ]; rw [substAlgHom_X]; rfl
  have ψ0 : ψ (X 0) = X 0 := by simp only [ψ]; rw [substAlgHom_X]; rfl
  have ψ1 : ψ (X 1) = X 1 := by simp only [ψ]; rw [substAlgHom_X]; rfl
  have ψ2 : ψ (X 2) = v * X 2 := by simp only [ψ]; rw [substAlgHom_X]; rfl
  have φu : φ u = u := root_fixed h3 hu hc u
  have ψu : ψ u = u := root_fixed h3 hu hc v
  have φv : φ v = v := by
    have h := congrArg φ huv
    rw [map_mul, map_one, φu] at h
    exact huu.mul_left_cancel (h.trans huv.symm)
  have hid : ∀ (a b : Fin 3 → R K) (ha : HasSubst a) (hb : HasSubst b),
      (∀ i, substAlgHom (R := K) (S := K) hb (a i) = X i) →
      ∀ p, substAlgHom (R := K) (S := K) hb (substAlgHom (R := K) (S := K) ha p) = p := by
    intro a b ha hb h p
    rw [substAlgHom_comp_substAlgHom_apply, substAlgHom_apply]
    have : (fun s => substAlgHom (R := K) (S := K) hb (a s)) = (X : Fin 3 → R K) := funext h
    rw [this, subst_self]; rfl
  have h1 : ∀ p, φ (ψ p) = p := hid (sub v) (sub u) (hsub v) (hsub u) (by
    intro i
    fin_cases i
    · exact φ0
    · exact φ1
    · change φ (v * X 2) = X 2
      rw [map_mul, φv, φ2]; linear_combination (X 2) * huv)
  have h2 : ∀ p, ψ (φ p) = p := hid (sub u) (sub v) (hsub u) (hsub v) (by
    intro i
    fin_cases i
    · exact ψ0
    · exact ψ1
    · change ψ (u * X 2) = X 2
      rw [map_mul, ψu, ψ2]; linear_combination (X 2) * huv)
  let E : R K ≃ₐ[K] R K := AlgEquiv.ofAlgHom φ ψ (AlgHom.ext h1) (AlgHom.ext h2)
  have hE : ∀ p, E p = φ p := fun _ => rfl
  have hf : E (f K) = u ^ 3 * g K := by
    rw [hE, f, g]
    simp only [map_sub, map_mul, map_pow, map_one, φ0, φ1, φ2, hu]
    linear_combination (X 2 ^ 3) * hu
  have hspan : Ideal.span {g K} = (Ideal.span {f K}).map (E : R K →+* R K) := by
    rw [Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {E (f K)}
    rw [hf, Ideal.span_singleton_mul_left_unit (huu.pow 3)]
  refine ⟨Ideal.quotientEquivAlg _ _ E hspan, ?_, ?_⟩
  · change Ideal.Quotient.mk _ (E (X 0)) = _
    rw [hE, φ0]
  · change Ideal.Quotient.mk _ (E (X 1)) = _
    rw [hE, φ1]

private lemma smooth (h3 : (3 : K) ≠ 0) (h2 : (2 : K) ≠ 0) (p : Fin 3 → K)
    (h : ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i
        (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2))) = 0) :
    p = 0 := by
  have a := h 0
  have b := h 1
  have c := h 2
  simp [MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow] at a b c
  have c' : p 2 = 0 := by
    rcases c with c | c
    · exact absurd c h3
    · exact c
  have a' : p 1 = 0 ∨ p 0 = 0 := by
    rcases a with a | a
    · exact Or.inl a
    · rcases a with a | a
      · exact absurd a h2
      · exact Or.inr a
  have b' : p 0 ^ 2 = 3 * p 1 ^ 2 := by linear_combination b
  funext i
  have : p 0 = 0 ∧ p 1 = 0 := by
    rcases a' with a | a
    · rw [a] at b'
      exact ⟨by simpa using b', a⟩
    · rw [a] at b'
      refine ⟨a, ?_⟩
      have := b'.symm
      simpa [h3] using this
  fin_cases i
  exacts [this.1, this.2, c']

/-- The coefficient of `X i` in a product. -/
private lemma lin_mul (i : Fin 3) (a b : R K) :
    coeff (Finsupp.single i 1) (a * b) =
      coeff (Finsupp.single i 1) a * constantCoeff b + constantCoeff a * coeff (Finsupp.single i 1) b := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]
  ring

private lemma lin_f (i : Fin 3) : coeff (Finsupp.single i 1) (f K) = 0 := by
  simp [f, pow_succ, lin_mul, map_sub]

private lemma not_principal (c : K) :
    ¬ (Ideal.span {Ideal.Quotient.mk (Ideal.span {f K}) (X 1 - C c * X 0),
          Ideal.Quotient.mk (Ideal.span {f K}) (X 2)}).IsPrincipal := by
  rintro ⟨t, ht⟩
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [← Ideal.span] at ht
  have hf0 : constantCoeff (f K) = 0 := by simp [f]
  have m1 := ht ▸ Ideal.subset_span (Set.mem_insert (Ideal.Quotient.mk (Ideal.span {f K}) (X 1 - C c * X 0)) {Ideal.Quotient.mk (Ideal.span {f K}) (X 2)})
  have m2 := ht ▸ Ideal.subset_span (Set.mem_insert_of_mem (Ideal.Quotient.mk (Ideal.span {f K}) (X 1 - C c * X 0)) (Set.mem_singleton (Ideal.Quotient.mk (Ideal.span {f K}) (X 2))))
  have m3 := ht.symm ▸ Ideal.mem_span_singleton_self (Ideal.Quotient.mk (Ideal.span {f K}) h)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 m1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 m2
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.1 m3
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, Ideal.Quotient.eq] at ha hb
  rw [← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq] at hpq
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨t, ht'⟩ := Ideal.mem_span_singleton'.1 hpq
  have h0 : constantCoeff h = 0 := by
    have := congrArg constantCoeff ht'
    simpa [hf0] using this
  have r1 := congrArg (coeff (Finsupp.single 1 1)) hr
  have r2 := congrArg (coeff (Finsupp.single 2 1)) hr
  have s1 := congrArg (coeff (Finsupp.single 1 1)) hs
  have s2 := congrArg (coeff (Finsupp.single 2 1)) hs
  simp [lin_mul, lin_f, hf0, h0, coeff_X, Finsupp.single_left_inj] at r1 r2 s1 s2
  grind

end ConeSing

open ConeSing in
theorem OMA.solution : type_of% @OMA.S_mo_80329_c2.main :=
  fun _ _ h3 => ⟨iso h3, smooth h3, fun c => not_principal c⟩
