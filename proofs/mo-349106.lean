import OMAStatements.S_mo_349106
import Mathlib

-- Problem: finite subgroups of discrete arithmetic groups
-- Credit: @kent234535

open Matrix NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_349106.main := by
  intro K _ _ _ _ σ m hm
  let f := σ.comp (algebraMap (𝓞 K) K)
  have hf : Function.Injective f := σ.injective.comp (IsFractionRing.injective _ K)
  constructor
  · rintro ⟨H, hH⟩
    have : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hm.ne')
    have := Fintype.ofFinite H
    let ρ := (SpecialLinearGroup.map f).comp H.subtype
    have hρ : Function.Injective ρ := fun x y h =>
      Subtype.ext <| Subtype.ext <| Matrix.map_injective hf <| congrArg Subtype.val h
    -- the invariant positive definite form
    let M := ∑ h, (ρ h).1ᵀ * (ρ h).1
    have hM : M.PosDef := by
      classical
      simp only [M]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
      exact (show ((ρ 1).1ᵀ * (ρ 1).1).PosDef by simpa using PosDef.one).add_posSemidef
        (posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _)
    have hc : (M 1 1 : ℂ) ≠ 0 := mod_cast hM.diag_pos.ne'
    have hs : M 1 0 = M 0 1 := by simpa using hM.isHermitian.apply 0 1
    obtain ⟨w, hw⟩ := exists_quadratic_eq_zero (b := 2 * (M 0 1 : ℂ)) (c := (M 0 0 : ℂ)) hc
      (IsAlgClosed.exists_eq_mul_self _)
    have him : w.im ≠ 0 := fun h => by
      rw [← show (w.re : ℂ) = w from Complex.ext rfl h.symm] at hw
      norm_cast at hw
      have := hM.dotProduct_mulVec_pos (x := ![1, w.re]) (by simp)
      simp [mulVec, dotProduct, Fin.sum_univ_two, hs] at this
      linarith
    -- (1, w) is a common eigenvector
    have hv : ∀ g, ((ρ g).1 1 0 : ℂ) + (ρ g).1 1 1 * w = w * ((ρ g).1 0 0 + (ρ g).1 0 1 * w) := by
      intro g
      have h : (ρ g).1.adjugateᵀ * M = M * (ρ g).1 := by
        have : (ρ g).1ᵀ * M * (ρ g).1 = M := by
          simp only [M, Matrix.mul_sum, Matrix.sum_mul]
          exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => by simp [Matrix.mul_assoc]
        conv_lhs => rw [← this]
        simp [← Matrix.mul_assoc, ← transpose_mul, mul_adjugate]
      rw [adjugate_fin_two] at h
      have h1 := congrFun₂ h 0 1
      have h2 := congrFun₂ h 1 1
      simp [mul_apply, Fin.sum_univ_two, hs, ← Complex.ofReal_inj] at h1 h2
      apply mul_left_cancel₀ hc
      linear_combination -h1 - w * h2 - (ρ g).1 0 1 * hw
    let χ : H →* ℂ :=
      { toFun := fun g => (ρ g).1 0 0 + (ρ g).1 0 1 * w
        map_one' := by simp
        map_mul' := fun g h => by
          simp [mul_apply, Fin.sum_univ_two]
          linear_combination ((ρ g).1 0 1 : ℂ) * hv h }
    have hχ : Function.Injective χ := (injective_iff_map_eq_one χ).2 fun g h => by
      replace h : ((ρ g).1 0 0 : ℂ) + (ρ g).1 0 1 * w = 1 := h
      have h2 := hv g
      rw [h, mul_one] at h2
      simp [Complex.ext_iff, him] at h h2
      obtain ⟨⟨h, h0⟩, h2, h3⟩ := And.intro h h2
      refine hρ (Subtype.ext ?_)
      rw [map_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all
    have := isCyclic_of_injective_ringHom χ hχ
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have e : χ g + χ g⁻¹ = (ρ g).1.trace := by
      simp [χ, adjugate_fin_two, trace_fin_two]
      ring
    exact Or.inr <| Or.inr ⟨g.1.1.trace, χ g,
      IsPrimitiveRoot.iff_orderOf.2 (by rw [orderOf_injective χ hχ, hg, hH]),
      by rw [← map_inv, e]; exact congrArg _ (AddMonoidHom.map_trace f _).symm⟩
  · intro h
    by_cases h1 : m = 1
    · exact ⟨⊥, h1 ▸ Subgroup.card_bot⟩
    by_cases h2 : m = 2
    · refine ⟨Subgroup.zpowers (-1), ?_⟩
      rw [h2, Nat.card_zpowers]
      refine orderOf_eq_prime neg_one_sq fun e => ?_
      have := congrFun₂ (congrArg Subtype.val e) 0 0
      norm_num at this
    obtain ⟨t, ζ, hζ, ht⟩ := (h.resolve_left h1).resolve_left h2
    have ht' : (f t : ℂ) = ζ + ζ⁻¹ := ht.symm
    have hz := hζ.ne_zero hm.ne'
    have hd : ζ ≠ ζ⁻¹ := fun e => by
      have := Nat.le_of_dvd two_pos <| hζ.dvd_of_pow_eq_one 2 <|
        (sq ζ).trans <| (mul_eq_one_iff_eq_inv₀ hz).2 e
      omega
    let A : SpecialLinearGroup (Fin 2) (𝓞 K) := ⟨!![0, -1; 1, t], by simp⟩
    let φ := SpecialLinearGroup.coeMonoidHom.comp
      (SpecialLinearGroup.map (n := Fin 2) (Complex.ofRealHom.comp f))
    have hφ : Function.Injective φ := fun x y e =>
      Subtype.ext <| Matrix.map_injective (Complex.ofReal_injective.comp hf) e
    have hC : φ A = !![0, -1; 1, ζ + ζ⁻¹] := by
      change !![0, -1; 1, t].map (Complex.ofRealHom.comp f) = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ht']
    refine ⟨Subgroup.zpowers A, ?_⟩
    rw [Nat.card_zpowers, hζ.eq_orderOf, ← orderOf_injective φ hφ, hC]
    refine orderOf_eq_orderOf_iff.2 fun n => ?_
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -ζ, -ζ⁻¹]
    have hP : IsUnit P := (isUnit_iff_isUnit_det _).2 <| isUnit_iff_ne_zero.2 fun e => hd <| by
      rw [det_fin_two_of] at e
      linear_combination e
    have hS : SemiconjBy P (diagonal ![ζ, ζ⁻¹]) !![0, -1; 1, ζ + ζ⁻¹] := by
      change P * _ = _ * P
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    rw [← hP.mul_left_inj, ← (hS.pow_right n).eq, one_mul, hP.mul_eq_left, diagonal_pow,
      ← diagonal_one, diagonal_eq_diagonal_iff]
    simp [Fin.forall_fin_two]
