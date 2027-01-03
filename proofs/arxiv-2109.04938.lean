import OMAStatements.S_arxiv_2109_04938
open OMA.S_arxiv_2109_04938

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ h
  have neg (x : K) : e (residueAut n K (-1) x) = star (e x) := by
    let ζ := IsCyclotomicExtension.zeta n.succ ℚ K
    have hz := IsCyclotomicExtension.zeta_spec n.succ ℚ K
    let p := hz.powerBasis ℚ
    have he : e.comp (residueAut n K (-1)).toAlgHom = (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp e := by
      apply p.algHom_ext
      change e (residueAut n K (-1) ζ) = star (e ζ)
      unfold residueAut; rw [IsCyclotomicExtension.autEquivPow_symm_apply]
      change e ((p.equivOfMinpoly _ _) p.gen) = _; rw [PowerBasis.equivOfMinpoly_gen]; simp [IsPrimitiveRoot.powerBasis_gen]
      let z := e ζ; change z ^ n = (starRingEnd ℂ) z
      have hp : z ^ n.succ = 1 := by change e ζ ^ n.succ = 1; rw [← map_pow, hz.pow_eq_one, map_one]
      have hn : Complex.normSq z ^ n.succ = 1 := by rw [← map_pow, hp, map_one]
      have hs : Complex.normSq z = 1 := le_antisymm
        (by by_contra! hh; exact (one_lt_pow₀ hh n.succ_ne_zero).ne' hn)
        (by by_contra! hh; exact (pow_lt_one₀ (Complex.normSq_nonneg z) hh n.succ_ne_zero).ne hn)
      apply mul_left_cancel₀ (show z ≠ 0 by intro hh; simp [hh] at hp)
      rw [← pow_succ', hp, Complex.mul_conj, hs]; norm_num
    exact DFunLike.congr_fun he x
  simp only [definingResidues, Set.mem_setOf_eq]
  refine ⟨forall_congr' fun g => ?_, fun hm u hu g => by rw [← neg_one_mul u, map_mul, AlgEquiv.mul_apply, hu, hm],
    fun hc => by simpa using hc 1 fun _ => by simp⟩
  rw [← e.injective.eq_iff]; change _ ↔ e (residueAut n K (-1) (χ g)) = e (χ g)
  rw [neg, h, Complex.ext_iff]; simp [Complex.star_def]; constructor <;> intro ha <;> linarith
