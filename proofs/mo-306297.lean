import OMAStatements.S_mo_306297

open OMA.S_mo_306297 NumberField NumberField.hermiteTheorem NumberField.InfinitePlace
  Module Ideal UniqueFactorizationMonoid
open scoped nonZeroDivisors Real NNReal

theorem OMA.solution : type_of% @OMA.S_mo_306297.main := by
  classical
  intro L _ _ S _ p n D _ hlow hhigh
  by_contra! hD
  have hD' : |discr L| ≤ (D : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hD
  let divs (J : Ideal (𝓞 L)) : Finset (Ideal (𝓞 L)) :=
    (normalizedFactors J).powerset.toFinset.image Multiset.prod
  let B := max 1 ⌈(boundOfDiscBdd D : ℝ)⌉₊
  let r := rankOfDiscrBdd D
  have hB : 1 ≤ B := le_max_left ..
  have hr : finrank ℤ (𝓞 L) ≤ r := RingOfIntegers.rank L ▸ rank_le_rankOfDiscrBdd hD'
  let T : Finset (Ideal (𝓞 L)) := (Finset.Icc 1 B).biUnion fun m => divs (span {(m : 𝓞 L)})
  have hT : T.card ≤ B * B ^ r := by
    simpa [T] using Finset.card_biUnion_le_card_mul (Finset.Icc 1 B)
      (fun m => divs (span {(m : 𝓞 L)})) (B ^ r) fun m hm => by
        obtain ⟨hm1, hmB⟩ := Finset.mem_Icc.1 hm
        have hn : (span {(m : 𝓞 L)} : Ideal (𝓞 L)) ≠ 0 := by
          simpa [Submodule.zero_eq_bot, span_singleton_eq_bot] using show m ≠ 0 by omega
        calc (divs (span {(m : 𝓞 L)})).card
            ≤ (normalizedFactors _).powerset.toFinset.card := Finset.card_image_le
          _ ≤ (normalizedFactors _).powerset.card := Multiset.toFinset_card_le _
          _ = 2 ^ ((normalizedFactors _).map absNorm).card := by rw [Multiset.card_powerset, Multiset.card_map]
          _ ≤ ((normalizedFactors _).map absNorm).prod := Multiset.pow_card_le_prod fun k hk => by
              obtain ⟨P, hp, rfl⟩ := Multiset.mem_map.1 hk
              have hP := irreducible_of_normalized_factor P hp
              have : absNorm P ≠ 0 := fun h => hP.ne_zero (absNorm_eq_zero_iff.1 h)
              have : absNorm P ≠ 1 := fun h => hP.not_isUnit (Ideal.isUnit_iff.2 (absNorm_eq_one_iff.1 h))
              omega
          _ = absNorm (span {(m : 𝓞 L)}) := by rw [← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self hn]
          _ = m ^ finrank ℤ (𝓞 L) := absNorm_span_natCast _
          _ ≤ B ^ r := by gcongr
  have hmink : (4 / π) ^ nrComplexPlaces L * ((Nat.factorial (finrank ℚ L) : ℝ) /
      (finrank ℚ L : ℝ) ^ (finrank ℚ L) * √|(discr L : ℝ)|) ≤ boundOfDiscBdd D := by
    have hc : nrComplexPlaces L ≤ finrank ℚ L := by have := card_add_two_mul_card_eq_rank L; omega
    have hp : (4 / π : ℝ) ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
    have hdiv : (Nat.factorial (finrank ℚ L) : ℝ) / (finrank ℚ L : ℝ) ^ (finrank ℚ L) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le_pow _) (by positivity)
    have hpow : (4 / π : ℝ) ^ nrComplexPlaces L ≤ 2 ^ r :=
      (pow_le_pow_left₀ (by positivity) hp _).trans (pow_le_pow_right₀ (by norm_num) (hc.trans (rank_le_rankOfDiscrBdd hD')))
    calc _ ≤ 2 ^ r * (1 * √D) := by gcongr; exact_mod_cast hD'
      _ ≤ _ := by simp [boundOfDiscBdd, r]; linarith
  have ex (C : ClassGroup (𝓞 L)) : ∃ I : (Ideal (𝓞 L))⁰, ClassGroup.mk0 I = C ∧ (I : Ideal (𝓞 L)) ∈ T := by
    obtain ⟨I, hI, hnorm⟩ := exists_ideal_in_class_of_norm_le C
    let m := absNorm (I : Ideal (𝓞 L))
    have hm1 : 1 ≤ m := absNorm_pos_of_nonZeroDivisors I
    have hmB : m ≤ B := (Nat.cast_le (α := ℝ)).1 <|
      hnorm.trans <| hmink.trans <| (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(boundOfDiscBdd D : ℝ)⌉₊)
    have hn : (span {(m : 𝓞 L)} : Ideal (𝓞 L)) ≠ 0 := by
      simpa [Submodule.zero_eq_bot, span_singleton_eq_bot] using show m ≠ 0 by omega
    refine ⟨I, hI, Finset.mem_biUnion.2 ⟨m, Finset.mem_Icc.2 ⟨hm1, hmB⟩, Finset.mem_image.2
      ⟨normalizedFactors (I : Ideal (𝓞 L)), Multiset.mem_toFinset.2 <| Multiset.mem_powerset.2 <|
        (dvd_iff_normalizedFactors_le_normalizedFactors (nonZeroDivisors.coe_ne_zero I) hn).1
          (Ideal.dvd_iff_le.2 (span_singleton_absNorm_le _)),
        Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)⟩⟩⟩
  choose f hf hmem using ex
  have hc : Nat.card (ClassGroup (𝓞 L)) ≤ classBound D := calc
    _ ≤ Nat.card T := Nat.card_le_card_of_injective (fun C => (⟨f C, hmem C⟩ : T))
        fun a b h => by rw [← hf a, ← hf b]; exact congrArg ClassGroup.mk0 (Subtype.ext (congrArg (Subtype.val : T → _) h))
    _ = T.card := Nat.card_eq_finsetCard T
    _ ≤ B * B ^ r := hT
    _ = classBound D := by simp [classBound, B, r, pow_succ, mul_comm]
  have hq := Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective (s := (powMonoidHom (α := SClass L S) p).range))
  have hs := Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective (s := removedClasses L S))
  exact (not_lt_of_ge (hlow.trans (hq.trans (hs.trans hc)))) hhigh
