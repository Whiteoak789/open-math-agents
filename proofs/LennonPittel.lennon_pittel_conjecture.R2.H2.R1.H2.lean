import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1

-- Second-moment upper bound for uniform random stable matchings (Lennon-Pittel 2009):
-- E[S_n^2] <= K * ((n + 2) * log (n + 2))^2.

section

open MeasureTheory ProbabilityTheory Set StableMarriage
open scoped BigOperators ENNReal Topology

namespace LennonPittelSecondMoment

-- Section 1: Continuous i.i.d. Uniform[0, 1] score model coupled to StableMarriage.uniformProfile

theorem ae_injective_iid (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), Function.Injective (x : Fin n → ℝ) := by
  let law : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) law :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ ↦ hij
  have hi : Measurable (fun x : Fin n → ℝ ↦ x i) := measurable_pi_apply i
  have hj : Measurable (fun x : Fin n → ℝ ↦ x j) := measurable_pi_apply j
  have hpair : law.map (fun x ↦ (x i, x j)) = μ.prod μ :=
    ((indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).1
      (hind.indepFun hij)).trans
        (congrArg₂ Measure.prod (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
          (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq)
  let diagonal : Set (ℝ × ℝ) := {z | z.1 = z.2}
  have hd : MeasurableSet diagonal := measurableSet_eq_fun measurable_fst measurable_snd
  have hnull : (μ.prod μ) diagonal = 0 := by
    rw [Measure.prod_apply hd]
    have hsection (u : ℝ) : Prod.mk u ⁻¹' diagonal = {u} := Set.ext fun _ ↦ eq_comm
    simp [hsection]
  have hpull : law {x | x i = x j} = 0 := by
    rw [← hpair, Measure.map_apply (hi.prodMk hj) hd] at hnull
    exact hnull
  exact ae_iff.2 (by simpa [hij] using hpull)

private theorem perm_eq_of_lt_iff {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (h : ∀ i j, p i < p j ↔ q i < q j) : p = q := by
  let f := fun i ↦ q (p.symm i)
  have hf : StrictMono f := fun i j hij ↦ (h (p.symm i) (p.symm j)).1 (by simpa using hij)
  exact Equiv.ext fun i ↦ by
    simpa [f] using (hf.id_le (p i)).antisymm (hf.le_id (p i))

theorem measurePreserving_rank_of_iid (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {r : (Fin n → ℝ) → Equiv.Perm (Fin n)} (hr : Measurable r)
    (hcmp : ∀ x, Function.Injective x → ∀ i j, r x i < r x j ↔ x i < x j) :
    MeasurePreserving r (Measure.pi fun _ : Fin n ↦ μ)
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure := by
  let law : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let ν : Measure (Equiv.Perm (Fin n)) := law.map r
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hr.aemeasurable
  have hequal (p q : Equiv.Perm (Fin n)) : ν {p} = ν {q} := by
    let e : Equiv.Perm (Fin n) := q.trans p.symm
    let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm
    have hm : MeasurePreserving reindex law law :=
      measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) e.symm
    have he (x : Fin n → ℝ) (i : Fin n) : reindex x i = x (e i) := by
      simp [reindex, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hcongr : r ⁻¹' ({p} : Set (Equiv.Perm (Fin n))) =ᶠ[ae law] reindex ⁻¹' (r ⁻¹' {q}) :=
      (ae_injective_iid μ n).mono fun x hx ↦ by
        have hre : r (reindex x) = e.trans (r x) := perm_eq_of_lt_iff fun i j ↦
          (hcmp (reindex x) (by
            simpa only [Function.Injective, Function.comp_apply, he] using
              hx.comp e.injective) i j).trans
            (by simpa only [he, Equiv.trans_apply] using (hcmp x hx (e i) (e j)).symm)
        apply propext
        change (r x = p) ↔ r (reindex x) = q
        rw [hre]
        constructor
        · rintro rfl
          simp [e, Equiv.trans_assoc]
        · intro h
          apply Equiv.ext
          intro i
          have hi := DFunLike.congr_fun h (e.symm i)
          simpa [e] using hi
    change law.map r {p} = law.map r {q}
    rw [Measure.map_apply hr (measurableSet_singleton p),
      Measure.map_apply hr (measurableSet_singleton q)]
    exact (measure_congr hcongr).trans
      (hm.measure_preimage (hr (measurableSet_singleton q)).nullMeasurableSet)
  refine ⟨hr, Measure.ext_of_singleton fun p ↦ ?_⟩
  have hsum : ν {p} * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) = 1 := by
    calc
      _ = ∑' q : Equiv.Perm (Fin n), ν {q} := by
        rw [tsum_fintype, Finset.sum_congr rfl (fun q _ ↦ hequal q p), Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ = 1 := by simpa only [Measure.toPMF_apply] using ν.toPMF.tsum_coe
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

private noncomputable def scoreImage {n : ℕ} (x : Fin n → ℝ) : Finset ℝ :=
  Finset.univ.image x

private theorem card_scoreImage {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    (scoreImage x).card = n := by
  rw [scoreImage, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]

private noncomputable def scoreEquiv {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    Fin n ≃ (scoreImage x : Set ℝ) :=
  Equiv.ofBijective (fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hx (congrArg Subtype.val h), fun y ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (show y.val ∈ Finset.univ.image x from y.property)
      ⟨i, Subtype.ext hi⟩⟩

noncomputable def rankPermutation {n : ℕ} (x : Fin n → ℝ) : Equiv.Perm (Fin n) := by
  classical
  exact if h : Function.Injective x then
    (scoreEquiv x h).trans ((scoreImage x).orderIsoOfFin (card_scoreImage h)).symm.toEquiv
  else Equiv.refl _

theorem rankPermutation_lt_iff {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (i j : Fin n) :
    rankPermutation x i < rankPermutation x j ↔ x i < x j := by
  classical
  unfold rankPermutation
  rw [dif_pos hx]
  exact ((scoreImage x).orderIsoOfFin (card_scoreImage hx)).symm.lt_iff_lt
    (x := scoreEquiv x hx i) (y := scoreEquiv x hx j)

private def rankChamber {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | ∀ i j, p i < p j → x i < x j}

private theorem measurableSet_rankChamber {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet (rankChamber p) := by
  unfold rankChamber
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : p i < p j
  · simpa only [h, true_implies] using
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j) :
        MeasurableSet {x : Fin n → ℝ | x i < x j})
  · simp [h]

private theorem measurableSet_injective_row (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | Function.Injective x} := by
  unfold Function.Injective
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · exact ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j) :
      MeasurableSet {x : Fin n → ℝ | x i = x j}).compl).congr (by ext x; simp [h])

private theorem rankPermutation_eq_iff {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (p : Equiv.Perm (Fin n)) : rankPermutation x = p ↔ x ∈ rankChamber p := by
  constructor
  · rintro rfl i j hij
    exact (rankPermutation_lt_iff hx i j).mp hij
  · intro hp
    have hmono : StrictMono (rankPermutation x ∘ p.symm) := fun i j hij ↦
      (rankPermutation_lt_iff hx (p.symm i) (p.symm j)).mpr <|
        hp (p.symm i) (p.symm j) (by simpa using hij)
    apply Equiv.ext
    intro i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] using
      le_antisymm (hmono.le_id (p i)) (hmono.id_le (p i))

theorem measurable_rankPermutation (n : ℕ) :
    @Measurable (Fin n → ℝ) (Equiv.Perm (Fin n)) inferInstance ⊤ rankPermutation := by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  apply measurable_to_countable'
  intro p
  have hpre : rankPermutation ⁻¹' {p} =
      ({x : Fin n → ℝ | Function.Injective x} ∩ rankChamber p) ∪
        ({x : Fin n → ℝ | Function.Injective x}ᶜ ∩ {x : Fin n → ℝ | Equiv.refl (Fin n) = p}) := by
    ext x
    by_cases hx : Function.Injective x
    · simpa only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_compl_iff, hx, not_true_eq_false, true_and, false_and, or_false] using
          rankPermutation_eq_iff hx p
    · simp [rankPermutation, hx]
  rw [hpre]
  exact ((measurableSet_injective_row n).inter (measurableSet_rankChamber p)).union
    ((measurableSet_injective_row n).compl.inter (MeasurableSet.const _))

abbrev ScoreProfile (n : ℕ) := (Fin n ⊕ Fin n) → Fin n → ℝ

noncomputable def profileOfScores {n : ℕ} (x : ScoreProfile n) : Profile n :=
  ⟨fun m ↦ rankPermutation (x (.inl m)), fun w ↦ rankPermutation (x (.inr w))⟩

def IsScoreBlockingPair {n : ℕ} (x : ScoreProfile n) (μ : Matching n) (m w : Fin n) : Prop :=
  μ m ≠ w ∧ x (.inl m) w < x (.inl m) (μ m) ∧ x (.inr w) m < x (.inr w) (μ.symm w)

def IsScoreStable {n : ℕ} (x : ScoreProfile n) (μ : Matching n) : Prop :=
  ∀ m w, ¬ IsScoreBlockingPair x μ m w

theorem isBlockingPair_profileOfScores_iff {n : ℕ} {x : ScoreProfile n}
    (hx : ∀ r, Function.Injective (x r)) (μ : Matching n) (m w : Fin n) :
    IsBlockingPair (profileOfScores x) μ m w ↔ IsScoreBlockingPair x μ m w := by
  simp only [IsBlockingPair, profileOfScores, IsScoreBlockingPair,
    rankPermutation_lt_iff (hx (.inl m)), rankPermutation_lt_iff (hx (.inr w))]

theorem isStable_profileOfScores_iff {n : ℕ} {x : ScoreProfile n}
    (hx : ∀ r, Function.Injective (x r)) (μ : Matching n) :
    IsStable (profileOfScores x) μ ↔ IsScoreStable x μ := by
  unfold StableMarriage.IsStable IsScoreStable
  exact forall₂_congr fun m w ↦ not_congr (isBlockingPair_profileOfScores_iff hx μ m w)

theorem measurableSet_isScoreStable {n : ℕ} (μ : Matching n) :
    MeasurableSet {x : ScoreProfile n | IsScoreStable x μ} := by
  have hcell (r : Fin n ⊕ Fin n) (a : Fin n) : Measurable (fun x : ScoreProfile n ↦ x r a) :=
    (measurable_pi_apply a).comp (measurable_pi_apply r)
  unfold IsScoreStable
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun m ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun w ↦ ?_
  by_cases h : μ m = w
  · simp [IsScoreBlockingPair, h]
  · exact ((measurableSet_lt (hcell (.inl m) w) (hcell (.inl m) (μ m))).inter
      (measurableSet_lt (hcell (.inr w) m) (hcell (.inr w) (μ.symm w)))).compl.congr
        (Set.ext fun x ↦ by simp [IsScoreBlockingPair, h])

noncomputable def unitScoreLaw : Measure ℝ :=
  volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitScoreLaw :=
  ⟨by simp [unitScoreLaw, Real.volume_Icc]⟩

instance : NullSingletonClass unitScoreLaw :=
  Measure.restrict.instNullSingletonClass _

private def rankRowsEquiv (n : ℕ) :
    ((Fin n ⊕ Fin n) → Equiv.Perm (Fin n)) ≃ Profile n where
  toFun p := ⟨p ∘ Sum.inl, p ∘ Sum.inr⟩
  invFun p := Sum.elim p.manRank p.womanRank
  left_inv _ := funext fun i ↦ Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl) i
  right_inv := fun ⟨_, _⟩ ↦ rfl

private theorem measurePreserving_rankRowsEquiv (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))] :
    MeasurePreserving (rankRowsEquiv n)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure)
      (uniformProfile n).toMeasure := by
  have hdisc : DiscreteMeasurableSpace (Profile n) := ⟨fun _ ↦ trivial⟩
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun p ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton p)]
  rw [show (rankRowsEquiv n) ⁻¹' {p} = {(rankRowsEquiv n).symm p} by
    ext x
    simp [← Equiv.eq_symm_apply]]
  rw [uniformProfile, PMF.toMeasure_apply_singleton _ p (measurableSet_singleton _)]
  have hpi : (Measure.pi fun _ : Fin n ⊕ Fin n ↦
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure) {(rankRowsEquiv n).symm p} =
      ∏ r : Fin n ⊕ Fin n,
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure {((rankRowsEquiv n).symm p) r} := by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
  rw [hpi]
  have hrow : ∀ r : Fin n ⊕ Fin n,
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure {((rankRowsEquiv n).symm p) r} =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by
    intro r
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]
  simp_rw [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_sum]
  rw [PMF.uniformOfFintype_apply, ← ENNReal.inv_pow, ← Fintype.card_congr (rankRowsEquiv n)]
  simp [Fintype.card_pi, Fintype.card_sum, pow_add]

noncomputable def continuousScoreLaw (n : ℕ) : Measure (ScoreProfile n) :=
  Measure.pi fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ unitScoreLaw

instance (n : ℕ) : IsProbabilityMeasure (continuousScoreLaw n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ⊕ Fin n ↦
    Measure.pi fun _ : Fin n ↦ unitScoreLaw))

theorem ae_injective_rows (n : ℕ) :
    ∀ᵐ x ∂continuousScoreLaw n, ∀ r, Function.Injective (x r) :=
  ae_all_iff.2 fun _ ↦ Measure.tendsto_eval_ae_ae.eventually (ae_injective_iid unitScoreLaw n)

theorem ae_scores_mem_Icc (n : ℕ) :
    ∀ᵐ x ∂continuousScoreLaw n, ∀ r j, x r j ∈ Icc (0 : ℝ) 1 := by
  refine ae_all_iff.2 fun r ↦ ae_all_iff.2 fun j ↦ ?_
  have hr := measurePreserving_eval (fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ unitScoreLaw) r
  have hj := measurePreserving_eval (fun _ : Fin n ↦ unitScoreLaw) j
  exact (hj.comp hr).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

theorem measurePreserving_profileOfScores (n : ℕ) :
    MeasurePreserving (@profileOfScores n) (continuousScoreLaw n)
      (uniformProfile n).toMeasure := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  exact (measurePreserving_rankRowsEquiv n).comp
    (measurePreserving_pi _ _ fun _ ↦
      measurePreserving_rank_of_iid unitScoreLaw (measurable_rankPermutation n)
        (fun _ hx ↦ rankPermutation_lt_iff hx))

-- Section 2: Second-moment identity, relabeling symmetry, and men-women symmetry

theorem secondMoment_eq_sum_pairs (n : ℕ) :
    ENNReal.ofReal (∫ p, (numStableMatchings p : ℝ) ^ 2 ∂(uniformProfile n).toMeasure) =
      ∑ μ : Matching n, ∑ ν : Matching n,
        continuousScoreLaw n {x | IsScoreStable x μ ∧ IsScoreStable x ν} := by
  classical
  have hdisc : DiscreteMeasurableSpace (Profile n) := ⟨fun _ ↦ trivial⟩
  have hint : Integrable (fun p : Profile n ↦ (numStableMatchings p : ℝ) ^ 2)
      (uniformProfile n).toMeasure :=
    memLp_one_iff_integrable.mp MemLp.of_discrete
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hmp := measurePreserving_profileOfScores n
  have hmeas_num : Measurable (fun p : Profile n ↦ ENNReal.ofReal ((numStableMatchings p : ℝ) ^ 2)) :=
    measurable_of_countable _
  rw [← hmp.lintegral_comp hmeas_num]
  have hfn : ∀ᵐ x ∂continuousScoreLaw n,
      ENNReal.ofReal ((numStableMatchings (profileOfScores x) : ℝ) ^ 2) =
        ∑ μ : Matching n, ∑ ν : Matching n,
          ({x : ScoreProfile n | IsScoreStable x μ ∧ IsScoreStable x ν}).indicator 1 x := by
    filter_upwards [ae_injective_rows n] with x hx
    have hcard : (numStableMatchings (profileOfScores x) : ℝ≥0∞) =
        ∑ μ : Matching n, ({x : ScoreProfile n | IsScoreStable x μ}).indicator 1 x := by
      unfold numStableMatchings
      rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [isStable_profileOfScores_iff hx μ]
      by_cases h : IsScoreStable x μ <;> simp [h]
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, sq, hcard,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases h1 : IsScoreStable x μ <;> by_cases h2 : IsScoreStable x ν <;> simp [h1, h2]
  rw [lintegral_congr_ae hfn]
  have hmeas_and (μ ν : Matching n) : MeasurableSet {x : ScoreProfile n | IsScoreStable x μ ∧ IsScoreStable x ν} :=
    (measurableSet_isScoreStable μ).inter (measurableSet_isScoreStable ν)
  have hmeas_ind (μ ν : Matching n) :
      Measurable (({x : ScoreProfile n | IsScoreStable x μ ∧ IsScoreStable x ν}).indicator (1 : ScoreProfile n → ℝ≥0∞)) :=
    measurable_const.indicator (hmeas_and μ ν)
  rw [lintegral_finsetSum _ fun μ _ ↦ Finset.measurable_sum _ fun ν _ ↦ hmeas_ind μ ν]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [lintegral_finsetSum _ fun ν _ ↦ hmeas_ind μ ν]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [lintegral_indicator_one (hmeas_and μ ν)]

def relabelWomen {n : ℕ} (μ : Matching n) : ScoreProfile n ≃ᵐ ScoreProfile n where
  toFun x r := match r with
    | .inl m => fun w ↦ x (.inl m) (μ w)
    | .inr w => x (.inr (μ w))
  invFun x r := match r with
    | .inl m => fun w ↦ x (.inl m) (μ.symm w)
    | .inr w => x (.inr (μ.symm w))
  left_inv x := by
    funext r j
    cases r <;> simp
  right_inv x := by
    funext r j
    cases r <;> simp
  measurable_toFun := by
    refine measurable_pi_lambda _ fun r ↦ ?_
    cases r with
    | inl m =>
      refine measurable_pi_lambda _ fun w ↦
        (measurable_pi_apply (μ w)).comp (measurable_pi_apply (Sum.inl m : Fin n ⊕ Fin n))
    | inr w => exact measurable_pi_apply (Sum.inr (μ w) : Fin n ⊕ Fin n)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun r ↦ ?_
    cases r with
    | inl m =>
      refine measurable_pi_lambda _ fun w ↦
        (measurable_pi_apply (μ.symm w)).comp (measurable_pi_apply (Sum.inl m : Fin n ⊕ Fin n))
    | inr w => exact measurable_pi_apply (Sum.inr (μ.symm w) : Fin n ⊕ Fin n)

theorem measurePreserving_relabelWomen {n : ℕ} (μ : Matching n) :
    MeasurePreserving (relabelWomen μ) (continuousScoreLaw n) (continuousScoreLaw n) := by
  let eSum : (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) := Equiv.sumCongr (Equiv.refl _) μ
  let step1 : ScoreProfile n ≃ᵐ ScoreProfile n :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ Fin n → ℝ) eSum.symm
  let rowEquiv (r : Fin n ⊕ Fin n) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    match r with
    | .inl _ => MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) μ.symm
    | .inr _ => MeasurableEquiv.refl _
  let step2 : ScoreProfile n ≃ᵐ ScoreProfile n := MeasurableEquiv.piCongrRight rowEquiv
  have hmp1 : MeasurePreserving step1 (continuousScoreLaw n) (continuousScoreLaw n) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ unitScoreLaw) eSum.symm
  have hmp2 : MeasurePreserving step2 (continuousScoreLaw n) (continuousScoreLaw n) := by
    refine measurePreserving_pi _ _ fun r ↦ ?_
    cases r with
    | inl _ => exact measurePreserving_piCongrLeft (fun _ : Fin n ↦ unitScoreLaw) μ.symm
    | inr _ => exact MeasurePreserving.id _
  have hcomp : (relabelWomen μ : ScoreProfile n → ScoreProfile n) = step2 ∘ step1 := by
    funext x r j
    cases r with
    | inl m =>
      change x (Sum.inl m) (μ j) =
        (rowEquiv (Sum.inl m)) ((Equiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ Fin n → ℝ) eSum.symm x) (Sum.inl m)) j
      simp [rowEquiv, eSum, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    | inr w =>
      change x (Sum.inr (μ w)) j =
        (rowEquiv (Sum.inr w)) ((Equiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ Fin n → ℝ) eSum.symm x) (Sum.inr w)) j
      simp [rowEquiv, eSum, Equiv.piCongrLeft_apply_eq_cast]
  rw [hcomp]
  exact hmp2.comp hmp1

theorem isScoreStable_relabelWomen {n : ℕ} (μ ν : Matching n) (x : ScoreProfile n) :
    IsScoreStable (relabelWomen μ x) (ν.trans μ.symm) ↔ IsScoreStable x ν := by
  constructor
  · intro h m w hblk
    refine h m (μ.symm w) ?_
    rcases hblk with ⟨hne, hm, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      apply hne
      have := congrArg μ heq
      simpa using this
    · simpa [relabelWomen] using hm
    · simpa [relabelWomen] using hw
  · intro h m w' hblk
    refine h m (μ w') ?_
    rcases hblk with ⟨hne, hm, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      apply hne
      simp [heq]
    · simpa [relabelWomen] using hm
    · simpa [relabelWomen] using hw

theorem secondMoment_eq_factorial_mul_sum (n : ℕ) :
    ENNReal.ofReal (∫ p, (numStableMatchings p : ℝ) ^ 2 ∂(uniformProfile n).toMeasure) =
      (n.factorial : ℝ≥0∞) * ∑ π : Matching n,
        continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} := by
  rw [secondMoment_eq_sum_pairs]
  have hinner (μ : Matching n) :
      (∑ ν : Matching n, continuousScoreLaw n {x | IsScoreStable x μ ∧ IsScoreStable x ν}) =
        ∑ π : Matching n, continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} := by
    let e : Matching n ≃ Matching n := Equiv.permCongr (Equiv.refl _) |>.trans (Equiv.mulRight μ.symm)
    have hterm (ν : Matching n) :
        continuousScoreLaw n {x | IsScoreStable x μ ∧ IsScoreStable x ν} =
          continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x (ν.trans μ.symm)} := by
      have hset : {x : ScoreProfile n | IsScoreStable x μ ∧ IsScoreStable x ν} =
          (relabelWomen μ) ⁻¹' {x : ScoreProfile n | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x (ν.trans μ.symm)} := by
        ext x
        simp only [mem_preimage, mem_ofPred_eq]
        have h1 : IsScoreStable (relabelWomen μ x) (Equiv.refl _) ↔ IsScoreStable x μ := by
          simpa using isScoreStable_relabelWomen μ μ x
        rw [h1, isScoreStable_relabelWomen μ ν x]
      rw [hset]
      exact (measurePreserving_relabelWomen μ).measure_preimage
        ((measurableSet_isScoreStable (Equiv.refl _)).inter
          (measurableSet_isScoreStable (ν.trans μ.symm))).nullMeasurableSet
    simp_rw [hterm]
    refine Fintype.sum_equiv (Equiv.mk (fun ν : Matching n ↦ ν.trans μ.symm)
      (fun π : Matching n ↦ π.trans μ)
      (fun ν ↦ by ext i; simp) (fun π ↦ by ext i; simp)) _ _ (fun _ ↦ rfl)
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

def swapProfile {n : ℕ} : ScoreProfile n ≃ᵐ ScoreProfile n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ Fin n → ℝ) (Equiv.sumComm (Fin n) (Fin n))

theorem measurePreserving_swapProfile (n : ℕ) :
    MeasurePreserving (@swapProfile n) (continuousScoreLaw n) (continuousScoreLaw n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ unitScoreLaw)
    (Equiv.sumComm (Fin n) (Fin n))

theorem isScoreStable_swapProfile {n : ℕ} (μ : Matching n) (x : ScoreProfile n) :
    IsScoreStable (swapProfile x) μ ↔ IsScoreStable x μ.symm := by
  have hsw1 (i j : Fin n) : swapProfile x (.inl i) j = x (.inr i) j := by
    simp [swapProfile, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hsw2 (j i : Fin n) : swapProfile x (.inr j) i = x (.inl j) i := by
    simp [swapProfile, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  constructor
  · intro h m w ⟨hne, hm, hw⟩
    refine h w m ⟨?_, ?_, ?_⟩
    · intro heq
      apply hne
      have := congrArg μ.symm heq
      simpa using this.symm
    · simpa [hsw1] using hw
    · simpa [hsw2] using hm
  · intro h m w ⟨hne, hm, hw⟩
    refine h w m ⟨?_, ?_, ?_⟩
    · intro heq
      apply hne
      have := congrArg μ heq
      simpa using this.symm
    · simpa [hsw2] using hw
    · simpa [hsw1] using hm

def menMinSum {n : ℕ} (π : Matching n) (x : ScoreProfile n) : ℝ :=
  ∑ i : Fin n, min (x (.inl i) i) (x (.inl i) (π i))

def womenMinSum {n : ℕ} (π : Matching n) (x : ScoreProfile n) : ℝ :=
  ∑ j : Fin n, min (x (.inr j) j) (x (.inr j) (π.symm j))

theorem measurable_menMinSum {n : ℕ} (π : Matching n) : Measurable (menMinSum π) :=
  Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp (measurable_pi_apply (Sum.inl i : Fin n ⊕ Fin n))).min
      ((measurable_pi_apply (π i)).comp (measurable_pi_apply (Sum.inl i : Fin n ⊕ Fin n)))

theorem measurable_womenMinSum {n : ℕ} (π : Matching n) : Measurable (womenMinSum π) :=
  Finset.measurable_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp (measurable_pi_apply (Sum.inr j : Fin n ⊕ Fin n))).min
      ((measurable_pi_apply (π.symm j)).comp (measurable_pi_apply (Sum.inr j : Fin n ⊕ Fin n)))

theorem womenMinSum_swapProfile {n : ℕ} (π : Matching n) (x : ScoreProfile n) :
    womenMinSum π.symm (swapProfile x) = menMinSum π x := by
  unfold womenMinSum menMinSum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [swapProfile, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

theorem sum_regime_split (n : ℕ) :
    (∑ π : Matching n,
        continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π}) ≤
      (∑ π : Matching n,
        continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20}) +
      2 * ∑ π : Matching n,
        continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          (1 : ℝ) / 20 ≤ womenMinSum π x} := by
  have hsymm :
      (∑ π : Matching n,
        continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          (1 : ℝ) / 20 ≤ menMinSum π x}) =
      (∑ π : Matching n,
        continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          (1 : ℝ) / 20 ≤ womenMinSum π x}) := by
    refine Fintype.sum_equiv (Equiv.inv (Matching n)) _ _ fun π ↦ ?_
    have hset :
        {x : ScoreProfile n | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          (1 : ℝ) / 20 ≤ menMinSum π x} =
        swapProfile ⁻¹' {x : ScoreProfile n | IsScoreStable x (Equiv.refl _) ∧
          IsScoreStable x π.symm ∧ (1 : ℝ) / 20 ≤ womenMinSum π.symm x} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, womenMinSum_swapProfile]
      have h1 : IsScoreStable (swapProfile x) (Equiv.refl _) ↔ IsScoreStable x (Equiv.refl _) := by
        simpa using isScoreStable_swapProfile (Equiv.refl _) x
      have h2 : IsScoreStable (swapProfile x) π.symm ↔ IsScoreStable x π := by
        simpa using isScoreStable_swapProfile π.symm x
      rw [h1, h2]
    rw [hset]
    have hms : MeasurableSet {x : ScoreProfile n | IsScoreStable x (Equiv.refl _) ∧
        IsScoreStable x π.symm ∧ (1 : ℝ) / 20 ≤ womenMinSum π.symm x} :=
      (measurableSet_isScoreStable (Equiv.refl _)).inter
        ((measurableSet_isScoreStable π.symm).inter
          (measurableSet_le measurable_const (measurable_womenMinSum π.symm)))
    exact (measurePreserving_swapProfile n).measure_preimage hms.nullMeasurableSet
  have h2sum :
      2 * (∑ π : Matching n, continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          (1 : ℝ) / 20 ≤ womenMinSum π x}) =
      (∑ π : Matching n, continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          (1 : ℝ) / 20 ≤ womenMinSum π x}) +
      (∑ π : Matching n, continuousScoreLaw n {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          (1 : ℝ) / 20 ≤ menMinSum π x}) := by
    rw [two_mul, hsymm]
  rw [h2sum, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun π _ ↦ ?_
  have hsub :
      {x : ScoreProfile n | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ⊆
        ({x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20} ∪
        {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          (1 : ℝ) / 20 ≤ womenMinSum π x}) ∪
        {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          (1 : ℝ) / 20 ≤ menMinSum π x} := by
    intro x ⟨h1, h2⟩
    by_cases hm : menMinSum π x < (1 : ℝ) / 20
    · by_cases hw : womenMinSum π x < (1 : ℝ) / 20
      · exact Or.inl (Or.inl ⟨h1, h2, hm, hw⟩)
      · exact Or.inl (Or.inr ⟨h1, h2, le_of_not_gt hw⟩)
    · exact Or.inr ⟨h1, h2, le_of_not_gt hm⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

-- Section 3: Conway orientation partition and combinatorial counting

def IsCompatiblePartition {n : ℕ} (π : Matching n) (A B : Finset (Fin n)) : Prop :=
  Disjoint A B ∧ A.card ≠ 1 ∧ B.card ≠ 1 ∧
    (∀ i, i ∉ A ∪ B → π i = i) ∧
    (∀ i ∈ A, π i ∈ A ∧ π i ≠ i) ∧
    (∀ i ∈ B, π i ∈ B ∧ π i ≠ i)

theorem isCompatiblePartition_symm {n : ℕ} {π : Matching n} {A B : Finset (Fin n)}
    (h : IsCompatiblePartition π A B) :
    (∀ j ∈ A, π.symm j ∈ A ∧ π.symm j ≠ j) ∧
    (∀ j ∈ B, π.symm j ∈ B ∧ π.symm j ≠ j) ∧
    (∀ j, j ∉ A ∪ B → π.symm j = j) := by
  rcases h with ⟨hdisj, _, _, hF, hA, hB⟩
  have hAB : ∀ i, i ∈ A ↔ π i ∈ A := by
    intro i
    constructor
    · intro hi; exact (hA i hi).1
    · intro hpi
      by_contra hi
      by_cases hiB : i ∈ B
      · exact Finset.disjoint_left.mp hdisj hpi (hB i hiB).1
      · have hfix := hF i (by simp [hi, hiB])
        rw [hfix] at hpi
        exact hi hpi
  have hBB : ∀ i, i ∈ B ↔ π i ∈ B := by
    intro i
    constructor
    · intro hi; exact (hB i hi).1
    · intro hpi
      by_contra hi
      by_cases hiA : i ∈ A
      · exact Finset.disjoint_left.mp hdisj (hA i hiA).1 hpi
      · have hfix := hF i (by simp [hi, hiA])
        rw [hfix] at hpi
        exact hi hpi
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hmem : π.symm j ∈ A := (hAB (π.symm j)).mpr (by simpa using hj)
    refine ⟨hmem, fun heq ↦ (hA j hj).2 ?_⟩
    have := congrArg π heq
    simpa using this.symm
  · have hmem : π.symm j ∈ B := (hBB (π.symm j)).mpr (by simpa using hj)
    refine ⟨hmem, fun heq ↦ (hB j hj).2 ?_⟩
    have := congrArg π heq
    simpa using this.symm
  · have hnotA : π.symm j ∉ A := fun hm ↦ hj (Finset.mem_union_left _ (by simpa using (hA _ hm).1))
    have hnotB : π.symm j ∉ B := fun hm ↦ hj (Finset.mem_union_right _ (by simpa using (hB _ hm).1))
    have hfix := hF (π.symm j) (by simp [hnotA, hnotB])
    simpa using hfix.symm

def OrientedEvent {n : ℕ} (π : Matching n) (A B : Finset (Fin n)) : Set (ScoreProfile n) :=
  {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
    (∀ i ∈ A, x (.inl i) i < x (.inl i) (π i) ∧ x (.inr i) (π.symm i) < x (.inr i) i) ∧
    (∀ i ∈ B, x (.inl i) (π i) < x (.inl i) i ∧ x (.inr i) i < x (.inr i) (π.symm i))}

theorem exists_compatiblePartition_of_stable {n : ℕ} {π : Matching n} {x : ScoreProfile n}
    (hinj : ∀ r, Function.Injective (x r))
    (h1 : IsScoreStable x (Equiv.refl _)) (h2 : IsScoreStable x π) :
    ∃ A B : Finset (Fin n), IsCompatiblePartition π A B ∧ x ∈ OrientedEvent π A B := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ π i ≠ i ∧ x (.inl i) i < x (.inl i) (π i)
  let B : Finset (Fin n) := Finset.univ.filter fun i ↦ π i ≠ i ∧ x (.inl i) (π i) < x (.inl i) i
  have hA_woman : ∀ i ∈ A, x (.inr i) (π.symm i) < x (.inr i) i := by
    intro i hi
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : π.symm i ≠ i := fun heq ↦ hi.1 (by have := congrArg π heq; simpa using this.symm)
    have hnot : ¬ x (.inr i) i < x (.inr i) (π.symm i) := fun hlt ↦
      h2 i i ⟨hi.1, hi.2, hlt⟩
    rcases lt_or_gt_of_ne (fun heq ↦ hne (hinj (.inr i) heq)) with hlt | hgt
    · exact hlt
    · exact (hnot hgt).elim
  have hB_woman : ∀ i ∈ B, x (.inr (π i)) (π i) < x (.inr (π i)) i := by
    intro i hi
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hnot : ¬ x (.inr (π i)) i < x (.inr (π i)) (π i) := fun hlt ↦
      h1 i (π i) ⟨hi.1.symm, hi.2, by simpa using hlt⟩
    rcases lt_or_gt_of_ne (fun heq ↦ hi.1 (hinj (.inr (π i)) heq)) with hlt | hgt
    · exact hlt
    · exact (hnot hgt).elim
  have hA_symm : ∀ i ∈ A, π.symm i ∈ A := by
    intro i hi
    have hpi : π i ≠ i := (Finset.mem_filter.mp hi).2.1
    have hne : π.symm i ≠ i := fun heq ↦ hpi (by have := congrArg π heq; simpa using this.symm)
    have hw : x (.inr i) (π.symm i) < x (.inr i) i := hA_woman i hi
    have hnot : ¬ x (.inl (π.symm i)) i < x (.inl (π.symm i)) (π.symm i) := fun hlt ↦
      h1 (π.symm i) i ⟨hne, hlt, by simpa using hw⟩
    have hm : x (.inl (π.symm i)) (π.symm i) < x (.inl (π.symm i)) i := by
      rcases lt_or_gt_of_ne (fun heq ↦ hne (hinj (.inl (π.symm i)) heq)) with hlt | hgt
      · exact hlt
      · exact (hnot hgt).elim
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa using hne.symm
    · simpa using hm
  have hB_step : ∀ i ∈ B, π i ∈ B := by
    intro i hi
    have hpi : π i ≠ i := (Finset.mem_filter.mp hi).2.1
    have hpi2 : π (π i) ≠ π i := fun heq ↦ hpi (π.injective heq)
    have hw : x (.inr (π i)) (π i) < x (.inr (π i)) i := hB_woman i hi
    have hnot : ¬ x (.inl (π i)) (π i) < x (.inl (π i)) (π (π i)) := fun hlt ↦
      h2 (π i) (π i) ⟨hpi2, hlt, by simpa using hw⟩
    have hm : x (.inl (π i)) (π (π i)) < x (.inl (π i)) (π i) := by
      rcases lt_or_gt_of_ne (fun heq ↦ hpi2 (hinj (.inl (π i)) heq)) with hlt | hgt
      · exact hlt
      · exact (hnot hgt).elim
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi2, hm⟩
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun i hiA hiB ↦ ?_
    exact lt_asymm (Finset.mem_filter.mp hiA).2.2 (Finset.mem_filter.mp hiB).2.2
  have hF : ∀ i, i ∉ A ∪ B → π i = i := by
    intro i hi
    by_contra hne
    rcases lt_or_gt_of_ne (fun heq ↦ hne (hinj (.inl i) heq).symm) with hlt | hgt
    · exact hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hlt⟩))
    · exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hgt⟩))
  have hA_step : ∀ i ∈ A, π i ∈ A ∧ π i ≠ i := by
    intro i hi
    have hpi : π i ≠ i := (Finset.mem_filter.mp hi).2.1
    refine ⟨?_, hpi⟩
    have hpi2 : π (π i) ≠ π i := fun heq ↦ hpi (π.injective heq)
    by_contra hnotA
    have hmemB : π i ∈ B := by
      by_contra hnotB
      exact hpi2 (hF (π i) (by simp [hnotA, hnotB]))
    have hcard_inv : ∀ k : ℕ, (π.symm ^ k) i ∈ A := by
      intro k
      induction k with
      | zero => simpa using hi
      | succ k ih => simpa [pow_succ'] using hA_symm _ ih
    have hord : ∃ k : ℕ, 0 < k ∧ (π.symm ^ k) i = i := by
      have hpos : 0 < orderOf π.symm := orderOf_pos π.symm
      exact ⟨orderOf π.symm, hpos, by rw [pow_orderOf_eq_one]; rfl⟩
    rcases hord with ⟨k, hkpos, hkeq⟩
    have hprev : (π.symm ^ (k - 1)) i ∈ A := hcard_inv (k - 1)
    have hpi_eq : π i = (π.symm ^ (k - 1)) i := by
      have hk : k = (k - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
      have h1' : π.symm ((π.symm ^ (k - 1)) i) = i := by
        rw [hk, pow_succ'] at hkeq
        exact hkeq
      have := congrArg π h1'
      simpa using this.symm
    rw [← hpi_eq] at hprev
    exact hnotA hprev
  have hA_card : A.card ≠ 1 := by
    intro h1c
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1c
    have him : i ∈ A := hi ▸ Finset.mem_singleton_self i
    have hpi : π i ∈ A := (hA_step i him).1
    rw [hi, Finset.mem_singleton] at hpi
    exact (hA_step i him).2 hpi
  have hB_card : B.card ≠ 1 := by
    intro h1c
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1c
    have him : i ∈ B := hi ▸ Finset.mem_singleton_self i
    have hpi : π i ∈ B := hB_step i him
    rw [hi, Finset.mem_singleton] at hpi
    exact (Finset.mem_filter.mp him).2.1 hpi
  have hcompat : IsCompatiblePartition π A B :=
    ⟨hdisj, hA_card, hB_card, hF, hA_step, fun i hi ↦ ⟨hB_step i hi, (Finset.mem_filter.mp hi).2.1⟩⟩
  refine ⟨A, B, hcompat, h1, h2, fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2.2, hA_woman i hi⟩,
    fun i hi ↦ ⟨(Finset.mem_filter.mp hi).2.2, ?_⟩⟩
  have hprev : π.symm i ∈ B := (isCompatiblePartition_symm hcompat).2.1 i hi |>.1
  simpa using hB_woman (π.symm i) hprev

theorem card_compatible_perms_le {n : ℕ} (A B : Finset (Fin n)) (_hdisj : Disjoint A B)
    [DecidablePred fun π : Matching n ↦ IsCompatiblePartition π A B] :
    (Finset.univ.filter fun π : Matching n ↦ IsCompatiblePartition π A B).card ≤
      A.card.factorial * B.card.factorial := by
  let S := Finset.univ.filter fun π : Matching n ↦ IsCompatiblePartition π A B
  let f : {π : Matching n // π ∈ S} → Equiv.Perm {i : Fin n // i ∈ A} × Equiv.Perm {i : Fin n // i ∈ B} :=
    fun ⟨π, hπ⟩ ↦
      have hc : IsCompatiblePartition π A B := (Finset.mem_filter.mp hπ).2
      have hs := isCompatiblePartition_symm hc
      (⟨fun i ↦ ⟨π i.1, (hc.2.2.2.2.1 i.1 i.2).1⟩,
        fun i ↦ ⟨π.symm i.1, (hs.1 i.1 i.2).1⟩,
        fun i ↦ Subtype.ext (by simp),
        fun i ↦ Subtype.ext (by simp)⟩,
       ⟨fun i ↦ ⟨π i.1, (hc.2.2.2.2.2 i.1 i.2).1⟩,
        fun i ↦ ⟨π.symm i.1, (hs.2.1 i.1 i.2).1⟩,
        fun i ↦ Subtype.ext (by simp),
        fun i ↦ Subtype.ext (by simp)⟩)
  have hfinj : Function.Injective f := by
    intro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
    have hc₁ : IsCompatiblePartition π₁ A B := (Finset.mem_filter.mp hπ₁).2
    have hc₂ : IsCompatiblePartition π₂ A B := (Finset.mem_filter.mp hπ₂).2
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hiA : i ∈ A
    · have h1 := congrArg (fun p ↦ (p.1 ⟨i, hiA⟩).1) heq
      simpa [f] using h1
    · by_cases hiB : i ∈ B
      · have h2 := congrArg (fun p ↦ (p.2 ⟨i, hiB⟩).1) heq
        simpa [f] using h2
      · rw [hc₁.2.2.2.1 i (by simp [hiA, hiB]), hc₂.2.2.2.1 i (by simp [hiA, hiB])]
  have hle := Fintype.card_le_of_injective f hfinj
  rw [← Fintype.card_subtype]
  simpa [S, Fintype.card_coe, Fintype.card_perm] using hle

theorem card_disjoint_pairs_mul_factorial (n m₁ m₂ : ℕ) (hsum : m₁ + m₂ ≤ n) :
    ((Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
        Disjoint p.1 p.2 ∧ p.1.card = m₁ ∧ p.2.card = m₂).card) *
      (m₁.factorial * m₂.factorial * (n - m₁ - m₂).factorial) = n.factorial := by
  classical
  let P := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
    Disjoint p.1 p.2 ∧ p.1.card = m₁ ∧ p.2.card = m₂
  let Q := ((Finset.univ : Finset (Fin n)).powersetCard m₁).biUnion fun A ↦
    (Aᶜ.powersetCard m₂).map ⟨fun B ↦ (A, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hPQ : P = Q := by
    ext ⟨A, B⟩
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_map,
      Finset.subset_compl_iff_disjoint_left]
    constructor
    · rintro ⟨hd, hA, hB⟩
      exact ⟨A, hA, B, ⟨hd, hB⟩, rfl⟩
    · rintro ⟨A', hA', B', ⟨hd, hB'⟩, hEq⟩
      injection hEq with h1 h2
      subst h1; subst h2
      exact ⟨hd, hA', hB'⟩
  have hcard : P.card = n.choose m₁ * (n - m₁).choose m₂ := by
    rw [hPQ, Finset.card_biUnion]
    · have hterm : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard m₁,
          ((Aᶜ.powersetCard m₂).map ⟨fun B ↦ (A, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card =
            (n - m₁).choose m₂ := by
        intro A hA
        rw [Finset.card_map, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hA).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro A₁ _ A₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  rw [hcard]
  have h1 : n.choose m₁ * m₁.factorial * (n - m₁).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (n - m₁).choose m₂ * m₂.factorial * (n - m₁ - m₂).factorial = (n - m₁).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  calc
    n.choose m₁ * (n - m₁).choose m₂ * (m₁.factorial * m₂.factorial * (n - m₁ - m₂).factorial)
      = (n.choose m₁ * m₁.factorial) * ((n - m₁).choose m₂ * m₂.factorial * (n - m₁ - m₂).factorial) := by ring
    _ = (n.choose m₁ * m₁.factorial) * (n - m₁).factorial := by rw [h2]
    _ = n.factorial := h1

-- Section 4: Coordinate disintegration, unmatched pairs, diagonal lemma, Regime 0 and men's integral

abbrev Idx (n : ℕ) := (Fin n ⊕ Fin n) × Fin n

noncomputable def flatScoreLaw (n : ℕ) : Measure (Idx n → ℝ) :=
  Measure.pi fun _ : Idx n ↦ unitScoreLaw

instance (n : ℕ) : IsProbabilityMeasure (flatScoreLaw n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Idx n ↦ unitScoreLaw))

theorem measurePreserving_uncurryScore (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n ⊕ Fin n) (Fin n) ℝ).symm
      (continuousScoreLaw n) (flatScoreLaw n) := by
  refine ⟨(MeasurableEquiv.curry (Fin n ⊕ Fin n) (Fin n) ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [MeasurableEquiv.map_apply]
  rw [show (MeasurableEquiv.curry (Fin n ⊕ Fin n) (Fin n) ℝ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun r ↦ Set.univ.pi fun j ↦ s (r, j)) by
    ext x
    simp [Set.mem_pi, Prod.forall]]
  simp_rw [continuousScoreLaw, Measure.pi_pi]
  rw [← Finset.prod_product']
  simp

abbrev UnmatchedPair {n : ℕ} (π : Matching n) := {p : Fin n × Fin n // p.2 ≠ p.1 ∧ p.2 ≠ π p.1}

abbrev WomenIdx (n : ℕ) (A B : Finset (Fin n)) :=
  Fin n ⊕ ({j : Fin n // j ∈ A} ⊕ {j : Fin n // j ∈ B})

abbrev MenIdx (n : ℕ) (A B : Finset (Fin n)) :=
  Fin n ⊕ {i : Fin n // i ∈ A ∪ B}

abbrev PartIdx {n : ℕ} (π : Matching n) (A B : Finset (Fin n)) :=
  (WomenIdx n A B ⊕ MenIdx n A B) ⊕ (UnmatchedPair π ⊕ UnmatchedPair π)

noncomputable def partIdxEquiv {n : ℕ} (π : Matching n) (A B : Finset (Fin n))
    (hc : IsCompatiblePartition π A B) : PartIdx π A B ≃ Idx n := by
  have hs := isCompatiblePartition_symm hc
  refine
    { toFun := fun
        | .inl (.inl (.inl j)) => (.inr j, if j ∈ A then π.symm j else j)
        | .inl (.inl (.inr (.inl ⟨j, _⟩))) => (.inr j, j)
        | .inl (.inl (.inr (.inr ⟨j, _⟩))) => (.inr j, π.symm j)
        | .inl (.inr (.inl i)) => (.inl i, if i ∈ B then π i else i)
        | .inl (.inr (.inr ⟨i, _⟩)) => (.inl i, if i ∈ B then i else π i)
        | .inr (.inl ⟨⟨i, j⟩, _⟩) => (.inl i, j)
        | .inr (.inr ⟨⟨i, j⟩, _⟩) => (.inr j, i)
      invFun := fun
        | (.inl i, j) =>
          if hji : j = i then
            if hiB : i ∈ B then .inl (.inr (.inr ⟨i, Finset.mem_union_right _ hiB⟩))
            else .inl (.inr (.inl i))
          else if hjpi : j = π i then
            if hiB : i ∈ B then .inl (.inr (.inl i))
            else
              have hiAB : i ∈ A ∪ B := by
                by_contra hnot
                exact hji (hjpi.trans (hc.2.2.2.1 i hnot))
              .inl (.inr (.inr ⟨i, hiAB⟩))
          else .inr (.inl ⟨(i, j), ⟨hji, hjpi⟩⟩)
        | (.inr j, i) =>
          if hij : i = j then
            if hjA : j ∈ A then .inl (.inl (.inr (.inl ⟨j, hjA⟩)))
            else .inl (.inl (.inl j))
          else if hipj : i = π.symm j then
            if hjA : j ∈ A then .inl (.inl (.inl j))
            else
              have hjB : j ∈ B := by
                by_contra hnotB
                have hnotAB : j ∉ A ∪ B := by simp [hjA, hnotB]
                exact hij (hipj.trans (hs.2.2 j hnotAB))
              .inl (.inl (.inr (.inr ⟨j, hjB⟩)))
          else
            have h1 : j ≠ i := fun h ↦ hij h.symm
            have h2 : j ≠ π i := fun h ↦ hipj (by have := congrArg π.symm h; simpa using this.symm)
            .inr (.inr ⟨(i, j), ⟨h1, h2⟩⟩)
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    rcases z with ((j | (⟨j, hj⟩ | ⟨j, hj⟩)) | (i | ⟨i, hi⟩)) | (⟨⟨i, j⟩, h1, h2⟩ | ⟨⟨i, j⟩, h1, h2⟩)
    · by_cases hjA : j ∈ A
      · have hne : π.symm j ≠ j := (hs.1 j hjA).2
        simp [hjA, hne]
      · simp [hjA]
    · simp [hj]
    · have hjA : j ∉ A := Finset.disjoint_right.mp hc.1 hj
      have hne : π.symm j ≠ j := (hs.2.1 j hj).2
      simp [hjA, hne]
    · by_cases hiB : i ∈ B
      · have hne : π i ≠ i := (hc.2.2.2.2.2 i hiB).2
        simp [hiB, hne]
      · simp [hiB]
    · by_cases hiB : i ∈ B
      · simp [hiB]
      · have hiA : i ∈ A := by
          rcases Finset.mem_union.mp hi with hA | hB
          · exact hA
          · exact (hiB hB).elim
        have hne : π i ≠ i := (hc.2.2.2.2.1 i hiA).2
        simp [hiB, hne]
    · simp [h1, h2]
    · have h1' : i ≠ j := fun h ↦ h1 h.symm
      have h2' : i ≠ π.symm j := fun h ↦ h2 (by have := congrArg π h; simpa using this.symm)
      simp [h1', h2']
  · rintro ⟨(i | j), c⟩
    · by_cases hci : c = i
      · subst hci
        by_cases hiB : c ∈ B <;> simp [hiB]
      · by_cases hcpi : c = π i
        · subst hcpi
          by_cases hiB : i ∈ B <;> simp [hci, hiB]
        · simp [hci, hcpi]
    · by_cases hcj : c = j
      · subst hcj
        by_cases hjA : c ∈ A <;> simp [hjA]
      · by_cases hcpj : c = π.symm j
        · subst hcpj
          by_cases hjA : j ∈ A <;> simp [hcj, hjA]
        · simp [hcj, hcpj]

abbrev WomenSpace (n : ℕ) (A B : Finset (Fin n)) :=
  (Fin n → ℝ) × (({j : Fin n // j ∈ A} → ℝ) × ({j : Fin n // j ∈ B} → ℝ))

abbrev MenSpace (n : ℕ) (A B : Finset (Fin n)) :=
  (Fin n → ℝ) × ({i : Fin n // i ∈ A ∪ B} → ℝ)

abbrev UnmatchedSpace {n : ℕ} (π : Matching n) :=
  UnmatchedPair π → (ℝ × ℝ)

noncomputable def womenLaw (n : ℕ) (A B : Finset (Fin n)) : Measure (WomenSpace n A B) :=
  (Measure.pi fun _ : Fin n ↦ unitScoreLaw).prod
    ((Measure.pi fun _ : {j : Fin n // j ∈ A} ↦ unitScoreLaw).prod
      (Measure.pi fun _ : {j : Fin n // j ∈ B} ↦ unitScoreLaw))

noncomputable def menLaw (n : ℕ) (A B : Finset (Fin n)) : Measure (MenSpace n A B) :=
  (Measure.pi fun _ : Fin n ↦ unitScoreLaw).prod
    (Measure.pi fun _ : {i : Fin n // i ∈ A ∪ B} ↦ unitScoreLaw)

noncomputable def unmatchedLaw {n : ℕ} (π : Matching n) : Measure (UnmatchedSpace π) :=
  Measure.pi fun _ : UnmatchedPair π ↦ unitScoreLaw.prod unitScoreLaw

instance (n : ℕ) (A B : Finset (Fin n)) : IsProbabilityMeasure (womenLaw n A B) := by
  unfold womenLaw; infer_instance

instance (n : ℕ) (A B : Finset (Fin n)) : IsProbabilityMeasure (menLaw n A B) := by
  unfold menLaw; infer_instance

instance {n : ℕ} (π : Matching n) : IsProbabilityMeasure (unmatchedLaw π) := by
  unfold unmatchedLaw; infer_instance

noncomputable def splitProfileEquiv {n : ℕ} (π : Matching n) (A B : Finset (Fin n))
    (hc : IsCompatiblePartition π A B) :
    ScoreProfile n ≃ᵐ ((WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π) :=
  let e1 : ScoreProfile n ≃ᵐ (PartIdx π A B → ℝ) :=
    (MeasurableEquiv.curry (Fin n ⊕ Fin n) (Fin n) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Idx n ↦ ℝ) (partIdxEquiv π A B hc)).symm
  let eW : (WomenIdx n A B → ℝ) ≃ᵐ WomenSpace n A B :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : WomenIdx n A B ↦ ℝ)).trans
      ((MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : {j // j ∈ A} ⊕ {j // j ∈ B} ↦ ℝ)))
  let eM : (MenIdx n A B → ℝ) ≃ᵐ MenSpace n A B :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : MenIdx n A B ↦ ℝ)
  let eWM : ((WomenIdx n A B ⊕ MenIdx n A B) → ℝ) ≃ᵐ (WomenSpace n A B × MenSpace n A B) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : WomenIdx n A B ⊕ MenIdx n A B ↦ ℝ)).trans
      (eW.prodCongr eM)
  let eU : ((UnmatchedPair π ⊕ UnmatchedPair π) → ℝ) ≃ᵐ UnmatchedSpace π :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : UnmatchedPair π ⊕ UnmatchedPair π ↦ ℝ)).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (UnmatchedPair π)).symm
  e1.trans ((MeasurableEquiv.sumPiEquivProdPi (fun _ : PartIdx π A B ↦ ℝ)).trans
    (eWM.prodCongr eU))

theorem measurePreserving_splitProfileEquiv {n : ℕ} (π : Matching n) (A B : Finset (Fin n))
    (hc : IsCompatiblePartition π A B) :
    MeasurePreserving (splitProfileEquiv π A B hc) (continuousScoreLaw n)
      (((womenLaw n A B).prod (menLaw n A B)).prod (unmatchedLaw π)) := by
  unfold splitProfileEquiv womenLaw menLaw unmatchedLaw
  have h1 : MeasurePreserving
      ((MeasurableEquiv.curry (Fin n ⊕ Fin n) (Fin n) ℝ).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Idx n ↦ ℝ) (partIdxEquiv π A B hc)).symm)
      (continuousScoreLaw n) (Measure.pi fun _ : PartIdx π A B ↦ unitScoreLaw) :=
    (measurePreserving_piCongrLeft (fun _ : Idx n ↦ unitScoreLaw) (partIdxEquiv π A B hc)).symm.comp
      (measurePreserving_uncurryScore n)
  have hW : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : WomenIdx n A B ↦ ℝ)).trans
        ((MeasurableEquiv.refl _).prodCongr
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : {j // j ∈ A} ⊕ {j // j ∈ B} ↦ ℝ))))
      (Measure.pi fun _ : WomenIdx n A B ↦ unitScoreLaw)
      ((Measure.pi fun _ : Fin n ↦ unitScoreLaw).prod
        ((Measure.pi fun _ : {j : Fin n // j ∈ A} ↦ unitScoreLaw).prod
          (Measure.pi fun _ : {j : Fin n // j ∈ B} ↦ unitScoreLaw))) :=
    ((MeasurePreserving.id _).prod
      (measurePreserving_sumPiEquivProdPi (fun _ : {j // j ∈ A} ⊕ {j // j ∈ B} ↦ unitScoreLaw))).comp
      (measurePreserving_sumPiEquivProdPi (fun _ : WomenIdx n A B ↦ unitScoreLaw))
  have hM : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : MenIdx n A B ↦ ℝ))
      (Measure.pi fun _ : MenIdx n A B ↦ unitScoreLaw)
      ((Measure.pi fun _ : Fin n ↦ unitScoreLaw).prod
        (Measure.pi fun _ : {i : Fin n // i ∈ A ∪ B} ↦ unitScoreLaw)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : MenIdx n A B ↦ unitScoreLaw)
  have hWM := (hW.prod hM).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : WomenIdx n A B ⊕ MenIdx n A B ↦ unitScoreLaw))
  have hU := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (UnmatchedPair π)
      (fun _ ↦ unitScoreLaw) (fun _ ↦ unitScoreLaw)).symm.comp
    (measurePreserving_sumPiEquivProdPi (fun _ : UnmatchedPair π ⊕ UnmatchedPair π ↦ unitScoreLaw))
  exact ((hWM.prod hU).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : PartIdx π A B ↦ unitScoreLaw))).comp h1

-- Nonblocking 2D pair cell area bound

def nonblockingPairCell (m1 m2 w1 w2 : ℝ) : Set (ℝ × ℝ) :=
  {z | ¬ (z.1 < m1 ∧ z.2 < w1) ∧ ¬ (z.1 < m2 ∧ z.2 < w2)}

theorem measurableSet_nonblockingPairCell (m1 m2 w1 w2 : ℝ) :
    MeasurableSet (nonblockingPairCell m1 m2 w1 w2) :=
  (((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_snd measurable_const)).compl).inter
    (((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_snd measurable_const)).compl)

private theorem unitScoreLaw_Ico_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    unitScoreLaw (Ico a b) = ENNReal.ofReal (b - a) := by
  have hsub : Ico a b ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.le.trans hb⟩
  rw [unitScoreLaw, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub, Real.volume_Ico]

private theorem unitScoreLaw_Iio_of_mem_Icc {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unitScoreLaw (Iio a) = ENNReal.ofReal a := by
  have hsub : Iio a ∩ Icc (0 : ℝ) 1 = Ico 0 a := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ha1⟩⟩
  rw [unitScoreLaw, Measure.restrict_apply measurableSet_Iio, hsub, Real.volume_Ico, sub_zero]

theorem nonblockingPairCell_measure_same {m1 m2 w1 w2 : ℝ}
    (hm1 : m1 ∈ Icc (0 : ℝ) 1) (hm2 : m2 ∈ Icc (0 : ℝ) 1)
    (hw1 : w1 ∈ Icc (0 : ℝ) 1) (hw2 : w2 ∈ Icc (0 : ℝ) 1)
    (hle : (m1 ≤ m2 ∧ w1 ≤ w2) ∨ (m2 ≤ m1 ∧ w2 ≤ w1)) :
    (unitScoreLaw.prod unitScoreLaw) (nonblockingPairCell m1 m2 w1 w2) ≤
      ENNReal.ofReal (Real.exp (- (max m1 m2 * max w1 w2))) := by
  let U : Set (ℝ × ℝ) := Iio (max m1 m2) ×ˢ Iio (max w1 w2)
  have hdisj : Disjoint (nonblockingPairCell m1 m2 w1 w2) U := by
    refine Set.disjoint_left.mpr fun z hz hU ↦ ?_
    dsimp only [U] at hU
    rcases hle with ⟨hm, hw⟩ | ⟨hm, hw⟩
    · rw [max_eq_right hm, max_eq_right hw] at hU
      exact hz.2 ⟨hU.1, hU.2⟩
    · rw [max_eq_left hm, max_eq_left hw] at hU
      exact hz.1 ⟨hU.1, hU.2⟩
  have hUmeas : MeasurableSet U := measurableSet_Iio.prod measurableSet_Iio
  have hUvol : (unitScoreLaw.prod unitScoreLaw) U = ENNReal.ofReal (max m1 m2 * max w1 w2) := by
    rw [Measure.prod_prod,
      unitScoreLaw_Iio_of_mem_Icc (le_max_of_le_left hm1.1) (max_le hm1.2 hm2.2),
      unitScoreLaw_Iio_of_mem_Icc (le_max_of_le_left hw1.1) (max_le hw1.2 hw2.2),
      ← ENNReal.ofReal_mul (le_max_of_le_left hm1.1)]
  have hsum : (unitScoreLaw.prod unitScoreLaw) (nonblockingPairCell m1 m2 w1 w2) +
      (unitScoreLaw.prod unitScoreLaw) U ≤ 1 := by
    rw [← measure_union hdisj hUmeas]
    exact prob_le_one
  have hfin : (unitScoreLaw.prod unitScoreLaw) U ≠ ⊤ := by rw [hUvol]; exact ENNReal.ofReal_ne_top
  have hsub : (unitScoreLaw.prod unitScoreLaw) (nonblockingPairCell m1 m2 w1 w2) ≤
      1 - (unitScoreLaw.prod unitScoreLaw) U := ENNReal.le_sub_of_add_le_right hfin hsum
  refine hsub.trans ?_
  rw [hUvol, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg (le_max_of_le_left hm1.1) (le_max_of_le_left hw1.1))]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (- (max m1 m2 * max w1 w2))])

theorem nonblockingPairCell_measure_opp {m1 m2 w1 w2 : ℝ}
    (hm1 : m1 ∈ Icc (0 : ℝ) 1) (hm2 : m2 ∈ Icc (0 : ℝ) 1)
    (hw1 : w1 ∈ Icc (0 : ℝ) 1) (hw2 : w2 ∈ Icc (0 : ℝ) 1)
    (hopp : (m1 ≤ m2 ∧ w2 ≤ w1) ∨ (m2 ≤ m1 ∧ w1 ≤ w2)) :
    (unitScoreLaw.prod unitScoreLaw) (nonblockingPairCell m1 m2 w1 w2) ≤
      ENNReal.ofReal (Real.exp (- (min m1 m2 * max w1 w2 + (max m1 m2 - min m1 m2) * min w1 w2))) := by
  let u := min m1 m2
  let U := max m1 m2
  let v := min w1 w2
  let V := max w1 w2
  let R1 : Set (ℝ × ℝ) := Iio u ×ˢ Iio V
  let R2 : Set (ℝ × ℝ) := Ico u U ×ˢ Iio v
  have hR12 : Disjoint R1 R2 := by
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz2.1.1 hz1.1
  have hdisj : Disjoint (nonblockingPairCell m1 m2 w1 w2) (R1 ∪ R2) := by
    refine Set.disjoint_left.mpr fun z hz hR ↦ ?_
    rcases hopp with ⟨hm, hw⟩ | ⟨hm, hw⟩
    · have hu : u = m1 := min_eq_left hm
      have hU : U = m2 := max_eq_right hm
      have hv : v = w2 := min_eq_right hw
      have hV : V = w1 := max_eq_left hw
      rcases hR with h1 | h2
      · dsimp only [R1] at h1; rw [hu, hV] at h1; exact hz.1 ⟨h1.1, h1.2⟩
      · dsimp only [R2] at h2; rw [hU, hv] at h2; exact hz.2 ⟨h2.1.2, h2.2⟩
    · have hu : u = m2 := min_eq_right hm
      have hU : U = m1 := max_eq_left hm
      have hv : v = w1 := min_eq_left hw
      have hV : V = w2 := max_eq_right hw
      rcases hR with h1 | h2
      · dsimp only [R1] at h1; rw [hu, hV] at h1; exact hz.2 ⟨h1.1, h1.2⟩
      · dsimp only [R2] at h2; rw [hU, hv] at h2; exact hz.1 ⟨h2.1.2, h2.2⟩
  have hR1m : MeasurableSet R1 := measurableSet_Iio.prod measurableSet_Iio
  have hR2m : MeasurableSet R2 := measurableSet_Ico.prod measurableSet_Iio
  have hu0 : 0 ≤ u := le_min hm1.1 hm2.1
  have huU : u ≤ U := min_le_max
  have hU1 : U ≤ 1 := max_le hm1.2 hm2.2
  have hv0 : 0 ≤ v := le_min hw1.1 hw2.1
  have hV0 : 0 ≤ V := le_max_of_le_left hw1.1
  have hV1 : V ≤ 1 := max_le hw1.2 hw2.2
  have hv1 : v ≤ 1 := min_le_of_left_le hw1.2
  have hvol : (unitScoreLaw.prod unitScoreLaw) (R1 ∪ R2) =
      ENNReal.ofReal (u * V + (U - u) * v) := by
    rw [measure_union hR12 hR2m, Measure.prod_prod, Measure.prod_prod,
      unitScoreLaw_Iio_of_mem_Icc hu0 (huU.trans hU1),
      unitScoreLaw_Iio_of_mem_Icc hV0 hV1,
      unitScoreLaw_Ico_of_mem_Icc hu0 huU hU1,
      unitScoreLaw_Iio_of_mem_Icc hv0 hv1,
      ← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul (sub_nonneg.mpr huU),
      ← ENNReal.ofReal_add (mul_nonneg hu0 hV0) (mul_nonneg (sub_nonneg.mpr huU) hv0)]
  have hsum : (unitScoreLaw.prod unitScoreLaw) (nonblockingPairCell m1 m2 w1 w2) +
      (unitScoreLaw.prod unitScoreLaw) (R1 ∪ R2) ≤ 1 := by
    rw [← measure_union hdisj (hR1m.union hR2m)]
    exact prob_le_one
  have hfin : (unitScoreLaw.prod unitScoreLaw) (R1 ∪ R2) ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hsub : (unitScoreLaw.prod unitScoreLaw) (nonblockingPairCell m1 m2 w1 w2) ≤
      1 - (unitScoreLaw.prod unitScoreLaw) (R1 ∪ R2) := ENNReal.le_sub_of_add_le_right hfin hsum
  refine hsub.trans ?_
  rw [hvol, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (add_nonneg (mul_nonneg hu0 hV0) (mul_nonneg (sub_nonneg.mpr huU) hv0))]
  exact ENNReal.ofReal_le_ofReal
    (by linarith [Real.add_one_le_exp (- (u * V + (U - u) * v))])

-- Universal Diagonal Lemma

theorem prod_inv_max_one_sub_le {ι : Type*} (s : Finset ι) {M : ℝ} (hM : 0 < M)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 2) (hsum : ∑ i ∈ s, c i ≤ 2 * M) :
    (∏ i ∈ s, (1 / max 1 (M - c i))) ≤ 64 * Real.exp 4 / M ^ s.card := by
  classical
  have hgood_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 1 / (1 - u) ≤ Real.exp (2 * u) := by
    intro u hu0 hu1
    have h1 : 0 < 1 - u := by linarith
    rw [div_le_iff₀ h1]
    have hpoly : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
    have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    nlinarith [mul_le_mul_of_nonneg_left hexp h1.le]
  let sBad := s.filter fun i ↦ M / 2 < c i
  let sGood := s.filter fun i ↦ ¬ (M / 2 < c i)
  have hsplit : (∏ i ∈ s, (1 / max 1 (M - c i))) =
      (∏ i ∈ sBad, (1 / max 1 (M - c i))) * (∏ i ∈ sGood, (1 / max 1 (M - c i))) :=
    (Finset.prod_filter_mul_prod_filter_not s (fun i ↦ M / 2 < c i) _).symm
  have hcard : sBad.card + sGood.card = s.card := by
    simp only [sBad, sGood, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _i ∈ s, 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : M / 2 < c i <;> simp [h]
    · simp
  have hgood : (∏ i ∈ sGood, (1 / max 1 (M - c i))) ≤ Real.exp 4 / M ^ sGood.card := by
    have hterm : ∀ i ∈ sGood, 1 / max 1 (M - c i) ≤ Real.exp (2 * c i / M) / M := by
      intro i hi
      have his : i ∈ s := (Finset.mem_filter.mp hi).1
      have hci_le : c i ≤ M / 2 := le_of_not_gt (Finset.mem_filter.mp hi).2
      have hpos : 0 < M - c i := by linarith
      have hmax : M - c i ≤ max 1 (M - c i) := le_max_right _ _
      have h1 : 1 / max 1 (M - c i) ≤ 1 / (M - c i) :=
        one_div_le_one_div_of_le hpos hmax
      have hu0 : 0 ≤ c i / M := div_nonneg (hc i his).1 hM.le
      have hu1 : c i / M ≤ 1 / 2 := by rw [div_le_div_iff₀ hM (by norm_num)]; linarith
      have h2 := hgood_bound (c i / M) hu0 hu1
      have hrew : 1 / (M - c i) = (1 / (1 - c i / M)) / M := by
        have hMne : M ≠ 0 := hM.ne'
        have hsub : M - c i = M * (1 - c i / M) := by field_simp
        rw [hsub, div_div, mul_comm (1 - c i / M) M]
      rw [hrew] at h1
      have h2' : 2 * (c i / M) = 2 * c i / M := by ring
      rw [h2'] at h2
      exact h1.trans (div_le_div_of_nonneg_right h2 hM.le)
    calc
      (∏ i ∈ sGood, (1 / max 1 (M - c i)))
          ≤ ∏ i ∈ sGood, (Real.exp (2 * c i / M) / M) :=
        Finset.prod_le_prod (fun i _ ↦ by positivity) hterm
      _ = (∏ i ∈ sGood, Real.exp (2 * c i / M)) / M ^ sGood.card := by
        rw [Finset.prod_div_distrib, Finset.prod_const]
      _ = Real.exp (∑ i ∈ sGood, (2 * c i / M)) / M ^ sGood.card := by
        rw [Real.exp_sum]
      _ ≤ Real.exp 4 / M ^ sGood.card := by
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsum_good : ∑ i ∈ sGood, c i ≤ 2 * M :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
            (fun i hi _ ↦ (hc i hi).1)).trans hsum
        have hrew : (∑ i ∈ sGood, (2 * c i / M)) = (2 / M) * ∑ i ∈ sGood, c i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hrew]
        have hMne : M ≠ 0 := hM.ne'
        calc
          (2 / M) * ∑ i ∈ sGood, c i ≤ (2 / M) * (2 * M) :=
            mul_le_mul_of_nonneg_left hsum_good (by positivity)
          _ = 4 := by field_simp; ring
  have hbad : (∏ i ∈ sBad, (1 / max 1 (M - c i))) ≤ 64 / M ^ sBad.card := by
    by_cases hM4 : 4 ≤ M
    · have hempty : sBad = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
        have hgt : M / 2 < c i := (Finset.mem_filter.mp hi).2
        have hle : c i ≤ 2 := (hc i (Finset.mem_filter.mp hi).1).2
        linarith
      rw [hempty]
      norm_num
    · have hM4' : M < 4 := lt_of_not_ge hM4
      have hbad_card : sBad.card ≤ 3 := by
        by_contra hge
        have h4 : (4 : ℕ) ≤ sBad.card := by omega
        have hlt : (sBad.card : ℝ) * (M / 2) < ∑ i ∈ sBad, c i := by
          have hne : sBad.Nonempty := Finset.card_pos.mp (by omega)
          have hstrict : ∑ _i ∈ sBad, (M / 2) < ∑ i ∈ sBad, c i :=
            Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ (Finset.mem_filter.mp hi).2
          simpa [Finset.sum_const, nsmul_eq_mul] using hstrict
        have hsum_bad : ∑ i ∈ sBad, c i ≤ 2 * M :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
            (fun i hi _ ↦ (hc i hi).1)).trans hsum
        have h4R : (4 : ℝ) ≤ (sBad.card : ℝ) := by exact_mod_cast h4
        nlinarith
      have hterm : ∀ i ∈ sBad, 1 / max 1 (M - c i) ≤ 4 / M := by
        intro i _
        have h1 : 1 / max 1 (M - c i) ≤ 1 := by
          rw [div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
          exact le_max_left _ _
        have h2 : (1 : ℝ) ≤ 4 / M := by rw [le_div_iff₀ hM]; linarith
        exact h1.trans h2
      calc
        (∏ i ∈ sBad, (1 / max 1 (M - c i)))
            ≤ ∏ _i ∈ sBad, (4 / M) :=
          Finset.prod_le_prod (fun i _ ↦ by positivity) hterm
        _ = (4 : ℝ) ^ sBad.card / M ^ sBad.card := by
          rw [Finset.prod_const, div_pow]
        _ ≤ 64 / M ^ sBad.card := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hpow : (4 : ℝ) ^ sBad.card ≤ (4 : ℝ) ^ 3 :=
            pow_le_pow_right₀ (by norm_num) hbad_card
          norm_num at hpow ⊢
          exact hpow
  rw [hsplit]
  calc
    (∏ i ∈ sBad, (1 / max 1 (M - c i))) * (∏ i ∈ sGood, (1 / max 1 (M - c i)))
        ≤ (64 / M ^ sBad.card) * (Real.exp 4 / M ^ sGood.card) :=
      mul_le_mul hbad hgood (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = 64 * Real.exp 4 / M ^ s.card := by
      rw [div_mul_div_comm, ← pow_add, hcard]

-- 1D exponential integral over [0, 1] and shifted interval [u, 1]

theorem lintegral_exp_neg_unitScoreLaw {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-a * t)) ∂unitScoreLaw) ≤ ENNReal.ofReal (1 / max 1 a) := by
  by_cases ha1 : a ≤ 1
  · rw [max_eq_left ha1, div_one]
    calc
      (∫⁻ t, ENNReal.ofReal (Real.exp (-a * t)) ∂unitScoreLaw)
          ≤ ∫⁻ _t, (1 : ℝ≥0∞) ∂unitScoreLaw := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))]
          with t ht
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
      _ = 1 := by simp
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  · have ha_gt : 1 < a := lt_of_not_ge ha1
    have ha_pos : 0 < a := zero_lt_one.trans ha_gt
    rw [max_eq_right ha_gt.le]
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-a * t)) := by fun_prop
    have hint : Integrable (fun t : ℝ ↦ Real.exp (-a * t)) unitScoreLaw :=
      hcont.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [unitScoreLaw, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ - Real.exp (-a * x) / a) (Real.exp (-a * t)) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) t := by
        simpa using (hasDerivAt_id t).const_mul (-a)
      have hd2 := hd1.exp.neg.div_const a
      have ha_ne : a ≠ 0 := ha_pos.ne'
      have hEq : -(Real.exp (-a * t) * -a) / a = Real.exp (-a * t) := by
        field_simp [ha_ne]
      rw [← hEq]
      exact hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hpos : 0 < Real.exp (-a * 1) := Real.exp_pos _
    have hrew : -Real.exp (-a * 1) / a - -Real.exp (-a * 0) / a = (1 - Real.exp (-a)) / a := by
      simp [sub_div]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a)]) ha_pos.le

theorem lintegral_exp_neg_shift_unitScoreLaw {a u : ℝ} (ha : 0 ≤ a) (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫⁻ t, ({t : ℝ | u < t}).indicator (fun t ↦ ENNReal.ofReal (Real.exp (-a * (t - u)))) t
      ∂unitScoreLaw) ≤ ENNReal.ofReal (1 / max 1 a) := by
  have hmeas : MeasurableSet {t : ℝ | u < t} := measurableSet_lt measurable_const measurable_id
  rw [unitScoreLaw, lintegral_indicator hmeas, Measure.restrict_restrict hmeas]
  have hsub : {t : ℝ | u < t} ∩ Icc (0 : ℝ) 1 ⊆ (fun s : ℝ ↦ s + u) '' Icc (0 : ℝ) 1 := by
    intro t ⟨hut, _, ht1⟩
    have hut' : u < t := hut
    exact ⟨t - u, ⟨by linarith, by linarith [hu.1]⟩, by ring⟩
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ s + u) 1 (Icc 0 1) s :=
    fun s _ ↦ by simpa using ((hasDerivAt_id s).add_const u).hasDerivWithinAt
  calc
    (∫⁻ t in {t : ℝ | u < t} ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-a * (t - u))))
        ≤ ∫⁻ t in (fun s : ℝ ↦ s + u) '' Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-a * (t - u))) :=
      lintegral_mono_set hsub
    _ = ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-a * s)) := by
      rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv
        (fun _ _ _ _ h ↦ add_right_cancel h)]
      simp
    _ ≤ ENNReal.ofReal (1 / max 1 a) := lintegral_exp_neg_unitScoreLaw ha

-- Section 5a: Simplex volume, simplex pushforward, and exact analytical integral bounds

def scoreSimplex (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s}

theorem measurableSet_scoreSimplex (n : ℕ) (s : ℝ) : MeasurableSet (scoreSimplex n s) := by
  unfold scoreSimplex
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)

theorem volume_scoreSimplex (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    volume (scoreSimplex n s) = ENNReal.ofReal (s ^ n / (n.factorial : ℝ)) := by
  induction n generalizing s with
  | zero =>
    simp [scoreSimplex, hs, volume_pi]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin n → ℝ)) := {a | 0 ≤ a.1 ∧ a.2 ∈ scoreSimplex n (s - a.1)}
    have heq : e ⁻¹' S = scoreSimplex (n + 1) s := by
      ext y
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth, Fin.succAbove_zero, mem_preimage, S, scoreSimplex, mem_ofPred_eq,
        Fin.forall_fin_succ, Fin.sum_univ_succ]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, by linarith [h.2.2]⟩,
        fun h ↦ ⟨h.1.1, h.1.2, by linarith [h.2]⟩⟩
    have hS : MeasurableSet S :=
      e.measurableSet_preimage.mp (heq.symm ▸ measurableSet_scoreSimplex _ _)
    have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
    rw [← heq, he.measure_preimage_emb e.measurableEmbedding]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) S = _
    rw [Measure.prod_apply hS]
    let f (t : ℝ) : ℝ := (s - t) ^ n / (n.factorial : ℝ)
    have hslice (t : ℝ) :
        volume (Prod.mk t ⁻¹' S) = (Icc 0 s).indicator (fun t ↦ ENNReal.ofReal (f t)) t := by
      by_cases ht : t ∈ Icc 0 s
      · rw [indicator_of_mem ht, ← ih (sub_nonneg.mpr ht.2)]
        congr 1
        ext y
        change (0 ≤ t ∧ y ∈ scoreSimplex n (s - t)) ↔ y ∈ scoreSimplex n (s - t)
        exact and_iff_right ht.1
      · rw [indicator_of_notMem ht]
        have hempty : Prod.mk t ⁻¹' S = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          change 0 ≤ t ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s - t at hy
          have hsum : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hy.2.1 i
          exact ht ⟨hy.1, by linarith [hy.2.2]⟩
        rw [hempty, measure_empty]
    rw [lintegral_congr hslice, lintegral_indicator measurableSet_Icc]
    have hfi : IntegrableOn f (Icc 0 s) := (by fun_prop : Continuous f).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hfi
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        dsimp only [f]
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (Nat.cast_nonneg _))]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
    congr 1
    dsimp only [f]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) s,
      sub_self, sub_zero, integral_pow, zero_pow (by omega : n + 1 ≠ 0), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm]

theorem lintegral_comp_sum_scoreSimplex {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : 0 ≤ R)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in scoreSimplex r R, f (∑ i, y i)) =
      ∫⁻ s in Ioc (0 : ℝ) R, ENNReal.ofReal (s ^ (r - 1) / ((r - 1).factorial : ℝ)) * f s := by
  let g : (Fin r → ℝ) → ℝ := fun y ↦ ∑ i, y i
  have hg : Measurable g := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  let μ : Measure ℝ := (volume.restrict (scoreSimplex r R)).map g
  let dens : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (r - 1) / ((r - 1).factorial : ℝ))
  have hdens : Measurable dens := by fun_prop
  let ν : Measure ℝ := (volume.restrict (Ioc (0 : ℝ) R)).withDensity dens
  have hμfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      volume_scoreSimplex r hR]
    exact ENNReal.ofReal_lt_top
  have hdens_int (t : ℝ) (ht : 0 ≤ t) :
      (∫⁻ s in Ioc (0 : ℝ) t, dens s) = ENNReal.ofReal (t ^ r / (r.factorial : ℝ)) := by
    have hcont : Continuous (fun s : ℝ ↦ s ^ (r - 1) / ((r - 1).factorial : ℝ)) := by fun_prop
    have hint : IntegrableOn (fun s : ℝ ↦ s ^ (r - 1) / ((r - 1).factorial : ℝ)) (Ioc 0 t) :=
      hcont.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        div_nonneg (pow_nonneg hs.1.le _) (Nat.cast_nonneg _))]
    rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_div, integral_pow]
    have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr
    rw [hsub, zero_pow (by omega), sub_zero]
    congr 1
    have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
      have : r.factorial = r * (r - 1).factorial := by
        cases r with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      exact_mod_cast this
    have hr' : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hsub
    rw [hfac, div_div, hr', mul_comm (r : ℝ)]
  have heq : μ = ν := by
    refine Measure.ext_of_Iic μ ν fun t ↦ ?_
    rw [Measure.map_apply hg measurableSet_Iic, Measure.restrict_apply (hg measurableSet_Iic),
      withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    by_cases ht0 : t ≤ 0
    · have hempty_nu : Iic t ∩ Ioc (0 : ℝ) R = ∅ := by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
        intro ⟨h1, h2, _⟩; linarith
      rw [hempty_nu, setLIntegral_empty]
      by_cases htlt : t < 0
      · have hempty_mu : g ⁻¹' Iic t ∩ scoreSimplex r R = ∅ := by
          ext y
          simp only [mem_inter_iff, mem_preimage, mem_Iic, scoreSimplex, mem_ofPred_eq,
            mem_empty_iff_false, iff_false]
          intro ⟨hsum, hnn, _⟩
          have : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hnn i
          linarith
        rw [hempty_mu, measure_empty]
      · have ht_eq : t = 0 := le_antisymm ht0 (le_of_not_gt htlt)
        subst ht_eq
        have hsub : g ⁻¹' Iic (0 : ℝ) ∩ scoreSimplex r R = scoreSimplex r 0 := by
          ext y
          simp only [mem_inter_iff, mem_preimage, mem_Iic, scoreSimplex, mem_ofPred_eq, g]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hR⟩⟩
        rw [hsub, volume_scoreSimplex r le_rfl, zero_pow (by omega), zero_div, ENNReal.ofReal_zero]
    · have htpos : 0 < t := lt_of_not_ge ht0
      by_cases htR : t ≤ R
      · have hmu : g ⁻¹' Iic t ∩ scoreSimplex r R = scoreSimplex r t := by
          ext y
          simp only [mem_inter_iff, mem_preimage, mem_Iic, scoreSimplex, mem_ofPred_eq, g]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans htR⟩⟩
        have hnu : Iic t ∩ Ioc (0 : ℝ) R = Ioc 0 t := by
          ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans htR⟩⟩
        rw [hmu, hnu, volume_scoreSimplex r htpos.le, hdens_int t htpos.le]
      · have htgt : R < t := lt_of_not_ge htR
        have hmu : g ⁻¹' Iic t ∩ scoreSimplex r R = scoreSimplex r R := by
          ext y
          simp only [mem_inter_iff, mem_preimage, mem_Iic, scoreSimplex, mem_ofPred_eq, g]
          exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.trans htgt.le, h1, h2⟩⟩
        have hnu : Iic t ∩ Ioc (0 : ℝ) R = Ioc 0 R := by
          ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.trans htgt.le, h1, h2⟩⟩
        rw [hmu, hnu, volume_scoreSimplex r hR, hdens_int R hR]
  have hmap : (∫⁻ y in scoreSimplex r R, f (g y)) = ∫⁻ s, f s ∂μ :=
    (lintegral_map hf hg).symm
  rw [hmap, heq, lintegral_withDensity_eq_lintegral_mul _ hdens hf]
  rfl

theorem lintegral_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal (1 / t)) = ENNReal.ofReal (Real.log (b / a)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / t) (Icc a b) :=
    continuousOn_const.div continuousOn_id fun t ht ↦ (ha.trans_le ht.1).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ 1 / t) (Ioc a b) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      div_nonneg zero_le_one (ha.trans ht.1).le)]
  rw [← intervalIntegral.integral_of_le hab]
  congr 1
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt Real.log (1 / t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    simpa [one_div] using Real.hasDerivAt_log (ha.trans_le ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab),
    Real.log_div (ha.trans_le hab).ne' ha.ne']

theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    (∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b) =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      Nat.factorial_zero, Nat.cast_one, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, ha1]
  | succ b ih =>
    have hf : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (u ^ a) u := by
      intro u _
      have hd := (hasDerivAt_pow (a + 1) u).div_const ((a + 1 : ℕ) : ℝ)
      have hne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hEq : ((a + 1 : ℕ) : ℝ) * u ^ (a + 1 - 1) / ((a + 1 : ℕ) : ℝ) = u ^ a := by
        rw [Nat.add_sub_cancel]; field_simp [hne]
      rw [← hEq]
      exact hd
    have hg : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (b + 1)) (-((b + 1 : ℕ) : ℝ) * (1 - u) ^ b) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have h2 := h1.pow (b + 1)
      have hEq : ((b + 1 : ℕ) : ℝ) * (1 - u) ^ (b + 1 - 1) * (-1) = -((b + 1 : ℕ) : ℝ) * (1 - u) ^ b := by
        rw [Nat.add_sub_cancel]; ring
      rw [← hEq]
      exact h2
    have hfi : IntervalIntegrable (fun x : ℝ ↦ x ^ a) volume 0 1 :=
      (by fun_prop : Continuous (fun x : ℝ ↦ x ^ a)).intervalIntegrable 0 1
    have hgi : IntervalIntegrable (fun x : ℝ ↦ -((b + 1 : ℕ) : ℝ) * (1 - x) ^ b) volume 0 1 :=
      (by fun_prop : Continuous (fun x : ℝ ↦ -((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg hfi hgi
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), mul_zero, zero_pow (Nat.succ_ne_zero a),
      zero_div, zero_mul, sub_zero] at hibp
    have heq : (∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ (b + 1)) =
        (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (∫ u in (0 : ℝ)..1, u ^ (a + 1) * (1 - u) ^ b) := by
      have hrew : (∫ u in (0 : ℝ)..1, (u ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) * (-((b + 1 : ℕ) : ℝ) * (1 - u) ^ b)) =
          - ((((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (∫ u in (0 : ℝ)..1, u ^ (a + 1) * (1 - u) ^ b)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      linarith
    rw [heq, ih (a + 1)]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ha1]

theorem lintegral_beta_ratio_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {R : ℝ} (_hR : 0 ≤ R) :
    (∫⁻ b in Ioc (0 : ℝ) R, ENNReal.ofReal (b ^ (m - 1) / (1 + b) ^ (m + k))) ≤
      ENNReal.ofReal (((m - 1).factorial : ℝ) * ((k - 1).factorial : ℝ) / ((m + k - 1).factorial : ℝ)) := by
  let φ : ℝ → ℝ := fun u ↦ u / (1 - u)
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext b
    simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos hu0 (sub_pos.mpr hu1)
    · intro hb
      refine ⟨b / (1 + b), ⟨div_pos hb (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have h1 : 1 - b / (1 + b) = 1 / (1 + b) := by field_simp [show 1 + b ≠ 0 by linarith]; ring
      rw [h1]
      field_simp [show 1 + b ≠ 0 by linarith]
  have hsub : Ioc (0 : ℝ) R ⊆ φ '' Ioo (0 : ℝ) 1 := by
    rw [himg]; exact fun b hb ↦ hb.1
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (1 / (1 - u) ^ 2) (Ioo 0 1) u := by
    intro u hu
    have h1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hd : HasDerivAt φ ((1 * (1 - u) - u * (-1)) / (1 - u) ^ 2) u :=
      (hasDerivAt_id u).div hden h1
    have hEq : (1 * (1 - u) - u * (-1)) / (1 - u) ^ 2 = 1 / (1 - u) ^ 2 := by ring
    rw [← hEq]
    exact hd.hasDerivWithinAt
  have hinj : InjOn φ (Ioo (0 : ℝ) 1) := by
    intro u hu v hv heq
    have h1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have h2 : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
    dsimp [φ] at heq
    rw [div_eq_div_iff h1 h2] at heq
    linarith
  calc
    (∫⁻ b in Ioc (0 : ℝ) R, ENNReal.ofReal (b ^ (m - 1) / (1 + b) ^ (m + k)))
        ≤ ∫⁻ b in φ '' Ioo (0 : ℝ) 1, ENNReal.ofReal (b ^ (m - 1) / (1 + b) ^ (m + k)) :=
      lintegral_mono_set hsub
    _ = ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (|1 / (1 - u) ^ 2|) * ENNReal.ofReal (φ u ^ (m - 1) / (1 + φ u) ^ (m + k)) :=
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj _
    _ = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (m - 1) * (1 - u) ^ (k - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have h1pos : 0 < 1 - u := sub_pos.mpr hu.2
      rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1add : 1 + φ u = 1 / (1 - u) := by dsimp [φ]; field_simp [h1pos.ne']; ring
      rw [h1add]
      dsimp [φ]
      rw [div_pow, one_div_pow, div_div_eq_mul_div, mul_div_assoc']
      have hexp : m + k = (m - 1) + 2 + (k - 1) := by omega
      rw [hexp, pow_add, pow_add]
      field_simp [h1pos.ne']
    _ = ENNReal.ofReal (∫ u in (0 : ℝ)..1, u ^ (m - 1) * (1 - u) ^ (k - 1)) := by
      have hcont : Continuous (fun u : ℝ ↦ u ^ (m - 1) * (1 - u) ^ (k - 1)) := by fun_prop
      have hint : IntegrableOn (fun u : ℝ ↦ u ^ (m - 1) * (1 - u) ^ (k - 1)) (Ioo 0 1) :=
        hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
          exact mul_nonneg (pow_nonneg hu.1.le _) (pow_nonneg (sub_nonneg.mpr hu.2.le) _))]
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    _ = ENNReal.ofReal (((m - 1).factorial : ℝ) * ((k - 1).factorial : ℝ) / ((m + k - 1).factorial : ℝ)) := by
      rw [integral_pow_mul_one_sub_pow (m - 1) (k - 1)]
      have hidx : m - 1 + (k - 1) + 1 = m + k - 1 := by omega
      rw [hidx]

theorem lintegral_b_pow_div_one_add_le {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ b in Ioc (0 : ℝ) R, ENNReal.ofReal (b ^ (n - 1) / (1 + b) ^ n)) ≤
      ENNReal.ofReal (Real.log (1 + R)) := by
  have hmono : (∫⁻ b in Ioc (0 : ℝ) R, ENNReal.ofReal (b ^ (n - 1) / (1 + b) ^ n)) ≤
      ∫⁻ b in Ioc (0 : ℝ) R, ENNReal.ofReal (1 / (1 + b)) := by
    refine setLIntegral_mono' measurableSet_Ioc fun b hb ↦ ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : b ^ (n - 1) ≤ (1 + b) ^ (n - 1) :=
      pow_le_pow_left₀ hb.1.le (by linarith) (n - 1)
    have h1 : (1 + b) ^ n = (1 + b) ^ (n - 1) * (1 + b) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hb0 : 0 < b := hb.1
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 < 1 + b by linarith [hb.1]]
  refine hmono.trans ?_
  have hcont : ContinuousOn (fun b : ℝ ↦ 1 / (1 + b)) (Icc 0 R) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun b hb ↦ by linarith [hb.1]
  have hint : IntegrableOn (fun b : ℝ ↦ 1 / (1 + b)) (Ioc 0 R) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun b hb ↦
      div_nonneg zero_le_one (by linarith [hb.1]))]
  rw [← intervalIntegral.integral_of_le hR]
  have hderiv : ∀ b ∈ uIcc (0 : ℝ) R, HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + b)) b := by
    intro b hb
    rw [uIcc_of_le hR] at hb
    have hpos : 1 + b ≠ 0 := by linarith [hb.1]
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 b := by
      simpa using (hasDerivAt_id b).const_add (1 : ℝ)
    simpa [one_div] using hlin.log hpos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hR)]
  simp

theorem harmonic_sum_le {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ))) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at hlog
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = - (1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1pos.ne']; ring
        linarith
      linarith [ih hm1]

-- 3-term multinomial identity and mixed-orientation 2D integral bound

private theorem trinomial_sum_eq (M : ℕ) (p q r : ℝ) :
    (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
      ((M.factorial : ℝ) / (((M - i - j).factorial : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ))) *
        p ^ (M - i - j) * q ^ i * r ^ j) = (p + q + r) ^ M := by
  have h1 : (p + (q + r)) ^ M =
      ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * p ^ k * (q + r) ^ (M - k) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hinner : ∀ i ∈ Finset.range (M + 1),
      (∑ j ∈ Finset.range (M + 1 - i),
        ((M.factorial : ℝ) / (((M - i - j).factorial : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ))) *
          p ^ (M - i - j) * q ^ i * r ^ j) =
        (M.choose i : ℝ) * q ^ i * (p + r) ^ (M - i) := by
    intro i hi
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hrange : M + 1 - i = (M - i) + 1 := by omega
    rw [hrange, add_comm p r, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : j ≤ M - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc1 : (M.choose i : ℝ) * (i.factorial : ℝ) * ((M - i).factorial : ℝ) = (M.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiM
    have hc2 : ((M - i).choose j : ℝ) * (j.factorial : ℝ) * ((M - i - j).factorial : ℝ) = ((M - i).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjM
    have hfac_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfac2_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfac3_ne : ((M - i - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac4_ne : ((M - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hratio : (M.factorial : ℝ) / (((M - i - j).factorial : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ)) =
        (M.choose i : ℝ) * ((M - i).choose j : ℝ) := by
      rw [div_eq_iff (by positivity)]
      calc
        (M.factorial : ℝ) = (M.choose i : ℝ) * (i.factorial : ℝ) * ((M - i).factorial : ℝ) := hc1.symm
        _ = (M.choose i : ℝ) * (i.factorial : ℝ) * (((M - i).choose j : ℝ) * (j.factorial : ℝ) * ((M - i - j).factorial : ℝ)) := by rw [hc2]
        _ = (M.choose i : ℝ) * ((M - i).choose j : ℝ) * (((M - i - j).factorial : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ)) := by ring
    rw [hratio]
    ring
  rw [Finset.sum_congr rfl hinner]
  have h2 : (q + (p + r)) ^ M =
      ∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) * q ^ i * (p + r) ^ (M - i) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← h2]
  congr 1; ring

noncomputable def mixedIntegrand (n : ℕ) (a b : ℝ) : ℝ :=
  ∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
    (((n - 2).factorial : ℝ) /
      (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
      (b ^ (m₁ - 1) * a ^ (m₂ - 1) / ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂))

private theorem mixedIntegrand_le {n : ℕ} (hn : 5 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let N := n - 2
    let X := 1 / (1 + a + b)
    let Y := b / ((1 + a) * (1 + a + b))
    let Z := a / ((1 + b) * (1 + a + b))
    mixedIntegrand n a b ≤
      min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * Y * Z) 1 * (X + Y + Z) ^ (N - 2) /
        ((1 + a) * (1 + b) * (1 + a + b) ^ 2) := by
  intro N X Y Z
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hY0 : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hden : 0 < (1 + a) * (1 + b) * (1 + a + b) ^ 2 := by positivity
  have hXYZ_le1 : X + Y + Z ≤ 1 := by
    have h1 : 1 + a > 0 := by linarith
    have h2 : 1 + b > 0 := by linarith
    have h3 : 1 + a + b > 0 := by linarith
    have hdiff : 1 - (X + Y + Z) = a * b * (2 + a + b) / ((1 + a) * (1 + b) * (1 + a + b)) := by
      dsimp [X, Y, Z]
      field_simp [h1.ne', h2.ne', h3.ne']
      ring
    have hnn : 0 ≤ 1 - (X + Y + Z) := by rw [hdiff]; positivity
    linarith
  have hterm_eq : ∀ m₁ ∈ Finset.Icc 2 n, ∀ m₂ ∈ Finset.Icc 2 (n - m₁),
      b ^ (m₁ - 1) * a ^ (m₂ - 1) / ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂) =
        (X ^ (n - m₁ - m₂) * Y ^ (m₁ - 1) * Z ^ (m₂ - 1)) /
          ((1 + a) * (1 + b) * (1 + a + b) ^ 2) := by
    intro m₁ hm₁ m₂ hm₂
    have hm1_2 : 2 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
    have hm2_2 : 2 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
    have hm12 : m₁ + m₂ ≤ n := by have := (Finset.mem_Icc.mp hm₂).2; omega
    dsimp [X, Y, Z]
    rw [one_div_pow, div_pow, div_pow, mul_pow, mul_pow]
    have hexp1 : (1 + a) ^ m₁ = (1 + a) ^ (m₁ - 1) * (1 + a) := by
      conv_lhs => rw [show m₁ = (m₁ - 1) + 1 by omega, pow_succ]
    have hexp2 : (1 + b) ^ m₂ = (1 + b) ^ (m₂ - 1) * (1 + b) := by
      conv_lhs => rw [show m₂ = (m₂ - 1) + 1 by omega, pow_succ]
    have hexp3 : (1 + a + b) ^ n =
        (1 + a + b) ^ (n - m₁ - m₂) * (1 + a + b) ^ (m₁ - 1) * (1 + a + b) ^ (m₂ - 1) * (1 + a + b) ^ 2 := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    rw [hexp1, hexp2, hexp3]
    have ha1 : 1 + a ≠ 0 := by linarith
    have hb1 : 1 + b ≠ 0 := by linarith
    have hab1 : 1 + a + b ≠ 0 := by linarith
    field_simp [ha1, hb1, hab1]
  have hrew : mixedIntegrand n a b =
      (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
        ((N.factorial : ℝ) / (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
          X ^ (n - m₁ - m₂) * Y ^ (m₁ - 1) * Z ^ (m₂ - 1)) /
        ((1 + a) * (1 + b) * (1 + a + b) ^ 2) := by
    unfold mixedIntegrand
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
    rw [hterm_eq m₁ hm₁ m₂ hm₂]
    dsimp [N]
    ring
  rw [hrew]
  refine div_le_div_of_nonneg_right ?_ hden.le
  let S := ∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
    ((N.factorial : ℝ) / (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
      X ^ (n - m₁ - m₂) * Y ^ (m₁ - 1) * Z ^ (m₂ - 1)
  have hB : S ≤ (X + Y + Z) ^ (N - 2) := by
    have hleN : S ≤ (X + Y + Z) ^ N := by
      rw [← trinomial_sum_eq N X Y Z]
      dsimp [S]
      have hshift :
          (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
            ((N.factorial : ℝ) / (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
              X ^ (n - m₁ - m₂) * Y ^ (m₁ - 1) * Z ^ (m₂ - 1)) ≤
          ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N - i),
            ((N.factorial : ℝ) / (((N - i - j).factorial : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ))) *
              X ^ (N - i - j) * Y ^ i * Z ^ j := by
        have hsum_eq :
            (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
              ((N.factorial : ℝ) / (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
                X ^ (n - m₁ - m₂) * Y ^ (m₁ - 1) * Z ^ (m₂ - 1)) =
            ∑ m₁ ∈ Finset.Icc 2 (n - 1), ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
              ((N.factorial : ℝ) / (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
                X ^ (n - m₁ - m₂) * Y ^ (m₁ - 1) * Z ^ (m₂ - 1) := by
          have hsub : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp; omega)]
          have hempty : Finset.Icc 2 (n - n) = ∅ := by ext k; simp
          rw [hempty, Finset.sum_empty, zero_add]
        rw [hsum_eq]
        refine Finset.sum_bij (fun m₁ _ ↦ m₁ - 1) (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ m₁' hm₁' h ↦ ?_)
          (fun i hi ↦ ⟨i + 1, ?_, by omega⟩) (fun m₁ hm₁ ↦ ?_) |>.le
        · simp only [Finset.mem_Icc] at hm₁ ⊢; dsimp [N]; omega
        · simp only [Finset.mem_Icc] at hm₁ hm₁'; omega
        · simp only [Finset.mem_Icc] at hi ⊢; dsimp [N] at hi; omega
        · refine Finset.sum_bij (fun m₂ _ ↦ m₂ - 1) (fun m₂ hm₂ ↦ ?_) (fun m₂ hm₂ m₂' hm₂' h ↦ ?_)
            (fun j hj ↦ ⟨j + 1, ?_, by omega⟩) (fun m₂ hm₂ ↦ ?_)
          · simp only [Finset.mem_Icc] at hm₁ hm₂ ⊢; dsimp [N]; omega
          · simp only [Finset.mem_Icc] at hm₂ hm₂'; omega
          · simp only [Finset.mem_Icc] at hm₁ hj ⊢; dsimp [N] at hj; omega
          · have hsub1 : n - m₁ - m₂ = N - (m₁ - 1) - (m₂ - 1) := by
              simp only [Finset.mem_Icc] at hm₁ hm₂; dsimp [N]; omega
            rw [hsub1]
      refine hshift.trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (N + 1)) (fun i hi ↦ ?_) (fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)).trans ?_
      · simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · refine Finset.sum_le_sum fun i hi ↦ ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ by positivity)
        simp only [Finset.mem_Icc, Finset.mem_range] at hi hj ⊢; omega
    refine hleN.trans ?_
    have hpow : (X + Y + Z) ^ N = (X + Y + Z) ^ (N - 2) * (X + Y + Z) ^ 2 := by
      rw [← pow_add]; congr 1; dsimp [N]; omega
    rw [hpow]
    have hsq1 : (X + Y + Z) ^ 2 ≤ 1 := by nlinarith [add_nonneg (add_nonneg hX0 hY0) hZ0]
    nlinarith [pow_nonneg (add_nonneg (add_nonneg hX0 hY0) hZ0) (N - 2)]
  have hA : S ≤ ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * Y * Z * (X + Y + Z) ^ (N - 2) := by
    rw [← trinomial_sum_eq (N - 2) X Y Z, Finset.mul_sum]
    have hrew_S : S =
        ∑ i' ∈ Finset.range (N - 2 + 1), ∑ j' ∈ Finset.range (N - 2 + 1 - i'),
          ((N.factorial : ℝ) / (((N - 2 - i' - j').factorial : ℝ) * ((i' + 1).factorial : ℝ) * ((j' + 1).factorial : ℝ))) *
            X ^ (N - 2 - i' - j') * Y ^ (i' + 1) * Z ^ (j' + 1) := by
      dsimp [S]
      have hsub :
          (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
            ((N.factorial : ℝ) / (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
              X ^ (n - m₁ - m₂) * Y ^ (m₁ - 1) * Z ^ (m₂ - 1)) =
          ∑ m₁ ∈ Finset.Icc 2 (n - 2), ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
            ((N.factorial : ℝ) / (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
              X ^ (n - m₁ - m₂) * Y ^ (m₁ - 1) * Z ^ (m₂ - 1) := by
        symm
        refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hk' ↦ ?_)
        · simp only [Finset.mem_Icc] at hk ⊢; omega
        · have hempty : Finset.Icc 2 (n - k) = ∅ := by
            simp only [Finset.mem_Icc] at hk hk'; ext m; simp; omega
          rw [hempty, Finset.sum_empty]
      rw [hsub]
      refine Finset.sum_bij (fun m₁ _ ↦ m₁ - 2) (fun m₁ hm₁ ↦ ?_) (fun m₁ hm₁ m₁' hm₁' h ↦ ?_)
        (fun i' hi' ↦ ⟨i' + 2, ?_, by omega⟩) (fun m₁ hm₁ ↦ ?_)
      · simp only [Finset.mem_Icc, Finset.mem_range] at hm₁ ⊢; dsimp [N]; omega
      · simp only [Finset.mem_Icc] at hm₁ hm₁'; omega
      · simp only [Finset.mem_Icc, Finset.mem_range] at hi' ⊢; dsimp [N] at hi'; omega
      · refine Finset.sum_bij (fun m₂ _ ↦ m₂ - 2) (fun m₂ hm₂ ↦ ?_) (fun m₂ hm₂ m₂' hm₂' h ↦ ?_)
          (fun j' hj' ↦ ⟨j' + 2, ?_, by omega⟩) (fun m₂ hm₂ ↦ ?_)
        · simp only [Finset.mem_Icc, Finset.mem_range] at hm₁ hm₂ ⊢; dsimp [N]; omega
        · simp only [Finset.mem_Icc] at hm₂ hm₂'; omega
        · simp only [Finset.mem_Icc, Finset.mem_range] at hm₁ hj' ⊢; dsimp [N] at hj'; omega
        · simp only [Finset.mem_Icc] at hm₁ hm₂
          have e1 : n - m₁ - m₂ = N - 2 - (m₁ - 2) - (m₂ - 2) := by dsimp [N]; omega
          have e2 : m₁ - 1 = m₁ - 2 + 1 := by omega
          have e3 : m₂ - 1 = m₂ - 2 + 1 := by omega
          rw [e1, e2, e3]
    rw [hrew_S]
    refine Finset.sum_le_sum fun i' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j' _ ↦ ?_
    have hfacN : (N.factorial : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).factorial : ℝ) := by
      have hN2 : 2 ≤ N := by dsimp [N]; omega
      have hnat : N.factorial = N * (N - 1) * (N - 2).factorial := by
        obtain ⟨k, hk⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
        rw [hk]; simp [Nat.factorial_succ]; ring
      exact_mod_cast hnat
    have hfac_i : ((i' + 1).factorial : ℝ) = ((i' + 1 : ℕ) : ℝ) * (i'.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ i'
    have hfac_j : ((j' + 1).factorial : ℝ) = ((j' + 1 : ℕ) : ℝ) * (j'.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ j'
    have hge1 : (1 : ℝ) ≤ ((i' + 1 : ℕ) : ℝ) * ((j' + 1 : ℕ) : ℝ) := by
      have hi1 : (1 : ℝ) ≤ ((i' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i'
      have hj1 : (1 : ℝ) ≤ ((j' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j'
      nlinarith
    have hcoef :
        (N.factorial : ℝ) / (((N - 2 - i' - j').factorial : ℝ) * ((i' + 1).factorial : ℝ) * ((j' + 1).factorial : ℝ)) ≤
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
          (((N - 2).factorial : ℝ) / (((N - 2 - i' - j').factorial : ℝ) * (i'.factorial : ℝ) * (j'.factorial : ℝ))) := by
      rw [hfacN, hfac_i, hfac_j]
      have hpos1 : 0 < ((N - 2 - i' - j').factorial : ℝ) * (i'.factorial : ℝ) * (j'.factorial : ℝ) := by positivity
      have hrew_l :
          (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).factorial : ℝ) /
            (((N - 2 - i' - j').factorial : ℝ) * (((i' + 1 : ℕ) : ℝ) * (i'.factorial : ℝ)) *
              (((j' + 1 : ℕ) : ℝ) * (j'.factorial : ℝ))) =
          (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
            (((N - 2).factorial : ℝ) / (((N - 2 - i' - j').factorial : ℝ) * (i'.factorial : ℝ) * (j'.factorial : ℝ)))) /
            (((i' + 1 : ℕ) : ℝ) * ((j' + 1 : ℕ) : ℝ)) := by
        field_simp
      rw [hrew_l]
      exact div_le_self (by positivity) hge1
    calc
      ((N.factorial : ℝ) / (((N - 2 - i' - j').factorial : ℝ) * ((i' + 1).factorial : ℝ) * ((j' + 1).factorial : ℝ))) *
          X ^ (N - 2 - i' - j') * Y ^ (i' + 1) * Z ^ (j' + 1)
        = ((N.factorial : ℝ) / (((N - 2 - i' - j').factorial : ℝ) * ((i' + 1).factorial : ℝ) * ((j' + 1).factorial : ℝ))) *
            (X ^ (N - 2 - i' - j') * Y ^ (i' + 1) * Z ^ (j' + 1)) := by ring
      _ ≤ (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
            (((N - 2).factorial : ℝ) / (((N - 2 - i' - j').factorial : ℝ) * (i'.factorial : ℝ) * (j'.factorial : ℝ)))) *
            (X ^ (N - 2 - i' - j') * Y ^ (i' + 1) * Z ^ (j' + 1)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * Y * Z *
            ((((N - 2).factorial : ℝ) / (((N - 2 - i' - j').factorial : ℝ) * (i'.factorial : ℝ) * (j'.factorial : ℝ))) *
              X ^ (N - 2 - i' - j') * Y ^ i' * Z ^ j') := by
        rw [pow_succ Y i', pow_succ Z j']; ring
  rw [min_mul_of_nonneg _ _ (pow_nonneg (add_nonneg (add_nonneg hX0 hY0) hZ0) (N - 2))]
  simpa [one_mul] using le_min hA hB

private theorem lintegral_mul_neg_log_Ioo_le {t0 : ℝ} (ht0 : 0 < t0) (ht1 : t0 ≤ 1) :
    (∫⁻ t in Ioo (0 : ℝ) t0, ENNReal.ofReal (t * (-Real.log t))) ≤
      ENNReal.ofReal (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0) := by
  let F : ℝ → ℝ := fun t ↦ t ^ 2 / 4 - t ^ 2 / 2 * Real.log t
  have hF_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ F t := by
    intro t ht
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
    dsimp [F]
    nlinarith [sq_nonneg t]
  have hstep : ∀ k : ℕ,
      (∫⁻ t in Ioc (t0 / ((k + 2 : ℕ) : ℝ)) t0, ENNReal.ofReal (t * (-Real.log t))) ≤
        ENNReal.ofReal (F t0) := by
    intro k
    let ε : ℝ := t0 / ((k + 2 : ℕ) : ℝ)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_lt : ε < t0 := by
      dsimp [ε]
      rw [div_lt_iff₀ (by positivity)]
      have h2 : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 2 by omega)
      nlinarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t * (-Real.log t)) (Icc ε t0) :=
      continuousOn_id.mul (Real.continuousOn_log.mono (fun t ht ↦ (hε_pos.trans_le ht.1).ne')).neg
    have hint : IntegrableOn (fun t : ℝ ↦ t * (-Real.log t)) (Ioc ε t0) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        mul_nonneg (hε_pos.trans ht.1).le (neg_nonneg.mpr (Real.log_nonpos (hε_pos.trans ht.1).le (ht.2.trans ht1))))]
    rw [← intervalIntegral.integral_of_le hε_lt.le]
    have hderiv : ∀ t ∈ uIcc ε t0, HasDerivAt F (t * (-Real.log t)) t := by
      intro t ht
      rw [uIcc_of_le hε_lt.le] at ht
      have htpos : t ≠ 0 := (hε_pos.trans_le ht.1).ne'
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (2 * t / 4) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 4
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (2 * t / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hd3 := hd1.sub (hd2.mul (Real.hasDerivAt_log htpos))
      have hEq : 2 * t / 4 - (2 * t / 2 * Real.log t + t ^ 2 / 2 * t⁻¹) = t * -Real.log t := by
        field_simp [htpos]; ring
      rw [← hEq]
      exact hd3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hε_lt.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hFε : 0 ≤ F ε := hF_nonneg ε ⟨hε_pos, hε_lt.trans_le ht1⟩
    linarith
  let s : ℕ → Set ℝ := fun k ↦ Ioc (t0 / ((k + 2 : ℕ) : ℝ)) t0
  have hs_mono : Monotone s := by
    intro a b hab t ht
    refine ⟨lt_of_le_of_lt ?_ ht.1, ht.2⟩
    refine div_le_div_of_nonneg_left ht0.le (by positivity) ?_
    exact_mod_cast (show a + 2 ≤ b + 2 by omega)
  have hunion : (⋃ k : ℕ, s k) = Ioc (0 : ℝ) t0 := by
    ext t
    simp only [mem_iUnion, mem_Ioc, s]
    constructor
    · rintro ⟨k, hk1, hk2⟩
      exact ⟨lt_trans (by positivity) hk1, hk2⟩
    · rintro ⟨htp, htt0⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (t0 / t)
      refine ⟨k, ?_, htt0⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : t0 / t < ((k + 2 : ℕ) : ℝ) := lt_trans hk (by push_cast; linarith)
      rw [div_lt_iff₀ htp] at h1
      linarith
  have hfn_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t * (-Real.log t))) := by fun_prop
  have hind_eq : (Ioc (0 : ℝ) t0).indicator (fun t : ℝ ↦ ENNReal.ofReal (t * (-Real.log t))) =
      ⨆ k : ℕ, (s k).indicator (fun t : ℝ ↦ ENNReal.ofReal (t * (-Real.log t))) := by
    ext t
    rw [iSup_apply]
    by_cases ht : t ∈ Ioc (0 : ℝ) t0
    · rw [indicator_of_mem ht]
      rw [← hunion, mem_iUnion] at ht
      rcases ht with ⟨k0, hk0⟩
      refine le_antisymm ?_ (iSup_le fun k ↦ indicator_le_self _ _ t)
      exact le_iSup_of_le k0 (by rw [indicator_of_mem hk0])
    · rw [indicator_of_notMem ht]
      symm
      rw [ENNReal.iSup_eq_zero]
      intro k
      have hnot : t ∉ s k := fun hk ↦ ht (hunion ▸ mem_iUnion.mpr ⟨k, hk⟩)
      rw [indicator_of_notMem hnot]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← lintegral_indicator measurableSet_Ioc, hind_eq]
  simp_rw [iSup_apply]
  rw [lintegral_iSup]
  · refine iSup_le fun k ↦ ?_
    rw [lintegral_indicator measurableSet_Ioc]
    exact hstep k
  · intro k; exact hfn_meas.indicator measurableSet_Ioc
  · intro a b hab t
    dsimp only
    by_cases ht : t ∈ s a
    · rw [indicator_of_mem ht, indicator_of_mem (hs_mono hab ht)]
    · rw [indicator_of_notMem ht]; exact zero_le

private noncomputable def mixedG (n : ℕ) (t : ℝ) : ℝ :=
  min ((((n - 2 : ℕ) : ℝ) * (((n - 2) - 1 : ℕ) : ℝ)) * t) 1 * (1 - t) ^ ((n - 2) - 2)

private theorem mixed_2d_step1 {n : ℕ} (hn : 5 ≤ n) :
    (∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
      ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (mixedIntegrand n a b)) ≤
    ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (mixedG n (x * y)) := by
  let N : ℕ := n - 2
  let φ : ℝ → ℝ := fun u ↦ u / (1 - u)
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext b
    simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos hu0 (sub_pos.mpr hu1)
    · intro hb
      refine ⟨b / (1 + b), ⟨div_pos hb (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have h1 : 1 - b / (1 + b) = 1 / (1 + b) := by field_simp [show 1 + b ≠ 0 by linarith]; ring
      rw [h1]; field_simp [show 1 + b ≠ 0 by linarith]
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (1 / (1 - u) ^ 2) (Ioo 0 1) u := by
    intro u hu
    have h1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hd : HasDerivAt φ ((1 * (1 - u) - u * (-1)) / (1 - u) ^ 2) u :=
      (hasDerivAt_id u).div hden h1
    have hEq : (1 * (1 - u) - u * (-1)) / (1 - u) ^ 2 = 1 / (1 - u) ^ 2 := by ring
    rw [← hEq]
    exact hd.hasDerivWithinAt
  have hinj : InjOn φ (Ioo (0 : ℝ) 1) := by
    intro u hu v hv heq
    have h1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have h2 : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
    dsimp [φ] at heq
    rw [div_eq_div_iff h1 h2] at heq; linarith
  calc
    (∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
      ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (mixedIntegrand n a b))
      ≤ ∫⁻ a in φ '' Ioo (0 : ℝ) 1,
          ∫⁻ b in φ '' Ioo (0 : ℝ) 1, ENNReal.ofReal (mixedIntegrand n a b) := by
        have hsub_dom : Ioc (0 : ℝ) (20 * (n : ℝ)) ⊆ φ '' Ioo (0 : ℝ) 1 := by
          rw [himg]; exact fun a ha ↦ ha.1
        refine (lintegral_mono_set hsub_dom).trans ?_
        refine setLIntegral_mono' (by rw [himg]; exact measurableSet_Ioi) fun a _ ↦ ?_
        exact lintegral_mono_set hsub_dom
    _ = ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (|1 / (1 - x) ^ 2|) *
            ∫⁻ y in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (|1 / (1 - y) ^ 2|) * ENNReal.ofReal (mixedIntegrand n (φ x) (φ y)) := by
        rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
        refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (mixedG n (x * y)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
        have hx0 : 0 < x := hx.1
        have hy0 : 0 < y := hy.1
        have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
        have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
        have hxy1 : 0 < 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
        have hφx : 0 < φ x := div_pos hx.1 hx1
        have hφy : 0 < φ y := div_pos hy.1 hy1
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpt := mixedIntegrand_le hn hφx hφy
        have h1a : 1 + φ x = 1 / (1 - x) := by dsimp [φ]; field_simp [hx1.ne']; ring
        have h1b : 1 + φ y = 1 / (1 - y) := by dsimp [φ]; field_simp [hy1.ne']; ring
        have h1ab : 1 + φ x + φ y = (1 - x * y) / ((1 - x) * (1 - y)) := by
          dsimp [φ]; field_simp [hx1.ne', hy1.ne']; ring
        have hXYZ : 1 / (1 + φ x + φ y) + φ y / ((1 + φ x) * (1 + φ x + φ y)) +
            φ x / ((1 + φ y) * (1 + φ x + φ y)) ≤ 1 - x * y := by
          rw [h1ab, h1a, h1b]
          dsimp [φ]
          have hrew : 1 / ((1 - x * y) / ((1 - x) * (1 - y))) +
              y / (1 - y) / (1 / (1 - x) * ((1 - x * y) / ((1 - x) * (1 - y)))) +
              x / (1 - x) / (1 / (1 - y) * ((1 - x * y) / ((1 - x) * (1 - y)))) =
              ((1 - x) * (1 - y) + y * (1 - x) ^ 2 + x * (1 - y) ^ 2) / (1 - x * y) := by
            field_simp [hx1.ne', hy1.ne', hxy1.ne']
          rw [hrew, div_le_iff₀ hxy1]
          have h4 : 0 ≤ x * y * (1 - x) * (1 - y) := by positivity
          have hid : (1 - x * y) * (1 - x * y) -
              ((1 - x) * (1 - y) + y * (1 - x) ^ 2 + x * (1 - y) ^ 2) =
              x * y * (1 - x) * (1 - y) := by ring
          linarith
        have hYZ : (φ y / ((1 + φ x) * (1 + φ x + φ y))) *
            (φ x / ((1 + φ y) * (1 + φ x + φ y))) ≤ x * y := by
          rw [h1ab, h1a, h1b]
          dsimp [φ]
          have hrew : y / (1 - y) / (1 / (1 - x) * ((1 - x * y) / ((1 - x) * (1 - y)))) *
              (x / (1 - x) / (1 / (1 - y) * ((1 - x * y) / ((1 - x) * (1 - y))))) =
              (x * y) * ((1 - x) ^ 2 * (1 - y) ^ 2 / (1 - x * y) ^ 2) := by
            field_simp [hx1.ne', hy1.ne', hxy1.ne']
          rw [hrew]
          have hfac : (1 - x) ^ 2 * (1 - y) ^ 2 / (1 - x * y) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            have hle1 : 1 - x ≤ 1 - x * y := by nlinarith [hx.1, hy.2]
            have hle2 : 1 - y ≤ 1 - x * y := by nlinarith [hy.1, hx.2]
            have hmul : (1 - x) * (1 - y) ≤ 1 - x * y := by nlinarith [hx.1, hy.1]
            nlinarith
          nlinarith [mul_nonneg hx.1.le hy.1.le]
        have hjac : (1 / (1 - x) ^ 2) * ((1 / (1 - y) ^ 2) / ((1 + φ x) * (1 + φ y) * (1 + φ x + φ y) ^ 2)) =
            (1 - x) * (1 - y) / (1 - x * y) ^ 2 := by
          rw [h1ab, h1a, h1b]
          field_simp [hx1.ne', hy1.ne', hxy1.ne']
        have hjac_le1 : (1 - x) * (1 - y) / (1 - x * y) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg (x - y), mul_nonneg (mul_nonneg hx1.le hy1.le) (show 0 ≤ x + y + x * y by nlinarith [hx.1, hy.1])]
        have hmin : min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (φ y / ((1 + φ x) * (1 + φ x + φ y))) *
            (φ x / ((1 + φ y) * (1 + φ x + φ y)))) 1 ≤ min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (x * y)) 1 := by
          refine min_le_min_right 1 ?_
          have hassoc : ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (φ y / ((1 + φ x) * (1 + φ x + φ y))) *
              (φ x / ((1 + φ y) * (1 + φ x + φ y))) =
              ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * ((φ y / ((1 + φ x) * (1 + φ x + φ y))) *
              (φ x / ((1 + φ y) * (1 + φ x + φ y)))) := by ring
          rw [hassoc]
          exact mul_le_mul_of_nonneg_left hYZ (by positivity)
        have hpow : (1 / (1 + φ x + φ y) + φ y / ((1 + φ x) * (1 + φ x + φ y)) +
            φ x / ((1 + φ y) * (1 + φ x + φ y))) ^ (N - 2) ≤ (1 - x * y) ^ (N - 2) :=
          pow_le_pow_left₀ (by positivity) hXYZ (N - 2)
        have hnum : min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (φ y / ((1 + φ x) * (1 + φ x + φ y))) *
            (φ x / ((1 + φ y) * (1 + φ x + φ y)))) 1 *
            (1 / (1 + φ x + φ y) + φ y / ((1 + φ x) * (1 + φ x + φ y)) +
            φ x / ((1 + φ y) * (1 + φ x + φ y))) ^ (N - 2) ≤ mixedG n (x * y) := by
          unfold mixedG
          exact mul_le_mul hmin hpow (by positivity) (le_min (by positivity) zero_le_one)
        have hpt' : mixedIntegrand n (φ x) (φ y) ≤
            min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (φ y / ((1 + φ x) * (1 + φ x + φ y))) *
              (φ x / ((1 + φ y) * (1 + φ x + φ y)))) 1 *
              (1 / (1 + φ x + φ y) + φ y / ((1 + φ x) * (1 + φ x + φ y)) +
                φ x / ((1 + φ y) * (1 + φ x + φ y))) ^ (N - 2) /
              ((1 + φ x) * (1 + φ y) * (1 + φ x + φ y) ^ 2) := by
          simpa [N] using hpt
        have hmul_le := mul_le_mul_of_nonneg_left (a := 1 / (1 - x) ^ 2)
          (mul_le_mul_of_nonneg_left (a := 1 / (1 - y) ^ 2) hpt' (by positivity)) (by positivity)
        have hrew_rhs :
            1 / (1 - x) ^ 2 * (1 / (1 - y) ^ 2 *
              (min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (φ y / ((1 + φ x) * (1 + φ x + φ y))) *
                (φ x / ((1 + φ y) * (1 + φ x + φ y)))) 1 *
                (1 / (1 + φ x + φ y) + φ y / ((1 + φ x) * (1 + φ x + φ y)) +
                  φ x / ((1 + φ y) * (1 + φ x + φ y))) ^ (N - 2) /
                ((1 + φ x) * (1 + φ y) * (1 + φ x + φ y) ^ 2))) =
            ((1 / (1 - x) ^ 2) * ((1 / (1 - y) ^ 2) / ((1 + φ x) * (1 + φ y) * (1 + φ x + φ y) ^ 2))) *
              (min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (φ y / ((1 + φ x) * (1 + φ x + φ y))) *
                (φ x / ((1 + φ y) * (1 + φ x + φ y)))) 1 *
                (1 / (1 + φ x + φ y) + φ y / ((1 + φ x) * (1 + φ x + φ y)) +
                  φ x / ((1 + φ y) * (1 + φ x + φ y))) ^ (N - 2)) := by ring
        rw [hrew_rhs, hjac] at hmul_le
        refine hmul_le.trans ?_
        calc
          (1 - x) * (1 - y) / (1 - x * y) ^ 2 *
              (min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (φ y / ((1 + φ x) * (1 + φ x + φ y))) *
                (φ x / ((1 + φ y) * (1 + φ x + φ y)))) 1 *
                (1 / (1 + φ x + φ y) + φ y / ((1 + φ x) * (1 + φ x + φ y)) +
                  φ x / ((1 + φ y) * (1 + φ x + φ y))) ^ (N - 2))
            ≤ 1 * mixedG n (x * y) := mul_le_mul hjac_le1 hnum (by positivity) zero_le_one
          _ = mixedG n (x * y) := one_mul _

private theorem mixed_2d_step2 (n : ℕ) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (mixedG n (x * y))) =
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (mixedG n t) * ENNReal.ofReal (-Real.log t) := by
  have hg_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (mixedG n t)) := by
    unfold mixedG; fun_prop
  have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
      (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (mixedG n (x * y))) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ({p : ℝ × ℝ | p.2 < p.1}).indicator
          (fun p ↦ ENNReal.ofReal (1 / p.1) * ENNReal.ofReal (mixedG n p.2)) (x, t) := by
    intro x hx
    have hmul_img : (fun y : ℝ ↦ x * y) '' Ioo (0 : ℝ) 1 = Ioo 0 x := by
      ext t
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        exact ⟨mul_pos hx.1 hy0, by nlinarith [hx.1]⟩
      · rintro ⟨ht0, htx⟩
        exact ⟨t / x, ⟨div_pos ht0 hx.1, (div_lt_one hx.1).mpr htx⟩, mul_div_cancel₀ t hx.1.ne'⟩
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1) (f := fun y : ℝ ↦ x * y)
      (f' := fun _ ↦ x) measurableSet_Ioo
      (fun y _ ↦ by simpa using ((hasDerivAt_id y).const_mul x).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hx.1.ne' h)
      (fun t ↦ ENNReal.ofReal (mixedG n t))
    rw [hmul_img] at hchg
    have hmul_inv : ENNReal.ofReal (1 / x) * (∫⁻ t in Ioo 0 x, ENNReal.ofReal (mixedG n t)) =
        ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (mixedG n (x * y)) := by
      rw [hchg, abs_of_pos hx.1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg zero_le_one hx.1.le), one_div_mul_cancel hx.1.ne',
        ENNReal.ofReal_one, one_mul]
    rw [← hmul_inv, ← lintegral_const_mul _ hg_meas]
    have hmeas_lt : MeasurableSet {t : ℝ | t < x} := measurableSet_lt measurable_id measurable_const
    have hsub : Ioo (0 : ℝ) 1 ∩ {t : ℝ | t < x} = Ioo 0 x := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hx.2⟩, h2⟩⟩
    have hind_eq : ∀ t, ({p : ℝ × ℝ | p.2 < p.1}).indicator
        (fun p ↦ ENNReal.ofReal (1 / p.1) * ENNReal.ofReal (mixedG n p.2)) (x, t) =
        ({t : ℝ | t < x}).indicator (fun t ↦ ENNReal.ofReal (1 / x) * ENNReal.ofReal (mixedG n t)) t := by
      intro t; by_cases h : t < x <;> simp [h]
    simp_rw [hind_eq]
    rw [lintegral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt, inter_comm, hsub]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hprod_meas : Measurable (fun p : ℝ × ℝ ↦
      ({p : ℝ × ℝ | p.2 < p.1}).indicator
        (fun p ↦ ENNReal.ofReal (1 / p.1) * ENNReal.ofReal (mixedG n p.2)) p) := by
    refine Measurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
    exact (measurable_const.div measurable_fst).ennreal_ofReal.mul (hg_meas.comp measurable_snd)
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hmeas_gt : MeasurableSet {x : ℝ | t < x} := measurableSet_lt measurable_const measurable_id
  have hind_eq : ∀ x, ({p : ℝ × ℝ | p.2 < p.1}).indicator
      (fun p ↦ ENNReal.ofReal (1 / p.1) * ENNReal.ofReal (mixedG n p.2)) (x, t) =
      ({x : ℝ | t < x}).indicator (fun x ↦ ENNReal.ofReal (1 / x) * ENNReal.ofReal (mixedG n t)) x := by
    intro x; by_cases h : t < x <;> simp [h]
  simp_rw [hind_eq]
  rw [lintegral_indicator hmeas_gt, Measure.restrict_restrict hmeas_gt]
  have hsub : {x : ℝ | t < x} ∩ Ioo (0 : ℝ) 1 = Ioo t 1 := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht.1.trans h1, h2⟩⟩
  rw [hsub, lintegral_mul_const _ (by fun_prop), mul_comm]
  congr 1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_inv_Ioc ht.1 ht.2.le,
    Real.log_div one_ne_zero ht.1.ne', Real.log_one, zero_sub]

private theorem mixed_2d_step3 {n : ℕ} (hn : 5 ≤ n) :
    let N : ℕ := n - 2
    let t0 : ℝ := 1 / (N : ℝ) ^ 2
    (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (mixedG n t) * ENNReal.ofReal (-Real.log t)) ≤
    ENNReal.ofReal (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0) +
      (2 * Real.log (N : ℝ)) / ((N - 1 : ℕ) : ℝ)) := by
  intro N t0
  have hN3 : 3 ≤ N := by dsimp [N]; omega
  have ht0_pos : 0 < t0 := by dsimp [t0]; positivity
  have ht0_lt1 : t0 < 1 := by
    dsimp [t0]
    rw [div_lt_one (by positivity)]
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    nlinarith
  have hunion : Ioo (0 : ℝ) 1 = Ioo 0 t0 ∪ Ico t0 1 := by
    ext t; simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hlt : t < t0
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨le_of_not_gt hlt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans ht0_lt1⟩
      · exact ⟨ht0_pos.trans_le h1, h2⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) t0) (Ico t0 1) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [hunion, lintegral_union measurableSet_Ico hdisj]
  have hpart1 :
      (∫⁻ t in Ioo (0 : ℝ) t0, ENNReal.ofReal (mixedG n t) * ENNReal.ofReal (-Real.log t)) ≤
      ENNReal.ofReal (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0)) := by
    calc
      (∫⁻ t in Ioo (0 : ℝ) t0, ENNReal.ofReal (mixedG n t) * ENNReal.ofReal (-Real.log t))
        ≤ ∫⁻ t in Ioo (0 : ℝ) t0,
            ENNReal.ofReal ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * ENNReal.ofReal (t * (-Real.log t)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
          have ht0' : 0 < t := ht.1
          have ht1 : t < 1 := ht.2.trans ht0_lt1
          have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht1.le)
          have hmg_nn : 0 ≤ mixedG n t := by
            unfold mixedG
            exact mul_nonneg (le_min (by positivity) zero_le_one) (pow_nonneg (sub_nonneg.mpr ht1.le) _)
          rw [← ENNReal.ofReal_mul hmg_nn, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hg_le : mixedG n t ≤ ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * t := by
            unfold mixedG
            have hpow1 : (1 - t) ^ (N - 2) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht1.le) (by linarith [ht.1])
            calc
              min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * t) 1 * (1 - t) ^ (N - 2)
                ≤ (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * t) * 1 :=
                  mul_le_mul (min_le_left _ _) hpow1 (pow_nonneg (sub_nonneg.mpr ht1.le) _) (by positivity)
              _ = ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * t := mul_one _
          nlinarith
      _ = ENNReal.ofReal ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
            ∫⁻ t in Ioo (0 : ℝ) t0, ENNReal.ofReal (t * (-Real.log t)) :=
        lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
            ENNReal.ofReal (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0) :=
        mul_le_mul' le_rfl (lintegral_mul_neg_log_Ioo_le ht0_pos ht0_lt1.le)
      _ = ENNReal.ofReal (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
  have hpart2 :
      (∫⁻ t in Ico t0 1, ENNReal.ofReal (mixedG n t) * ENNReal.ofReal (-Real.log t)) ≤
      ENNReal.ofReal ((2 * Real.log (N : ℝ)) / ((N - 1 : ℕ) : ℝ)) := by
    have hlog_t0 : -Real.log t0 = 2 * Real.log (N : ℝ) := by
      dsimp [t0]
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, neg_neg, Real.log_pow]
      push_cast; ring
    have hNlog_nn : 0 ≤ 2 * Real.log (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      exact mul_nonneg zero_le_two (Real.log_nonneg hN1)
    calc
      (∫⁻ t in Ico t0 1, ENNReal.ofReal (mixedG n t) * ENNReal.ofReal (-Real.log t))
        ≤ ∫⁻ t in Ico t0 1, ENNReal.ofReal (2 * Real.log (N : ℝ)) * ENNReal.ofReal ((1 - t) ^ (N - 2)) := by
          refine setLIntegral_mono' measurableSet_Ico fun t ht ↦ ?_
          have hlog_le : -Real.log t ≤ 2 * Real.log (N : ℝ) := by
            rw [← hlog_t0]
            exact neg_le_neg (Real.log_le_log ht0_pos ht.1)
          have hg_le : mixedG n t ≤ (1 - t) ^ (N - 2) := by
            unfold mixedG
            calc
              min (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * t) 1 * (1 - t) ^ (N - 2)
                ≤ 1 * (1 - t) ^ (N - 2) :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (sub_nonneg.mpr ht.2.le) _)
              _ = (1 - t) ^ (N - 2) := one_mul _
          rw [mul_comm (ENNReal.ofReal (2 * Real.log (N : ℝ)))]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hg_le) (ENNReal.ofReal_le_ofReal hlog_le)
      _ = ENNReal.ofReal (2 * Real.log (N : ℝ)) * ∫⁻ t in Ico t0 1, ENNReal.ofReal ((1 - t) ^ (N - 2)) :=
        lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (2 * Real.log (N : ℝ)) * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (N - 2)) := by
        refine mul_le_mul' le_rfl ?_
        rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
        exact lintegral_mono_set (fun t ht ↦ ⟨ht0_pos.trans ht.1, ht.2⟩)
      _ = ENNReal.ofReal (2 * Real.log (N : ℝ)) * ENNReal.ofReal (1 / ((N - 1 : ℕ) : ℝ)) := by
        congr 1
        have hcont : Continuous (fun t : ℝ ↦ (1 - t) ^ (N - 2)) := by fun_prop
        rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ pow_nonneg (sub_nonneg.mpr ht.2) _)]
        rw [← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (N - 2)) 1, sub_self, sub_zero,
          integral_pow, one_pow, zero_pow (by omega), sub_zero]
        congr 1
        have hidx : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show N - 2 + 1 = N - 1 by omega)
        rw [hidx]
      _ = ENNReal.ofReal ((2 * Real.log (N : ℝ)) / ((N - 1 : ℕ) : ℝ)) := by
        rw [← ENNReal.ofReal_mul hNlog_nn, mul_one_div]
  have hnn1 : 0 ≤ ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0) := by
    have hlog : Real.log t0 ≤ 0 := Real.log_nonpos ht0_pos.le ht0_lt1.le
    refine mul_nonneg (by positivity) ?_
    nlinarith [sq_nonneg t0]
  have hnn2 : 0 ≤ (2 * Real.log (N : ℝ)) / ((N - 1 : ℕ) : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hN1)) (by positivity)
  rw [ENNReal.ofReal_add hnn1 hnn2]
  exact add_le_add hpart1 hpart2

theorem mixed_2d_integral_le {n : ℕ} (hn : 5 ≤ n) :
    ENNReal.ofReal ((n - 1 : ℝ)) *
      (∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
        ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (mixedIntegrand n a b)) ≤
      ENNReal.ofReal (8 * Real.log ((n : ℝ) + 2)) := by
  let N : ℕ := n - 2
  let t0 : ℝ := 1 / (N : ℝ) ^ 2
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    ENNReal.ofReal ((n - 1 : ℝ)) *
        (∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
          ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (mixedIntegrand n a b))
      ≤ ENNReal.ofReal ((n - 1 : ℝ)) *
          ENNReal.ofReal (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0) +
            (2 * Real.log (N : ℝ)) / ((N - 1 : ℕ) : ℝ)) :=
      mul_le_mul' le_rfl ((mixed_2d_step1 hn).trans ((mixed_2d_step2 n).symm ▸ mixed_2d_step3 hn))
    _ = ENNReal.ofReal (((n - 1 : ℝ)) *
          (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0) +
            (2 * Real.log (N : ℝ)) / ((N - 1 : ℕ) : ℝ))) :=
      (ENNReal.ofReal_mul (by linarith)).symm
    _ ≤ ENNReal.ofReal (8 * Real.log ((n : ℝ) + 2)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hNR : (N : ℝ) = (n : ℝ) - 2 := by dsimp [N]; rw [Nat.cast_sub (by omega)]; norm_num
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hN1R : ((N - 1 : ℕ) : ℝ) = (n : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), hNR]; ring
      have hlog_t0 : -Real.log t0 = 2 * Real.log (N : ℝ) := by
        dsimp [t0]
        rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, neg_neg, Real.log_pow]
        push_cast; ring
      have hlogN_le : Real.log (N : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      have hlog7 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
        have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := (Real.exp_one_lt_d9.le).trans (by linarith)
        calc
          (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) h3
      have hterm1 : ((n - 1 : ℝ)) * (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0)) ≤
          2 * Real.log ((n : ℝ) + 2) := by
        have hrew : ((n - 1 : ℝ)) * (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0)) =
            ((n - 1 : ℝ) * (n - 3 : ℝ) / ((n - 2 : ℝ) ^ 3)) * (1 / 4 + Real.log (N : ℝ)) := by
          have hlog_eq : Real.log t0 = -(2 * Real.log (N : ℝ)) := by linarith [hlog_t0]
          have hsub : t0 ^ 2 / 4 - t0 ^ 2 / 2 * Real.log t0 = t0 ^ 2 * (1 / 4 + Real.log (N : ℝ)) := by
            rw [hlog_eq]; ring
          rw [hsub]
          dsimp [t0]
          rw [hNR, hN1R]
          have hne : (n : ℝ) - 2 ≠ 0 := by linarith
          field_simp [hne]
        rw [hrew]
        have hfrac : (n - 1 : ℝ) * (n - 3 : ℝ) / ((n - 2 : ℝ) ^ 3) ≤ 1 / 3 := by
          rw [div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < (n : ℝ) - 2) 3)]
          have hd : 0 ≤ (n : ℝ) - 5 := by linarith
          have h3 : 0 ≤ ((n : ℝ) - 5) ^ 3 + 6 * ((n : ℝ) - 5) ^ 2 + 9 * ((n : ℝ) - 5) + 3 := by
            positivity
          have hid : (1 / 3 : ℝ) * ((n : ℝ) - 2) ^ 3 - (n - 1 : ℝ) * (n - 3 : ℝ) =
              (((n : ℝ) - 5) ^ 3 + 6 * ((n : ℝ) - 5) ^ 2 + 9 * ((n : ℝ) - 5) + 3) / 3 := by ring
          linarith
        have hmid : (1 / 4 + Real.log (N : ℝ)) ≤ 2 * Real.log ((n : ℝ) + 2) := by linarith
        calc
          ((n - 1 : ℝ) * (n - 3 : ℝ) / ((n - 2 : ℝ) ^ 3)) * (1 / 4 + Real.log (N : ℝ))
            ≤ (1 / 3) * (2 * Real.log ((n : ℝ) + 2)) :=
              mul_le_mul hfrac hmid (by linarith) (by norm_num)
          _ ≤ 2 * Real.log ((n : ℝ) + 2) := by linarith
      have hterm2 : ((n - 1 : ℝ)) * ((2 * Real.log (N : ℝ)) / ((N - 1 : ℕ) : ℝ)) ≤
          6 * Real.log ((n : ℝ) + 2) := by
        rw [hN1R]
        have hpos : 0 < (n : ℝ) - 3 := by linarith
        have hrat : (n - 1 : ℝ) / ((n : ℝ) - 3) ≤ 3 := by
          rw [div_le_iff₀ hpos]; linarith
        have hrew : (n - 1 : ℝ) * (2 * Real.log (N : ℝ) / ((n : ℝ) - 3)) =
            ((n - 1 : ℝ) / ((n : ℝ) - 3)) * (2 * Real.log (N : ℝ)) := by ring
        rw [hrew]
        nlinarith
      linarith

-- Section 5b: Coordinate evaluation, Regime 0 bound, Regime 1 men/women disintegration

private theorem splitProfileEquiv_apply {n : ℕ} (π : Matching n) (A B : Finset (Fin n))
    (hc : IsCompatiblePartition π A B) (x : ScoreProfile n) :
    let e := splitProfileEquiv π A B hc x
    (∀ j : Fin n, e.1.1.1 j = x (.inr j) (if j ∈ A then π.symm j else j)) ∧
    (∀ j : {j : Fin n // j ∈ A}, e.1.1.2.1 j = x (.inr j.1) j.1) ∧
    (∀ j : {j : Fin n // j ∈ B}, e.1.1.2.2 j = x (.inr j.1) (π.symm j.1)) ∧
    (∀ i : Fin n, e.1.2.1 i = x (.inl i) (if i ∈ B then π i else i)) ∧
    (∀ i : {i : Fin n // i ∈ A ∪ B}, e.1.2.2 i = x (.inl i.1) (if i.1 ∈ B then i.1 else π i.1)) ∧
    (∀ p : UnmatchedPair π, e.2 p = (x (.inl p.1.1) p.1.2, x (.inr p.1.2) p.1.1)) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun p ↦ ?_⟩
  all_goals
    rfl

theorem orientedEvent_regime0_le {n : ℕ} (π : Matching n) (A B : Finset (Fin n))
    (hc : IsCompatiblePartition π A B) :
    continuousScoreLaw n
      (OrientedEvent π A B ∩ {x | menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20}) ≤
      ENNReal.ofReal ((((1 : ℝ) / 20) ^ n / (n.factorial : ℝ)) ^ 2) := by
  classical
  let E_box : Set (ScoreProfile n) := {x | ∀ r j, x r j ∈ Icc (0 : ℝ) 1}
  have hae : ((OrientedEvent π A B ∩ {x | menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20}) : Set (ScoreProfile n)) =ᵐ[continuousScoreLaw n]
      ((OrientedEvent π A B ∩ {x | menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20}) ∩ E_box : Set (ScoreProfile n)) := by
    filter_upwards [ae_scores_mem_Icc n] with x hx
    exact propext ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  rw [measure_congr hae]
  let S_target : Set ((WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π) :=
    ((scoreSimplex n (1 / 20) ×ˢ (Set.univ : Set (({j // j ∈ A} → ℝ) × ({j // j ∈ B} → ℝ)))) ×ˢ
     (scoreSimplex n (1 / 20) ×ˢ (Set.univ : Set ({i // i ∈ A ∪ B} → ℝ)))) ×ˢ
    (Set.univ : Set (UnmatchedSpace π))
  have hS_meas : MeasurableSet S_target :=
    (((measurableSet_scoreSimplex n (1 / 20)).prod MeasurableSet.univ).prod
      ((measurableSet_scoreSimplex n (1 / 20)).prod MeasurableSet.univ)).prod MeasurableSet.univ
  have hsub : (OrientedEvent π A B ∩ {x | menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20}) ∩ E_box ⊆
      (splitProfileEquiv π A B hc) ⁻¹' S_target := by
    intro x ⟨⟨hor, hm, hw⟩, hbox⟩
    have hev := splitProfileEquiv_apply π A B hc x
    have hhs := isCompatiblePartition_symm hc
    have hv_simp : (splitProfileEquiv π A B hc x).1.1.1 ∈ scoreSimplex n (1 / 20) := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [hev.1 j]; exact (hbox _ _).1
      · have hsum_eq : ∑ j : Fin n, (splitProfileEquiv π A B hc x).1.1.1 j = womenMinSum π x := by
          unfold womenMinSum
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hev.1 j]
          by_cases hjA : j ∈ A
          · simp only [hjA, ↓reduceIte]
            exact (min_eq_right (hor.2.2.1 j hjA).2.le).symm
          · simp only [hjA, ↓reduceIte]
            by_cases hjB : j ∈ B
            · exact (min_eq_left (hor.2.2.2 j hjB).2.le).symm
            · have hfix : π.symm j = j := hhs.2.2 j (by simp [hjA, hjB])
              simp [hfix]
        rw [hsum_eq]; exact hw.le
    have hu_simp : (splitProfileEquiv π A B hc x).1.2.1 ∈ scoreSimplex n (1 / 20) := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [hev.2.2.2.1 i]; exact (hbox _ _).1
      · have hsum_eq : ∑ i : Fin n, (splitProfileEquiv π A B hc x).1.2.1 i = menMinSum π x := by
          unfold menMinSum
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hev.2.2.2.1 i]
          by_cases hiB : i ∈ B
          · simp only [hiB, ↓reduceIte]
            exact (min_eq_right (hor.2.2.2 i hiB).1.le).symm
          · simp only [hiB, ↓reduceIte]
            by_cases hiA : i ∈ A
            · exact (min_eq_left (hor.2.2.1 i hiA).1.le).symm
            · have hfix : π i = i := hc.2.2.2.1 i (by simp [hiA, hiB])
              simp [hfix]
        rw [hsum_eq]; exact hm.le
    exact ⟨⟨⟨hv_simp, trivial⟩, ⟨hu_simp, trivial⟩⟩, trivial⟩
  have hpi_le : (Measure.pi fun _ : Fin n ↦ unitScoreLaw) (scoreSimplex n (1 / 20)) ≤
      volume (scoreSimplex n (1 / 20)) := by
    have hlaw : (Measure.pi fun _ : Fin n ↦ unitScoreLaw) =
        (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) := by
      rw [volume_pi, Measure.restrict_pi_pi]; rfl
    rw [hlaw]
    exact Measure.restrict_le_self _
  calc
    continuousScoreLaw n ((OrientedEvent π A B ∩ {x | menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20}) ∩ E_box)
      ≤ continuousScoreLaw n ((splitProfileEquiv π A B hc) ⁻¹' S_target) := measure_mono hsub
    _ = (((womenLaw n A B).prod (menLaw n A B)).prod (unmatchedLaw π)) S_target :=
        (measurePreserving_splitProfileEquiv π A B hc).measure_preimage hS_meas.nullMeasurableSet
    _ = ((Measure.pi fun _ : Fin n ↦ unitScoreLaw) (scoreSimplex n (1 / 20))) *
        ((Measure.pi fun _ : Fin n ↦ unitScoreLaw) (scoreSimplex n (1 / 20))) := by
        simp [S_target, womenLaw, menLaw, Measure.prod_prod]
    _ ≤ volume (scoreSimplex n (1 / 20)) * volume (scoreSimplex n (1 / 20)) :=
        mul_le_mul' hpi_le hpi_le
    _ = ENNReal.ofReal ((((1 : ℝ) / 20) ^ n / (n.factorial : ℝ)) ^ 2) := by
        rw [volume_scoreSimplex n (by norm_num), ← ENNReal.ofReal_mul (by positivity), sq]

-- Regime 1: Men's integral bound given women's matched scores

noncomputable def C0 : ℝ := (64 * Real.exp 4) ^ 3

theorem C0_pos : 0 < C0 := by unfold C0; positivity

def womenDom (n : ℕ) (A B : Finset (Fin n)) : Set (WomenSpace n A B) :=
  {w | (∀ j, w.1 j ∈ Icc (0 : ℝ) 1) ∧
       (∀ j, w.2.1 j ∈ Icc (0 : ℝ) 1) ∧
       (∀ j, w.2.2 j ∈ Icc (0 : ℝ) 1) ∧
       (∀ j : {j // j ∈ A}, w.1 j.1 < w.2.1 j) ∧
       (∀ j : {j // j ∈ B}, w.1 j.1 < w.2.2 j) ∧
       (1 : ℝ) / 20 ≤ ∑ j : Fin n, w.1 j}

theorem measurableSet_womenDom (n : ℕ) (A B : Finset (Fin n)) :
    MeasurableSet (womenDom n A B) := by
  have hv (j : Fin n) : Measurable (fun w : WomenSpace n A B ↦ w.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hVA (j : {j // j ∈ A}) : Measurable (fun w : WomenSpace n A B ↦ w.2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hVB (j : {j // j ∈ B}) : Measurable (fun w : WomenSpace n A B ↦ w.2.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have h1 : MeasurableSet (⋂ j : Fin n, (fun w : WomenSpace n A B ↦ w.1 j) ⁻¹' Icc (0 : ℝ) 1) :=
    MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage (hv j)
  have h2 : MeasurableSet (⋂ j : {j // j ∈ A}, (fun w : WomenSpace n A B ↦ w.2.1 j) ⁻¹' Icc (0 : ℝ) 1) :=
    MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage (hVA j)
  have h3 : MeasurableSet (⋂ j : {j // j ∈ B}, (fun w : WomenSpace n A B ↦ w.2.2 j) ⁻¹' Icc (0 : ℝ) 1) :=
    MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage (hVB j)
  have h4 : MeasurableSet (⋂ j : {j // j ∈ A}, {w : WomenSpace n A B | w.1 j.1 < w.2.1 j}) :=
    MeasurableSet.iInter fun j ↦ measurableSet_lt (hv j.1) (hVA j)
  have h5 : MeasurableSet (⋂ j : {j // j ∈ B}, {w : WomenSpace n A B | w.1 j.1 < w.2.2 j}) :=
    MeasurableSet.iInter fun j ↦ measurableSet_lt (hv j.1) (hVB j)
  have h6 : MeasurableSet {w : WomenSpace n A B | (1 : ℝ) / 20 ≤ ∑ j : Fin n, w.1 j} :=
    measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun j _ ↦ hv j)
  have hset : womenDom n A B =
      (((((⋂ j : Fin n, (fun w : WomenSpace n A B ↦ w.1 j) ⁻¹' Icc (0 : ℝ) 1) ∩
        (⋂ j : {j // j ∈ A}, (fun w : WomenSpace n A B ↦ w.2.1 j) ⁻¹' Icc (0 : ℝ) 1)) ∩
        (⋂ j : {j // j ∈ B}, (fun w : WomenSpace n A B ↦ w.2.2 j) ⁻¹' Icc (0 : ℝ) 1)) ∩
        (⋂ j : {j // j ∈ A}, {w : WomenSpace n A B | w.1 j.1 < w.2.1 j})) ∩
        (⋂ j : {j // j ∈ B}, {w : WomenSpace n A B | w.1 j.1 < w.2.2 j})) ∩
        {w : WomenSpace n A B | (1 : ℝ) / 20 ≤ ∑ j : Fin n, w.1 j} := by
    ext w; simp [womenDom, mem_iInter, and_assoc]
  rw [hset]
  exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6

noncomputable def womenKernel (n : ℕ) (A B : Finset (Fin n)) (w : WomenSpace n A B) : ℝ≥0∞ :=
  let T := ∑ j : Fin n, w.1 j
  let dA := ∑ j : {j // j ∈ A}, (w.2.1 j - w.1 j.1)
  let dB := ∑ j : {j // j ∈ B}, (w.2.2 j - w.1 j.1)
  ENNReal.ofReal (C0 / ((T + dA + dB) ^ n * (T + dB) ^ A.card * (T + dA) ^ B.card))

theorem measurable_womenKernel (n : ℕ) (A B : Finset (Fin n)) :
    Measurable (womenKernel n A B) := by
  have hv (j : Fin n) : Measurable (fun w : WomenSpace n A B ↦ w.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hVA (j : {j // j ∈ A}) : Measurable (fun w : WomenSpace n A B ↦ w.2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hVB (j : {j // j ∈ B}) : Measurable (fun w : WomenSpace n A B ↦ w.2.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hT : Measurable (fun w : WomenSpace n A B ↦ ∑ j : Fin n, w.1 j) :=
    Finset.measurable_sum _ fun j _ ↦ hv j
  have hdA : Measurable (fun w : WomenSpace n A B ↦ ∑ j : {j // j ∈ A}, (w.2.1 j - w.1 j.1)) :=
    Finset.measurable_sum _ fun j _ ↦ (hVA j).sub (hv j.1)
  have hdB : Measurable (fun w : WomenSpace n A B ↦ ∑ j : {j // j ∈ B}, (w.2.2 j - w.1 j.1)) :=
    Finset.measurable_sum _ fun j _ ↦ (hVB j).sub (hv j.1)
  unfold womenKernel
  exact (measurable_const.div
    (((((hT.add hdA).add hdB).pow_const n).mul ((hT.add hdB).pow_const A.card)).mul ((hT.add hdA).pow_const B.card))).ennreal_ofReal

private noncomputable def wHighVal {n : ℕ} {A B : Finset (Fin n)} (w : WomenSpace n A B) (j : Fin n) : ℝ := by
  classical
  exact if hA : j ∈ A then w.2.1 ⟨j, hA⟩ else if hB : j ∈ B then w.2.2 ⟨j, hB⟩ else w.1 j

private noncomputable def wDyVal {n : ℕ} {A B : Finset (Fin n)} (w : WomenSpace n A B) (j : Fin n) : ℝ :=
  wHighVal w j - w.1 j

private noncomputable def mHighVal {n : ℕ} {A B : Finset (Fin n)} (m : MenSpace n A B) (i : Fin n) : ℝ := by
  classical
  exact if h : i ∈ A ∪ B then m.2 ⟨i, h⟩ else m.1 i

private noncomputable def mDxVal {n : ℕ} {A B : Finset (Fin n)} (m : MenSpace n A B) (i : Fin n) : ℝ :=
  mHighVal m i - m.1 i

private noncomputable def pairExp {n : ℕ} (A B : Finset (Fin n)) (w : WomenSpace n A B)
    (m : MenSpace n A B) (i j : Fin n) : ℝ := by
  classical
  exact m.1 i * wHighVal w j +
    mDxVal m i * (w.1 j + if (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ A) then wDyVal w j else 0)

theorem orientedEvent_regime1_le_women_lintegral {n : ℕ} (π : Matching n) (A B : Finset (Fin n))
    (hc : IsCompatiblePartition π A B) :
    continuousScoreLaw n (OrientedEvent π A B ∩ {x | (1 : ℝ) / 20 ≤ womenMinSum π x}) ≤
      ∫⁻ w in womenDom n A B, womenKernel n A B w ∂(womenLaw n A B) := by
  classical
  let E_box : Set (ScoreProfile n) := {x | ∀ r j, x r j ∈ Icc (0 : ℝ) 1}
  have hae : ((OrientedEvent π A B ∩ {x | (1 : ℝ) / 20 ≤ womenMinSum π x}) : Set (ScoreProfile n)) =ᵐ[continuousScoreLaw n]
      ((OrientedEvent π A B ∩ {x | (1 : ℝ) / 20 ≤ womenMinSum π x}) ∩ E_box : Set (ScoreProfile n)) := by
    filter_upwards [ae_scores_mem_Icc n] with x hx
    exact propext ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  rw [measure_congr hae]
  -- Define measurable outer event on split coordinates
  let m1Of (m : MenSpace n A B) (i : Fin n) : ℝ :=
    if hB : i ∈ B then m.2 ⟨i, Finset.mem_union_right _ hB⟩ else m.1 i
  let m2Of (m : MenSpace n A B) (i : Fin n) : ℝ :=
    if hB : i ∈ B then m.1 i else if hA : i ∈ A then m.2 ⟨i, Finset.mem_union_left _ hA⟩ else m.1 i
  let w1Of (w : WomenSpace n A B) (j : Fin n) : ℝ :=
    if hA : j ∈ A then w.2.1 ⟨j, hA⟩ else w.1 j
  let w2Of (w : WomenSpace n A B) (j : Fin n) : ℝ :=
    if hA : j ∈ A then w.1 j else if hB : j ∈ B then w.2.2 ⟨j, hB⟩ else w.1 j
  let menDom : Set (MenSpace n A B) :=
    {m | (∀ i, m.1 i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, m.2 i ∈ Icc (0 : ℝ) 1) ∧ (∀ i : {i // i ∈ A ∪ B}, m.1 i.1 < m.2 i)}
  let S_split : Set ((WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π) :=
    {q | q.1.1 ∈ womenDom n A B ∧ q.1.2 ∈ menDom ∧
      ∀ p : UnmatchedPair π,
        q.2 p ∈ nonblockingPairCell (m1Of q.1.2 p.1.1) (m2Of q.1.2 p.1.1)
          (w1Of q.1.1 p.1.2) (w2Of q.1.1 p.1.2)}
  have hS_meas : MeasurableSet S_split := by
    have hmenDom : MeasurableSet menDom := by
      have hu (i : Fin n) : Measurable (fun m : MenSpace n A B ↦ m.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      have hU (i : {i // i ∈ A ∪ B}) : Measurable (fun m : MenSpace n A B ↦ m.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      have h1 : MeasurableSet (((⋂ i : Fin n, (fun m : MenSpace n A B ↦ m.1 i) ⁻¹' Icc (0 : ℝ) 1) ∩
          (⋂ i : {i // i ∈ A ∪ B}, (fun m : MenSpace n A B ↦ m.2 i) ⁻¹' Icc (0 : ℝ) 1)) ∩
          (⋂ i : {i // i ∈ A ∪ B}, {m : MenSpace n A B | m.1 i.1 < m.2 i})) :=
        ((MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (hu i)).inter
          (MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (hU i))).inter
          (MeasurableSet.iInter fun i ↦ measurableSet_lt (hu i.1) (hU i))
      convert h1 using 1
      ext m; simp [menDom, and_assoc]
    have hm1 (i : Fin n) : Measurable (fun q : (WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π ↦ m1Of q.1.2 i) := by
      dsimp [m1Of]
      by_cases hB : i ∈ B
      · simp only [hB, ↓reduceDIte]
        exact (measurable_pi_apply (⟨i, Finset.mem_union_right _ hB⟩ : {k // k ∈ A ∪ B})).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
      · simp only [hB, ↓reduceDIte]
        exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hm2 (i : Fin n) : Measurable (fun q : (WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π ↦ m2Of q.1.2 i) := by
      dsimp [m2Of]
      by_cases hB : i ∈ B
      · simp only [hB]
        exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
      · simp only [hB]
        by_cases hA : i ∈ A
        · simp only [hA, ↓reduceDIte]
          exact (measurable_pi_apply (⟨i, Finset.mem_union_left _ hA⟩ : {k // k ∈ A ∪ B})).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
        · simp only [hA, ↓reduceDIte]
          exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hw1 (j : Fin n) : Measurable (fun q : (WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π ↦ w1Of q.1.1 j) := by
      dsimp [w1Of]
      by_cases hA : j ∈ A
      · simp only [hA, ↓reduceDIte]
        exact (measurable_pi_apply (⟨j, hA⟩ : {k // k ∈ A})).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      · simp only [hA, ↓reduceDIte]
        exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
    have hw2 (j : Fin n) : Measurable (fun q : (WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π ↦ w2Of q.1.1 j) := by
      dsimp [w2Of]
      by_cases hA : j ∈ A
      · simp only [hA]
        exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
      · simp only [hA]
        by_cases hB : j ∈ B
        · simp only [hB, ↓reduceDIte]
          exact (measurable_pi_apply (⟨j, hB⟩ : {k // k ∈ B})).comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
        · simp only [hB, ↓reduceDIte]
          exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
    have hcell (p : UnmatchedPair π) :
        MeasurableSet {q : (WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π |
          q.2 p ∈ nonblockingPairCell (m1Of q.1.2 p.1.1) (m2Of q.1.2 p.1.1)
            (w1Of q.1.1 p.1.2) (w2Of q.1.1 p.1.2)} := by
      have hz1 : Measurable (fun q : (WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π ↦ (q.2 p).1) :=
        measurable_fst.comp ((measurable_pi_apply p).comp measurable_snd)
      have hz2 : Measurable (fun q : (WomenSpace n A B × MenSpace n A B) × UnmatchedSpace π ↦ (q.2 p).2) :=
        measurable_snd.comp ((measurable_pi_apply p).comp measurable_snd)
      unfold nonblockingPairCell
      exact (((measurableSet_lt hz1 (hm1 p.1.1)).inter (measurableSet_lt hz2 (hw1 p.1.2))).compl).inter
        (((measurableSet_lt hz1 (hm2 p.1.1)).inter (measurableSet_lt hz2 (hw2 p.1.2))).compl)
    refine (((measurableSet_womenDom n A B).preimage (measurable_fst.comp measurable_fst)).inter
      (hmenDom.preimage (measurable_snd.comp measurable_fst))).inter
      (MeasurableSet.iInter hcell) |>.congr ?_
    ext q; simp [S_split, and_assoc]
  have hsub : (OrientedEvent π A B ∩ {x | (1 : ℝ) / 20 ≤ womenMinSum π x}) ∩ E_box ⊆
      (splitProfileEquiv π A B hc) ⁻¹' S_split := by
    intro x ⟨⟨hor, hw_ge⟩, hbox⟩
    have hev := splitProfileEquiv_apply π A B hc x
    have hhs := isCompatiblePartition_symm hc
    set q := splitProfileEquiv π A B hc x
    have hw_in : q.1.1 ∈ womenDom n A B := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · rw [hev.1 j]; exact hbox _ _
      · rw [hev.2.1 j]; exact hbox _ _
      · rw [hev.2.2.1 j]; exact hbox _ _
      · rw [hev.1 j.1, hev.2.1 j]; simp only [j.2, ↓reduceIte]; exact (hor.2.2.1 j.1 j.2).2
      · rw [hev.1 j.1, hev.2.2.1 j]
        have hjA : j.1 ∉ A := Finset.disjoint_right.mp hc.1 j.2
        simp only [hjA, ↓reduceIte]; exact (hor.2.2.2 j.1 j.2).2
      · have hsum_eq : ∑ j : Fin n, q.1.1.1 j = womenMinSum π x := by
          unfold womenMinSum
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hev.1 j]
          by_cases hjA : j ∈ A
          · simp only [hjA, ↓reduceIte]; exact (min_eq_right (hor.2.2.1 j hjA).2.le).symm
          · simp only [hjA, ↓reduceIte]
            by_cases hjB : j ∈ B
            · exact (min_eq_left (hor.2.2.2 j hjB).2.le).symm
            · have hfix : π.symm j = j := hhs.2.2 j (by simp [hjA, hjB])
              simp [hfix]
        rw [hsum_eq]; exact hw_ge
    have hm_in : q.1.2 ∈ menDom := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [hev.2.2.2.1 i]; exact hbox _ _
      · rw [hev.2.2.2.2.1 i]; exact hbox _ _
      · rw [hev.2.2.2.1 i.1, hev.2.2.2.2.1 i]
        by_cases hiB : i.1 ∈ B
        · simp only [hiB, ↓reduceIte]; exact (hor.2.2.2 i.1 hiB).1
        · simp only [hiB, ↓reduceIte]
          have hiA : i.1 ∈ A := by
            rcases Finset.mem_union.mp i.2 with hA | hB
            · exact hA
            · exact (hiB hB).elim
          exact (hor.2.2.1 i.1 hiA).1
    refine ⟨hw_in, hm_in, fun p ↦ ?_⟩
    have hm1_eq : m1Of q.1.2 p.1.1 = x (.inl p.1.1) p.1.1 := by
      dsimp [m1Of]
      by_cases hB : p.1.1 ∈ B
      · simp only [↓reduceDIte, hev.2.2.2.2.1, hB, ↓reduceIte]
      · simp only [↓reduceDIte, hev.2.2.2.1, hB, ↓reduceIte]
    have hm2_eq : m2Of q.1.2 p.1.1 = x (.inl p.1.1) (π p.1.1) := by
      dsimp [m2Of]
      by_cases hB : p.1.1 ∈ B
      · simp only [hev.2.2.2.1, hB, ↓reduceIte]
      · simp only [hB]
        by_cases hA : p.1.1 ∈ A
        · simp only [hA, ↓reduceDIte, hev.2.2.2.2.1, hB, ↓reduceIte]
        · simp only [hA, ↓reduceDIte, hev.2.2.2.1, hB, ↓reduceIte]
          rw [hc.2.2.2.1 p.1.1 (by simp [hA, hB])]
    have hw1_eq : w1Of q.1.1 p.1.2 = x (.inr p.1.2) p.1.2 := by
      dsimp [w1Of]
      by_cases hA : p.1.2 ∈ A
      · simp only [hA, ↓reduceDIte, hev.2.1]
      · simp only [↓reduceDIte, hev.1, hA, ↓reduceIte]
    have hw2_eq : w2Of q.1.1 p.1.2 = x (.inr p.1.2) (π.symm p.1.2) := by
      dsimp [w2Of]
      by_cases hA : p.1.2 ∈ A
      · simp only [hev.1, hA, ↓reduceIte]
      · simp only [hA]
        by_cases hB : p.1.2 ∈ B
        · simp only [hB, ↓reduceDIte, hev.2.2.1, ↓reduceIte]
        · simp only [hB, ↓reduceDIte, hev.1, hA, ↓reduceIte]
          rw [hhs.2.2 p.1.2 (by simp [hA, hB])]
    rw [hev.2.2.2.2.2 p, hm1_eq, hm2_eq, hw1_eq, hw2_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ hor.1 p.1.1 p.1.2 ⟨p.2.1.symm, h1, by simpa using h2⟩,
      fun ⟨h1, h2⟩ ↦ hor.2.1 p.1.1 p.1.2 ⟨p.2.2.symm, h1, h2⟩⟩
  have hpush : continuousScoreLaw n ((OrientedEvent π A B ∩ {x | (1 : ℝ) / 20 ≤ womenMinSum π x}) ∩ E_box) ≤
      ∫⁻ w, (∫⁻ m, unmatchedLaw π {z | ((w, m), z) ∈ S_split} ∂(menLaw n A B)) ∂(womenLaw n A B) := by
    calc
      continuousScoreLaw n ((OrientedEvent π A B ∩ {x | (1 : ℝ) / 20 ≤ womenMinSum π x}) ∩ E_box)
        ≤ continuousScoreLaw n ((splitProfileEquiv π A B hc) ⁻¹' S_split) := measure_mono hsub
      _ = (((womenLaw n A B).prod (menLaw n A B)).prod (unmatchedLaw π)) S_split :=
          (measurePreserving_splitProfileEquiv π A B hc).measure_preimage hS_meas.nullMeasurableSet
      _ = ∫⁻ wm, unmatchedLaw π (Prod.mk wm ⁻¹' S_split) ∂((womenLaw n A B).prod (menLaw n A B)) :=
          Measure.prod_apply hS_meas
      _ = ∫⁻ w, (∫⁻ m, unmatchedLaw π {z | ((w, m), z) ∈ S_split} ∂(menLaw n A B)) ∂(womenLaw n A B) := by
          exact lintegral_prod _ (measurable_measure_prodMk_left hS_meas).aemeasurable
  refine hpush.trans ?_
  rw [← lintegral_indicator (measurableSet_womenDom n A B)]
  refine lintegral_mono fun w ↦ ?_
  by_cases hw : w ∈ womenDom n A B
  · rw [indicator_of_mem hw]
    -- Bound inner integral over men for fixed w ∈ womenDom
    let α (i : Fin n) : ℝ :=
      ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i), wHighVal w j
    let β (i : Fin n) : ℝ :=
      ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i),
        (w.1 j + if (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ A) then wDyVal w j else 0)
    have hwHigh_Icc : ∀ j, wHighVal w j ∈ Icc (0 : ℝ) 1 := by
      intro j
      unfold wHighVal
      by_cases hA : j ∈ A
      · simp only [hA, ↓reduceDIte]; exact hw.2.1 ⟨j, hA⟩
      · simp only [hA, ↓reduceDIte]
        by_cases hB : j ∈ B
        · simp only [hB, ↓reduceDIte]; exact hw.2.2.1 ⟨j, hB⟩
        · simp only [hB, ↓reduceDIte]; exact hw.1 j
    have hwDy_nn : ∀ j, 0 ≤ wDyVal w j := by
      intro j
      unfold wDyVal wHighVal
      by_cases hA : j ∈ A
      · simp only [hA, ↓reduceDIte]; linarith [hw.2.2.2.1 ⟨j, hA⟩]
      · simp only [hA, ↓reduceDIte]
        by_cases hB : j ∈ B
        · simp only [hB, ↓reduceDIte]; linarith [hw.2.2.2.2.1 ⟨j, hB⟩]
        · simp only [hB, ↓reduceDIte, sub_self, le_refl]
    have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ Finset.sum_nonneg fun j _ ↦ (hwHigh_Icc j).1
    have hβ_nn : ∀ i, 0 ≤ β i := fun i ↦ Finset.sum_nonneg fun j _ ↦ by
      have hv0 := (hw.1 j).1
      split_ifs
      · linarith [hwDy_nn j]
      · linarith
    have hunmatched_le : ∀ m : MenSpace n A B,
        unmatchedLaw π {z | ((w, m), z) ∈ S_split} ≤
          ({m : MenSpace n A B | ∀ i : {i // i ∈ A ∪ B}, m.1 i.1 < m.2 i}).indicator
            (fun m ↦ (∏ i : Fin n, ENNReal.ofReal (Real.exp (-α i * m.1 i))) *
              (∏ i : {i // i ∈ A ∪ B}, ENNReal.ofReal (Real.exp (-β i.1 * (m.2 i - m.1 i.1))))) m := by
      intro m
      by_cases hm : m ∈ menDom
      · rw [indicator_of_mem (show m ∈ {m : MenSpace n A B | ∀ i : {i // i ∈ A ∪ B}, m.1 i.1 < m.2 i} from hm.2.2)]
        have hslice : {z : UnmatchedSpace π | ((w, m), z) ∈ S_split} =
            Set.univ.pi fun p : UnmatchedPair π ↦
              nonblockingPairCell (m1Of m p.1.1) (m2Of m p.1.1) (w1Of w p.1.2) (w2Of w p.1.2) := by
          ext z; simp [S_split, hw, hm, Set.mem_pi]
        rw [hslice, unmatchedLaw, Measure.pi_pi]
        have hpair_le : ∀ p : UnmatchedPair π,
            (unitScoreLaw.prod unitScoreLaw)
              (nonblockingPairCell (m1Of m p.1.1) (m2Of m p.1.1) (w1Of w p.1.2) (w2Of w p.1.2)) ≤
              ENNReal.ofReal (Real.exp (- pairExp A B w m p.1.1 p.1.2)) := by
          intro ⟨⟨i, j⟩, _⟩
          have hm1_Icc : m1Of m i ∈ Icc (0 : ℝ) 1 := by
            dsimp [m1Of]; split_ifs with hB; exact hm.2.1 _; exact hm.1 i
          have hm2_Icc : m2Of m i ∈ Icc (0 : ℝ) 1 := by
            dsimp [m2Of]; split_ifs with hB hA; exact hm.1 i; exact hm.2.1 _; exact hm.1 i
          have hw1_Icc : w1Of w j ∈ Icc (0 : ℝ) 1 := by
            dsimp [w1Of]; split_ifs with hA; exact hw.2.1 _; exact hw.1 j
          have hw2_Icc : w2Of w j ∈ Icc (0 : ℝ) 1 := by
            dsimp [w2Of]; split_ifs with hA hB; exact hw.1 j; exact hw.2.2.1 _; exact hw.1 j
          by_cases hiA : i ∈ A
          · have hiB : i ∉ B := Finset.disjoint_left.mp hc.1 hiA
            have hiAB : i ∈ A ∪ B := Finset.mem_union_left _ hiA
            have hm_lt : m.1 i ≤ m.2 ⟨i, hiAB⟩ := (hm.2.2 ⟨i, hiAB⟩).le
            have hm1e : m1Of m i = m.1 i := by dsimp [m1Of]; simp [hiB]
            have hm2e : m2Of m i = m.2 ⟨i, hiAB⟩ := by dsimp [m2Of]; simp [hiB, hiA]
            have hmdxe : mDxVal m i = m.2 ⟨i, hiAB⟩ - m.1 i := by
              unfold mDxVal mHighVal; simp [hiAB]
            by_cases hjB : j ∈ B
            · have hjA : j ∉ A := Finset.disjoint_right.mp hc.1 hjB
              have hw_lt : w.1 j ≤ w.2.2 ⟨j, hjB⟩ := (hw.2.2.2.2.1 ⟨j, hjB⟩).le
              have hw1e : w1Of w j = w.1 j := by dsimp [w1Of]; simp [hjA]
              have hw2e : w2Of w j = w.2.2 ⟨j, hjB⟩ := by dsimp [w2Of]; simp [hjA, hjB]
              have hsame := nonblockingPairCell_measure_same hm1_Icc hm2_Icc hw1_Icc hw2_Icc
                (Or.inl ⟨by rw [hm1e, hm2e]; exact hm_lt, by rw [hw1e, hw2e]; exact hw_lt⟩)
              refine hsame.trans (le_of_eq ?_)
              congr 2; rw [hm1e, hm2e, hw1e, hw2e, max_eq_right hm_lt, max_eq_right hw_lt]
              unfold pairExp wDyVal wHighVal; rw [hmdxe]; simp [hiA, hiB, hjA, hjB]; ring
            · by_cases hjA : j ∈ A
              · have hw_lt : w.1 j ≤ w.2.1 ⟨j, hjA⟩ := (hw.2.2.2.1 ⟨j, hjA⟩).le
                have hw1e : w1Of w j = w.2.1 ⟨j, hjA⟩ := by dsimp [w1Of]; simp [hjA]
                have hw2e : w2Of w j = w.1 j := by dsimp [w2Of]; simp [hjA]
                have hopp := nonblockingPairCell_measure_opp hm1_Icc hm2_Icc hw1_Icc hw2_Icc
                  (Or.inl ⟨by rw [hm1e, hm2e]; exact hm_lt, by rw [hw1e, hw2e]; exact hw_lt⟩)
                refine hopp.trans (le_of_eq ?_)
                congr 2
                rw [hm1e, hm2e, hw1e, hw2e, min_eq_left hm_lt, max_eq_right hm_lt,
                  min_eq_right hw_lt, max_eq_left hw_lt]
                unfold pairExp wHighVal; rw [hmdxe]; simp [hiA, hiB, hjA, hjB]
              · have hw1e : w1Of w j = w.1 j := by dsimp [w1Of]; simp [hjA]
                have hw2e : w2Of w j = w.1 j := by dsimp [w2Of]; simp [hjA, hjB]
                have hsame := nonblockingPairCell_measure_same hm1_Icc hm2_Icc hw1_Icc hw2_Icc
                  (Or.inl ⟨by rw [hm1e, hm2e]; exact hm_lt, by rw [hw1e, hw2e]⟩)
                refine hsame.trans (le_of_eq ?_)
                congr 2; rw [hm1e, hm2e, hw1e, hw2e, max_eq_right hm_lt, max_self]
                unfold pairExp wHighVal; rw [hmdxe]; simp [hiA, hiB, hjA, hjB]; ring
          · by_cases hiB : i ∈ B
            · have hiAB : i ∈ A ∪ B := Finset.mem_union_right _ hiB
              have hm_lt : m.1 i ≤ m.2 ⟨i, hiAB⟩ := (hm.2.2 ⟨i, hiAB⟩).le
              have hm1e : m1Of m i = m.2 ⟨i, hiAB⟩ := by dsimp [m1Of]; simp [hiB]
              have hm2e : m2Of m i = m.1 i := by dsimp [m2Of]; simp [hiB]
              have hmdxe : mDxVal m i = m.2 ⟨i, hiAB⟩ - m.1 i := by
                unfold mDxVal mHighVal; simp [hiAB]
              by_cases hjA : j ∈ A
              · have hjB : j ∉ B := Finset.disjoint_left.mp hc.1 hjA
                have hw_lt : w.1 j ≤ w.2.1 ⟨j, hjA⟩ := (hw.2.2.2.1 ⟨j, hjA⟩).le
                have hw1e : w1Of w j = w.2.1 ⟨j, hjA⟩ := by dsimp [w1Of]; simp [hjA]
                have hw2e : w2Of w j = w.1 j := by dsimp [w2Of]; simp [hjA]
                have hsame := nonblockingPairCell_measure_same hm1_Icc hm2_Icc hw1_Icc hw2_Icc
                  (Or.inr ⟨by rw [hm1e, hm2e]; exact hm_lt, by rw [hw1e, hw2e]; exact hw_lt⟩)
                refine hsame.trans (le_of_eq ?_)
                congr 2; rw [hm1e, hm2e, hw1e, hw2e, max_eq_left hm_lt, max_eq_left hw_lt]
                unfold pairExp wDyVal wHighVal; rw [hmdxe]; simp [hiA, hiB, hjA, hjB]; ring
              · by_cases hjB : j ∈ B
                · have hw_lt : w.1 j ≤ w.2.2 ⟨j, hjB⟩ := (hw.2.2.2.2.1 ⟨j, hjB⟩).le
                  have hw1e : w1Of w j = w.1 j := by dsimp [w1Of]; simp [hjA]
                  have hw2e : w2Of w j = w.2.2 ⟨j, hjB⟩ := by dsimp [w2Of]; simp [hjA, hjB]
                  have hopp := nonblockingPairCell_measure_opp hm1_Icc hm2_Icc hw1_Icc hw2_Icc
                    (Or.inr ⟨by rw [hm1e, hm2e]; exact hm_lt, by rw [hw1e, hw2e]; exact hw_lt⟩)
                  refine hopp.trans (le_of_eq ?_)
                  congr 2
                  rw [hm1e, hm2e, hw1e, hw2e, min_eq_right hm_lt, max_eq_left hm_lt,
                    min_eq_left hw_lt, max_eq_right hw_lt]
                  unfold pairExp wHighVal; rw [hmdxe]; simp [hiA, hiB, hjA, hjB]
                · have hw1e : w1Of w j = w.1 j := by dsimp [w1Of]; simp [hjA]
                  have hw2e : w2Of w j = w.1 j := by dsimp [w2Of]; simp [hjA, hjB]
                  have hsame := nonblockingPairCell_measure_same hm1_Icc hm2_Icc hw1_Icc hw2_Icc
                    (Or.inr ⟨by rw [hm1e, hm2e]; exact hm_lt, by rw [hw1e, hw2e]⟩)
                  refine hsame.trans (le_of_eq ?_)
                  congr 2; rw [hm1e, hm2e, hw1e, hw2e, max_eq_left hm_lt, max_self]
                  unfold pairExp wHighVal; rw [hmdxe]; simp [hiA, hiB, hjA, hjB]; ring
            · have hiAB : i ∉ A ∪ B := by simp [hiA, hiB]
              have hm1e : m1Of m i = m.1 i := by dsimp [m1Of]; simp [hiB]
              have hm2e : m2Of m i = m.1 i := by dsimp [m2Of]; simp [hiA, hiB]
              have hmdxe : mDxVal m i = 0 := by unfold mDxVal mHighVal; simp [hiAB]
              by_cases hjA : j ∈ A
              · have hw_lt : w.1 j ≤ w.2.1 ⟨j, hjA⟩ := (hw.2.2.2.1 ⟨j, hjA⟩).le
                have hw1e : w1Of w j = w.2.1 ⟨j, hjA⟩ := by dsimp [w1Of]; simp [hjA]
                have hw2e : w2Of w j = w.1 j := by dsimp [w2Of]; simp [hjA]
                have hsame := nonblockingPairCell_measure_same hm1_Icc hm2_Icc hw1_Icc hw2_Icc
                  (Or.inr ⟨by rw [hm1e, hm2e], by rw [hw1e, hw2e]; exact hw_lt⟩)
                refine hsame.trans (le_of_eq ?_)
                congr 2; rw [hm1e, hm2e, hw1e, hw2e, max_self, max_eq_left hw_lt]
                unfold pairExp wHighVal; rw [hmdxe]; simp [hjA]
              · by_cases hjB : j ∈ B
                · have hw_lt : w.1 j ≤ w.2.2 ⟨j, hjB⟩ := (hw.2.2.2.2.1 ⟨j, hjB⟩).le
                  have hw1e : w1Of w j = w.1 j := by dsimp [w1Of]; simp [hjA]
                  have hw2e : w2Of w j = w.2.2 ⟨j, hjB⟩ := by dsimp [w2Of]; simp [hjA, hjB]
                  have hsame := nonblockingPairCell_measure_same hm1_Icc hm2_Icc hw1_Icc hw2_Icc
                    (Or.inl ⟨by rw [hm1e, hm2e], by rw [hw1e, hw2e]; exact hw_lt⟩)
                  refine hsame.trans (le_of_eq ?_)
                  congr 2; rw [hm1e, hm2e, hw1e, hw2e, max_self, max_eq_right hw_lt]
                  unfold pairExp wHighVal; rw [hmdxe]; simp [hjA, hjB]
                · have hw1e : w1Of w j = w.1 j := by dsimp [w1Of]; simp [hjA]
                  have hw2e : w2Of w j = w.1 j := by dsimp [w2Of]; simp [hjA, hjB]
                  have hsame := nonblockingPairCell_measure_same hm1_Icc hm2_Icc hw1_Icc hw2_Icc
                    (Or.inl ⟨by rw [hm1e, hm2e], by rw [hw1e, hw2e]⟩)
                  refine hsame.trans (le_of_eq ?_)
                  congr 2; rw [hm1e, hm2e, hw1e, hw2e, max_self, max_self]
                  unfold pairExp wHighVal; rw [hmdxe]; simp [hjA, hjB]
        refine (Finset.prod_le_prod' fun p _ ↦ hpair_le p).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
          ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
          ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
          ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
        congr 2
        have hsum_unm : (∑ p : UnmatchedPair π, - pairExp A B w m p.1.1 p.1.2) =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i), - pairExp A B w m i j := by
          let eSig : UnmatchedPair π ≃ (i : Fin n) × {j : Fin n // j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i)} :=
            { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩⟩
              invFun := fun s ↦ ⟨(s.1, s.2.1), (Finset.mem_filter.mp s.2.2).2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
          rw [Fintype.sum_equiv eSig (fun p ↦ - pairExp A B w m p.1.1 p.1.2)
            (fun s ↦ - pairExp A B w m s.1 s.2.1) (fun _ ↦ rfl), Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only
          exact (Finset.sum_subtype (Finset.univ.filter fun j ↦ j ≠ i ∧ j ≠ π i)
            (fun _ ↦ Iff.rfl) (fun j ↦ - pairExp A B w m i j)).symm
        rw [hsum_unm]
        have hsplit_i : ∀ i : Fin n,
            (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i), - pairExp A B w m i j) =
              -α i * m.1 i + (-β i * mDxVal m i) := by
          intro i
          unfold pairExp α β
          simp_rw [neg_add, Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          congr 1
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          · rw [← Finset.sum_add_distrib, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hsplit_i, Finset.sum_add_distrib]
        congr 1
        have hsum_AB : (∑ i : Fin n, -β i * mDxVal m i) =
            ∑ i ∈ A ∪ B, -β i * mDxVal m i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have h0 : mDxVal m i = 0 := by unfold mDxVal mHighVal; simp [hi]
          rw [h0, mul_zero]
        rw [hsum_AB, ← Finset.sum_coe_sort (A ∪ B)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdx : mDxVal m i.1 = m.2 i - m.1 i.1 := by unfold mDxVal mHighVal; simp [i.2]
        rw [hdx]
      · have hempty : {z : UnmatchedSpace π | ((w, m), z) ∈ S_split} = ∅ := by
          ext z; simp [S_split, hm]
        rw [hempty, measure_empty]
        exact zero_le
    -- Integrate the factorized exponential bound over menLaw
    have hmen_int :
        (∫⁻ m, unmatchedLaw π {z | ((w, m), z) ∈ S_split} ∂(menLaw n A B)) ≤
          (∏ i : Fin n, ENNReal.ofReal (1 / max 1 (α i))) *
            (∏ i : {i // i ∈ A ∪ B}, ENNReal.ofReal (1 / max 1 (β i.1))) := by
      have hmeas_ind : Measurable (fun m : MenSpace n A B ↦
          ({m : MenSpace n A B | ∀ i : {i // i ∈ A ∪ B}, m.1 i.1 < m.2 i}).indicator
            (fun m ↦ (∏ i : Fin n, ENNReal.ofReal (Real.exp (-α i * m.1 i))) *
              (∏ i : {i // i ∈ A ∪ B}, ENNReal.ofReal (Real.exp (-β i.1 * (m.2 i - m.1 i.1))))) m) := by
        refine Measurable.indicator ?_ ?_
        · exact (Finset.measurable_prod _ fun i _ ↦
              ((measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).exp).ennreal_ofReal).mul
            (Finset.measurable_prod _ fun i _ ↦
              ((measurable_const.mul (((measurable_pi_apply i).comp measurable_snd).sub
                ((measurable_pi_apply i.1).comp measurable_fst))).exp).ennreal_ofReal)
        · rw [Set.ofPred_forall]
          exact MeasurableSet.iInter fun i ↦
            measurableSet_lt ((measurable_pi_apply i.1).comp measurable_fst)
              ((measurable_pi_apply i).comp measurable_snd)
      calc
        (∫⁻ m, unmatchedLaw π {z | ((w, m), z) ∈ S_split} ∂(menLaw n A B))
          ≤ ∫⁻ m, ({m : MenSpace n A B | ∀ i : {i // i ∈ A ∪ B}, m.1 i.1 < m.2 i}).indicator
              (fun m ↦ (∏ i : Fin n, ENNReal.ofReal (Real.exp (-α i * m.1 i))) *
                (∏ i : {i // i ∈ A ∪ B}, ENNReal.ofReal (Real.exp (-β i.1 * (m.2 i - m.1 i.1))))) m
              ∂(menLaw n A B) := lintegral_mono hunmatched_le
        _ = ∫⁻ u, (∏ i : Fin n, ENNReal.ofReal (Real.exp (-α i * u i))) *
              (∫⁻ U, ∏ i : {i // i ∈ A ∪ B},
                ({t : ℝ | u i.1 < t}).indicator (fun t ↦ ENNReal.ofReal (Real.exp (-β i.1 * (t - u i.1)))) (U i)
                ∂(Measure.pi fun _ : {i // i ∈ A ∪ B} ↦ unitScoreLaw))
              ∂(Measure.pi fun _ : Fin n ↦ unitScoreLaw) := by
            rw [menLaw, lintegral_prod _ hmeas_ind.aemeasurable]
            refine lintegral_congr fun u ↦ ?_
            rw [← lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)]
            refine lintegral_congr fun U ↦ ?_
            by_cases hU : ∀ i : {i // i ∈ A ∪ B}, u i.1 < U i
            · rw [indicator_of_mem (show (u, U) ∈ {m : MenSpace n A B | ∀ i : {i // i ∈ A ∪ B}, m.1 i.1 < m.2 i} from hU)]
              congr 1
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [indicator_of_mem (show U i ∈ {t : ℝ | u i.1 < t} from hU i)]
            · rw [indicator_of_notMem (show (u, U) ∉ {m : MenSpace n A B | ∀ i : {i // i ∈ A ∪ B}, m.1 i.1 < m.2 i} from hU)]
              have hex : ∃ i : {i // i ∈ A ∪ B}, ¬ u i.1 < U i := not_forall.mp hU
              rcases hex with ⟨i0, hi0⟩
              have hprod0 : (∏ i : {i // i ∈ A ∪ B},
                  ({t : ℝ | u i.1 < t}).indicator (fun t ↦ ENNReal.ofReal (Real.exp (-β i.1 * (t - u i.1)))) (U i)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i0) (indicator_of_notMem (show U i0 ∉ {t : ℝ | u i0.1 < t} from hi0) _)
              rw [hprod0, mul_zero]
        _ ≤ ∫⁻ u, (∏ i : Fin n, ENNReal.ofReal (Real.exp (-α i * u i))) *
              (∏ i : {i // i ∈ A ∪ B}, ENNReal.ofReal (1 / max 1 (β i.1)))
              ∂(Measure.pi fun _ : Fin n ↦ unitScoreLaw) := by
            refine lintegral_mono_ae ?_
            have hae_u : ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ unitScoreLaw), ∀ i, u i ∈ Icc (0 : ℝ) 1 :=
              ae_all_iff.2 fun i ↦
                (measurePreserving_eval (fun _ : Fin n ↦ unitScoreLaw) i).quasiMeasurePreserving.ae
                  (ae_restrict_mem measurableSet_Icc)
            filter_upwards [hae_u] with u hu
            refine mul_le_mul' le_rfl ?_
            let f (i : {i // i ∈ A ∪ B}) (t : ℝ) : ℝ≥0∞ :=
              ({t : ℝ | u i.1 < t}).indicator (fun t ↦ ENNReal.ofReal (Real.exp (-β i.1 * (t - u i.1)))) t
            have hf (i : {i // i ∈ A ∪ B}) : Measurable (f i) :=
              Measurable.indicator (by fun_prop) (measurableSet_lt measurable_const measurable_id)
            have hind := iIndepFun_pi (μ := fun _ : {i // i ∈ A ∪ B} ↦ unitScoreLaw) (X := f)
              (fun i ↦ (hf i).aemeasurable)
            rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
              (fun i ↦ (hf i).comp (measurable_pi_apply i))]
            refine Finset.prod_le_prod' fun i _ ↦ ?_
            rw [(measurePreserving_eval (fun _ : {i // i ∈ A ∪ B} ↦ unitScoreLaw) i).lintegral_comp (hf i)]
            exact lintegral_exp_neg_shift_unitScoreLaw (hβ_nn i.1) (hu i.1)
        _ = (∫⁻ u, (∏ i : Fin n, ENNReal.ofReal (Real.exp (-α i * u i)))
              ∂(Measure.pi fun _ : Fin n ↦ unitScoreLaw)) *
            (∏ i : {i // i ∈ A ∪ B}, ENNReal.ofReal (1 / max 1 (β i.1))) :=
            lintegral_mul_const _ (Finset.measurable_prod _ fun i _ ↦ by
              exact ((measurable_const.mul (measurable_pi_apply i)).exp).ennreal_ofReal)
        _ ≤ (∏ i : Fin n, ENNReal.ofReal (1 / max 1 (α i))) *
            (∏ i : {i // i ∈ A ∪ B}, ENNReal.ofReal (1 / max 1 (β i.1))) := by
            refine mul_le_mul' ?_ le_rfl
            let g (i : Fin n) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-α i * t))
            have hg (i : Fin n) : Measurable (g i) := by fun_prop
            have hind := iIndepFun_pi (μ := fun _ : Fin n ↦ unitScoreLaw) (X := g)
              (fun i ↦ (hg i).aemeasurable)
            rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
              (fun i ↦ (hg i).comp (measurable_pi_apply i))]
            refine Finset.prod_le_prod' fun i _ ↦ ?_
            rw [(measurePreserving_eval (fun _ : Fin n ↦ unitScoreLaw) i).lintegral_comp (hg i)]
            exact lintegral_exp_neg_unitScoreLaw (hα_nn i)
    -- Apply Universal Diagonal Lemma three times (Finset.univ, A, B)
    refine hmen_int.trans ?_
    let T := ∑ j : Fin n, w.1 j
    let dA := ∑ j : {j // j ∈ A}, (w.2.1 j - w.1 j.1)
    let dB := ∑ j : {j // j ∈ B}, (w.2.2 j - w.1 j.1)
    have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) hw.2.2.2.2.2
    have hdA_nn : 0 ≤ dA := Finset.sum_nonneg fun j _ ↦ by linarith [hw.2.2.2.1 j]
    have hdB_nn : 0 ≤ dB := Finset.sum_nonneg fun j _ ↦ by linarith [hw.2.2.2.2.1 j]
    have hsum_wHigh : (∑ j : Fin n, wHighVal w j) = T + dA + dB := by
      have hdecomp : ∀ j : Fin n, wHighVal w j =
          w.1 j + (if hA : j ∈ A then w.2.1 ⟨j, hA⟩ - w.1 j else 0) +
            (if hB : j ∈ B then w.2.2 ⟨j, hB⟩ - w.1 j else 0) := by
        intro j
        unfold wHighVal
        by_cases hA : j ∈ A
        · have hB : j ∉ B := Finset.disjoint_left.mp hc.1 hA
          simp [hA, hB]
        · by_cases hB : j ∈ B <;> simp [hA, hB]
      simp_rw [hdecomp, Finset.sum_add_distrib]
      congr 1
      · congr 1
        dsimp [dA]
        rw [← Finset.sum_subset (Finset.subset_univ A) (fun j _ hj ↦ by simp [hj]),
          ← Finset.sum_coe_sort A (fun j ↦ if hA : j ∈ A then w.2.1 ⟨j, hA⟩ - w.1 j else 0)]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
      · dsimp [dB]
        rw [← Finset.sum_subset (Finset.subset_univ B) (fun j _ hj ↦ by simp [hj]),
          ← Finset.sum_coe_sort B (fun j ↦ if hB : j ∈ B then w.2.2 ⟨j, hB⟩ - w.1 j else 0)]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    have hdiag1 : (∏ i : Fin n, (1 / max 1 (α i))) ≤ 64 * Real.exp 4 / (T + dA + dB) ^ n := by
      let c1 (i : Fin n) : ℝ := ∑ j ∈ Finset.univ.filter (fun j ↦ j = i ∨ j = π i), wHighVal w j
      have hα_eq : ∀ i : Fin n, α i = (T + dA + dB) - c1 i := by
        intro i
        rw [← hsum_wHigh]
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun j ↦ j = i ∨ j = π i) (wHighVal w)
        have hfilt : Finset.univ.filter (fun j ↦ ¬ (j = i ∨ j = π i)) =
            Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i) := by
          ext j; simp [not_or]
        rw [hfilt] at hpart
        dsimp [α, c1]
        linarith
      simp_rw [hα_eq]
      have hc1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ c1 i ∧ c1 i ≤ 2 := by
        intro i _
        refine ⟨Finset.sum_nonneg fun j _ ↦ (hwHigh_Icc j).1, ?_⟩
        have hsub : Finset.univ.filter (fun j ↦ j = i ∨ j = π i) ⊆ {i, π i} := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [hj]
        calc
          c1 i ≤ ∑ j ∈ ({i, π i} : Finset (Fin n)), wHighVal w j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hwHigh_Icc j).1
          _ ≤ ∑ _j ∈ ({i, π i} : Finset (Fin n)), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ (hwHigh_Icc j).2
          _ = (({i, π i} : Finset (Fin n)).card : ℝ) := by simp
          _ ≤ 2 := by exact_mod_cast Finset.card_le_two
      have hsum_c1 : (∑ i : Fin n, c1 i) ≤ 2 * (T + dA + dB) := by
        have hle : ∀ i : Fin n, c1 i ≤ wHighVal w i + wHighVal w (π i) := by
          intro i
          by_cases hpi : π i = i
          · have hfilt : Finset.univ.filter (fun j ↦ j = i ∨ j = π i) = {i} := by
              ext j; simp [hpi]
            dsimp [c1]; rw [hfilt, Finset.sum_singleton, hpi]; linarith [(hwHigh_Icc i).1]
          · have hfilt : Finset.univ.filter (fun j ↦ j = i ∨ j = π i) = {i, π i} := by
              ext j; simp
            dsimp [c1]; rw [hfilt, Finset.sum_pair (Ne.symm hpi)]
        calc
          (∑ i : Fin n, c1 i) ≤ ∑ i : Fin n, (wHighVal w i + wHighVal w (π i)) :=
            Finset.sum_le_sum fun i _ ↦ hle i
          _ = (∑ i : Fin n, wHighVal w i) + (∑ i : Fin n, wHighVal w (π i)) :=
            Finset.sum_add_distrib
          _ = 2 * (T + dA + dB) := by
            rw [Equiv.sum_comp π (wHighVal w), hsum_wHigh]; ring
      simpa [Finset.card_univ, Fintype.card_fin] using
        prod_inv_max_one_sub_le Finset.univ (by linarith) c1 hc1 hsum_c1
    have hdiagA : (∏ i ∈ A, (1 / max 1 (β i))) ≤ 64 * Real.exp 4 / (T + dB) ^ A.card := by
      let cA (i : Fin n) : ℝ := w.1 i + w.1 (π i)
      have hβ_eq : ∀ i ∈ A, β i = (T + dB) - cA i := by
        intro i hiA
        have hpiA : π i ∈ A := (hc.2.2.2.2.1 i hiA).1
        have hne : π i ≠ i := (hc.2.2.2.2.1 i hiA).2
        have hB_sub : ∀ j ∈ B, j ≠ i ∧ j ≠ π i := by
          intro j hjB
          exact ⟨fun h ↦ Finset.disjoint_left.mp hc.1 (h ▸ hiA) hjB,
            fun h ↦ Finset.disjoint_left.mp hc.1 (h ▸ hpiA) hjB⟩
        have hiB : i ∉ B := Finset.disjoint_left.mp hc.1 hiA
        have hterm : ∀ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i),
            (w.1 j + if (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ A) then wDyVal w j else 0) =
              w.1 j + if j ∈ B then wDyVal w j else 0 := by
          intro j _; simp [hiA, hiB]
        dsimp [β]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have hpart_v := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun j ↦ j = i ∨ j = π i) w.1
        have hfilt1 : Finset.univ.filter (fun j ↦ j = i ∨ j = π i) = {i, π i} := by ext j; simp
        have hfilt2 : Finset.univ.filter (fun j ↦ ¬ (j = i ∨ j = π i)) =
            Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i) := by ext j; simp [not_or]
        rw [hfilt1, hfilt2, Finset.sum_pair (Ne.symm hne)] at hpart_v
        have hsum_dy : (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i), if j ∈ B then wDyVal w j else 0) = dB := by
          rw [← Finset.sum_filter]
          have hfB : (Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i)).filter (fun j ↦ j ∈ B) = B := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h.2, fun hjB ↦ ⟨hB_sub j hjB, hjB⟩⟩
          rw [hfB, ← Finset.sum_coe_sort B]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjA : j.1 ∉ A := Finset.disjoint_right.mp hc.1 j.2
          unfold wDyVal wHighVal; simp [hjA, j.2]
        rw [hsum_dy]
        dsimp [T, cA]; linarith
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [hβ_eq i hi]]
      have hcA : ∀ i ∈ A, 0 ≤ cA i ∧ cA i ≤ 2 := fun i _ ↦
        ⟨by linarith [(hw.1 i).1, (hw.1 (π i)).1], by linarith [(hw.1 i).2, (hw.1 (π i)).2]⟩
      have hsum_cA : ∑ i ∈ A, cA i ≤ 2 * (T + dB) := by
        have hpermA : ∑ i ∈ A, w.1 (π i) = ∑ i ∈ A, w.1 i := by
          refine Finset.sum_bij (fun i _ ↦ π i) (fun i hi ↦ (hc.2.2.2.2.1 i hi).1)
            (fun _ _ _ _ h ↦ π.injective h)
            (fun j hj ↦ ⟨π.symm j, ((isCompatiblePartition_symm hc).1 j hj).1, by simp⟩)
            (fun _ _ ↦ rfl)
        have hleT : ∑ i ∈ A, w.1 i ≤ T :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun j _ _ ↦ (hw.1 j).1
        dsimp [cA]; rw [Finset.sum_add_distrib, hpermA]; linarith
      exact prod_inv_max_one_sub_le A (by linarith) cA hcA hsum_cA
    have hdiagB : (∏ i ∈ B, (1 / max 1 (β i))) ≤ 64 * Real.exp 4 / (T + dA) ^ B.card := by
      let cB (i : Fin n) : ℝ := w.1 i + w.1 (π i)
      have hβ_eq : ∀ i ∈ B, β i = (T + dA) - cB i := by
        intro i hiB
        have hpiB : π i ∈ B := (hc.2.2.2.2.2 i hiB).1
        have hne : π i ≠ i := (hc.2.2.2.2.2 i hiB).2
        have hA_sub : ∀ j ∈ A, j ≠ i ∧ j ≠ π i := by
          intro j hjA
          exact ⟨fun h ↦ Finset.disjoint_left.mp hc.1 hjA (h ▸ hiB),
            fun h ↦ Finset.disjoint_left.mp hc.1 hjA (h ▸ hpiB)⟩
        have hiA : i ∉ A := Finset.disjoint_right.mp hc.1 hiB
        have hterm : ∀ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i),
            (w.1 j + if (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ A) then wDyVal w j else 0) =
              w.1 j + if j ∈ A then wDyVal w j else 0 := by
          intro j _; simp [hiA, hiB]
        dsimp [β]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have hpart_v := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun j ↦ j = i ∨ j = π i) w.1
        have hfilt1 : Finset.univ.filter (fun j ↦ j = i ∨ j = π i) = {i, π i} := by ext j; simp
        have hfilt2 : Finset.univ.filter (fun j ↦ ¬ (j = i ∨ j = π i)) =
            Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i) := by ext j; simp [not_or]
        rw [hfilt1, hfilt2, Finset.sum_pair (Ne.symm hne)] at hpart_v
        have hsum_dy : (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i), if j ∈ A then wDyVal w j else 0) = dA := by
          rw [← Finset.sum_filter]
          have hfA : (Finset.univ.filter (fun j ↦ j ≠ i ∧ j ≠ π i)).filter (fun j ↦ j ∈ A) = A := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h.2, fun hjA ↦ ⟨hA_sub j hjA, hjA⟩⟩
          rw [hfA, ← Finset.sum_coe_sort A]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          unfold wDyVal wHighVal; simp [j.2]
        rw [hsum_dy]
        dsimp [T, cB]; linarith
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [hβ_eq i hi]]
      have hcB : ∀ i ∈ B, 0 ≤ cB i ∧ cB i ≤ 2 := fun i _ ↦
        ⟨by linarith [(hw.1 i).1, (hw.1 (π i)).1], by linarith [(hw.1 i).2, (hw.1 (π i)).2]⟩
      have hsum_cB : ∑ i ∈ B, cB i ≤ 2 * (T + dA) := by
        have hpermB : ∑ i ∈ B, w.1 (π i) = ∑ i ∈ B, w.1 i := by
          refine Finset.sum_bij (fun i _ ↦ π i) (fun i hi ↦ (hc.2.2.2.2.2 i hi).1)
            (fun _ _ _ _ h ↦ π.injective h)
            (fun j hj ↦ ⟨π.symm j, ((isCompatiblePartition_symm hc).2.1 j hj).1, by simp⟩)
            (fun _ _ ↦ rfl)
        have hleT : ∑ i ∈ B, w.1 i ≤ T :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun j _ _ ↦ (hw.1 j).1
        dsimp [cB]; rw [Finset.sum_add_distrib, hpermB]; linarith
      exact prod_inv_max_one_sub_le B (by linarith) cB hcB hsum_cB
    have hprod_AB : (∏ i : {i // i ∈ A ∪ B}, ENNReal.ofReal (1 / max 1 (β i.1))) =
        ENNReal.ofReal ((∏ i ∈ A, (1 / max 1 (β i))) * (∏ i ∈ B, (1 / max 1 (β i)))) := by
      rw [Finset.prod_coe_sort (A ∪ B) (fun i ↦ ENNReal.ofReal (1 / max 1 (β i))), Finset.prod_union hc.1,
        ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity,
        ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    rw [hprod_AB, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    unfold womenKernel
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul hdiag1
      (mul_le_mul hdiagA hdiagB (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (by positivity)
    refine hmul.trans (le_of_eq ?_)
    unfold C0
    dsimp only [T, dA, dB]
    ring
  · rw [indicator_of_notMem hw]
    have hzero : ∀ m : MenSpace n A B, unmatchedLaw π {z | ((w, m), z) ∈ S_split} = 0 := by
      intro m
      have hempty : {z : UnmatchedSpace π | ((w, m), z) ∈ S_split} = ∅ := by
        ext z; simp [S_split, hw]
      rw [hempty, measure_empty]
    simp [hzero]

-- Shift & simplex pushforward for women's integral

private theorem lintegral_shift_pi_unitScoreLaw {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (hv : ∀ j, 0 ≤ v j) {g : (ι → ℝ) → ℝ≥0∞} (_hg : Measurable g) :
    (∫⁻ V, ({V : ι → ℝ | ∀ j, v j < V j}).indicator (fun V ↦ g (fun j ↦ V j - v j)) V
      ∂(Measure.pi fun _ : ι ↦ unitScoreLaw)) ≤
      ∫⁻ Δ in {Δ : ι → ℝ | ∀ j, Δ j ∈ Icc (0 : ℝ) 1}, g Δ := by
  let cube : Set (ι → ℝ) := {Δ | ∀ j, Δ j ∈ Icc (0 : ℝ) 1}
  have hcube_eq : cube = Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1 := by
    ext Δ; simp only [cube, mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  have hlaw : (Measure.pi fun _ : ι ↦ unitScoreLaw) = volume.restrict cube := by
    rw [hcube_eq, volume_pi, Measure.restrict_pi_pi]; rfl
  let φ : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrRight fun j ↦ MeasurableEquiv.subRight (v j)
  have hφ_mp : MeasurePreserving φ volume volume :=
    measurePreserving_pi (fun _ : ι ↦ volume) (fun _ : ι ↦ volume)
      fun j ↦ measurePreserving_sub_right volume (v j)
  have hlt_meas : MeasurableSet {V : ι → ℝ | ∀ j, v j < V j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  rw [hlaw, lintegral_indicator hlt_meas, Measure.restrict_restrict hlt_meas]
  have hsub : {V : ι → ℝ | ∀ j, v j < V j} ∩ cube ⊆ φ ⁻¹' cube := by
    intro V ⟨hgt, hV⟩ j
    have hφ_eq : φ V j = V j - v j := rfl
    rw [hφ_eq]
    exact ⟨by linarith [hgt j], by linarith [(hV j).2, hv j]⟩
  calc
    (∫⁻ V in {V : ι → ℝ | ∀ j, v j < V j} ∩ cube, g (φ V))
      ≤ ∫⁻ V in φ ⁻¹' cube, g (φ V) := lintegral_mono_set hsub
    _ = ∫⁻ Δ in cube, g Δ := hφ_mp.setLIntegral_comp_preimage_emb φ.measurableEmbedding g cube

private theorem lintegral_cube_le_simplex {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hcard : Fintype.card ι = r) {R : ℝ} (hR : (r : ℝ) ≤ R)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Δ in {Δ : ι → ℝ | ∀ j, Δ j ∈ Icc (0 : ℝ) 1}, f (∑ j, Δ j)) ≤
      ∫⁻ s in Ioc (0 : ℝ) R, ENNReal.ofReal (s ^ (r - 1) / ((r - 1).factorial : ℝ)) * f s := by
  let e : ι ≃ Fin r := Fintype.equivFinOfCardEq hcard
  let ePi : (ι → ℝ) ≃ᵐ (Fin r → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) e
  have hmp : MeasurePreserving ePi volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) e
  have hsub : {Δ : ι → ℝ | ∀ j, Δ j ∈ Icc (0 : ℝ) 1} ⊆ ePi ⁻¹' scoreSimplex r R := by
    intro Δ hΔ
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := (hΔ (e.symm i)).1
      simpa [ePi, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using this
    · have hsum_eq : (∑ i : Fin r, ePi Δ i) = ∑ j : ι, Δ j := by
        refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
        simp [ePi, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      rw [hsum_eq]
      calc
        (∑ j : ι, Δ j) ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hΔ j).2
        _ = (r : ℝ) := by simp [hcard]
        _ ≤ R := hR
  have hcomp : ∀ Δ : ι → ℝ, f (∑ j : ι, Δ j) = f (∑ i : Fin r, ePi Δ i) := by
    intro Δ
    congr 1
    symm
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
    simp [ePi, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp_rw [hcomp]
  calc
    (∫⁻ Δ in {Δ : ι → ℝ | ∀ j, Δ j ∈ Icc (0 : ℝ) 1}, f (∑ i : Fin r, ePi Δ i))
      ≤ ∫⁻ Δ in ePi ⁻¹' scoreSimplex r R, f (∑ i : Fin r, ePi Δ i) := lintegral_mono_set hsub
    _ = ∫⁻ y in scoreSimplex r R, f (∑ i : Fin r, y i) :=
        hmp.setLIntegral_comp_preimage_emb ePi.measurableEmbedding (fun y ↦ f (∑ i, y i)) _
    _ = ∫⁻ s in Ioc (0 : ℝ) R, ENNReal.ofReal (s ^ (r - 1) / ((r - 1).factorial : ℝ)) * f s :=
        lintegral_comp_sum_scoreSimplex hr (le_trans (by positivity) hR) hf

private theorem lintegral_shift_cube_le_simplex {ι : Type*} [Fintype ι] {r : ℕ}
    (v : ι → ℝ) (hv : ∀ j, 0 ≤ v j) (hr : 1 ≤ r) (hcard : Fintype.card ι = r)
    {R : ℝ} (hR : (r : ℝ) ≤ R) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ V, ({V : ι → ℝ | ∀ j, v j < V j}).indicator (fun V ↦ f (∑ j, (V j - v j))) V
      ∂(Measure.pi fun _ : ι ↦ unitScoreLaw)) ≤
      ∫⁻ s in Ioc (0 : ℝ) R, ENNReal.ofReal (s ^ (r - 1) / ((r - 1).factorial : ℝ)) * f s :=
  (lintegral_shift_pi_unitScoreLaw v hv (g := fun Δ ↦ f (∑ j, Δ j))
    (hf.comp (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j))).trans
    (lintegral_cube_le_simplex hr hcard hR hf)

private theorem lintegral_scale_Ioc {T R : ℝ} (hT : 0 < T) (_hR : 0 ≤ R) (f : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioc (0 : ℝ) R, f s) =
      ENNReal.ofReal T * ∫⁻ b in Ioc (0 : ℝ) (R / T), f (T * b) := by
  have himg : (fun b : ℝ ↦ T * b) '' Ioc (0 : ℝ) (R / T) = Ioc 0 R := by
    ext s
    simp only [mem_image, mem_Ioc]
    constructor
    · rintro ⟨b, ⟨hb0, hbR⟩, rfl⟩
      exact ⟨mul_pos hT hb0, (le_div_iff₀' hT).mp hbR⟩
    · rintro ⟨hs0, hsR⟩
      exact ⟨s / T, ⟨div_pos hs0 hT, (div_le_div_iff_of_pos_right hT).mpr hsR⟩, mul_div_cancel₀ s hT.ne'⟩
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioc (0 : ℝ) (R / T)) (f := fun b : ℝ ↦ T * b)
    (f' := fun _ ↦ T) measurableSet_Ioc
    (fun b _ ↦ by simpa using ((hasDerivAt_id b).const_mul T).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hT.ne' h) f
  rw [himg] at hchg
  rw [hchg, abs_of_pos hT, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

-- Case bounds on ∫⁻ w in womenDom n A B, womenKernel n A B w

theorem women_lintegral_case00 {n : ℕ} (hn : 5 ≤ n) (A B : Finset (Fin n))
    (hA : A.card = 0) (hB : B.card = 0) :
    (∫⁻ w in womenDom n A B, womenKernel n A B w ∂(womenLaw n A B)) ≤
      ENNReal.ofReal (C0 / ((n - 1).factorial : ℝ) * Real.log (20 * (n : ℝ))) := by
  have hAe : A = ∅ := Finset.card_eq_zero.mp hA
  have hBe : B = ∅ := Finset.card_eq_zero.mp hB
  subst hAe; subst hBe
  rw [← lintegral_indicator (measurableSet_womenDom n ∅ ∅), womenLaw,
    lintegral_prod _ ((measurable_womenKernel n ∅ ∅).indicator (measurableSet_womenDom n ∅ ∅)).aemeasurable]
  have hinner : ∀ v : Fin n → ℝ,
      (∫⁻ p, (womenDom n ∅ ∅).indicator (womenKernel n ∅ ∅) (v, p)
        ∂((Measure.pi fun _ : {j : Fin n // j ∈ (∅ : Finset (Fin n))} ↦ unitScoreLaw).prod
          (Measure.pi fun _ : {j : Fin n // j ∈ (∅ : Finset (Fin n))} ↦ unitScoreLaw))) ≤
      ({v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j}).indicator
        (fun v ↦ ENNReal.ofReal (C0 / (∑ j, v j) ^ n)) v := by
    intro v
    by_cases hv : (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j
    · rw [indicator_of_mem (show v ∈ _ from hv)]
      calc
        _ ≤ ∫⁻ _p, ENNReal.ofReal (C0 / (∑ j, v j) ^ n)
            ∂((Measure.pi fun _ : {j : Fin n // j ∈ (∅ : Finset (Fin n))} ↦ unitScoreLaw).prod
              (Measure.pi fun _ : {j : Fin n // j ∈ (∅ : Finset (Fin n))} ↦ unitScoreLaw)) := by
          refine lintegral_mono fun p ↦ ?_
          by_cases hmem : (v, p) ∈ womenDom n ∅ ∅
          · rw [indicator_of_mem hmem]; simp [womenKernel]
          · rw [indicator_of_notMem hmem]; exact zero_le
        _ = ENNReal.ofReal (C0 / (∑ j, v j) ^ n) := by simp
    · rw [indicator_of_notMem (show v ∉ _ from hv)]
      have h0 : ∀ p, (womenDom n ∅ ∅).indicator (womenKernel n ∅ ∅) (v, p) = 0 := by
        intro p
        have hnot : (v, p) ∉ womenDom n ∅ ∅ := fun h ↦ hv ⟨h.1, h.2.2.2.2.2⟩
        rw [indicator_of_notMem hnot]
      simp [h0]
  refine (lintegral_mono hinner).trans ?_
  have hlaw_le : (Measure.pi fun _ : Fin n ↦ unitScoreLaw) ≤ volume := by
    rw [show (Measure.pi fun _ : Fin n ↦ unitScoreLaw) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) by
        rw [volume_pi, Measure.restrict_pi_pi]; rfl]
    exact Measure.restrict_le_self
  have hsub : {v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j} ⊆
      scoreSimplex n (n : ℝ) ∩ {v | (1 : ℝ) / 20 ≤ ∑ j, v j} := by
    intro v ⟨hv, hge⟩
    refine ⟨⟨fun j ↦ (hv j).1, ?_⟩, hge⟩
    calc ∑ j : Fin n, v j ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hv j).2
      _ = (n : ℝ) := by simp
  have hmeas_ge : MeasurableSet {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  have hmeas_set : MeasurableSet {v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j} := by
    have h1 : MeasurableSet ((⋂ j : Fin n, (fun v : Fin n → ℝ ↦ v j) ⁻¹' Icc (0 : ℝ) 1) ∩
        {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j}) :=
      (MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage (measurable_pi_apply j)).inter hmeas_ge
    convert h1 using 1
    ext v; simp
  calc
    (∫⁻ v, ({v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j}).indicator
        (fun v ↦ ENNReal.ofReal (C0 / (∑ j, v j) ^ n)) v ∂(Measure.pi fun _ : Fin n ↦ unitScoreLaw))
      ≤ ∫⁻ v, ({v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j}).indicator
          (fun v ↦ ENNReal.ofReal (C0 / (∑ j, v j) ^ n)) v ∂volume := lintegral_mono' hlaw_le le_rfl
    _ = ∫⁻ v in {v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j},
          ENNReal.ofReal (C0 / (∑ j, v j) ^ n) := by rw [lintegral_indicator hmeas_set]
    _ ≤ ∫⁻ v in scoreSimplex n (n : ℝ),
          (Ici ((1 : ℝ) / 20)).indicator (fun T ↦ ENNReal.ofReal (C0 / T ^ n)) (∑ j, v j) := by
        have hind_sum : ∀ v : Fin n → ℝ,
            (Ici ((1 : ℝ) / 20)).indicator (fun T ↦ ENNReal.ofReal (C0 / T ^ n)) (∑ j, v j) =
            ({v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j}).indicator (fun v ↦ ENNReal.ofReal (C0 / (∑ j, v j) ^ n)) v := by
          intro v
          by_cases h : (1 : ℝ) / 20 ≤ ∑ j, v j
          · rw [indicator_of_mem (show ∑ j, v j ∈ Ici ((1 : ℝ) / 20) from h),
              indicator_of_mem (show v ∈ {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j} from h)]
          · rw [indicator_of_notMem (show ∑ j, v j ∉ Ici ((1 : ℝ) / 20) from h),
              indicator_of_notMem (show v ∉ {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j} from h)]
        simp_rw [hind_sum]
        rw [lintegral_indicator hmeas_ge, Measure.restrict_restrict hmeas_ge, inter_comm]
        exact lintegral_mono_set hsub
    _ = ∫⁻ T in Ioc (0 : ℝ) (n : ℝ),
          ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) *
            (Ici ((1 : ℝ) / 20)).indicator (fun T ↦ ENNReal.ofReal (C0 / T ^ n)) T :=
        lintegral_comp_sum_scoreSimplex (by omega) (by positivity)
          ((by fun_prop : Measurable fun T : ℝ ↦ ENNReal.ofReal (C0 / T ^ n)).indicator
            measurableSet_Ici)
    _ = ∫⁻ T in Ioc ((1 : ℝ) / 20) (n : ℝ),
          ENNReal.ofReal (C0 / ((n - 1).factorial : ℝ)) * ENNReal.ofReal (1 / T) := by
        have hind : ∀ T, ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) *
            (Ici ((1 : ℝ) / 20)).indicator (fun T ↦ ENNReal.ofReal (C0 / T ^ n)) T =
            (Ici ((1 : ℝ) / 20)).indicator
              (fun T ↦ ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) * ENNReal.ofReal (C0 / T ^ n)) T := by
          intro T
          by_cases h : (1 : ℝ) / 20 ≤ T
          · rw [indicator_of_mem (show T ∈ Ici ((1 : ℝ) / 20) from h),
              indicator_of_mem (show T ∈ Ici ((1 : ℝ) / 20) from h)]
          · rw [indicator_of_notMem (show T ∉ Ici ((1 : ℝ) / 20) from h),
              indicator_of_notMem (show T ∉ Ici ((1 : ℝ) / 20) from h), mul_zero]
        simp_rw [hind]
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have hset_ae : (Ici ((1 : ℝ) / 20) ∩ Ioc (0 : ℝ) (n : ℝ) : Set ℝ) =ᵐ[volume] Ioc ((1 : ℝ) / 20) (n : ℝ) := by
          have h1 : Ici ((1 : ℝ) / 20) ∩ Ioc (0 : ℝ) (n : ℝ) = Icc ((1 : ℝ) / 20) (n : ℝ) := by
            ext T; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
            exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le (by norm_num) h1, h2⟩⟩
          rw [h1]
          exact Ioc_ae_eq_Icc.symm
        rw [Measure.restrict_congr_set hset_ae]
        refine setLIntegral_congr_fun measurableSet_Ioc fun T hT ↦ ?_
        have hTpos : 0 < T := lt_trans (by norm_num : (0 : ℝ) < 1 / 20) hT.1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (div_nonneg C0_pos.le (by positivity))]
        congr 1
        have hpow : T ^ n = T ^ (n - 1) * T := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        rw [hpow]
        have hfac : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hTpos.ne', hfac]
    _ = ENNReal.ofReal (C0 / ((n - 1).factorial : ℝ) * Real.log (20 * (n : ℝ))) := by
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_inv_Ioc (by norm_num) (le_trans (by norm_num) (show (5 : ℝ) ≤ n by exact_mod_cast hn)),
          ← ENNReal.ofReal_mul (div_nonneg C0_pos.le (by positivity))]
        congr 2
        field_simp

theorem women_lintegral_case10 {n : ℕ} (hn : 5 ≤ n) (A B : Finset (Fin n))
    (hA : 2 ≤ A.card) (hB : B.card = 0) :
    (∫⁻ w in womenDom n A B, womenKernel n A B w ∂(womenLaw n A B)) ≤
      ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
        ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (A.card - 1) / (1 + b) ^ n) := by
  have hBe : B = ∅ := Finset.card_eq_zero.mp hB
  subst hBe
  have hA_le : A.card ≤ n := by simpa using Finset.card_le_univ A
  rw [← lintegral_indicator (measurableSet_womenDom n A ∅), womenLaw,
    lintegral_prod _ ((measurable_womenKernel n A ∅).indicator (measurableSet_womenDom n A ∅)).aemeasurable]
  have hinner : ∀ v : Fin n → ℝ,
      (∫⁻ p, (womenDom n A ∅).indicator (womenKernel n A ∅) (v, p)
        ∂((Measure.pi fun _ : {j : Fin n // j ∈ A} ↦ unitScoreLaw).prod
          (Measure.pi fun _ : {j : Fin n // j ∈ (∅ : Finset (Fin n))} ↦ unitScoreLaw))) ≤
      ({v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j}).indicator
        (fun v ↦ ∫⁻ s in Ioc (0 : ℝ) (n : ℝ),
          ENNReal.ofReal (s ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
            ENNReal.ofReal (C0 / (((∑ j, v j) + s) ^ n * (∑ j, v j) ^ A.card))) v := by
    intro v
    by_cases hv : (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j
    · rw [indicator_of_mem (show v ∈ _ from hv)]
      let f_s (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (C0 / (((∑ j, v j) + s) ^ n * (∑ j, v j) ^ A.card))
      have hf_s : Measurable f_s := by fun_prop
      have hprod_step :
          (∫⁻ p, (womenDom n A ∅).indicator (womenKernel n A ∅) (v, p)
            ∂((Measure.pi fun _ : {j : Fin n // j ∈ A} ↦ unitScoreLaw).prod
              (Measure.pi fun _ : {j : Fin n // j ∈ (∅ : Finset (Fin n))} ↦ unitScoreLaw))) ≤
          ∫⁻ VA, ({VA : {j // j ∈ A} → ℝ | ∀ j, v j.1 < VA j}).indicator
            (fun VA ↦ f_s (∑ j : {j // j ∈ A}, (VA j - v j.1))) VA
            ∂(Measure.pi fun _ : {j : Fin n // j ∈ A} ↦ unitScoreLaw) := by
        have hmeas_p : Measurable (fun p : ({j : Fin n // j ∈ A} → ℝ) × ({j : Fin n // j ∈ (∅ : Finset (Fin n))} → ℝ) ↦
            (womenDom n A ∅).indicator (womenKernel n A ∅) (v, p)) :=
          ((measurable_womenKernel n A ∅).indicator (measurableSet_womenDom n A ∅)).comp
            (measurable_const.prodMk measurable_id)
        rw [lintegral_prod _ hmeas_p.aemeasurable]
        refine lintegral_mono fun VA ↦ ?_
        by_cases hVA : ∀ j : {j // j ∈ A}, v j.1 < VA j
        · rw [indicator_of_mem (show VA ∈ {VA : {j // j ∈ A} → ℝ | ∀ j, v j.1 < VA j} from hVA)]
          calc
            _ ≤ ∫⁻ _VB, f_s (∑ j : {j // j ∈ A}, (VA j - v j.1))
                ∂(Measure.pi fun _ : {j : Fin n // j ∈ (∅ : Finset (Fin n))} ↦ unitScoreLaw) := by
              refine lintegral_mono fun VB ↦ ?_
              by_cases hmem : (v, (VA, VB)) ∈ womenDom n A ∅
              · rw [indicator_of_mem hmem]; simp [womenKernel, f_s]
              · rw [indicator_of_notMem hmem]; exact zero_le
            _ = f_s (∑ j : {j // j ∈ A}, (VA j - v j.1)) := by simp
        · rw [indicator_of_notMem (show VA ∉ {VA : {j // j ∈ A} → ℝ | ∀ j, v j.1 < VA j} from hVA)]
          have h0 : ∀ VB, (womenDom n A ∅).indicator (womenKernel n A ∅) (v, (VA, VB)) = 0 := by
            intro VB; rw [indicator_of_notMem (fun h ↦ hVA h.2.2.2.1)]
          simp [h0]
      refine hprod_step.trans ?_
      exact lintegral_shift_cube_le_simplex (fun j : {j // j ∈ A} ↦ v j.1)
        (fun j ↦ (hv.1 j.1).1) (by omega) (by simp) (by exact_mod_cast hA_le) hf_s
    · rw [indicator_of_notMem (show v ∉ _ from hv)]
      have h0 : ∀ p, (womenDom n A ∅).indicator (womenKernel n A ∅) (v, p) = 0 := by
        intro p; rw [indicator_of_notMem (fun h ↦ hv ⟨h.1, h.2.2.2.2.2⟩)]
      simp [h0]
  refine (lintegral_mono hinner).trans ?_
  let F_T (T : ℝ) : ℝ≥0∞ :=
    (Ici ((1 : ℝ) / 20)).indicator
      (fun T ↦ ∫⁻ s in Ioc (0 : ℝ) (n : ℝ),
        ENNReal.ofReal (s ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
          ENNReal.ofReal (C0 / ((T + s) ^ n * T ^ A.card))) T
  have hF_meas : Measurable F_T := by
    refine Measurable.indicator ?_ measurableSet_Ici
    exact Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.2 ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
          ENNReal.ofReal (C0 / ((p.1 + p.2) ^ n * p.1 ^ A.card)))
      (by fun_prop)
  have hlaw_le : (Measure.pi fun _ : Fin n ↦ unitScoreLaw) ≤ volume := by
    rw [show (Measure.pi fun _ : Fin n ↦ unitScoreLaw) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) by
        rw [volume_pi, Measure.restrict_pi_pi]; rfl]
    exact Measure.restrict_le_self
  have hsub : {v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j} ⊆
      scoreSimplex n (n : ℝ) ∩ {v | (1 : ℝ) / 20 ≤ ∑ j, v j} := by
    intro v ⟨hv, hge⟩
    refine ⟨⟨fun j ↦ (hv j).1, ?_⟩, hge⟩
    calc ∑ j : Fin n, v j ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hv j).2
      _ = (n : ℝ) := by simp
  have hmeas_ge : MeasurableSet {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  have hmeas_set : MeasurableSet {v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j} := by
    have h1 : MeasurableSet ((⋂ j : Fin n, (fun v : Fin n → ℝ ↦ v j) ⁻¹' Icc (0 : ℝ) 1) ∩
        {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j}) :=
      (MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage (measurable_pi_apply j)).inter hmeas_ge
    convert h1 using 1
    ext v; simp
  calc
    _ ≤ ∫⁻ v in scoreSimplex n (n : ℝ), F_T (∑ j, v j) := by
      refine (lintegral_mono' hlaw_le le_rfl).trans ?_
      rw [lintegral_indicator hmeas_set]
      refine (lintegral_mono_set hsub).trans ?_
      rw [inter_comm, ← Measure.restrict_restrict hmeas_ge, ← lintegral_indicator hmeas_ge]
      refine lintegral_mono fun v ↦ ?_
      by_cases hge : (1 : ℝ) / 20 ≤ ∑ j, v j
      · rw [indicator_of_mem (show v ∈ {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j} from hge)]
        dsimp only [F_T]
        rw [indicator_of_mem (show ∑ j, v j ∈ Ici ((1 : ℝ) / 20) from hge)]
      · rw [indicator_of_notMem (show v ∉ {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j} from hge)]
        exact zero_le
    _ = ∫⁻ T in Ioc (0 : ℝ) (n : ℝ),
          ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) * F_T T :=
      lintegral_comp_sum_scoreSimplex (by omega) (by positivity) hF_meas
    _ ≤ ∫⁻ T in Ioc ((1 : ℝ) / 20) (n : ℝ),
          ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ))) *
            ENNReal.ofReal (1 / T) *
            ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (A.card - 1) / (1 + b) ^ n) := by
      have hind : ∀ T, ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) * F_T T =
          (Ici ((1 : ℝ) / 20)).indicator
            (fun T ↦ ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) *
              ∫⁻ s in Ioc (0 : ℝ) (n : ℝ),
                ENNReal.ofReal (s ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
                  ENNReal.ofReal (C0 / ((T + s) ^ n * T ^ A.card))) T := by
        intro T
        dsimp only [F_T]
        by_cases h : (1 : ℝ) / 20 ≤ T
        · rw [indicator_of_mem (show T ∈ Ici ((1 : ℝ) / 20) from h),
            indicator_of_mem (show T ∈ Ici ((1 : ℝ) / 20) from h)]
        · rw [indicator_of_notMem (show T ∉ Ici ((1 : ℝ) / 20) from h),
            indicator_of_notMem (show T ∉ Ici ((1 : ℝ) / 20) from h), mul_zero]
      simp_rw [hind]
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hset_ae : (Ici ((1 : ℝ) / 20) ∩ Ioc (0 : ℝ) (n : ℝ) : Set ℝ) =ᵐ[volume] Ioc ((1 : ℝ) / 20) (n : ℝ) := by
        have h1 : Ici ((1 : ℝ) / 20) ∩ Ioc (0 : ℝ) (n : ℝ) = Icc ((1 : ℝ) / 20) (n : ℝ) := by
          ext T; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le (by norm_num) h1, h2⟩⟩
        rw [h1]; exact Ioc_ae_eq_Icc.symm
      rw [Measure.restrict_congr_set hset_ae]
      refine setLIntegral_mono' measurableSet_Ioc fun T hT ↦ ?_
      have hTpos : 0 < T := lt_trans (by norm_num : (0 : ℝ) < 1 / 20) hT.1
      rw [lintegral_scale_Ioc hTpos (by positivity)]
      have hdiv_le : (n : ℝ) / T ≤ 20 * (n : ℝ) := by
        rw [div_le_iff₀ hTpos]; nlinarith [hT.1]
      calc
        ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) *
            (ENNReal.ofReal T *
              ∫⁻ b in Ioc (0 : ℝ) ((n : ℝ) / T),
                ENNReal.ofReal ((T * b) ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
                  ENNReal.ofReal (C0 / ((T + T * b) ^ n * T ^ A.card)))
          ≤ ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) *
              (ENNReal.ofReal T *
                ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
                  ENNReal.ofReal ((T * b) ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
                    ENNReal.ofReal (C0 / ((T + T * b) ^ n * T ^ A.card))) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono_set (Ioc_subset_Ioc_right hdiv_le)))
        _ = ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ))) *
              ENNReal.ofReal (1 / T) *
              ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (A.card - 1) / (1 + b) ^ n) := by
            rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
              ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            refine setLIntegral_congr_fun measurableSet_Ioc fun b hb ↦ ?_
            have hbpos : 0 < b := hb.1
            have hC0 : 0 < C0 := C0_pos
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1b : T + T * b = T * (1 + b) := by ring
            rw [h1b, mul_pow, mul_pow]
            have hTpow1 : T ^ n = T ^ (n - 1) * T := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
            have hTpow2 : T ^ A.card = T ^ (A.card - 1) * T := by
              conv_lhs => rw [show A.card = (A.card - 1) + 1 by omega, pow_succ]
            rw [hTpow1, hTpow2]
            have hfac1 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hfac2 : ((A.card - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have h1b_ne : 1 + b ≠ 0 := by linarith
            field_simp [hTpos.ne', hfac1, hfac2, h1b_ne]
    _ = ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
          ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (A.card - 1) / (1 + b) ^ n) := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_inv_Ioc (by norm_num) (le_trans (by norm_num) (show (5 : ℝ) ≤ n by exact_mod_cast hn)),
        ← ENNReal.ofReal_mul (div_nonneg C0_pos.le (by positivity))]
      congr 2; field_simp

theorem women_lintegral_case01 {n : ℕ} (hn : 5 ≤ n) (A B : Finset (Fin n))
    (hA : A.card = 0) (hB : 2 ≤ B.card) :
    (∫⁻ w in womenDom n A B, womenKernel n A B w ∂(womenLaw n A B)) ≤
      ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((B.card - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
        ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (B.card - 1) / (1 + b) ^ n) := by
  let swapW : WomenSpace n A B ≃ᵐ WomenSpace n B A :=
    (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodComm)
  have hswap_eq : ∀ v VA VB, swapW (v, VA, VB) = (v, VB, VA) := fun _ _ _ ↦ rfl
  have hmp : MeasurePreserving swapW (womenLaw n A B) (womenLaw n B A) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have hdom : swapW ⁻¹' womenDom n B A = womenDom n A B := by
    ext ⟨v, VA, VB⟩
    simp only [mem_preimage, hswap_eq, womenDom, mem_ofPred_eq]
    tauto
  have hkern : ∀ w : WomenSpace n A B, womenKernel n A B w = womenKernel n B A (swapW w) := by
    intro ⟨v, VA, VB⟩
    rw [hswap_eq]
    dsimp only [womenKernel]
    apply congrArg ENNReal.ofReal
    apply congrArg (C0 / ·)
    ring
  simp_rw [hkern]
  rw [← hdom, hmp.setLIntegral_comp_preimage_emb swapW.measurableEmbedding (womenKernel n B A) (womenDom n B A)]
  exact women_lintegral_case10 hn B A hB hA

private theorem women_lintegral_case11_inner {n : ℕ} (A B : Finset (Fin n))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (v : Fin n → ℝ) :
    (∫⁻ p, (womenDom n A B).indicator (womenKernel n A B) (v, p)
      ∂((Measure.pi fun _ : {j : Fin n // j ∈ A} ↦ unitScoreLaw).prod
        (Measure.pi fun _ : {j : Fin n // j ∈ B} ↦ unitScoreLaw))) ≤
    ({v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j}).indicator
      (fun v ↦
        ∫⁻ sA in Ioc (0 : ℝ) (n : ℝ),
          ENNReal.ofReal (sA ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
            ∫⁻ sB in Ioc (0 : ℝ) (n : ℝ),
              ENNReal.ofReal (sB ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
                ENNReal.ofReal (C0 / (((∑ j, v j) + sA + sB) ^ n * ((∑ j, v j) + sB) ^ A.card * ((∑ j, v j) + sA) ^ B.card))) v := by
  have hA_le : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hB_le : B.card ≤ n := by simpa using Finset.card_le_univ B
  by_cases hv : (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j
  · rw [indicator_of_mem (show v ∈ _ from hv)]
    let gAB (sA sB : ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (C0 / (((∑ j, v j) + sA + sB) ^ n * ((∑ j, v j) + sB) ^ A.card * ((∑ j, v j) + sA) ^ B.card))
    let hA_fn (sA : ℝ) : ℝ≥0∞ :=
      ∫⁻ sB in Ioc (0 : ℝ) (n : ℝ),
        ENNReal.ofReal (sB ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) * gAB sA sB
    have hhA_meas : Measurable hA_fn :=
      Measurable.lintegral_prod_right'
        (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) * gAB p.1 p.2)
        (by fun_prop)
    have hmeas_p : Measurable (fun p : ({j : Fin n // j ∈ A} → ℝ) × ({j : Fin n // j ∈ B} → ℝ) ↦
        (womenDom n A B).indicator (womenKernel n A B) (v, p)) :=
      ((measurable_womenKernel n A B).indicator (measurableSet_womenDom n A B)).comp
        (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmeas_p.aemeasurable]
    have hstepA :
        (∫⁻ VA, (∫⁻ VB, (womenDom n A B).indicator (womenKernel n A B) (v, (VA, VB))
          ∂(Measure.pi fun _ : {j : Fin n // j ∈ B} ↦ unitScoreLaw))
          ∂(Measure.pi fun _ : {j : Fin n // j ∈ A} ↦ unitScoreLaw)) ≤
        ∫⁻ VA, ({VA : {j // j ∈ A} → ℝ | ∀ j, v j.1 < VA j}).indicator
          (fun VA ↦ hA_fn (∑ j : {j // j ∈ A}, (VA j - v j.1))) VA
          ∂(Measure.pi fun _ : {j : Fin n // j ∈ A} ↦ unitScoreLaw) := by
      refine lintegral_mono fun VA ↦ ?_
      by_cases hVA : ∀ j : {j // j ∈ A}, v j.1 < VA j
      · rw [indicator_of_mem (show VA ∈ {VA : {j // j ∈ A} → ℝ | ∀ j, v j.1 < VA j} from hVA)]
        have hstepB :
            (∫⁻ VB, (womenDom n A B).indicator (womenKernel n A B) (v, (VA, VB))
              ∂(Measure.pi fun _ : {j : Fin n // j ∈ B} ↦ unitScoreLaw)) ≤
            ∫⁻ VB, ({VB : {j // j ∈ B} → ℝ | ∀ j, v j.1 < VB j}).indicator
              (fun VB ↦ gAB (∑ j : {j // j ∈ A}, (VA j - v j.1)) (∑ j : {j // j ∈ B}, (VB j - v j.1))) VB
              ∂(Measure.pi fun _ : {j : Fin n // j ∈ B} ↦ unitScoreLaw) := by
          refine lintegral_mono fun VB ↦ ?_
          by_cases hmem : (v, (VA, VB)) ∈ womenDom n A B
          · rw [indicator_of_mem hmem,
              indicator_of_mem (show VB ∈ {VB : {j // j ∈ B} → ℝ | ∀ j, v j.1 < VB j} from hmem.2.2.2.2.1)]
            rfl
          · rw [indicator_of_notMem hmem]; exact zero_le
        refine hstepB.trans ?_
        have hgAB_B : Measurable (fun sB : ℝ ↦ gAB (∑ j : {j // j ∈ A}, (VA j - v j.1)) sB) := by
          fun_prop
        exact lintegral_shift_cube_le_simplex (fun j : {j // j ∈ B} ↦ v j.1)
          (fun j ↦ (hv.1 j.1).1) (by omega) (by simp) (by exact_mod_cast hB_le) hgAB_B
      · rw [indicator_of_notMem (show VA ∉ {VA : {j // j ∈ A} → ℝ | ∀ j, v j.1 < VA j} from hVA)]
        have h0 : ∀ VB, (womenDom n A B).indicator (womenKernel n A B) (v, (VA, VB)) = 0 := by
          intro VB; rw [indicator_of_notMem (fun h ↦ hVA h.2.2.2.1)]
        simp [h0]
    refine hstepA.trans ?_
    exact lintegral_shift_cube_le_simplex (fun j : {j // j ∈ A} ↦ v j.1)
      (fun j ↦ (hv.1 j.1).1) (by omega) (by simp) (by exact_mod_cast hA_le) hhA_meas
  · rw [indicator_of_notMem (show v ∉ _ from hv)]
    have h0 : ∀ p, (womenDom n A B).indicator (womenKernel n A B) (v, p) = 0 := by
      intro p; rw [indicator_of_notMem (fun h ↦ hv ⟨h.1, h.2.2.2.2.2⟩)]
    simp [h0]

private theorem women_lintegral_case11_scale {n : ℕ} (hn : 5 ≤ n) (A B : Finset (Fin n))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) {T : ℝ} (hT : T ∈ Ioc ((1 : ℝ) / 20) (n : ℝ)) :
    ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) *
      (∫⁻ sA in Ioc (0 : ℝ) (n : ℝ),
        ENNReal.ofReal (sA ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
          ∫⁻ sB in Ioc (0 : ℝ) (n : ℝ),
            ENNReal.ofReal (sB ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
              ENNReal.ofReal (C0 / ((T + sA + sB) ^ n * (T + sB) ^ A.card * (T + sA) ^ B.card))) ≤
    ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ) * ((B.card - 1).factorial : ℝ))) *
      ENNReal.ofReal (1 / T) *
      ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
        ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
          ENNReal.ofReal (b ^ (A.card - 1) * a ^ (B.card - 1) /
            ((1 + a + b) ^ n * (1 + a) ^ A.card * (1 + b) ^ B.card)) := by
  have hTpos : 0 < T := lt_trans (by norm_num : (0 : ℝ) < 1 / 20) hT.1
  have hdiv_le : (n : ℝ) / T ≤ 20 * (n : ℝ) := by
    rw [div_le_iff₀ hTpos]; nlinarith [hT.1]
  rw [lintegral_scale_Ioc hTpos (by positivity)]
  have hscaleB : ∀ b : ℝ,
      (∫⁻ sB in Ioc (0 : ℝ) (n : ℝ),
        ENNReal.ofReal (sB ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
          ENNReal.ofReal (C0 / ((T + T * b + sB) ^ n * (T + sB) ^ A.card * (T + T * b) ^ B.card))) =
      ENNReal.ofReal T * ∫⁻ a in Ioc (0 : ℝ) ((n : ℝ) / T),
        ENNReal.ofReal ((T * a) ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
          ENNReal.ofReal (C0 / ((T + T * b + T * a) ^ n * (T + T * a) ^ A.card * (T + T * b) ^ B.card)) :=
    fun b ↦ lintegral_scale_Ioc hTpos (by positivity) _
  simp_rw [hscaleB]
  calc
    ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) *
        (ENNReal.ofReal T *
          ∫⁻ b in Ioc (0 : ℝ) ((n : ℝ) / T),
            ENNReal.ofReal ((T * b) ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
              (ENNReal.ofReal T *
                ∫⁻ a in Ioc (0 : ℝ) ((n : ℝ) / T),
                  ENNReal.ofReal ((T * a) ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
                    ENNReal.ofReal (C0 / ((T + T * b + T * a) ^ n * (T + T * a) ^ A.card * (T + T * b) ^ B.card))))
      ≤ ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) *
          (ENNReal.ofReal T *
            ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
              ENNReal.ofReal ((T * b) ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
                (ENNReal.ofReal T *
                  ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
                    ENNReal.ofReal ((T * a) ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
                      ENNReal.ofReal (C0 / ((T + T * b + T * a) ^ n * (T + T * a) ^ A.card * (T + T * b) ^ B.card)))) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        refine (lintegral_mono_set (Ioc_subset_Ioc_right hdiv_le)).trans ?_
        refine setLIntegral_mono' measurableSet_Ioc fun b _ ↦ ?_
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono_set (Ioc_subset_Ioc_right hdiv_le)))
    _ = ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
          ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
            ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ) * ((B.card - 1).factorial : ℝ))) *
              ENNReal.ofReal (1 / T) *
              ENNReal.ofReal (b ^ (A.card - 1) * a ^ (B.card - 1) /
                ((1 + a + b) ^ n * (1 + a) ^ A.card * (1 + b) ^ B.card)) := by
        rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioc fun b hb ↦ ?_
        rw [← mul_assoc, ← mul_assoc,
          ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ?_
        have hbpos : 0 < b := hb.1
        have hapos : 0 < a := ha.1
        have hC0 : 0 < C0 := C0_pos
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1ab : T + T * b + T * a = T * (1 + a + b) := by ring
        have h1a : T + T * a = T * (1 + a) := by ring
        have h1b : T + T * b = T * (1 + b) := by ring
        rw [h1ab, h1a, h1b, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        have hTpow1 : T ^ n = T ^ (n - 1) * T := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        have hTpow2 : T ^ A.card = T ^ (A.card - 1) * T := by
          conv_lhs => rw [show A.card = (A.card - 1) + 1 by omega, pow_succ]
        have hTpow3 : T ^ B.card = T ^ (B.card - 1) * T := by
          conv_lhs => rw [show B.card = (B.card - 1) + 1 by omega, pow_succ]
        rw [hTpow1, hTpow2, hTpow3]
        have hfac1 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac2 : ((A.card - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac3 : ((B.card - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1a_ne : 1 + a ≠ 0 := by linarith
        have h1b_ne : 1 + b ≠ 0 := by linarith
        have h1ab_ne : 1 + a + b ≠ 0 := by linarith
        field_simp [hTpos.ne', hfac1, hfac2, hfac3, h1a_ne, h1b_ne, h1ab_ne]
    _ = ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ) * ((B.card - 1).factorial : ℝ))) *
          ENNReal.ofReal (1 / T) *
          ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
            ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
              ENNReal.ofReal (b ^ (A.card - 1) * a ^ (B.card - 1) /
                ((1 + a + b) ^ n * (1 + a) ^ A.card * (1 + b) ^ B.card)) := by
        have hswap_m : Measurable (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ) * ((B.card - 1).factorial : ℝ))) *
              ENNReal.ofReal (1 / T) *
              ENNReal.ofReal (p.1 ^ (A.card - 1) * p.2 ^ (B.card - 1) /
                ((1 + p.2 + p.1) ^ n * (1 + p.2) ^ A.card * (1 + p.1) ^ B.card))) := by fun_prop
        rw [lintegral_lintegral_swap hswap_m.aemeasurable]
        simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]

theorem women_lintegral_case11 {n : ℕ} (hn : 5 ≤ n) (A B : Finset (Fin n))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    (∫⁻ w in womenDom n A B, womenKernel n A B w ∂(womenLaw n A B)) ≤
      ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ) * ((B.card - 1).factorial : ℝ)) *
          Real.log (20 * (n : ℝ))) *
        ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
          ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
            ENNReal.ofReal (b ^ (A.card - 1) * a ^ (B.card - 1) /
              ((1 + a + b) ^ n * (1 + a) ^ A.card * (1 + b) ^ B.card)) := by
  rw [← lintegral_indicator (measurableSet_womenDom n A B), womenLaw,
    lintegral_prod _ ((measurable_womenKernel n A B).indicator (measurableSet_womenDom n A B)).aemeasurable]
  refine (lintegral_mono (women_lintegral_case11_inner A B hA hB)).trans ?_
  let F_T (T : ℝ) : ℝ≥0∞ :=
    (Ici ((1 : ℝ) / 20)).indicator
      (fun T ↦ ∫⁻ sA in Ioc (0 : ℝ) (n : ℝ),
        ENNReal.ofReal (sA ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
          ∫⁻ sB in Ioc (0 : ℝ) (n : ℝ),
            ENNReal.ofReal (sB ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
              ENNReal.ofReal (C0 / ((T + sA + sB) ^ n * (T + sB) ^ A.card * (T + sA) ^ B.card))) T
  have hF_meas : Measurable F_T := by
    refine Measurable.indicator ?_ measurableSet_Ici
    have hinner_m : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.2 ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
          ∫⁻ sB in Ioc (0 : ℝ) (n : ℝ),
            ENNReal.ofReal (sB ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
              ENNReal.ofReal (C0 / ((p.1 + p.2 + sB) ^ n * (p.1 + sB) ^ A.card * (p.1 + p.2) ^ B.card))) := by
      refine (by fun_prop : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (p.2 ^ (A.card - 1) / ((A.card - 1).factorial : ℝ))).mul ?_
      exact Measurable.lintegral_prod_right'
        (f := fun q : (ℝ × ℝ) × ℝ ↦
          ENNReal.ofReal (q.2 ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
            ENNReal.ofReal (C0 / ((q.1.1 + q.1.2 + q.2) ^ n * (q.1.1 + q.2) ^ A.card * (q.1.1 + q.1.2) ^ B.card)))
        (by fun_prop)
    exact Measurable.lintegral_prod_right' hinner_m
  have hlaw_le : (Measure.pi fun _ : Fin n ↦ unitScoreLaw) ≤ volume := by
    rw [show (Measure.pi fun _ : Fin n ↦ unitScoreLaw) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) by
        rw [volume_pi, Measure.restrict_pi_pi]; rfl]
    exact Measure.restrict_le_self
  have hsub : {v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j} ⊆
      scoreSimplex n (n : ℝ) ∩ {v | (1 : ℝ) / 20 ≤ ∑ j, v j} := by
    intro v ⟨hv, hge⟩
    refine ⟨⟨fun j ↦ (hv j).1, ?_⟩, hge⟩
    calc ∑ j : Fin n, v j ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hv j).2
      _ = (n : ℝ) := by simp
  have hmeas_ge : MeasurableSet {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  have hmeas_set : MeasurableSet {v : Fin n → ℝ | (∀ j, v j ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) / 20 ≤ ∑ j, v j} := by
    have h1 : MeasurableSet ((⋂ j : Fin n, (fun v : Fin n → ℝ ↦ v j) ⁻¹' Icc (0 : ℝ) 1) ∩
        {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j}) :=
      (MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage (measurable_pi_apply j)).inter hmeas_ge
    convert h1 using 1
    ext v; simp
  calc
    _ ≤ ∫⁻ v in scoreSimplex n (n : ℝ), F_T (∑ j, v j) := by
      refine (lintegral_mono' hlaw_le le_rfl).trans ?_
      rw [lintegral_indicator hmeas_set]
      refine (lintegral_mono_set hsub).trans ?_
      rw [inter_comm, ← Measure.restrict_restrict hmeas_ge, ← lintegral_indicator hmeas_ge]
      refine lintegral_mono fun v ↦ ?_
      by_cases hge : (1 : ℝ) / 20 ≤ ∑ j, v j
      · rw [indicator_of_mem (show v ∈ {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j} from hge)]
        dsimp only [F_T]
        rw [indicator_of_mem (show ∑ j, v j ∈ Ici ((1 : ℝ) / 20) from hge)]
      · rw [indicator_of_notMem (show v ∉ {v : Fin n → ℝ | (1 : ℝ) / 20 ≤ ∑ j, v j} from hge)]
        exact zero_le
    _ = ∫⁻ T in Ioc (0 : ℝ) (n : ℝ),
          ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) * F_T T :=
      lintegral_comp_sum_scoreSimplex (by omega) (by positivity) hF_meas
    _ ≤ ∫⁻ T in Ioc ((1 : ℝ) / 20) (n : ℝ),
          ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ) * ((B.card - 1).factorial : ℝ))) *
            ENNReal.ofReal (1 / T) *
            ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
              ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
                ENNReal.ofReal (b ^ (A.card - 1) * a ^ (B.card - 1) /
                  ((1 + a + b) ^ n * (1 + a) ^ A.card * (1 + b) ^ B.card)) := by
      have hind : ∀ T, ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) * F_T T =
          (Ici ((1 : ℝ) / 20)).indicator
            (fun T ↦ ENNReal.ofReal (T ^ (n - 1) / ((n - 1).factorial : ℝ)) *
              ∫⁻ sA in Ioc (0 : ℝ) (n : ℝ),
                ENNReal.ofReal (sA ^ (A.card - 1) / ((A.card - 1).factorial : ℝ)) *
                  ∫⁻ sB in Ioc (0 : ℝ) (n : ℝ),
                    ENNReal.ofReal (sB ^ (B.card - 1) / ((B.card - 1).factorial : ℝ)) *
                      ENNReal.ofReal (C0 / ((T + sA + sB) ^ n * (T + sB) ^ A.card * (T + sA) ^ B.card))) T := by
        intro T
        dsimp only [F_T]
        by_cases h : (1 : ℝ) / 20 ≤ T
        · rw [indicator_of_mem (show T ∈ Ici ((1 : ℝ) / 20) from h),
            indicator_of_mem (show T ∈ Ici ((1 : ℝ) / 20) from h)]
        · rw [indicator_of_notMem (show T ∉ Ici ((1 : ℝ) / 20) from h),
            indicator_of_notMem (show T ∉ Ici ((1 : ℝ) / 20) from h), mul_zero]
      simp_rw [hind]
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hset_ae : (Ici ((1 : ℝ) / 20) ∩ Ioc (0 : ℝ) (n : ℝ) : Set ℝ) =ᵐ[volume] Ioc ((1 : ℝ) / 20) (n : ℝ) := by
        have h1 : Ici ((1 : ℝ) / 20) ∩ Ioc (0 : ℝ) (n : ℝ) = Icc ((1 : ℝ) / 20) (n : ℝ) := by
          ext T; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le (by norm_num) h1, h2⟩⟩
        rw [h1]; exact Ioc_ae_eq_Icc.symm
      rw [Measure.restrict_congr_set hset_ae]
      refine setLIntegral_mono' measurableSet_Ioc fun T hT ↦
        women_lintegral_case11_scale hn A B hA hB hT
    _ = ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((A.card - 1).factorial : ℝ) * ((B.card - 1).factorial : ℝ)) *
            Real.log (20 * (n : ℝ))) *
          ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
            ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
              ENNReal.ofReal (b ^ (A.card - 1) * a ^ (B.card - 1) /
                ((1 + a + b) ^ n * (1 + a) ^ A.card * (1 + b) ^ B.card)) := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_inv_Ioc (by norm_num) (le_trans (by norm_num) (show (5 : ℝ) ≤ n by exact_mod_cast hn)),
        ← ENNReal.ofReal_mul (div_nonneg C0_pos.le (by positivity))]
      congr 2; field_simp

-- Section 6: Global assembly for n >= 5 and final theorem

private theorem sum_by_card_le {n : ℕ} (F : ℕ → ℕ → ℝ≥0∞)
    (hE : Matching n → Set (ScoreProfile n))
    (hbound : ∀ π A B, IsCompatiblePartition π A B →
      continuousScoreLaw n (OrientedEvent π A B ∩ hE π) ≤ F A.card B.card) :
    (∑ π : Matching n, continuousScoreLaw n ({x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ∩ hE π)) ≤
      ∑ m₁ ∈ Finset.range (n + 1), ∑ m₂ ∈ Finset.range (n + 1 - m₁),
        if m₁ = 1 ∨ m₂ = 1 then 0
        else ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) * F m₁ m₂ := by
  classical
  have hpi_le : ∀ π : Matching n,
      continuousScoreLaw n ({x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ∩ hE π) ≤
        ∑ p : Finset (Fin n) × Finset (Fin n),
          if IsCompatiblePartition π p.1 p.2 then F p.1.card p.2.card else 0 := by
    intro π
    have hcov : ({x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ∩ hE π) ∩
        {x | ∀ r, Function.Injective (x r)} ⊆
        ⋃ p ∈ (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
          IsCompatiblePartition π p.1 p.2), (OrientedEvent π p.1 p.2 ∩ hE π) := by
      intro x ⟨⟨⟨h1, h2⟩, hEx⟩, hinj⟩
      obtain ⟨A, B, hc, hor⟩ := exists_compatiblePartition_of_stable hinj h1 h2
      exact mem_iUnion₂.mpr ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hor, hEx⟩
    have hae : (({x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ∩ hE π) : Set (ScoreProfile n)) =ᵐ[continuousScoreLaw n]
        ((({x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ∩ hE π) ∩
          {x | ∀ r, Function.Injective (x r)}) : Set (ScoreProfile n)) := by
      filter_upwards [ae_injective_rows n] with x hx
      exact propext ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
    rw [measure_congr hae]
    calc
      continuousScoreLaw n (({x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ∩ hE π) ∩
          {x | ∀ r, Function.Injective (x r)})
        ≤ continuousScoreLaw n (⋃ p ∈ (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
            IsCompatiblePartition π p.1 p.2), (OrientedEvent π p.1 p.2 ∩ hE π)) := measure_mono hcov
      _ ≤ ∑ p ∈ (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
            IsCompatiblePartition π p.1 p.2), continuousScoreLaw n (OrientedEvent π p.1 p.2 ∩ hE π) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ p ∈ (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
            IsCompatiblePartition π p.1 p.2), F p.1.card p.2.card :=
          Finset.sum_le_sum fun p hp ↦ hbound π p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = ∑ p : Finset (Fin n) × Finset (Fin n),
            if IsCompatiblePartition π p.1 p.2 then F p.1.card p.2.card else 0 :=
          Finset.sum_filter _ _
  calc
    (∑ π : Matching n, continuousScoreLaw n ({x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ∩ hE π))
      ≤ ∑ π : Matching n, ∑ p : Finset (Fin n) × Finset (Fin n),
          if IsCompatiblePartition π p.1 p.2 then F p.1.card p.2.card else 0 :=
        Finset.sum_le_sum fun π _ ↦ hpi_le π
    _ = ∑ p : Finset (Fin n) × Finset (Fin n), ∑ π : Matching n,
          if IsCompatiblePartition π p.1 p.2 then F p.1.card p.2.card else 0 :=
        Finset.sum_comm
    _ ≤ ∑ p : Finset (Fin n) × Finset (Fin n),
          if Disjoint p.1 p.2 ∧ p.1.card ≠ 1 ∧ p.2.card ≠ 1 then
            ((p.1.card.factorial * p.2.card.factorial : ℕ) : ℝ≥0∞) * F p.1.card p.2.card
          else 0 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hcond : Disjoint p.1 p.2 ∧ p.1.card ≠ 1 ∧ p.2.card ≠ 1
        · rw [if_pos hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul' ?_ le_rfl
          exact_mod_cast card_compatible_perms_le p.1 p.2 hcond.1
        · rw [if_neg hcond]
          have h0 : ∀ π : Matching n, ¬ IsCompatiblePartition π p.1 p.2 := fun π hc ↦
            hcond ⟨hc.1, hc.2.1, hc.2.2.1⟩
          simp [h0]
    _ = ∑ m₁ ∈ Finset.range (n + 1), ∑ m₂ ∈ Finset.range (n + 1 - m₁),
          if m₁ = 1 ∨ m₂ = 1 then 0
          else ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) * F m₁ m₂ := by
        let G (p : Finset (Fin n) × Finset (Fin n)) : ℝ≥0∞ :=
          if Disjoint p.1 p.2 ∧ p.1.card ≠ 1 ∧ p.2.card ≠ 1 then
            ((p.1.card.factorial * p.2.card.factorial : ℕ) : ℝ≥0∞) * F p.1.card p.2.card
          else 0
        have hpart : (∑ p : Finset (Fin n) × Finset (Fin n), G p) =
            ∑ m₁ ∈ Finset.range (n + 1), ∑ m₂ ∈ Finset.range (n + 1 - m₁),
              ∑ p ∈ (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
                Disjoint p.1 p.2 ∧ p.1.card = m₁ ∧ p.2.card = m₂), G p := by
          have hfilter : (∑ p : Finset (Fin n) × Finset (Fin n), G p) =
              ∑ p ∈ Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦ Disjoint p.1 p.2), G p := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hd : Disjoint p.1 p.2 <;> simp [G, hd]
          rw [hfilter]
          let fSig : ((_ : ℕ) × ℕ) → ℝ≥0∞ := fun s ↦
            ∑ p ∈ (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
              Disjoint p.1 p.2 ∧ p.1.card = s.1 ∧ p.2.card = s.2), G p
          change _ = ∑ m₁ ∈ Finset.range (n + 1), ∑ m₂ ∈ Finset.range (n + 1 - m₁), fSig ⟨m₁, m₂⟩
          rw [← Finset.sum_sigma (Finset.range (n + 1)) (fun m₁ ↦ Finset.range (n + 1 - m₁)) fSig]
          dsimp only [fSig]
          symm
          refine Finset.sum_biUnion (fun a _ b _ hab ↦ ?_) |>.symm.trans ?_
          · refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hab ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            exact Sigma.ext (hp1.2.1.symm.trans hp2.2.1) (heq_of_eq (hp1.2.2.symm.trans hp2.2.2))
          · congr 1
            ext ⟨A, B⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_sigma, Finset.mem_range]
            constructor
            · rintro ⟨⟨_, _⟩, _, hd, _, _⟩
              exact hd
            · intro hd
              have hsum_le : A.card + B.card ≤ n := by
                rw [← Finset.card_union_of_disjoint hd]
                simpa using Finset.card_le_univ (A ∪ B)
              exact ⟨⟨A.card, B.card⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hd, rfl, rfl⟩
        rw [hpart]
        refine Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
        have hsum_le : m₁ + m₂ ≤ n := by
          have h1 := Finset.mem_range.mp hm₁
          have h2 := Finset.mem_range.mp hm₂
          omega
        by_cases h1 : m₁ = 1 ∨ m₂ = 1
        · rw [if_pos h1]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpe := (Finset.mem_filter.mp hp).2
          have hneg : ¬ (Disjoint p.1 p.2 ∧ p.1.card ≠ 1 ∧ p.2.card ≠ 1) := by
            rcases h1 with rfl | rfl <;> intro hc <;> omega
          simp [G, hneg]
        · rw [if_neg h1]
          have hm1ne : m₁ ≠ 1 := fun h ↦ h1 (Or.inl h)
          have hm2ne : m₂ ≠ 1 := fun h ↦ h1 (Or.inr h)
          have hconst : ∀ p ∈ (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
              Disjoint p.1 p.2 ∧ p.1.card = m₁ ∧ p.2.card = m₂),
              G p = ((m₁.factorial * m₂.factorial : ℕ) : ℝ≥0∞) * F m₁ m₂ := by
            intro p hp
            rcases (Finset.mem_filter.mp hp).2 with ⟨hd, hc1, hc2⟩
            simp [G, hd, hc1, hc2, hm1ne, hm2ne]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          congr 1
          have hcnt := card_disjoint_pairs_mul_factorial n m₁ m₂ hsum_le
          have hcntR : ((Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
              Disjoint p.1 p.2 ∧ p.1.card = m₁ ∧ p.2.card = m₂).card : ℝ) *
              ((m₁.factorial * m₂.factorial : ℕ) : ℝ) =
              (n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ) := by
            have hfac_pos : (0 : ℝ) < ((n - m₁ - m₂).factorial : ℝ) := by positivity
            rw [eq_div_iff hfac_pos.ne']
            have hcast : ((Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
                Disjoint p.1 p.2 ∧ p.1.card = m₁ ∧ p.2.card = m₂).card : ℝ) *
                ((m₁.factorial : ℝ) * (m₂.factorial : ℝ) * ((n - m₁ - m₂).factorial : ℝ)) =
                (n.factorial : ℝ) := by exact_mod_cast hcnt
            push_cast
            linarith
          rw [← hcntR, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private lemma log_20n_le {n : ℕ} (hn : 5 ≤ n) :
    Real.log (20 * (n : ℝ)) ≤ 4 * Real.log ((n : ℝ) + 2) := by
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (49 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have hpow : 20 * (n : ℝ) ≤ ((n : ℝ) + 2) ^ 4 := by
    calc
      20 * (n : ℝ) ≤ 49 * ((n : ℝ) + 2) ^ 2 := by nlinarith
      _ ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ((n : ℝ) + 2) ^ 4 := by ring
  have hle := Real.log_le_log (by positivity) hpow
  rwa [Real.log_pow] at hle

private lemma log_1_add_20n_le {n : ℕ} (hn : 5 ≤ n) :
    Real.log (1 + 20 * (n : ℝ)) ≤ 4 * Real.log ((n : ℝ) + 2) := by
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (49 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have hpow : 1 + 20 * (n : ℝ) ≤ ((n : ℝ) + 2) ^ 4 := by
    calc
      1 + 20 * (n : ℝ) ≤ 49 * ((n : ℝ) + 2) ^ 2 := by nlinarith
      _ ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ((n : ℝ) + 2) ^ 4 := by ring
  have hle := Real.log_le_log (by positivity) hpow
  rwa [Real.log_pow] at hle

private lemma one_le_log_n_add_2 {n : ℕ} (hn : 5 ≤ n) :
    (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := (Real.exp_one_lt_d9.le).trans (by linarith)
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) h3

private lemma log_20n_nonneg {n : ℕ} (hn : 5 ≤ n) :
    0 ≤ Real.log (20 * (n : ℝ)) := by
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.log_nonneg (by linarith)

private theorem regime0_bound_large {n : ℕ} :
    (n.factorial : ℝ≥0∞) *
      (∑ π : Matching n, continuousScoreLaw n
        {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
          menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20}) ≤
    ENNReal.ofReal 1 := by
  have hrew : ∀ π : Matching n,
      {x : ScoreProfile n | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧
        menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20} =
      {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ∩
        {x | menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20} := by
    intro π; ext x; simp [and_assoc]
  simp_rw [hrew]
  have hsum_le := sum_by_card_le
    (fun _ _ ↦ ENNReal.ofReal ((((1 : ℝ) / 20) ^ n / (n.factorial : ℝ)) ^ 2))
    (fun π ↦ {x | menMinSum π x < (1 : ℝ) / 20 ∧ womenMinSum π x < (1 : ℝ) / 20})
    (fun π A B hc ↦ orientedEvent_regime0_le π A B hc)
  refine (mul_le_mul' le_rfl hsum_le).trans ?_
  have hterm_le :
      (∑ m₁ ∈ Finset.range (n + 1), ∑ m₂ ∈ Finset.range (n + 1 - m₁),
        if m₁ = 1 ∨ m₂ = 1 then (0 : ℝ≥0∞)
        else ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) *
          ENNReal.ofReal ((((1 : ℝ) / 20) ^ n / (n.factorial : ℝ)) ^ 2)) ≤
      ENNReal.ofReal (((n + 1 : ℝ) ^ 2 * (n.factorial : ℝ)) * ((((1 : ℝ) / 20) ^ n / (n.factorial : ℝ)) ^ 2)) := by
    calc
      _ ≤ ∑ _m₁ ∈ Finset.range (n + 1), ∑ _m₂ ∈ Finset.range (n + 1),
            ENNReal.ofReal (n.factorial : ℝ) * ENNReal.ofReal ((((1 : ℝ) / 20) ^ n / (n.factorial : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun m₁ _ ↦ ?_
          refine (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : n + 1 - m₁ ≤ n + 1))).trans ?_
          refine Finset.sum_le_sum fun m₂ _ ↦ ?_
          split_ifs
          · exact zero_le
          · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_pos _)
      _ = ENNReal.ofReal (((n + 1 : ℝ) ^ 2 * (n.factorial : ℝ)) * ((((1 : ℝ) / 20) ^ n / (n.factorial : ℝ)) ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
          rw [← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
  refine (mul_le_mul' le_rfl hterm_le).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsimp : (n.factorial : ℝ) * ((n + 1 : ℝ) ^ 2 * (n.factorial : ℝ) * (((1 : ℝ) / 20) ^ n / (n.factorial : ℝ)) ^ 2) =
      ((n : ℝ) + 1) ^ 2 / (400 : ℝ) ^ n := by
    have h400 : (((1 : ℝ) / 20) ^ n) ^ 2 = 1 / (400 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num [one_div_pow]
    rw [div_pow, h400]; field_simp [hfac_ne]
  rw [hsimp, div_le_one (by positivity)]
  have h400_ge : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 ≤ (400 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      push_cast
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc
        ((k : ℝ) + 1 + 1) ^ 2 ≤ 400 * ((k : ℝ) + 1) ^ 2 := by nlinarith
        _ ≤ 400 * (400 : ℝ) ^ k := by linarith
        _ = (400 : ℝ) ^ (k + 1) := by rw [pow_succ']
  exact h400_ge n

private theorem regime1_1d_sum_bound {n : ℕ} (hn : 5 ≤ n) :
    (∑ m ∈ Finset.Icc 2 n,
      (n.factorial : ℝ≥0∞) *
        (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) *
          (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
            ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (m - 1) / (1 + b) ^ n)))) ≤
    ENNReal.ofReal ((24 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
  have hC0 : 0 < C0 := C0_pos
  have hlog20 := log_20n_le hn
  have hlog20p1 := log_1_add_20n_le hn
  have hlog7 := one_le_log_n_add_2 hn
  have hlog_nn := log_20n_nonneg hn
  have hlog20p1_nn : 0 ≤ Real.log (1 + 20 * (n : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have : n.factorial = n * (n - 1).factorial := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [Nat.factorial_succ]
    exact_mod_cast this
  have hsplit_n : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit_n, Finset.sum_insert (by simp; omega)]
  have htop :
      (n.factorial : ℝ≥0∞) *
        (ENNReal.ofReal ((n.factorial : ℝ) / ((n - n).factorial : ℝ)) *
          (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((n - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
            ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (n - 1) / (1 + b) ^ n))) ≤
      ENNReal.ofReal ((16 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
    have hbt := lintegral_b_pow_div_one_add_le (n := n) (by omega) (by positivity : (0 : ℝ) ≤ 20 * n)
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hbt))).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one]
    have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrew_top : (n.factorial : ℝ) * ((n.factorial : ℝ) *
        (C0 / (((n - 1).factorial : ℝ) * ((n - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ)) *
          Real.log (1 + 20 * (n : ℝ)))) =
        C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) * Real.log (1 + 20 * (n : ℝ)) := by
      rw [hfac_n]; field_simp [hfac_ne]
    rw [hrew_top]
    have h1 : Real.log (20 * (n : ℝ)) * Real.log (1 + 20 * (n : ℝ)) ≤
        16 * (Real.log ((n : ℝ) + 2)) ^ 2 := by
      calc
        Real.log (20 * (n : ℝ)) * Real.log (1 + 20 * (n : ℝ))
          ≤ (4 * Real.log ((n : ℝ) + 2)) * (4 * Real.log ((n : ℝ) + 2)) :=
            mul_le_mul hlog20 hlog20p1 hlog20p1_nn (by linarith)
        _ = 16 * (Real.log ((n : ℝ) + 2)) ^ 2 := by ring
    have h2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h12 : (n : ℝ) ^ 2 * (Real.log (20 * (n : ℝ)) * Real.log (1 + 20 * (n : ℝ))) ≤
        ((n : ℝ) + 2) ^ 2 * (16 * (Real.log ((n : ℝ) + 2)) ^ 2) :=
      mul_le_mul h2 h1 (mul_nonneg hlog_nn hlog20p1_nn) (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h12 hC0.le
    calc
      C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) * Real.log (1 + 20 * (n : ℝ))
        = C0 * ((n : ℝ) ^ 2 * (Real.log (20 * (n : ℝ)) * Real.log (1 + 20 * (n : ℝ)))) := by ring
      _ ≤ C0 * (((n : ℝ) + 2) ^ 2 * (16 * (Real.log ((n : ℝ) + 2)) ^ 2)) := h3
      _ = (16 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by ring
  have hmid :
      (∑ m ∈ Finset.Icc 2 (n - 1),
        (n.factorial : ℝ≥0∞) *
          (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) *
            (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
              ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (m - 1) / (1 + b) ^ n)))) ≤
      ENNReal.ofReal ((8 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
    have hterm : ∀ m ∈ Finset.Icc 2 (n - 1),
        (n.factorial : ℝ≥0∞) *
          (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) *
            (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
              ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (m - 1) / (1 + b) ^ n))) ≤
        ENNReal.ofReal (C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) * (1 / ((n - m : ℕ) : ℝ))) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmn : m ≤ n - 1 := (Finset.mem_Icc.mp hm).2
      have hmk : m + (n - m) = n := by omega
      have hbt := lintegral_beta_ratio_le (m := m) (k := n - m) (by omega) (by omega) (by positivity : (0 : ℝ) ≤ 20 * n)
      rw [hmk] at hbt
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hbt))).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hfac_k : ((n - m).factorial : ℝ) = ((n - m : ℕ) : ℝ) * (((n - m) - 1).factorial : ℝ) := by
        have : (n - m).factorial = (n - m) * ((n - m) - 1).factorial := by
          obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
          rw [hk]; simp [Nat.factorial_succ]
        exact_mod_cast this
      have hne1 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : (((n - m) - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne4 : ((n - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - m ≠ 0 by omega)
      rw [hfac_n, hfac_k]
      field_simp [hne1, hne2, hne3, hne4]
    calc
      _ ≤ ∑ m ∈ Finset.Icc 2 (n - 1),
            ENNReal.ofReal (C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) * (1 / ((n - m : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) *
            ∑ m ∈ Finset.Icc 2 (n - 1), (1 / ((n - m : ℕ) : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((8 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum_harm : (∑ m ∈ Finset.Icc 2 (n - 1), (1 / ((n - m : ℕ) : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
            have hbij : (∑ m ∈ Finset.Icc 2 (n - 1), (1 / ((n - m : ℕ) : ℝ))) =
                ∑ k ∈ Finset.Icc 1 (n - 2), (1 / (k : ℝ)) := by
              refine Finset.sum_bij (fun m _ ↦ n - m) (fun m hm ↦ ?_) (fun m hm m' hm' h ↦ ?_)
                (fun k hk ↦ ⟨n - k, ?_, by simp only [Finset.mem_Icc] at hk; omega⟩) (fun _ _ ↦ rfl)
              · simp only [Finset.mem_Icc] at hm ⊢; omega
              · simp only [Finset.mem_Icc] at hm hm'; omega
              · simp only [Finset.mem_Icc] at hk ⊢; omega
            rw [hbij]
            exact (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (by omega : n - 2 ≤ n))
              (fun _ _ _ ↦ by positivity)).trans (harmonic_sum_le (by omega))
          have hlogn_le : 1 + Real.log (n : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by
            have := Real.log_le_log (by positivity : (0 : ℝ) < n) (by linarith : (n : ℝ) ≤ n + 2)
            linarith
          have hnn : 0 ≤ ∑ m ∈ Finset.Icc 2 (n - 1), (1 / ((n - m : ℕ) : ℝ)) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have hprod : Real.log (20 * (n : ℝ)) * (∑ m ∈ Finset.Icc 2 (n - 1), (1 / ((n - m : ℕ) : ℝ))) ≤
              8 * (Real.log ((n : ℝ) + 2)) ^ 2 := by
            calc
              Real.log (20 * (n : ℝ)) * (∑ m ∈ Finset.Icc 2 (n - 1), (1 / ((n - m : ℕ) : ℝ)))
                ≤ (4 * Real.log ((n : ℝ) + 2)) * (2 * Real.log ((n : ℝ) + 2)) :=
                  mul_le_mul hlog20 (hsum_harm.trans hlogn_le) hnn (by linarith)
              _ = 8 * (Real.log ((n : ℝ) + 2)) ^ 2 := by ring
          have h2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have h12 : (n : ℝ) ^ 2 * (Real.log (20 * (n : ℝ)) * ∑ m ∈ Finset.Icc 2 (n - 1), (1 / ((n - m : ℕ) : ℝ))) ≤
              ((n : ℝ) + 2) ^ 2 * (8 * (Real.log ((n : ℝ) + 2)) ^ 2) :=
            mul_le_mul h2 hprod (mul_nonneg hlog_nn hnn) (sq_nonneg _)
          have h3 := mul_le_mul_of_nonneg_left h12 hC0.le
          calc
            C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) * ∑ m ∈ Finset.Icc 2 (n - 1), (1 / ((n - m : ℕ) : ℝ))
              = C0 * ((n : ℝ) ^ 2 * (Real.log (20 * (n : ℝ)) * ∑ m ∈ Finset.Icc 2 (n - 1), (1 / ((n - m : ℕ) : ℝ)))) := by ring
            _ ≤ C0 * (((n : ℝ) + 2) ^ 2 * (8 * (Real.log ((n : ℝ) + 2)) ^ 2)) := h3
            _ = (8 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by ring
  refine (add_le_add htop hmid).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private theorem regime1_mixed_sum_bound {n : ℕ} (hn : 5 ≤ n) :
    (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
      (n.factorial : ℝ≥0∞) *
        (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) *
          (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) *
              Real.log (20 * (n : ℝ))) *
            ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
              ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
                ENNReal.ofReal (b ^ (m₁ - 1) * a ^ (m₂ - 1) /
                  ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂))))) ≤
    ENNReal.ofReal ((32 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
  have hC0 : 0 < C0 := C0_pos
  have hlog20 := log_20n_le hn
  have hlog7 := one_le_log_n_add_2 hn
  have hlog_nn := log_20n_nonneg hn
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have : n.factorial = n * (n - 1).factorial := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [Nat.factorial_succ]
    exact_mod_cast this
  have hfac_n2 : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
    have : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      simp [Nat.factorial_succ]
    exact_mod_cast this
  have hterm_eq : ∀ m₁ ∈ Finset.Icc 2 n, ∀ m₂ ∈ Finset.Icc 2 (n - m₁),
      (n.factorial : ℝ≥0∞) *
        (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) *
          (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) *
              Real.log (20 * (n : ℝ))) *
            ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
              ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
                ENNReal.ofReal (b ^ (m₁ - 1) * a ^ (m₂ - 1) /
                  ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂)))) =
      ENNReal.ofReal (C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ))) *
        ENNReal.ofReal ((n - 1 : ℝ)) *
        ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
          ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
            ENNReal.ofReal ((((n - 2).factorial : ℝ) /
              (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
              (b ^ (m₁ - 1) * a ^ (m₂ - 1) / ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂))) := by
    intro m₁ _ m₂ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun b hb ↦ ?_
    rw [← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((m₁ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : ((m₂ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : ((n - m₁ - m₂).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hcoeff : (n.factorial : ℝ) * ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ) *
        (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) *
          Real.log (20 * (n : ℝ)))) =
        C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) * ((n : ℝ) - 1) *
          (((n - 2).factorial : ℝ) /
            (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) := by
      rw [hfac_n, hfac_n2, hn1_cast]
      field_simp [hn1_pos.ne', hne2, hne3, hne4, hne5]
    let K := b ^ (m₁ - 1) * a ^ (m₂ - 1) / ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂)
    calc
      (n.factorial : ℝ) * ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ) *
          (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) *
            Real.log (20 * (n : ℝ)) * K))
        = ((n.factorial : ℝ) * ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ) *
            (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) *
              Real.log (20 * (n : ℝ))))) * K := by ring
      _ = (C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) * ((n : ℝ) - 1) *
            (((n - 2).factorial : ℝ) /
              (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)))) * K := by
          rw [hcoeff]
      _ = C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) * ((n : ℝ) - 1) *
            ((((n - 2).factorial : ℝ) /
              (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) * K) := by ring
  have hsum_eq :
      (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
        (n.factorial : ℝ≥0∞) *
          (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) *
            (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) *
                Real.log (20 * (n : ℝ))) *
              ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
                ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
                  ENNReal.ofReal (b ^ (m₁ - 1) * a ^ (m₂ - 1) /
                    ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂))))) =
      ENNReal.ofReal (C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ))) *
        (ENNReal.ofReal ((n - 1 : ℝ)) *
          ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
            ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (mixedIntegrand n a b)) := by
    rw [Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ hterm_eq m₁ hm₁ m₂ hm₂]
    simp_rw [← Finset.mul_sum]
    rw [mul_assoc]
    congr 1; congr 1
    have hmeas_b : ∀ m₁ m₂ : ℕ, Measurable (fun a : ℝ ↦
        ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
          ENNReal.ofReal ((((n - 2).factorial : ℝ) /
            (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
            (b ^ (m₁ - 1) * a ^ (m₂ - 1) / ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂)))) := fun m₁ m₂ ↦
      Measurable.lintegral_prod_right'
        (f := fun p : ℝ × ℝ ↦
          ENNReal.ofReal ((((n - 2).factorial : ℝ) /
            (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
            (p.2 ^ (m₁ - 1) * p.1 ^ (m₂ - 1) / ((1 + p.1 + p.2) ^ n * (1 + p.1) ^ m₁ * (1 + p.2) ^ m₂))))
        (by fun_prop)
    simp_rw [← lintegral_finsetSum _ fun m₂ _ ↦ hmeas_b _ m₂]
    rw [← lintegral_finsetSum _ fun m₁ _ ↦ Finset.measurable_sum _ fun m₂ _ ↦ hmeas_b m₁ m₂]
    refine setLIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ?_
    have hmeas_ab : ∀ m₁ m₂ : ℕ, Measurable (fun b : ℝ ↦
        ENNReal.ofReal ((((n - 2).factorial : ℝ) /
          (((n - m₁ - m₂).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ))) *
          (b ^ (m₁ - 1) * a ^ (m₂ - 1) / ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂)))) :=
      fun _ _ ↦ by fun_prop
    simp_rw [← lintegral_finsetSum _ fun m₂ _ ↦ hmeas_ab _ m₂]
    rw [← lintegral_finsetSum _ fun m₁ _ ↦ Finset.measurable_sum _ fun m₂ _ ↦ hmeas_ab m₁ m₂]
    refine setLIntegral_congr_fun measurableSet_Ioc fun b hb ↦ ?_
    unfold mixedIntegrand
    rw [ENNReal.ofReal_sum_of_nonneg fun m₁ _ ↦ Finset.sum_nonneg fun m₂ _ ↦ by
      have hap : 0 < a := ha.1; have hbp : 0 < b := hb.1; positivity]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun m₂ _ ↦ by
      have hap : 0 < a := ha.1; have hbp : 0 < b := hb.1; positivity]
  rw [hsum_eq]
  refine (mul_le_mul' le_rfl (mixed_2d_integral_le hn)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.log (20 * (n : ℝ)) * (8 * Real.log ((n : ℝ) + 2)) ≤
      32 * (Real.log ((n : ℝ) + 2)) ^ 2 := by
    calc
      Real.log (20 * (n : ℝ)) * (8 * Real.log ((n : ℝ) + 2))
        ≤ (4 * Real.log ((n : ℝ) + 2)) * (8 * Real.log ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hlog20 (by linarith)
      _ = 32 * (Real.log ((n : ℝ) + 2)) ^ 2 := by ring
  have h2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h12 : (n : ℝ) ^ 2 * (Real.log (20 * (n : ℝ)) * (8 * Real.log ((n : ℝ) + 2))) ≤
      ((n : ℝ) + 2) ^ 2 * (32 * (Real.log ((n : ℝ) + 2)) ^ 2) :=
    mul_le_mul h2 h1 (mul_nonneg hlog_nn (by linarith)) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h12 hC0.le
  calc
    C0 * (n : ℝ) ^ 2 * Real.log (20 * (n : ℝ)) * (8 * Real.log ((n : ℝ) + 2))
      = C0 * ((n : ℝ) ^ 2 * (Real.log (20 * (n : ℝ)) * (8 * Real.log ((n : ℝ) + 2)))) := by ring
    _ ≤ C0 * (((n : ℝ) + 2) ^ 2 * (32 * (Real.log ((n : ℝ) + 2)) ^ 2)) := h3
    _ = (32 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by ring

private theorem regime1_bound_large {n : ℕ} (hn : 5 ≤ n) :
    (n.factorial : ℝ≥0∞) *
      (∑ π : Matching n, continuousScoreLaw n
        {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧ (1 : ℝ) / 20 ≤ womenMinSum π x}) ≤
    ENNReal.ofReal ((96 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
  have hC0 : 0 < C0 := C0_pos
  have hlog20 := log_20n_le hn
  have hlog7 := one_le_log_n_add_2 hn
  have hlog_nn := log_20n_nonneg hn
  let F1 (m₁ m₂ : ℕ) : ℝ≥0∞ :=
    if m₁ = 0 ∧ m₂ = 0 then
      ENNReal.ofReal (C0 / ((n - 1).factorial : ℝ) * Real.log (20 * (n : ℝ)))
    else if 2 ≤ m₁ ∧ m₂ = 0 then
      ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
        ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (m₁ - 1) / (1 + b) ^ n)
    else if m₁ = 0 ∧ 2 ≤ m₂ then
      ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
        ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (m₂ - 1) / (1 + b) ^ n)
    else if 2 ≤ m₁ ∧ 2 ≤ m₂ then
      ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) *
          Real.log (20 * (n : ℝ))) *
        ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
          ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
            ENNReal.ofReal (b ^ (m₁ - 1) * a ^ (m₂ - 1) /
              ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂))
    else 0
  have hF1_bound : ∀ π A B, IsCompatiblePartition π A B →
      continuousScoreLaw n (OrientedEvent π A B ∩ {x | (1 : ℝ) / 20 ≤ womenMinSum π x}) ≤ F1 A.card B.card := by
    intro π A B hc
    refine (orientedEvent_regime1_le_women_lintegral π A B hc).trans ?_
    have hA1 : A.card ≠ 1 := hc.2.1
    have hB1 : B.card ≠ 1 := hc.2.2.1
    by_cases hA0 : A.card = 0
    · by_cases hB0 : B.card = 0
      · simp only [F1, hA0, hB0, and_self, ↓reduceIte]
        exact women_lintegral_case00 hn A B hA0 hB0
      · have hB2 : 2 ≤ B.card := by omega
        simp only [F1, hA0, hB0, hB2, and_false, and_self, ↓reduceIte]
        exact women_lintegral_case01 hn A B hA0 hB2
    · have hA2 : 2 ≤ A.card := by omega
      by_cases hB0 : B.card = 0
      · simp only [F1, hA0, hA2, hB0, and_true, ↓reduceIte]
        exact women_lintegral_case10 hn A B hA2 hB0
      · have hB2 : 2 ≤ B.card := by omega
        simp only [F1, hA0, hA2, hB0, hB2, and_false, and_true, ↓reduceIte]
        exact women_lintegral_case11 hn A B hA2 hB2
  have hrew : ∀ π : Matching n,
      {x : ScoreProfile n | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π ∧ (1 : ℝ) / 20 ≤ womenMinSum π x} =
      {x | IsScoreStable x (Equiv.refl _) ∧ IsScoreStable x π} ∩ {x | (1 : ℝ) / 20 ≤ womenMinSum π x} := by
    intro π; ext x; simp [and_assoc]
  simp_rw [hrew]
  have hsum_le := sum_by_card_le F1 (fun π ↦ {x | (1 : ℝ) / 20 ≤ womenMinSum π x}) hF1_bound
  refine (mul_le_mul' le_rfl hsum_le).trans ?_
  rw [Finset.mul_sum]
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have : n.factorial = n * (n - 1).factorial := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [Nat.factorial_succ]
    exact_mod_cast this
  have h00 :
      (n.factorial : ℝ≥0∞) *
        (ENNReal.ofReal ((n.factorial : ℝ) / ((n - 0 - 0).factorial : ℝ)) *
          ENNReal.ofReal (C0 / ((n - 1).factorial : ℝ) * Real.log (20 * (n : ℝ)))) ≤
      ENNReal.ofReal ((16 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
    simp only [Nat.sub_zero]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrew_00 : (n.factorial : ℝ) * (C0 / ((n - 1).factorial : ℝ) * Real.log (20 * (n : ℝ))) =
        C0 * (n : ℝ) * Real.log (20 * (n : ℝ)) := by
      rw [hfac_n]; field_simp [hne]
    rw [hrew_00]
    have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    have h2 : Real.log (20 * (n : ℝ)) ≤ 4 * (Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith
    have h12 : (n : ℝ) * Real.log (20 * (n : ℝ)) ≤
        ((n : ℝ) + 2) ^ 2 * (4 * (Real.log ((n : ℝ) + 2)) ^ 2) :=
      mul_le_mul h1 h2 hlog_nn (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h12 hC0.le
    have h4 : 4 * C0 * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 ≤
        (16 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by
      have hsq : 0 ≤ (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := sq_nonneg _
      nlinarith
    calc
      C0 * (n : ℝ) * Real.log (20 * (n : ℝ))
        = C0 * ((n : ℝ) * Real.log (20 * (n : ℝ))) := by ring
      _ ≤ C0 * (((n : ℝ) + 2) ^ 2 * (4 * (Real.log ((n : ℝ) + 2)) ^ 2)) := h3
      _ = 4 * C0 * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by ring
      _ ≤ (16 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := h4
  have hsplit_outer :
      (∑ m₁ ∈ Finset.range (n + 1),
        (n.factorial : ℝ≥0∞) *
          ∑ m₂ ∈ Finset.range (n + 1 - m₁),
            if m₁ = 1 ∨ m₂ = 1 then 0
            else ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) * F1 m₁ m₂) =
      ((n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - 0 - 0).factorial : ℝ)) * F1 0 0)) +
      (∑ m₂ ∈ Finset.Icc 2 n,
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₂).factorial : ℝ)) * F1 0 m₂)) +
      (∑ m₁ ∈ Finset.Icc 2 n,
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁).factorial : ℝ)) * F1 m₁ 0)) +
      (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) * F1 m₁ m₂)) := by
    have h01 : (0 : ℕ) ≠ 1 := by decide
    have hr0 : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hm1_zero : (∑ m₂ ∈ Finset.range (n + 1 - 1),
        if (1 : ℕ) = 1 ∨ m₂ = 1 then (0 : ℝ≥0∞)
        else ENNReal.ofReal ((n.factorial : ℝ) / ((n - 1 - m₂).factorial : ℝ)) * F1 1 m₂) = 0 := by
      simp
    rw [hm1_zero, mul_zero, zero_add]
    have hm0_part :
        (n.factorial : ℝ≥0∞) *
          (∑ m₂ ∈ Finset.range (n + 1 - 0),
            if (0 : ℕ) = 1 ∨ m₂ = 1 then 0
            else ENNReal.ofReal ((n.factorial : ℝ) / ((n - 0 - m₂).factorial : ℝ)) * F1 0 m₂) =
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - 0 - 0).factorial : ℝ)) * F1 0 0) +
        ∑ m₂ ∈ Finset.Icc 2 n,
          (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₂).factorial : ℝ)) * F1 0 m₂) := by
      simp only [Nat.sub_zero]
      rw [hr0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [h01, or_false, ↓reduceIte, or_true, zero_add, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
      have hne : m₂ ≠ 1 := by have := (Finset.mem_Icc.mp hm₂).1; omega
      simp [hne]
    have hge2_part :
        (∑ m₁ ∈ Finset.Icc 2 n,
          (n.factorial : ℝ≥0∞) *
            ∑ m₂ ∈ Finset.range (n + 1 - m₁),
              if m₁ = 1 ∨ m₂ = 1 then 0
              else ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) * F1 m₁ m₂) =
        (∑ m₁ ∈ Finset.Icc 2 n,
          (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁).factorial : ℝ)) * F1 m₁ 0)) +
        (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
          (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) * F1 m₁ m₂)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      have hm1_2 : 2 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
      have hm1_n : m₁ ≤ n := (Finset.mem_Icc.mp hm₁).2
      have hm1_ne1 : m₁ ≠ 1 := by omega
      by_cases hrem : n - m₁ < 2
      · have hIcc_empty : Finset.Icc 2 (n - m₁) = ∅ := by ext k; simp; omega
        rw [hIcc_empty, Finset.sum_empty, add_zero]
        by_cases hrem0 : n - m₁ = 0
        · have hrg : Finset.range (n + 1 - m₁) = {0} := by ext k; simp; omega
          rw [hrg, Finset.sum_singleton]; simp [hm1_ne1]
        · have hrg : Finset.range (n + 1 - m₁) = {0, 1} := by ext k; simp; omega
          rw [hrg, Finset.sum_pair (by decide)]; simp [hm1_ne1]
      · have hrg : Finset.range (n + 1 - m₁) = insert 0 (insert 1 (Finset.Icc 2 (n - m₁))) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrg, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [hm1_ne1, false_or, h01, ↓reduceIte, Nat.sub_zero, zero_add,
          mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
        have hne : m₂ ≠ 1 := by have := (Finset.mem_Icc.mp hm₂).1; omega
        simp [hne]
    rw [hm0_part, hge2_part]
    ac_rfl
  rw [hsplit_outer]
  have hF00 : F1 0 0 = ENNReal.ofReal (C0 / ((n - 1).factorial : ℝ) * Real.log (20 * (n : ℝ))) := by
    simp [F1]
  have hF02 : ∀ m₂ ∈ Finset.Icc 2 n,
      F1 0 m₂ = ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
        ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (m₂ - 1) / (1 + b) ^ n) := by
    intro m₂ hm₂
    have h2 : 2 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
    have hne : m₂ ≠ 0 := by omega
    simp [F1, h2, hne]
  have hF20 : ∀ m₁ ∈ Finset.Icc 2 n,
      F1 m₁ 0 = ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
        ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (m₁ - 1) / (1 + b) ^ n) := by
    intro m₁ hm₁
    have h2 : 2 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
    have hne : m₁ ≠ 0 := by omega
    simp [F1, h2, hne]
  have hF22 : ∀ m₁ ∈ Finset.Icc 2 n, ∀ m₂ ∈ Finset.Icc 2 (n - m₁),
      F1 m₁ m₂ = ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) *
          Real.log (20 * (n : ℝ))) *
        ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
          ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
            ENNReal.ofReal (b ^ (m₁ - 1) * a ^ (m₂ - 1) /
              ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂)) := by
    intro m₁ hm₁ m₂ hm₂
    have h1 : 2 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
    have h2 : 2 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
    have hne1 : m₁ ≠ 0 := by omega
    have hne2 : m₂ ≠ 0 := by omega
    simp [F1, h1, h2, hne1, hne2]
  have hS00 :
      (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - 0 - 0).factorial : ℝ)) * F1 0 0) ≤
      ENNReal.ofReal ((16 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
    rw [hF00]; exact h00
  have hS02 :
      (∑ m₂ ∈ Finset.Icc 2 n,
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₂).factorial : ℝ)) * F1 0 m₂)) ≤
      ENNReal.ofReal ((24 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
    have heq : (∑ m₂ ∈ Finset.Icc 2 n,
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₂).factorial : ℝ)) * F1 0 m₂)) =
        ∑ m ∈ Finset.Icc 2 n,
          (n.factorial : ℝ≥0∞) *
            (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) *
              (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
                ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (m - 1) / (1 + b) ^ n))) :=
      Finset.sum_congr rfl fun m₂ hm₂ ↦ by rw [hF02 m₂ hm₂]
    rw [heq]
    exact regime1_1d_sum_bound hn
  have hS20 :
      (∑ m₁ ∈ Finset.Icc 2 n,
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁).factorial : ℝ)) * F1 m₁ 0)) ≤
      ENNReal.ofReal ((24 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
    have heq : (∑ m₁ ∈ Finset.Icc 2 n,
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁).factorial : ℝ)) * F1 m₁ 0)) =
        ∑ m ∈ Finset.Icc 2 n,
          (n.factorial : ℝ≥0∞) *
            (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) *
              (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ)) * Real.log (20 * (n : ℝ))) *
                ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)), ENNReal.ofReal (b ^ (m - 1) / (1 + b) ^ n))) :=
      Finset.sum_congr rfl fun m₁ hm₁ ↦ by rw [hF20 m₁ hm₁]
    rw [heq]
    exact regime1_1d_sum_bound hn
  have hS22 :
      (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) * F1 m₁ m₂)) ≤
      ENNReal.ofReal ((32 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
    have heq : (∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) * F1 m₁ m₂)) =
        ∑ m₁ ∈ Finset.Icc 2 n, ∑ m₂ ∈ Finset.Icc 2 (n - m₁),
          (n.factorial : ℝ≥0∞) *
            (ENNReal.ofReal ((n.factorial : ℝ) / ((n - m₁ - m₂).factorial : ℝ)) *
              (ENNReal.ofReal (C0 / (((n - 1).factorial : ℝ) * ((m₁ - 1).factorial : ℝ) * ((m₂ - 1).factorial : ℝ)) *
                  Real.log (20 * (n : ℝ))) *
                ∫⁻ a in Ioc (0 : ℝ) (20 * (n : ℝ)),
                  ∫⁻ b in Ioc (0 : ℝ) (20 * (n : ℝ)),
                    ENNReal.ofReal (b ^ (m₁ - 1) * a ^ (m₂ - 1) /
                      ((1 + a + b) ^ n * (1 + a) ^ m₁ * (1 + b) ^ m₂)))) :=
      Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ by rw [hF22 m₁ hm₁ m₂ hm₂]
    rw [heq]
    exact regime1_mixed_sum_bound hn
  refine (add_le_add (add_le_add (add_le_add hS00 hS02) hS20) hS22).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem secondMoment_bound_large {n : ℕ} (hn : 5 ≤ n) :
    ∫ p, (numStableMatchings p : ℝ) ^ 2 ∂(uniformProfile n).toMeasure ≤
      (200 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by
  have hC0 : 0 < C0 := C0_pos
  have hlog7 := one_le_log_n_add_2 hn
  have htotal :
      ENNReal.ofReal (∫ p, (numStableMatchings p : ℝ) ^ 2 ∂(uniformProfile n).toMeasure) ≤
      ENNReal.ofReal ((200 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2) := by
    rw [secondMoment_eq_factorial_mul_sum]
    refine (mul_le_mul' le_rfl (sum_regime_split n)).trans ?_
    rw [mul_add, mul_left_comm (n.factorial : ℝ≥0∞) 2]
    refine (add_le_add regime0_bound_large (mul_le_mul' le_rfl (regime1_bound_large hn))).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ (8 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by
      have hC1 : (1 : ℝ) ≤ C0 := by
        unfold C0
        have he1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
        exact one_le_pow₀ (by linarith)
      have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have hprod : (1 : ℝ) ≤ ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by nlinarith
      have hsq : (1 : ℝ) ≤ (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hnn : 0 ≤ (200 * C0) * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by
    exact mul_nonneg (by linarith) (sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp htotal

theorem secondMoment_bound_small {n : ℕ} (hn : n ≤ 4) :
    ∫ p, (numStableMatchings p : ℝ) ^ 2 ∂(uniformProfile n).toMeasure ≤
      576 * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by
  have hpt : ∀ p : Profile n, (numStableMatchings p : ℝ) ^ 2 ≤ 576 := by
    intro p
    have hcard : numStableMatchings p ≤ n.factorial := by
      classical
      unfold numStableMatchings
      exact (Fintype.card_subtype_le _).trans (by simp [Matching, Fintype.card_perm])
    have hfac24 : n.factorial ≤ 24 := by
      interval_cases n <;> norm_num [Nat.factorial]
    have hle : (numStableMatchings p : ℝ) ≤ 24 := by exact_mod_cast hcard.trans hfac24
    have hnn : 0 ≤ (numStableMatchings p : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hint : Integrable (fun p : Profile n ↦ (numStableMatchings p : ℝ) ^ 2)
      (uniformProfile n).toMeasure := by
    have hdisc : DiscreteMeasurableSpace (Profile n) := ⟨fun _ ↦ trivial⟩
    exact memLp_one_iff_integrable.mp MemLp.of_discrete
  have hle_const : ∫ p, (numStableMatchings p : ℝ) ^ 2 ∂(uniformProfile n).toMeasure ≤ 576 := by
    calc
      ∫ p, (numStableMatchings p : ℝ) ^ 2 ∂(uniformProfile n).toMeasure
        ≤ ∫ _p, (576 : ℝ) ∂(uniformProfile n).toMeasure :=
          integral_mono hint (integrable_const 576) hpt
      _ = 576 := by simp
  have hscale : (1 : ℝ) ≤ (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2) ≤ 2 := by
        have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
    have hlog : (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) + 2) :=
      hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
    have hmul : (1 : ℝ) ≤ ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by nlinarith
    nlinarith
  nlinarith

end LennonPittelSecondMoment

end

theorem OMA.solution : OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1.H2 := by
  refine ⟨max 576 (200 * LennonPittelSecondMoment.C0), fun n ↦ ?_⟩
  have hsq : 0 ≤ (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 := sq_nonneg _
  by_cases hn : n ≤ 4
  · exact (LennonPittelSecondMoment.secondMoment_bound_small hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq)
  · exact (LennonPittelSecondMoment.secondMoment_bound_large (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq)
