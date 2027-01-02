import OMAStatements.S_mo_65029_c3

open Filter MeasureTheory Set Topology Metric

namespace OMA.P_mo_65029_c3
open OMA.S_mo_65029_c3

/-! ### The canonical limit representative -/

open Classical in
/-- pointwise limit where it exists, `0` elsewhere -/
noncomputable def glim (f : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L) then h.choose else 0

lemma glim_spec {f : ℕ → ℝ → ℝ} {x : ℝ} (h : ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L)) :
    Tendsto (fun n => f n x) atTop (𝓝 (glim f x)) := by
  unfold glim; rw [dif_pos h]; exact h.choose_spec

lemma glim_eq {f : ℕ → ℝ → ℝ} {x L : ℝ} (h : Tendsto (fun n => f n x) atTop (𝓝 L)) :
    glim f x = L := tendsto_nhds_unique (glim_spec ⟨L, h⟩) h

lemma glim_meas {f : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (f n)) : Measurable (glim f) := by
  classical
  have hC : MeasurableSet {x | ∃ c : ℝ, Tendsto (fun n => f n x) atTop (𝓝 c)} :=
    measurableSet_exists_tendsto (fun i => (hc i).measurable)
  refine measurable_of_tendsto_metrizable
    (f := fun n => {x | ∃ c : ℝ, Tendsto (fun n => f n x) atTop (𝓝 c)}.indicator (f n))
    (fun n => (hc n).measurable.indicator hC) ?_
  rw [tendsto_pi_nhds]
  intro x
  by_cases hx : ∃ c : ℝ, Tendsto (fun n => f n x) atTop (𝓝 c)
  · have hm : x ∈ {x | ∃ c : ℝ, Tendsto (fun n => f n x) atTop (𝓝 c)} := hx
    simp only [indicator_of_mem hm]
    exact glim_spec hx
  · have hm : x ∉ {x | ∃ c : ℝ, Tendsto (fun n => f n x) atTop (𝓝 c)} := hx
    have h0 : glim f x = 0 := by unfold glim; rw [dif_neg hx]
    rw [h0]
    simp only [indicator_of_notMem hm]
    exact tendsto_const_nhds

/-! ### Uniform Cauchy toolbox -/

lemma uc_empty {f : ℕ → ℝ → ℝ} : UniformCauchySeqOn f atTop ∅ := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε _
  exact ⟨0, fun m _ n _ x hx => absurd hx (notMem_empty x)⟩

lemma uc_union {f : ℕ → ℝ → ℝ} {A B : Set ℝ} (h1 : UniformCauchySeqOn f atTop A)
    (h2 : UniformCauchySeqOn f atTop B) : UniformCauchySeqOn f atTop (A ∪ B) := by
  rw [Metric.uniformCauchySeqOn_iff] at *
  intro ε hε
  obtain ⟨N1, h1⟩ := h1 ε hε
  obtain ⟨N2, h2⟩ := h2 ε hε
  refine ⟨max N1 N2, fun m hm n hn x hx => ?_⟩
  rcases hx with hx | hx
  · exact h1 m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn) x hx
  · exact h2 m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn) x hx

lemma uc_tendsto {f : ℕ → ℝ → ℝ} {A : Set ℝ} (h : UniformCauchySeqOn f atTop A) :
    TendstoUniformlyOn f (glim f) atTop A :=
  h.tendstoUniformlyOn_of_tendsto fun _ hx =>
    glim_spec (cauchy_map_iff_exists_tendsto.1 (h.cauchy_map hx))

lemma uc_singleton {f : ℕ → ℝ → ℝ} {x : ℝ}
    (h : ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L)) : UniformCauchySeqOn f atTop {x} := by
  obtain ⟨L, hL⟩ := h
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq ε hε
  exact ⟨N, fun m hm n hn y hy => by rw [mem_singleton_iff.1 hy]; exact hN m hm n hn⟩

lemma uc_closure {f : ℕ → ℝ → ℝ} {A : Set ℝ} (hc : ∀ n, Continuous (f n))
    (h : UniformCauchySeqOn f atTop A) : UniformCauchySeqOn f atTop (closure A) := by
  rw [Metric.uniformCauchySeqOn_iff] at *
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have hcl : IsClosed {y | dist (f m y) (f n y) ≤ ε / 2} :=
    isClosed_le ((hc m).dist (hc n)) continuous_const
  have hmem : x ∈ {y | dist (f m y) (f n y) ≤ ε / 2} :=
    closure_minimal (fun y hy => (hN m hm n hn y hy).le) hcl hx
  exact lt_of_le_of_lt hmem (half_lt_self hε)

/-! ### Isolated points toolbox -/

lemma iso_mono {S T : Set ℝ} (h : IsUnionOfIsolatedPoints S) (hT : T ⊆ S) :
    IsUnionOfIsolatedPoints T := by
  intro x hx
  obtain ⟨U, hU, hUS⟩ := h x (hT hx)
  have hxU : x ∈ U := by
    have : x ∈ U ∩ S := by rw [hUS]; rfl
    exact this.1
  refine ⟨U, hU, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyT⟩
    have : y ∈ U ∩ S := ⟨hyU, hT hyT⟩
    rw [hUS] at this
    exact this
  · intro hy
    rw [mem_singleton_iff.1 hy]
    exact ⟨hxU, hx⟩

lemma iso_finite {S : Set ℝ} (h : S.Finite) : IsUnionOfIsolatedPoints S := by
  intro x hx
  refine ⟨(S \ {x})ᶜ, (h.subset diff_subset).isClosed.isOpen_compl, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact h1 ⟨h2, hne⟩
  · intro hy
    rw [mem_singleton_iff.1 hy]
    exact ⟨fun h' => h'.2 rfl, hx⟩

lemma iso_compact_finite {S : Set ℝ} {a b : ℝ} (hS : IsClosed S) (hsub : S ⊆ Icc a b)
    (h : IsUnionOfIsolatedPoints S) : S.Finite := by
  by_contra hinf
  obtain ⟨x, hxS, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact (K := S) hinf
    (isCompact_Icc.of_isClosed_subset hS hsub) subset_rfl
  obtain ⟨U, hU, hUS⟩ := h x hxS
  have hxU : x ∈ U := by
    have : x ∈ U ∩ S := by rw [hUS]; rfl
    exact this.1
  obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.1 hacc U (hU.mem_nhds hxU)
  rw [hUS] at hy
  exact hne hy

/-! ### Tail sets and Egoroff sets -/

lemma mem_tail {I : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {k N : ℕ} {x : ℝ} :
    x ∈ tailSet I f g k N ↔ ∃ i, N ≤ i ∧ x ∈ I ∧ 1 / ((k : ℝ) + 1) ≤ |f i x - g x| := by
  simp only [tailSet, mem_iUnion, exists_prop, mem_setOf_eq, ge_iff_le]

lemma tail_anti {I : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {k N N' : ℕ} (h : N ≤ N') :
    tailSet I f g k N' ⊆ tailSet I f g k N := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_tail.1 hx
  exact mem_tail.2 ⟨i, le_trans h hi, hx⟩

lemma egoroff_sub (I : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (n : ℕ → ℝ → ℕ) (ε : ℝ) :
    egoroffSet I f g n ε ⊆ I := by
  intro x hx
  simp only [egoroffSet, mem_iUnion] at hx
  obtain ⟨k, hk⟩ := hx
  obtain ⟨i, _, hxI, _⟩ := mem_tail.1 hk
  exact hxI

lemma tu_egoroff (I : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (n : ℕ → ℝ → ℕ) (ε : ℝ) :
    TendstoUniformlyOn f g atTop (I \ egoroffSet I f g n ε) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  filter_upwards [eventually_ge_atTop (n k ε)] with i hi x hx
  by_contra hcon
  rw [not_lt, Real.dist_eq, abs_sub_comm] at hcon
  apply hx.2
  simp only [egoroffSet, mem_iUnion]
  exact ⟨k, mem_tail.2 ⟨i, hi, hx.1, by linarith⟩⟩

lemma egoroff (a b : ℝ) (f : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (f n))
    (hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b →
      ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L))
    (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ M, volume (tailSet (Icc a b) f (glim f) k M) < ENNReal.ofReal η := by
  have hfg : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b →
      Tendsto (fun n => f n x) atTop (𝓝 (glim f x)) := by
    filter_upwards [hae] with x hx hxI using glim_spec (hx hxI)
  have ht := MeasureTheory.Egorov.measure_notConvergentSeq_tendsto_zero (μ := volume)
    (s := Icc a b) (f := f) (g := glim f)
    (fun n => ((hc n).measurable.edist (glim_meas hc))) measurableSet_Icc
    (by simp) hfg (k + 2)
  obtain ⟨M, hM⟩ := (ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  refine ⟨M, lt_of_le_of_lt (measure_mono ?_) hM⟩
  intro x hx
  obtain ⟨i, hi, hxI, hle⟩ := mem_tail.1 hx
  refine ⟨hxI, Egorov.mem_notConvergentSeq_iff.2 ⟨i, hi, ?_⟩⟩
  rw [edist_dist, Real.dist_eq]
  have hcast : ((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
  have h1 : (((k + 2 : ℕ) : ENNReal))⁻¹ = ENNReal.ofReal (((k : ℝ) + 2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), hcast, ENNReal.ofReal_natCast]
  rw [h1]
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hpos hle)]
  have h2 : ((k : ℝ) + 2)⁻¹ < 1 / ((k : ℝ) + 1) := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

lemma mono_choice (P : ℝ → ℕ → Prop) (hex : ∀ ε > 0, ∃ m, P ε m)
    (hmono : ∀ ε₁ ε₂ m, 0 < ε₁ → ε₁ ≤ ε₂ → P ε₁ m → P ε₂ m) :
    ∃ c : ℝ → ℕ, (∀ ε > 0, P ε (c ε)) ∧ ∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → c ε₂ ≤ c ε₁ := by
  classical
  refine ⟨fun ε => if h : ∃ m, P ε m then Nat.find h else 0, fun ε hε => ?_,
    fun ε₁ ε₂ h1 h12 => ?_⟩
  · have h := hex ε hε
    simp only [dif_pos h]
    exact Nat.find_spec h
  · have h1' := hex ε₁ h1
    have h2' := hex ε₂ (lt_of_lt_of_le h1 h12)
    simp only [dif_pos h1', dif_pos h2']
    exact Nat.find_min' h2' (hmono ε₁ ε₂ _ h1 h12 (Nat.find_spec h1'))

lemma exists_choice (a b : ℝ) (f : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (f n))
    (hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b →
      ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L))
    (C : ℝ → Set ℝ) (hC : ∀ ε > 0, TendstoUniformlyOn f (glim f) atTop (C ε))
    (hCm : ∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → C ε₂ ⊆ C ε₁) :
    ∃ n : ℕ → ℝ → ℕ, IsValidEgoroffChoice (Icc a b) f (glim f) n ∧
      (∀ ε > 0, egoroffSet (Icc a b) f (glim f) n ε ⊆ Icc a b \ C ε) ∧
      (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ →
        egoroffSet (Icc a b) f (glim f) n ε₁ ⊆ egoroffSet (Icc a b) f (glim f) n ε₂) := by
  have key : ∀ k : ℕ, ∃ c : ℝ → ℕ,
      (∀ ε > 0, (volume (tailSet (Icc a b) f (glim f) k (c ε)) < ENNReal.ofReal (ε / 2 ^ (k + 1))
        ∧ ∀ i ≥ c ε, ∀ x ∈ C ε, |f i x - glim f x| < 1 / ((k : ℝ) + 1))) ∧
      ∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → c ε₂ ≤ c ε₁ := by
    intro k
    apply mono_choice (fun ε m =>
      volume (tailSet (Icc a b) f (glim f) k m) < ENNReal.ofReal (ε / 2 ^ (k + 1))
        ∧ ∀ i ≥ m, ∀ x ∈ C ε, |f i x - glim f x| < 1 / ((k : ℝ) + 1))
    · intro ε hε
      obtain ⟨M, hM⟩ := egoroff a b f hc hae k (ε / 2 ^ (k + 1)) (by positivity)
      have hev := Metric.tendstoUniformlyOn_iff.1 (hC ε hε) (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨R, hR⟩ := eventually_atTop.1 hev
      refine ⟨max M R, lt_of_le_of_lt (measure_mono (tail_anti (le_max_left _ _))) hM,
        fun i hi x hx => ?_⟩
      have h3 := hR i (le_trans (le_max_right _ _) hi) x hx
      rwa [Real.dist_eq, abs_sub_comm] at h3
    · rintro ε₁ ε₂ m h1 h12 ⟨hv, hu⟩
      exact ⟨lt_of_lt_of_le hv (ENNReal.ofReal_le_ofReal (by gcongr)),
        fun i hi x hx => hu i hi x (hCm ε₁ ε₂ h1 h12 hx)⟩
  choose n hn hnm using key
  refine ⟨n, fun ε hε k => (hn k ε hε).1, fun ε hε x hx => ?_, fun ε₁ ε₂ h1 h12 x hx => ?_⟩
  · simp only [egoroffSet, mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    obtain ⟨i, hi, hxI, hle⟩ := mem_tail.1 hk
    exact ⟨hxI, fun hxC => absurd ((hn k ε hε).2 i hi x hxC) (not_lt.2 hle)⟩
  · simp only [egoroffSet, mem_iUnion] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, tail_anti (hnm k ε₁ ε₂ h1 h12) hk⟩

/-! ### The non-uniform set -/

lemma nus_closed {I : Set ℝ} {f : ℕ → ℝ → ℝ} (hI : IsClosed I) :
    IsClosed (nonUniformSet I f) := by
  have h : nonUniformSet I f =
      I ∩ (⋃₀ {U | IsOpen U ∧ UniformCauchySeqOn f atTop (I ∩ U)})ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      rintro ⟨U, hU, hxU⟩
      exact h U hU.1 hxU hU.2
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun U hU hxU hUC => h ⟨U, ⟨hU, hUC⟩, hxU⟩⟩
  rw [h]
  exact hI.inter (isOpen_sUnion fun U hU => hU.1).isClosed_compl

lemma uc_off {I : Set ℝ} {f : ℕ → ℝ → ℝ} (hI : IsCompact I) (δ : ℝ) (hδ : 0 < δ) :
    UniformCauchySeqOn f atTop (I \ thickening δ (nonUniformSet I f)) := by
  have hK : IsCompact (I \ thickening δ (nonUniformSet I f)) := hI.diff isOpen_thickening
  refine hK.induction_on (p := fun s => UniformCauchySeqOn f atTop s) uc_empty
    (fun s t hst ht => ht.mono hst) (fun s t hs ht => uc_union hs ht) ?_
  intro x hx
  have hxN : x ∉ nonUniformSet I f := fun h => hx.2 (self_subset_thickening hδ _ h)
  have hex : ∃ U, IsOpen U ∧ x ∈ U ∧ UniformCauchySeqOn f atTop (I ∩ U) := by
    by_contra hcon
    push_neg at hcon
    exact hxN ⟨hx.1, fun U hU hxU hUC => hcon U hU hxU hUC⟩
  obtain ⟨U, hU, hxU, hUC⟩ := hex
  refine ⟨(I \ thickening δ (nonUniformSet I f)) ∩ U, inter_mem_nhdsWithin _ (hU.mem_nhds hxU),
    hUC.mono ?_⟩
  exact fun y hy => ⟨hy.1.1, hy.2⟩

lemma part1 {I : Set ℝ} {f : ℕ → ℝ → ℝ} (g : ℝ → ℝ) (E : Set ℝ) (hE : IsClosed E)
    (h : TendstoUniformlyOn f g atTop (I \ E)) : nonUniformSet I f ⊆ E := by
  intro x hx
  by_contra hxE
  refine hx.2 Eᶜ hE.isOpen_compl hxE ?_
  rw [← diff_eq]
  exact h.uniformCauchySeqOn

lemma exists_delta (N : Set ℝ) (hN : IsClosed N) (hb : Bornology.IsBounded N)
    (h0 : volume N = 0) :
    ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε ∧ δ ε ≤ ε ∧
        volume (cthickening (δ ε) N) < ENNReal.ofReal ε) ∧
      (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → δ ε₁ ≤ δ ε₂) := by
  have ht := tendsto_measure_cthickening_of_isClosed (μ := volume)
    ⟨1, zero_lt_one, hb.cthickening.measure_lt_top.ne⟩ hN
  rw [h0] at ht
  obtain ⟨c, hc1, hc2⟩ := mono_choice
    (fun ε m => volume (cthickening (1 / ((m : ℝ) + 1)) N) < ENNReal.ofReal ε ∧
      1 / ((m : ℝ) + 1) ≤ ε) (by
      intro ε hε
      have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have e1 := (ht.comp h1).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))
      have e2 := h1.eventually (Iic_mem_nhds hε)
      obtain ⟨m, hm1, hm2⟩ := (e1.and e2).exists
      exact ⟨m, hm1, hm2⟩) (by
      rintro ε₁ ε₂ m _ h12 ⟨hv, hu⟩
      exact ⟨lt_of_lt_of_le hv (ENNReal.ofReal_le_ofReal h12), le_trans hu h12⟩)
  refine ⟨fun ε => 1 / ((c ε : ℝ) + 1), fun ε hε => ⟨by positivity, (hc1 ε hε).2, (hc1 ε hε).1⟩,
    fun ε₁ ε₂ h1 h12 => ?_⟩
  have hle : (c ε₂ : ℝ) ≤ c ε₁ := by exact_mod_cast hc2 ε₁ ε₂ h1 h12
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma exists_E (a b : ℝ) (f : ℕ → ℝ → ℝ) (h0 : volume (nonUniformSet (Icc a b) f) = 0) :
    ∃ E : ℝ → Set ℝ,
      (∀ ε > 0, E ε ⊆ Icc a b ∧ IsClosed (E ε) ∧ volume (E ε) < ENNReal.ofReal ε ∧
        TendstoUniformlyOn f (glim f) atTop (Icc a b \ E ε)) ∧
      (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → E ε₁ ⊆ E ε₂) ∧
      (⋂ (ε : ℝ) (_ : 0 < ε), E ε) ⊆ nonUniformSet (Icc a b) f := by
  have hNc : IsClosed (nonUniformSet (Icc a b) f) := nus_closed isClosed_Icc
  have hNb : Bornology.IsBounded (nonUniformSet (Icc a b) f) :=
    (Metric.isBounded_Icc a b).subset (fun x hx => hx.1)
  obtain ⟨δ, hδ, hδm⟩ := exists_delta _ hNc hNb h0
  refine ⟨fun ε => Icc a b ∩ cthickening (δ ε) (nonUniformSet (Icc a b) f),
    fun ε hε => ⟨inter_subset_left, isClosed_Icc.inter isClosed_cthickening,
      lt_of_le_of_lt (measure_mono inter_subset_right) (hδ ε hε).2.2, ?_⟩,
    fun ε₁ ε₂ h1 h12 => inter_subset_inter_right _ (cthickening_mono (hδm ε₁ ε₂ h1 h12) _), ?_⟩
  · refine (uc_tendsto (uc_off (I := Icc a b) isCompact_Icc (δ ε) (hδ ε hε).1)).mono ?_
    intro y hy
    exact ⟨hy.1, fun hyt => hy.2 ⟨hy.1, thickening_subset_cthickening _ _ hyt⟩⟩
  · intro x hx
    have hcl : x ∈ closure (nonUniformSet (Icc a b) f) := by
      rw [closure_eq_iInter_cthickening]
      simp only [mem_iInter] at hx ⊢
      intro ε hε
      exact cthickening_mono (hδ ε hε).2.1 _ (hx ε hε).2
    rwa [hNc.closure_eq] at hcl

/-! ### σ-uniform sets and the perfect kernel -/

/-- covered by countably many sets on which `f` is uniformly Cauchy -/
def SigU (f : ℕ → ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∃ B : Set (Set ℝ), B.Countable ∧ A ⊆ ⋃₀ B ∧ ∀ s ∈ B, UniformCauchySeqOn f atTop s

lemma sigU_mono {f : ℕ → ℝ → ℝ} {A B : Set ℝ} (h : SigU f A) (hBA : B ⊆ A) : SigU f B := by
  obtain ⟨S, c, s, u⟩ := h
  exact ⟨S, c, hBA.trans s, u⟩

lemma sigU_of_uc {f : ℕ → ℝ → ℝ} {A : Set ℝ} (h : UniformCauchySeqOn f atTop A) : SigU f A :=
  ⟨{A}, countable_singleton _, by rw [sUnion_singleton],
    fun s hs => by rw [mem_singleton_iff.1 hs]; exact h⟩

lemma sigU_union {f : ℕ → ℝ → ℝ} {A B : Set ℝ} (h1 : SigU f A) (h2 : SigU f B) :
    SigU f (A ∪ B) := by
  obtain ⟨S1, c1, s1, u1⟩ := h1
  obtain ⟨S2, c2, s2, u2⟩ := h2
  refine ⟨S1 ∪ S2, c1.union c2, ?_, ?_⟩
  · rw [sUnion_union]; exact union_subset_union s1 s2
  · rintro s (hs | hs)
    · exact u1 s hs
    · exact u2 s hs

lemma sigU_biUnion {f : ℕ → ℝ → ℝ} {ι : Type} (T : Set ι) (hT : T.Countable) (A : ι → Set ℝ)
    (h : ∀ i ∈ T, SigU f (A i)) : SigU f (⋃ i ∈ T, A i) := by
  choose! S c s u using h
  refine ⟨⋃ i ∈ T, S i, hT.biUnion c, ?_, ?_⟩
  · intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨t, ht, hxt⟩ := s i hi hx
    exact ⟨t, mem_biUnion hi ht, hxt⟩
  · intro t ht
    simp only [mem_iUnion, exists_prop] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact u i hi t ht

lemma sigU_all {f : ℕ → ℝ → ℝ} (I D : Set ℝ) (hIc : IsClosed I)
    (hD : ∀ x ∈ I, x ∉ D → ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L))
    (hP : ¬ ∃ P ⊆ I, IsClosed P ∧ P.Nonempty ∧
          (∀ x ∈ P, ¬ ∃ U, IsOpen U ∧ U ∩ P = {x}) ∧
          ∀ U, IsOpen U → (U ∩ P).Nonempty → ¬ UniformCauchySeqOn f atTop (U ∩ P)) :
    SigU f (I \ D) := by
  obtain ⟨K, hKdef⟩ : ∃ K : Set ℝ,
      K = {x | ∀ U, IsOpen U → x ∈ U → ¬ SigU f ((I ∩ U) \ D)} := ⟨_, rfl⟩
  have hKmem : ∀ x, x ∉ K → ∃ U, IsOpen U ∧ x ∈ U ∧ SigU f ((I ∩ U) \ D) := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    exact hx (by rw [hKdef]; exact fun U hU hxU => hcon U hU hxU)
  have hKuse : ∀ x ∈ K, ∀ U, IsOpen U → x ∈ U → ¬ SigU f ((I ∩ U) \ D) := by
    intro x hx
    rw [hKdef] at hx
    exact hx
  have lind : ∀ V, IsOpen V → Disjoint V K → SigU f ((I ∩ V) \ D) := by
    intro V _ hVK
    have hex : ∀ x : V, ∃ U, IsOpen U ∧ (x : ℝ) ∈ U ∧ SigU f ((I ∩ U) \ D) :=
      fun x => hKmem x (fun h => (Set.disjoint_left.1 hVK) x.2 h)
    choose U hUo hxU hUs using hex
    obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
    refine sigU_mono (sigU_biUnion T hT (fun x => (I ∩ U x) \ D) (fun x _ => hUs x)) ?_
    rintro y ⟨⟨hyI, hyV⟩, hyD⟩
    have hy : y ∈ ⋃ i, U i := mem_iUnion.2 ⟨⟨y, hyV⟩, hxU ⟨y, hyV⟩⟩
    rw [← hTU] at hy
    simp only [mem_iUnion, exists_prop] at hy ⊢
    obtain ⟨i, hi, hyi⟩ := hy
    exact ⟨i, hi, ⟨hyI, hyi⟩, hyD⟩
  have hKI : K ⊆ I := by
    intro x hx
    by_contra hxI
    refine hKuse x hx Iᶜ hIc.isOpen_compl hxI (sigU_mono (sigU_of_uc uc_empty) ?_)
    rintro y ⟨⟨h1, h2⟩, _⟩
    exact (h2 h1).elim
  have hKc : IsClosed K := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨U, hU, hxU, hs⟩ := hKmem x hx
    exact ⟨U, fun y hy hyK => hKuse y hyK U hU hy hs, hU, hxU⟩
  by_cases hKe : K = ∅
  · have h1 := lind univ isOpen_univ (by rw [hKe]; exact disjoint_empty _)
    refine sigU_mono h1 ?_
    rintro y ⟨h1, h2⟩
    exact ⟨⟨h1, trivial⟩, h2⟩
  · exfalso
    apply hP
    refine ⟨K, hKI, hKc, nonempty_iff_ne_empty.2 hKe, ?_, ?_⟩
    · rintro x hxK ⟨U, hU, hUK⟩
      have hxU : x ∈ U := by
        have : x ∈ U ∩ K := by rw [hUK]; rfl
        exact this.1
      have hV : SigU f ((I ∩ (U \ {x})) \ D) := by
        refine lind (U \ {x}) (hU.sdiff isClosed_singleton) ?_
        rw [Set.disjoint_left]
        rintro y ⟨hyU, hyx⟩ hyK
        have : y ∈ U ∩ K := ⟨hyU, hyK⟩
        rw [hUK] at this
        exact hyx this
      apply hKuse x hxK U hU hxU
      by_cases hx : x ∈ I ∧ x ∉ D
      · refine sigU_mono (sigU_union hV (sigU_of_uc (uc_singleton (hD x hx.1 hx.2)))) ?_
        rintro y ⟨⟨hyI, hyU⟩, hyD⟩
        by_cases hyx : y = x
        · right; exact hyx
        · left; exact ⟨⟨hyI, hyU, hyx⟩, hyD⟩
      · refine sigU_mono hV ?_
        rintro y ⟨⟨hyI, hyU⟩, hyD⟩
        refine ⟨⟨hyI, hyU, ?_⟩, hyD⟩
        intro hyx
        rw [mem_singleton_iff.1 hyx] at hyI hyD
        exact hx ⟨hyI, hyD⟩
    · intro U hU hne hUC
      obtain ⟨x, hxU, hxK⟩ := hne
      apply hKuse x hxK U hU hxU
      have hV := lind (U \ K) (hU.sdiff hKc) (Set.disjoint_left.2 fun y hy hyK => hy.2 hyK)
      refine sigU_mono (sigU_union hV (sigU_of_uc hUC)) ?_
      rintro y ⟨⟨hyI, hyU⟩, hyD⟩
      by_cases hyK : y ∈ K
      · right; exact ⟨hyU, hyK⟩
      · left; exact ⟨⟨hyI, hyU, hyK⟩, hyD⟩

lemma uc_accumulate {f : ℕ → ℝ → ℝ} (B : ℕ → Set ℝ)
    (h : ∀ i, UniformCauchySeqOn f atTop (B i)) (j : ℕ) :
    UniformCauchySeqOn f atTop (Set.accumulate B j) := by
  induction j with
  | zero =>
    refine (h 0).mono ?_
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_accumulate.1 hx
    have : y = 0 := by omega
    rw [this] at hxy
    exact hxy
  | succ j ih =>
    refine (uc_union ih (h (j + 1))).mono ?_
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_accumulate.1 hx
    by_cases hyj : y ≤ j
    · left; exact Set.mem_accumulate.2 ⟨y, hyj, hxy⟩
    · right
      have : y = j + 1 := by omega
      rw [this] at hxy
      exact hxy

/-! ### Part 6 -/

lemma part6_mp (a b : ℝ) (f : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (f n))
    (hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b →
      ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L))
    (hDiso : IsUnionOfIsolatedPoints (divergenceSet (Icc a b) f))
    (hP : ¬ ∃ P ⊆ Icc a b, IsClosed P ∧ P.Nonempty ∧
          (∀ x ∈ P, ¬ ∃ U, IsOpen U ∧ U ∩ P = {x}) ∧
          ∀ U, IsOpen U → (U ∩ P).Nonempty → ¬ UniformCauchySeqOn f atTop (U ∩ P)) :
    ∃ n, IsValidEgoroffChoice (Icc a b) f (glim f) n ∧
      (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ →
        egoroffSet (Icc a b) f (glim f) n ε₁ ⊆ egoroffSet (Icc a b) f (glim f) n ε₂) ∧
      IsUnionOfIsolatedPoints (⋂ (ε : ℝ) (_ : 0 < ε), egoroffSet (Icc a b) f (glim f) n ε) := by
  have hD : ∀ x ∈ Icc a b, x ∉ divergenceSet (Icc a b) f →
      ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L) := by
    intro x hx hxD
    by_contra hcon
    exact hxD ⟨hx, hcon⟩
  obtain ⟨S, hSc, hScov, hSu⟩ := sigU_all (Icc a b) (divergenceSet (Icc a b) f) isClosed_Icc hD hP
  obtain ⟨B, hB⟩ := ((hSc.insert ∅).exists_eq_range (insert_nonempty _ _))
  have hBu : ∀ i, UniformCauchySeqOn f atTop (B i) := by
    intro i
    have hi : B i ∈ insert ∅ S := by rw [hB]; exact mem_range_self i
    rcases hi with hi | hi
    · rw [hi]; exact uc_empty
    · exact hSu _ hi
  have hcov : ∀ x ∈ Icc a b, x ∉ divergenceSet (Icc a b) f → ∃ j, x ∈ B j := by
    intro x hx hxD
    obtain ⟨t, ht, hxt⟩ := hScov ⟨hx, hxD⟩
    have ht' : t ∈ insert ∅ S := mem_insert_of_mem _ ht
    rw [hB] at ht'
    obtain ⟨j, rfl⟩ := ht'
    exact ⟨j, hxt⟩
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_choice a b f hc hae
    (fun ε => Set.accumulate B ⌈1 / ε⌉₊)
    (fun ε _ => uc_tendsto (uc_accumulate B hBu _))
    (fun ε₁ ε₂ h1 h12 => Set.monotone_accumulate
      (Nat.ceil_mono (one_div_le_one_div_of_le h1 h12)))
  refine ⟨n, hn1, hn3, iso_mono hDiso ?_⟩
  intro x hx
  simp only [mem_iInter] at hx
  have hxI : x ∈ Icc a b := (hn2 1 one_pos (hx 1 one_pos)).1
  by_contra hxD
  obtain ⟨j, hj⟩ := hcov x hxI hxD
  have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  refine (hn2 _ hε (hx _ hε)).2 (Set.mem_accumulate.2 ⟨j, ?_, hj⟩)
  have h1 : ((j : ℝ)) ≤ ⌈1 / (1 / ((j : ℝ) + 1))⌉₊ := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [one_div_one_div]
    linarith
  exact_mod_cast h1

lemma part6_mpr (a b : ℝ) (f : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (f n)) (g : ℝ → ℝ)
    (n : ℕ → ℝ → ℕ)
    (hnest' : ∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ →
      egoroffSet (Icc a b) f g n ε₁ ⊆ egoroffSet (Icc a b) f g n ε₂)
    (hiso' : IsUnionOfIsolatedPoints (⋂ (ε : ℝ) (_ : 0 < ε), egoroffSet (Icc a b) f g n ε)) :
    IsUnionOfIsolatedPoints (divergenceSet (Icc a b) f) ∧
      ¬ ∃ P ⊆ Icc a b, IsClosed P ∧ P.Nonempty ∧
          (∀ x ∈ P, ¬ ∃ U, IsOpen U ∧ U ∩ P = {x}) ∧
          ∀ U, IsOpen U → (U ∩ P).Nonempty → ¬ UniformCauchySeqOn f atTop (U ∩ P) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ → Set ℝ, E = egoroffSet (Icc a b) f g n := ⟨_, rfl⟩
  have hnest : ∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → E ε₁ ⊆ E ε₂ := by rw [hE]; exact hnest'
  have htu : ∀ ε, TendstoUniformlyOn f g atTop (Icc a b \ E ε) := by
    intro ε; rw [hE]; exact tu_egoroff _ _ _ _ _
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = ⋂ (ε : ℝ) (_ : 0 < ε), E ε := ⟨_, rfl⟩
  have hiso : IsUnionOfIsolatedPoints S := by rw [hS, hE]; exact hiso'
  have hSmem : ∀ x, (∀ ε > 0, x ∈ E ε) → x ∈ S := by
    intro x hx; rw [hS]; simp only [mem_iInter]; exact hx
  constructor
  · refine iso_mono hiso ?_
    intro x hx
    apply hSmem
    intro ε _
    by_contra hxE
    exact hx.2 ⟨g x, (htu ε).tendsto_at ⟨hx.1, hxE⟩⟩
  · rintro ⟨P, hPI, hPc, hPne, hPperf, hPbad⟩
    have : Nonempty P := hPne.to_subtype
    have : CompleteSpace P := hPc.completeSpace_coe
    let F : Option ℕ → Set P := fun o => match o with
      | none => closure (Subtype.val ⁻¹' S)
      | some j => closure (Subtype.val ⁻¹' (Icc a b \ E (1 / ((j : ℝ) + 1))))
    have hFc : ∀ o, IsClosed (F o) := by
      intro o
      cases o <;> exact isClosed_closure
    have hcov : ⋃ o, F o = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases hp : (p : ℝ) ∈ S
      · exact mem_iUnion.2 ⟨none, subset_closure hp⟩
      · have hex : ∃ ε > 0, (p : ℝ) ∉ E ε := by
          by_contra hcon
          push_neg at hcon
          exact hp (hSmem _ hcon)
        obtain ⟨ε, hε, hpE⟩ := hex
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
        have hpE' : (p : ℝ) ∉ E (1 / ((j : ℝ) + 1)) :=
          fun h => hpE (hnest _ _ (by positivity) hj.le h)
        exact mem_iUnion.2 ⟨some j, subset_closure ⟨hPI p.2, hpE'⟩⟩
    obtain ⟨o, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hFc hcov
    obtain ⟨W, hWF, hWo, hpW⟩ := mem_interior.1 hp
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hWo
    have key : ∀ T : Set ℝ,
        (Subtype.val ⁻¹' U : Set P) ⊆ closure (Subtype.val ⁻¹' T : Set P) →
        U ∩ P ⊆ closure T := by
      intro T hT y hy
      have h1 : (⟨y, hy.2⟩ : P) ∈ closure (Subtype.val ⁻¹' T : Set P) := hT hy.1
      have h2 := image_closure_subset_closure_image continuous_subtype_val
        (mem_image_of_mem Subtype.val h1)
      exact closure_mono (image_preimage_subset _ _) h2
    cases o with
    | some j =>
      have hWF' : (Subtype.val ⁻¹' U : Set P) ⊆
          closure (Subtype.val ⁻¹' (Icc a b \ E (1 / ((j : ℝ) + 1))) : Set P) := hWF
      refine hPbad U hU ⟨p, hpW, p.2⟩ ?_
      exact (uc_closure hc (htu _).uniformCauchySeqOn).mono (key _ hWF')
    | none =>
      have hWF' : (Subtype.val ⁻¹' U : Set P) ⊆ closure (Subtype.val ⁻¹' S : Set P) := hWF
      obtain ⟨s, hsW, hsS⟩ := mem_closure_iff.1 (hWF' hpW) _ hWo hpW
      obtain ⟨V, hV, hVS⟩ := hiso s hsS
      have hsV : (s : ℝ) ∈ V := by
        have : (s : ℝ) ∈ V ∩ S := by rw [hVS]; rfl
        exact this.1
      apply hPperf s s.2
      refine ⟨U ∩ V, hU.inter hV, ?_⟩
      ext y
      constructor
      · rintro ⟨⟨hyU, hyV⟩, hyP⟩
        by_contra hne
        have hycl : y ∈ closure S := key S hWF' ⟨hyU, hyP⟩
        obtain ⟨z, hz, hzS⟩ := mem_closure_iff.1 hycl (V ∩ {(s : ℝ)}ᶜ)
          (hV.inter isOpen_compl_singleton) ⟨hyV, hne⟩
        have hz' : z ∈ V ∩ S := ⟨hz.1, hzS⟩
        rw [hVS] at hz'
        exact hz.2 hz'
      · intro hy
        rw [mem_singleton_iff.1 hy]
        exact ⟨⟨hsW, hsV⟩, s.2⟩

/-! ### The general part -/

lemma partA (a b : ℝ) (hab : a < b) (f : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ)
    (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
    (hae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), Tendsto (fun n => f n x) atTop (nhds (f₀ x))) :
      (∀ g, g =ᵐ[volume.restrict (Icc a b)] f₀ →
        ∀ E ⊆ Icc a b, IsClosed E → TendstoUniformlyOn f g atTop (Icc a b \ E) →
          nonUniformSet (Icc a b) f ⊆ E) ∧
      (volume (nonUniformSet (Icc a b) f) = 0 ↔
        ∃ g, g =ᵐ[volume.restrict (Icc a b)] f₀ ∧
        ∃ E : ℝ → Set ℝ,
          (∀ ε > 0, E ε ⊆ Icc a b ∧ IsClosed (E ε) ∧ volume (E ε) < ENNReal.ofReal ε ∧
            TendstoUniformlyOn f g atTop (Icc a b \ E ε)) ∧
          (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → E ε₁ ⊆ E ε₂)) ∧
      (∀ x₀ ∈ Icc a b,
        nonUniformSet (Icc a b) f ⊆ {x₀} ↔
        ∃ g, g =ᵐ[volume.restrict (Icc a b)] f₀ ∧
        ∃ a' b' : ℝ → ℝ,
          (∀ ε > 0, a ≤ a' ε ∧ a' ε ≤ b' ε ∧ b' ε ≤ b ∧
            volume (Set.Icc (a' ε) (b' ε)) < ENNReal.ofReal ε ∧
            TendstoUniformlyOn f g atTop (Icc a b \ Set.Icc (a' ε) (b' ε))) ∧
          (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ →
            Set.Icc (a' ε₁) (b' ε₁) ⊆ Set.Icc (a' ε₂) (b' ε₂)) ∧
          (⋂ (ε : ℝ) (_ : 0 < ε), Set.Icc (a' ε) (b' ε)) = {x₀}) ∧
      ((nonUniformSet (Icc a b) f).Finite ↔
        ∃ g, g =ᵐ[volume.restrict (Icc a b)] f₀ ∧
        ∃ E : ℝ → Set ℝ,
          (∀ ε > 0, E ε ⊆ Icc a b ∧ IsClosed (E ε) ∧ volume (E ε) < ENNReal.ofReal ε ∧
            TendstoUniformlyOn f g atTop (Icc a b \ E ε)) ∧
          IsUnionOfIsolatedPoints (⋂ (ε : ℝ) (_ : 0 < ε), E ε)) ∧
      ((nonUniformSet (Icc a b) f).Finite ↔
        ∃ g, g =ᵐ[volume.restrict (Icc a b)] f₀ ∧
        ∃ n, IsValidEgoroffChoice (Icc a b) f g n ∧
          IsUnionOfIsolatedPoints
            (⋂ (ε : ℝ) (_ : 0 < ε), closure (egoroffSet (Icc a b) f g n ε))) ∧
      ((IsUnionOfIsolatedPoints (divergenceSet (Icc a b) f) ∧
        ¬ ∃ P ⊆ Icc a b, IsClosed P ∧ P.Nonempty ∧
          (∀ x ∈ P, ¬ ∃ U, IsOpen U ∧ U ∩ P = {x}) ∧
          ∀ U, IsOpen U → (U ∩ P).Nonempty → ¬ UniformCauchySeqOn f atTop (U ∩ P)) ↔
        ∃ g, g =ᵐ[volume.restrict (Icc a b)] f₀ ∧
        ∃ n, IsValidEgoroffChoice (Icc a b) f g n ∧
          (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ →
            egoroffSet (Icc a b) f g n ε₁ ⊆ egoroffSet (Icc a b) f g n ε₂) ∧
          IsUnionOfIsolatedPoints (⋂ (ε : ℝ) (_ : 0 < ε), egoroffSet (Icc a b) f g n ε)) := by
  have hc : ∀ n, Continuous (f n) := fun n => (hf n).continuous
  have hg : glim f =ᵐ[volume.restrict (Icc a b)] f₀ := by
    filter_upwards [hae] with x hx using glim_eq hx
  have hae' : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b →
      ∃ L : ℝ, Tendsto (fun n => f n x) atTop (𝓝 L) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae] with x hx hxI using ⟨_, hx hxI⟩
  have hNc : IsClosed (nonUniformSet (Icc a b) f) := nus_closed isClosed_Icc
  refine ⟨fun g _ E _ hE h => part1 g E hE h, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- 2 ⇒
    intro h0
    obtain ⟨E, hE1, hE2, _⟩ := exists_E a b f h0
    exact ⟨glim f, hg, E, hE1, hE2⟩
  · -- 2 ⇐
    rintro ⟨g, _, E, hE, _⟩
    have hlt : ∀ ε > 0, volume (nonUniformSet (Icc a b) f) < ENNReal.ofReal ε := fun ε hε =>
      lt_of_le_of_lt (measure_mono (part1 g (E ε) (hE ε hε).2.1 (hE ε hε).2.2.2))
        (hE ε hε).2.2.1
    by_contra hne
    have htop : volume (nonUniformSet (Icc a b) f) ≠ ⊤ := (hlt 1 one_pos).ne_top
    have hpos : 0 < (volume (nonUniformSet (Icc a b) f)).toReal := ENNReal.toReal_pos hne htop
    have h3 := hlt _ hpos
    rw [ENNReal.ofReal_toReal htop] at h3
    exact lt_irrefl _ h3
  · -- 3
    intro x₀ hx₀
    constructor
    · intro hN
      refine ⟨glim f, hg, fun ε => max a (x₀ - ε / 3), fun ε => min b (x₀ + ε / 3), ?_, ?_, ?_⟩
      · intro ε hε
        have h1 : max a (x₀ - ε / 3) ≤ min b (x₀ + ε / 3) :=
          le_min (max_le hab.le (by linarith [hx₀.2]))
            (max_le (by linarith [hx₀.1]) (by linarith))
        refine ⟨le_max_left _ _, h1, min_le_left _ _, ?_, ?_⟩
        · rw [Real.volume_Icc, ENNReal.ofReal_lt_ofReal_iff hε]
          have h2 : min b (x₀ + ε / 3) ≤ x₀ + ε / 3 := min_le_right _ _
          have h3 : x₀ - ε / 3 ≤ max a (x₀ - ε / 3) := le_max_right _ _
          linarith
        · refine (uc_tendsto (uc_off (I := Icc a b) isCompact_Icc (ε / 3) (by positivity))).mono ?_
          intro y hy
          refine ⟨hy.1, fun hyt => hy.2 ?_⟩
          obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 hyt
          rw [mem_singleton_iff.1 (hN hz), Real.dist_eq, abs_lt] at hd
          exact ⟨max_le hy.1.1 (by linarith [hd.1]), le_min hy.1.2 (by linarith [hd.2])⟩
      · intro ε₁ ε₂ _ h12
        exact Icc_subset_Icc (max_le_max le_rfl (by linarith)) (min_le_min le_rfl (by linarith))
      · ext y
        simp only [mem_iInter, mem_Icc, mem_singleton_iff]
        constructor
        · intro h
          by_contra hne
          have hpos : 0 < |y - x₀| := abs_pos.2 (sub_ne_zero.2 hne)
          obtain ⟨h1, h2⟩ := h _ hpos
          have h3 : x₀ - |y - x₀| / 3 ≤ y := le_trans (le_max_right _ _) h1
          have h4 : y ≤ x₀ + |y - x₀| / 3 := le_trans h2 (min_le_right _ _)
          have h5 : |y - x₀| ≤ |y - x₀| / 3 := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        · intro hy ε hε
          rw [hy]
          exact ⟨max_le hx₀.1 (by linarith), le_min hx₀.2 (by linarith)⟩
    · rintro ⟨g, _, a', b', h1, _, h3⟩
      intro x hx
      rw [← h3]
      simp only [mem_iInter]
      intro ε hε
      exact part1 g _ isClosed_Icc (h1 ε hε).2.2.2.2 hx
  · -- 4 ⇒
    intro hfin
    obtain ⟨E, hE1, _, hE3⟩ := exists_E a b f (hfin.measure_zero volume)
    exact ⟨glim f, hg, E, hE1, iso_mono (iso_finite hfin) hE3⟩
  · -- 4 ⇐
    rintro ⟨g, _, E, hE, hiso⟩
    have hScl : IsClosed (⋂ (ε : ℝ) (_ : 0 < ε), E ε) :=
      isClosed_iInter fun ε => isClosed_iInter fun hε => (hE ε hε).2.1
    have hSsub : (⋂ (ε : ℝ) (_ : 0 < ε), E ε) ⊆ Icc a b := by
      intro x hx
      simp only [mem_iInter] at hx
      exact (hE 1 one_pos).1 (hx 1 one_pos)
    refine (iso_compact_finite hScl hSsub hiso).subset ?_
    intro x hx
    simp only [mem_iInter]
    intro ε hε
    exact part1 g (E ε) (hE ε hε).2.1 (hE ε hε).2.2.2 hx
  · -- 5 ⇒
    intro hfin
    obtain ⟨n, hn1, hn2, _⟩ := exists_choice a b f hc hae'
      (fun ε => Icc a b \ thickening ε (nonUniformSet (Icc a b) f))
      (fun ε hε => uc_tendsto (uc_off (I := Icc a b) isCompact_Icc ε hε))
      (fun ε₁ ε₂ _ h12 => diff_subset_diff_right (thickening_mono h12 _))
    refine ⟨glim f, hg, n, hn1, iso_mono (iso_finite hfin) ?_⟩
    intro x hx
    have hcl : x ∈ closure (nonUniformSet (Icc a b) f) := by
      rw [closure_eq_iInter_cthickening]
      simp only [mem_iInter] at hx ⊢
      intro ε hε
      refine closure_minimal ?_ isClosed_cthickening (hx ε hε)
      intro y hy
      have hy' := hn2 ε hε hy
      by_contra hyc
      exact hy'.2 ⟨hy'.1, fun hyt => hyc (thickening_subset_cthickening _ _ hyt)⟩
    rwa [hNc.closure_eq] at hcl
  · -- 5 ⇐
    rintro ⟨g, _, n, _, hiso⟩
    have hScl : IsClosed (⋂ (ε : ℝ) (_ : 0 < ε), closure (egoroffSet (Icc a b) f g n ε)) :=
      isClosed_iInter fun ε => isClosed_iInter fun _ => isClosed_closure
    have hSsub : (⋂ (ε : ℝ) (_ : 0 < ε), closure (egoroffSet (Icc a b) f g n ε)) ⊆ Icc a b := by
      intro x hx
      simp only [mem_iInter] at hx
      exact closure_minimal (egoroff_sub _ _ _ _ _) isClosed_Icc (hx 1 one_pos)
    refine (iso_compact_finite hScl hSsub hiso).subset ?_
    intro x hx
    simp only [mem_iInter]
    intro ε _
    exact part1 g _ isClosed_closure
      ((tu_egoroff (Icc a b) f g n ε).mono (diff_subset_diff_right subset_closure)) hx
  · -- 6 ⇒
    rintro ⟨hDiso, hP⟩
    obtain ⟨n, h1, h2, h3⟩ := part6_mp a b f hc hae' hDiso hP
    exact ⟨glim f, hg, n, h1, h2, h3⟩
  · -- 6 ⇐
    rintro ⟨g, _, n, _, hnest, hiso⟩
    exact part6_mpr a b f hc g n hnest hiso

/-! ### The example -/

/-- centres running through all rationals, each infinitely often -/
noncomputable def cen (j : ℕ) : ℝ := ((Denumerable.ofNat ℚ (Nat.unpair j).1 : ℚ) : ℝ)

/-- the example sequence: zero for even `n`, a narrow peak of height one for odd `n` -/
noncomputable def F (n : ℕ) (x : ℝ) : ℝ :=
  ((n % 2 : ℕ) : ℝ) / (1 + 16 ^ n * (x - cen (n / 2)) ^ 2)

lemma F_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (F n) := by
  unfold F
  exact ContDiff.div contDiff_const (by fun_prop) (fun x => by positivity)

lemma F_not_uc (s : Set ℝ) (u v : ℝ) (huv : u < v) (hs : Ioo u v ⊆ s) :
    ¬ UniformCauchySeqOn F atTop s := by
  intro h
  rw [Metric.uniformCauchySeqOn_iff] at h
  obtain ⟨N, hN⟩ := h 1 one_pos
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn huv
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.pair ((Denumerable.eqv ℚ) q) N := ⟨_, rfl⟩
  have hjN : N ≤ j := by rw [hj]; exact Nat.right_le_pair _ _
  have hcj : cen j = q := by
    unfold cen
    have hq : Denumerable.ofNat ℚ ((Denumerable.eqv ℚ) q) = q :=
      (Denumerable.eqv ℚ).symm_apply_apply q
    rw [hj, Nat.unpair_pair]
    show ((Denumerable.ofNat ℚ ((Denumerable.eqv ℚ) q) : ℚ) : ℝ) = (q : ℝ)
    rw [hq]
  have e0 : (2 * j) % 2 = 0 := by omega
  have e1 : (2 * j + 1) % 2 = 1 := by omega
  have e2 : (2 * j + 1) / 2 = j := by omega
  have h0 : F (2 * j) q = 0 := by
    unfold F
    rw [e0]
    simp
  have h1 : F (2 * j + 1) q = 1 := by
    unfold F
    rw [e1, e2, hcj]
    simp
  have h2 := hN (2 * j) (by omega) (2 * j + 1) (by omega) q (hs ⟨hq1, hq2⟩)
  rw [h0, h1] at h2
  norm_num at h2

lemma F_ae : ∀ᵐ x ∂(volume : Measure ℝ), Tendsto (fun n => F n x) atTop (𝓝 0) := by
  have hsum : ∑' n : ℕ, volume (ball (cen (n / 2)) ((1 / 2 : ℝ) ^ n)) ≠ ⊤ := by
    simp_rw [Real.volume_ball]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_two.mul_left 2)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with x hx
  refine squeeze_zero' (g := fun n => (1 / 4 : ℝ) ^ n) ?_ ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · exact Eventually.of_forall fun n => by unfold F; positivity
  · filter_upwards [hx] with n hn
    rw [mem_ball, not_lt, Real.dist_eq] at hn
    unfold F
    have hsq : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ (x - cen (n / 2)) ^ 2 := by
      rw [← sq_abs (x - cen (n / 2))]
      exact pow_le_pow_left₀ (by positivity) hn 2
    have e1 : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : (16 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = 4 ^ n := by
      rw [← mul_pow]; norm_num
    have e3 : (1 / 4 : ℝ) ^ n * 4 ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have h16 : (0 : ℝ) < 16 ^ n := by positivity
    have hden : (4 : ℝ) ^ n ≤ 1 + 16 ^ n * (x - cen (n / 2)) ^ 2 := by
      rw [e1] at hsq
      nlinarith
    have hnum : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
      have : n % 2 ≤ 1 := by omega
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    have h14 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hden h14]

lemma partB :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Tendsto (fun n => f n x) atTop (nhds (0 : ℝ))) ∧
      nonUniformSet (Set.Icc (0 : ℝ) 1) f = Set.Icc (0 : ℝ) 1 ∧
      ∀ g, g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun _ => (0 : ℝ)) →
        ∀ E ⊆ Set.Icc (0 : ℝ) 1,
          TendstoUniformlyOn f g atTop (Set.Icc (0 : ℝ) 1 \ E) →
            interior (closure (Set.Icc (0 : ℝ) 1 \ E)) = ∅ := by
  refine ⟨F, F_smooth, ae_restrict_of_ae F_ae, ?_, ?_⟩
  · ext x
    refine ⟨fun h => h.1, fun hx => ⟨hx, fun U hU hxU => ?_⟩⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    refine F_not_uc _ (max 0 (x - r)) (min 1 (x + r)) ?_ ?_
    · exact lt_min (max_lt one_pos (by linarith [hx.2])) (max_lt (by linarith [hx.1]) (by linarith))
    · intro y hy
      have h1 : 0 < y := lt_of_le_of_lt (le_max_left _ _) hy.1
      have h2 : x - r < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have h3 : y < 1 := lt_of_lt_of_le hy.2 (min_le_left _ _)
      have h4 : y < x + r := lt_of_lt_of_le hy.2 (min_le_right _ _)
      refine ⟨⟨h1.le, h3.le⟩, hball ?_⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  · intro g _ E _ hconv
    by_contra hne
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    have huc := uc_closure (fun n => (F_smooth n).continuous) hconv.uniformCauchySeqOn
    refine F_not_uc _ (y - r) (y + r) (by linarith) ?_ huc
    intro z hz
    refine interior_subset (hball ?_)
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

end OMA.P_mo_65029_c3

/-- Off the closed non-uniform set the limit is locally uniform (compactness) so thickenings of it
give the closed exceptional sets; discreteness forces finiteness by compactness; the literal
Egoroff sets reduce to covering `I` minus the divergence set by countably many sets of uniform
convergence, handled by a Lindelöf perfect-kernel argument one way and Baire category the other;
the example uses narrow peaks centred at all rationals alternating with the zero function. -/
theorem OMA.solution : type_of% @OMA.S_mo_65029_c3.main :=
  ⟨fun a b hab f f₀ hf _ hae => OMA.P_mo_65029_c3.partA a b hab f f₀ hf hae,
    OMA.P_mo_65029_c3.partB⟩
