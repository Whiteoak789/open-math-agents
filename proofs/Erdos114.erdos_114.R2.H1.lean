import OMAReductions.R_Erdos114_erdos_114_R2
import Mathlib

/-
# Quadratic Case (`n = 2`) of Erdős Problem 114

Proves `OMA.R_Erdos114_erdos_114_R2.H1`: every monic quadratic `p : ℂ[X]` satisfies
`lemniscateLength p ≤ lemniscateLength (X ^ 2 - 1)`.

Proof outline:
1. By completing the square and applying a Euclidean isometry (`z ↦ (z + b / 2) / u`, `‖u‖ = 1`),
   `lemniscateLength p = lemniscateLength (X ^ 2 - C (a : ℂ))` for `a = ‖b^2 / 4 - c‖ ≥ 0`.
2. For all `a ≥ 0` and `t ∈ (-π, π)`, `a + exp(i t)` lies in `Complex.slitPlane`, so its
   principal square root `γ(t) = exp(log(a + exp(i t)) / 2)` gives a uniform injective `C^1`
   parameterization of the right half of `lemniscate (X ^ 2 - C a)` (and `-γ` of the left half)
   up to at most 2 points. Using the 1D Hausdorff arc-length formula for injective `C^1` curves,
   `lemniscateLength (X ^ 2 - C a) = ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (‖a + exp(i t)‖ ^ (-1/2))`.
3. For `a ≥ 1`, `‖a + exp(i t)‖ ≥ ‖1 + exp(i t)‖` pointwise on `(-π, π)`, giving `L(a) ≤ L(1)`.
4. For `0 ≤ a < 1`, the binomial series `F(r) = ∑' k, c_k (r e^{it})^k` satisfies
   `F(r)^4 (1 + r e^{it}) = 1`, hence `‖F(a)‖^2 = ‖a + e^{it}‖^(-1/2)`. Termwise orthogonality
   yields `∫_{-π}^{π} ‖a + e^{it}‖^(-1/2) = 2π ∑' k, c_k^2 a^(2k)`, which is monotone increasing
   on `[0, 1)`. Combining with the pointwise bound `L(b) ≤ b^(-1/4) L(1)` for `b ∈ (0, 1)` and
   letting `b → 1⁻` yields `L(a) ≤ L(1)`.
-/

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace Erdos114R2H1

-- ============================================================================
-- Section 1: 1D Hausdorff measure of injective C^1 curves in ℂ
-- ============================================================================
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos114.erdos_114.R1.H1.lean (via LTS Wiki)

private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma hausdorffMeasure_one_image_le_of_norm_le {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖) :
    (μH[1] : Measure ℂ) (f '' s) ≤ ENNReal.ofReal c * volume s := by
  have hlip : LipschitzOnWith (Real.toNNReal c) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [dist_eq_norm, Real.coe_toNNReal c hc] using hf x hx y hy
  have h := hlip.hausdorffMeasure_image_le zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  exact h

private lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    ENNReal.ofReal c * volume s ≤ (μH[1] : Measure ℂ) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : ℂ → ℝ := Function.invFunOn f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Function.invFunOn_mem hx'
        have hfeq : f (g (f x)) = f x := Function.invFunOn_eq hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : NNReal) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      have hnetop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

private noncomputable def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt; push_cast; ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ Finset.range M, Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) ⌊(x - a) / ((b - a) / (M : ℝ))⌋₊
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (⌊(x - a) / ((b - a) / (M : ℝ))⌋₊ : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ ⌊(x - a) / ((b - a) / (M : ℝ))⌋₊
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = ⌊(x - a) / ((b - a) / (M : ℝ))⌋₊ := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (⌊(x - a) / ((b - a) / (M : ℝ))⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) =
      ∑ j ∈ Finset.range M,
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set ℂ := γ '' ((Finset.range (M + 1)).image (gridPt a b M) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j _
    have hdiff : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    calc (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hdiff
      _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1),
          Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆
      γ '' Icc a b :=
    iUnion₂_subset fun j hj =>
      image_mono (Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Icc a b) =
      (μH[1] : Measure ℂ)
        (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Icc a b)
        ≤ (μH[1] : Measure ℂ)
            ((⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ)
            (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

private theorem hausdorffMeasure_one_image_Icc_eq_integral {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
    intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton _),
      intervalIntegral.integral_same, ENNReal.ofReal_zero]
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤
        (μH[1] : Measure ℂ) (γ '' Icc a b) ∧
      (μH[1] : Measure ℂ) (γ '' Icc a b) ≤
        ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ∧
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → ℂ := fun t => γ t - (t : ℂ) * γ' t₀
        have hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * γ' t₀) (γ' t₀) t := by
            have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
            simpa using hof.mul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀ := by
          simp only [g, Complex.ofReal_sub]; ring
        rwa [hgeq] at hconv
      have hvol : volume (Icc t₀ t₁) = ENNReal.ofReal ((b - a) / (M : ℝ)) := by
        rw [Real.volume_Icc, hlen]
      constructor
      · have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
          (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
        · rw [hvol, ← ENNReal.ofReal_mul (le_max_left _ _)] at hlb
          exact hlb
        · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
          · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
          · rw [max_eq_right (le_of_lt hpos)]
            have hm := hmvt x hx y hy
            have htri : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ - ‖γ x - γ y‖ ≤
                ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ := by
              have h := norm_sub_norm_le (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)
              rwa [norm_sub_rev (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)] at h
            have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
              rw [norm_mul, Complex.norm_real]
            nlinarith
      · have hub := hausdorffMeasure_one_image_le_of_norm_le (f := γ) (s := Icc t₀ t₁)
          (c := ‖γ' t₀‖ + ε) (by positivity) (fun x hx y hy => ?_)
        · rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at hub
          exact hub
        · have hm := hmvt x hx y hy
          have htri : ‖γ x - γ y‖ ≤ ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ +
              ‖((x - y : ℝ) : ℂ) * γ' t₀‖ := by
            have := norm_add_le ((γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀)
              (((x - y : ℝ) : ℂ) * γ' t₀)
            simpa using this
          have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_mul, Complex.norm_real]
          nlinarith
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) ∧
        (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have hle : t₀ ≤ t₁ := by linarith
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hcont_cell : ContinuousOn (fun t => ‖γ' t‖) (Icc t₀ t₁) :=
        (hcont'.mono hsub).norm
      have hint_cell : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ :=
        hcont_cell.intervalIntegrable_of_Icc hle
      have hpt : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ ∧ ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have hdiff : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h1 : ‖γ' t₀‖ - ‖γ' t‖ ≤ ‖γ' t - γ' t₀‖ := by
          have := norm_sub_norm_le (γ' t₀) (γ' t)
          rwa [norm_sub_rev] at this
        have h2 : ‖γ' t‖ - ‖γ' t₀‖ ≤ ‖γ' t - γ' t₀‖ := norm_sub_norm_le (γ' t) (γ' t₀)
        constructor <;> linarith
      constructor
      · have h1 := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_cell
          (fun t ht => (hpt t ht).1)
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h1
        linarith
      · have h2 := intervalIntegral.integral_mono_on hle hint_cell intervalIntegrable_const
          (fun t ht => (hpt t ht).2)
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h2
        linarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun t => ‖γ' t‖) (a := gridPt a b M) (n := M) fun j hj => by
          have hsub := gridPt_Icc_subset hab hM_pos hj
          have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
          exact (hcont'.mono hsub).norm.intervalIntegrable_of_Icc hle
      rw [gridPt_zero, gridPt_end a b hM_pos] at hsum
      exact hsum.symm
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    constructor
    · calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
          ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
              max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hint_grid]
            have h1 : ∑ j ∈ Finset.range M,
                (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                2 * ε * (b - a) =
                ∑ j ∈ Finset.range M,
                  ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                    2 * ε * ((b - a) / (M : ℝ))) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
            rw [h1]
            refine Finset.sum_le_sum fun j hj => ?_
            have hr := (hriem j hj).2
            have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
              le_max_right _ _
            nlinarith
        _ = ∑ j ∈ Finset.range M,
              ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
        _ ≤ ∑ j ∈ Finset.range M,
              (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).1
    · calc ∑ j ∈ Finset.range M,
              (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
          ≤ ∑ j ∈ Finset.range M,
              ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).2
        _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
              (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; positivity
        _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hint_grid]
            have h1 : ∑ j ∈ Finset.range M,
                (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                2 * ε * (b - a) =
                ∑ j ∈ Finset.range M,
                  ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                    2 * ε * ((b - a) / (M : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_step]
            rw [h1]
            refine Finset.sum_le_sum fun j hj => ?_
            have hr := (hriem j hj).1
            nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 one_pos).2
  apply (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.ofReal_ne_top).mp
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hub := (happrox _ hε).2
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    rw [ENNReal.toReal_ofReal hint_nn]
    have hcalc : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have : b - a ≠ 0 := by linarith
      field_simp
    linarith
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := (happrox _ hε).1
    have htr := ENNReal.toReal_mono hfin hlb
    rw [ENNReal.toReal_ofReal hint_nn]
    have hcalc : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have : b - a ≠ 0 := by linarith
      field_simp
    rw [hcalc] at htr
    have hle_of : (∫ t in a..b, ‖γ' t‖) - η ≤
        (ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - η)).toReal := by
      by_cases hneg : 0 ≤ (∫ t in a..b, ‖γ' t‖) - η
      · rw [ENNReal.toReal_ofReal hneg]
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hneg), ENNReal.toReal_zero]
        linarith
    linarith

private lemma Ioo_neg_pi_pi_eq_iUnion_Icc :
    Ioo (-Real.pi) Real.pi =
      ⋃ n : ℕ, Icc (-(Real.pi - 1 / ((n : ℝ) + 1))) (Real.pi - 1 / ((n : ℝ) + 1)) := by
  ext t
  simp only [mem_Ioo, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have hδ : 0 < min (t + Real.pi) (Real.pi - t) := lt_min (by linarith) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / min (t + Real.pi) (Real.pi - t))
    refine ⟨n, ?_, ?_⟩
    · have hinv : 1 / ((n : ℝ) + 1) < min (t + Real.pi) (Real.pi - t) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hlt := (div_lt_iff₀ hδ).mp hn
        nlinarith [min_le_left (t + Real.pi) (Real.pi - t)]
      linarith [min_le_left (t + Real.pi) (Real.pi - t)]
    · have hinv : 1 / ((n : ℝ) + 1) < min (t + Real.pi) (Real.pi - t) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hlt := (div_lt_iff₀ hδ).mp hn
        nlinarith [min_le_right (t + Real.pi) (Real.pi - t)]
      linarith [min_le_right (t + Real.pi) (Real.pi - t)]
  · rintro ⟨n, h1, h2⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    constructor <;> linarith

private theorem hausdorffMeasure_one_image_Ioo_eq_lintegral
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Ioo (-Real.pi) Real.pi))
    (hderiv : ∀ t ∈ Ioo (-Real.pi) Real.pi, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Ioo (-Real.pi) Real.pi)) :
    (μH[1] : Measure ℂ) (γ '' Ioo (-Real.pi) Real.pi) =
      ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ‖γ' t‖ := by
  let u : ℕ → ℝ := fun n => -(Real.pi - 1 / ((n : ℝ) + 1))
  let v : ℕ → ℝ := fun n => Real.pi - 1 / ((n : ℝ) + 1)
  let s : ℕ → Set ℝ := fun n => Icc (u n) (v n)
  have hs_sub : ∀ n : ℕ, s n ⊆ Ioo (-Real.pi) Real.pi := by
    intro n t ht
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huv : ∀ n : ℕ, u n ≤ v n := by
    intro n
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    dsimp only [u, v]
    linarith
  have hs_mono : Monotone s := by
    intro m n hmn t ht
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      gcongr
    exact ⟨by dsimp only [u] at *; linarith [ht.1], by dsimp only [v] at *; linarith [ht.2]⟩
  have hunion : Ioo (-Real.pi) Real.pi = ⋃ n : ℕ, s n := Ioo_neg_pi_pi_eq_iUnion_Icc
  have himg_mono : Monotone (fun n : ℕ => γ '' s n) := fun m n hmn => image_mono (hs_mono hmn)
  have h1 : (μH[1] : Measure ℂ) (γ '' Ioo (-Real.pi) Real.pi) =
      ⨆ n : ℕ, (μH[1] : Measure ℂ) (γ '' s n) := by
    rw [hunion, Set.image_iUnion, himg_mono.measure_iUnion]
  have h2 : ∀ n : ℕ, (μH[1] : Measure ℂ) (γ '' s n) =
      ∫⁻ t in s n, ENNReal.ofReal ‖γ' t‖ := by
    intro n
    have hEq := hausdorffMeasure_one_image_Icc_eq_integral (huv n)
      (hinj.mono (hs_sub n))
      (fun t ht => hderiv t (hs_sub n ht))
      (hcont'.mono (hs_sub n))
    rw [hEq, intervalIntegral.integral_of_le (huv n), ← integral_Icc_eq_integral_Ioc]
    have hint : IntegrableOn (fun t => ‖γ' t‖) (s n) volume :=
      (hcont'.mono (hs_sub n)).norm.integrableOn_Icc
    exact ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  have h3 : ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ‖γ' t‖ =
      ⨆ n : ℕ, ∫⁻ t in s n, ENNReal.ofReal ‖γ' t‖ := by
    let μ := volume.withDensity (fun t => ENNReal.ofReal ‖γ' t‖)
    have hμ_ioo : μ (Ioo (-Real.pi) Real.pi) =
        ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ‖γ' t‖ :=
      withDensity_apply _ measurableSet_Ioo
    have hμ_s : ∀ n, μ (s n) = ∫⁻ t in s n, ENNReal.ofReal ‖γ' t‖ := fun n =>
      withDensity_apply _ measurableSet_Icc
    rw [← hμ_ioo, hunion, hs_mono.measure_iUnion]
    simp_rw [hμ_s]
  rw [h1, h3]
  exact iSup_congr h2

-- ============================================================================
-- Section 2: Reduction to X^2 - C a and uniform integral representation
-- ============================================================================

private lemma lemniscateLength_quadratic_eq (p : ℂ[X]) (hp : p.Monic) (hdeg : p.natDegree = 2) :
    ∃ a : ℝ, 0 ≤ a ∧ Erdos114.lemniscateLength p = Erdos114.lemniscateLength (X ^ 2 - C (a : ℂ)) := by
  have hp_sum : p = ∑ i ∈ Finset.range 3, C (p.coeff i) * X ^ i := by
    have h := p.as_sum_range_C_mul_X_pow
    rw [hdeg] at h
    exact h
  have hc2 : p.coeff 2 = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff, hp.leadingCoeff]
  set b : ℂ := p.coeff 1
  set c : ℂ := p.coeff 0
  have heval : ∀ z : ℂ, p.eval z = z ^ 2 + b * z + c := fun z => by
    conv_lhs => rw [hp_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      eval_add, eval_mul, eval_C, eval_pow, eval_X, hc2, pow_zero, pow_one, one_mul, mul_one]
    ring
  set w : ℂ := b ^ 2 / 4 - c
  set a : ℝ := ‖w‖
  have ha : 0 ≤ a := norm_nonneg w
  have hu_ex : ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ 2 * (a : ℂ) = w := by
    by_cases hw : w = 0
    · refine ⟨1, norm_one, ?_⟩
      simp [a, hw]
    · have ha_pos : 0 < a := norm_pos_iff.mpr hw
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (w / (a : ℂ)) (by norm_num : 0 < 2)
      have hnu_sq : ‖u‖ ^ 2 = 1 := by
        rw [← norm_pow, hu, norm_div, Complex.norm_real, Real.norm_of_nonneg ha, div_self (ne_of_gt ha_pos)]
      have hnu : ‖u‖ = 1 := by
        nlinarith [norm_nonneg u]
      refine ⟨u, hnu, ?_⟩
      rw [hu, div_mul_cancel₀ _ ha_ne]
  obtain ⟨u, hnu, hu_eq⟩ := hu_ex
  have hune : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnu
    norm_num at hnu
  let e : ℂ ≃ᵢ ℂ :=
    { toFun := fun z => (z + b / 2) / u
      invFun := fun z => u * z - b / 2
      left_inv := fun z => by
        dsimp only
        rw [mul_div_cancel₀ _ hune]; ring
      right_inv := fun z => by
        dsimp only
        have : u * z - b / 2 + b / 2 = u * z := by ring
        rw [this, mul_div_cancel_left₀ _ hune]
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : (x + b / 2) / u - (y + b / 2) / u = (x - y) / u := by ring
        rw [hsub, norm_div, hnu, div_one] }
  have hset : Erdos114.lemniscate p = e ⁻¹' Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) := by
    ext z
    change ‖p.eval z‖ = 1 ↔ ‖(X ^ 2 - C (a : ℂ)).eval ((z + b / 2) / u)‖ = 1
    rw [heval]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    have halg : z ^ 2 + b * z + c = u ^ 2 * (((z + b / 2) / u) ^ 2 - (a : ℂ)) := by
      have h1 : u ^ 2 * (((z + b / 2) / u) ^ 2 - (a : ℂ)) = (z + b / 2) ^ 2 - u ^ 2 * (a : ℂ) := by
        rw [div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hune)]
      rw [h1, hu_eq]
      dsimp only [w]
      ring
    rw [halg, norm_mul, norm_pow, hnu, one_pow, one_mul]
  refine ⟨a, ha, ?_⟩
  rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, hset,
    IsometryEquiv.hausdorffMeasure_preimage]

private noncomputable def wCurve (a : ℝ) (t : ℝ) : ℂ :=
  (a : ℂ) + Complex.exp ((t : ℂ) * Complex.I)

private lemma wCurve_mem_slitPlane {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    wCurve a t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : (wCurve a t).re = a + Real.cos t := by
    simp [wCurve, Complex.exp_ofReal_mul_I_re]
  have him : (wCurve a t).im = Real.sin t := by
    simp [wCurve, Complex.exp_ofReal_mul_I_im]
  by_cases ht0 : t = 0
  · left
    rw [hre, ht0, Real.cos_zero]
    linarith
  · right
    rw [him]
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hsin_pos : 0 < Real.sin (-t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1])
      rw [Real.sin_neg] at hsin_pos
      linarith
    · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos ht.2)

private lemma wCurve_ne_zero {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    wCurve a t ≠ 0 :=
  Complex.slitPlane_ne_zero (wCurve_mem_slitPlane ha ht)

private noncomputable def gammaCurve (a : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.log (wCurve a t) / 2)

private noncomputable def gammaDeriv (a : ℝ) (t : ℝ) : ℂ :=
  gammaCurve a t * (Complex.I * Complex.exp ((t : ℂ) * Complex.I) / (2 * wCurve a t))

private lemma gammaCurve_sq {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    gammaCurve a t ^ 2 = wCurve a t := by
  unfold gammaCurve
  rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (wCurve_ne_zero ha ht)]

private lemma gammaCurve_re_pos {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    0 < (gammaCurve a t).re := by
  unfold gammaCurve
  rw [Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have him : (Complex.log (wCurve a t) / 2).im = (wCurve a t).arg / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  rw [him]
  apply Real.cos_pos_of_mem_Ioo
  have h1 : -Real.pi < (wCurve a t).arg := Complex.neg_pi_lt_arg _
  have h2 : (wCurve a t).arg < Real.pi := by
    rw [Complex.arg_lt_pi_iff]
    rcases Complex.mem_slitPlane_iff.mp (wCurve_mem_slitPlane ha ht) with hre | him'
    · exact Or.inl (le_of_lt hre)
    · exact Or.inr him'
  exact ⟨by linarith, by linarith⟩

private lemma gammaCurve_injOn {a : ℝ} (ha : 0 ≤ a) :
    InjOn (gammaCurve a) (Ioo (-Real.pi) Real.pi) := by
  intro s hs t ht hst
  have hsq : wCurve a s = wCurve a t := by
    rw [← gammaCurve_sq ha hs, ← gammaCurve_sq ha ht, hst]
  have hexp : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
    unfold wCurve at hsq
    exact add_left_cancel hsq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
  have hk0 : k = 0 := by
    have hlt1 : -2 * Real.pi < s - t := by linarith [hs.1, ht.2]
    have hlt2 : s - t < 2 * Real.pi := by linarith [hs.2, ht.1]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  rw [hk0] at him
  simpa using him

private lemma gammaCurve_hasDerivAt {a : ℝ} (ha : 0 ≤ a) {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt (gammaCurve a) (gammaDeriv a t) t := by
  let wC : ℂ → ℂ := fun z => (a : ℂ) + Complex.exp (z * Complex.I)
  have hwC : HasDerivAt wC (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) (t : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const Complex.I
    have h2 := h1.cexp
    simpa [wC, mul_comm] using h2.const_add (a : ℂ)
  have hlogC : HasDerivAt (fun z : ℂ => Complex.log (wC z))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I) / wC (t : ℂ)) (t : ℂ) :=
    hwC.clog (wCurve_mem_slitPlane ha ht)
  have hdivC : HasDerivAt (fun z : ℂ => Complex.log (wC z) / 2)
      ((Complex.I * Complex.exp ((t : ℂ) * Complex.I) / wC (t : ℂ)) / 2) (t : ℂ) :=
    hlogC.div_const 2
  have hexpC := hdivC.cexp.comp_ofReal
  refine hexpC.congr_deriv ?_
  have hwne : wCurve a t ≠ 0 := wCurve_ne_zero ha ht
  dsimp only [gammaDeriv, gammaCurve, wC, wCurve] at hwne ⊢
  field_simp [hwne]

private lemma gammaDeriv_continuousOn {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (gammaDeriv a) (Ioo (-Real.pi) Real.pi) := by
  intro t ht
  have hw_cont : ContinuousAt (wCurve a) t := by
    unfold wCurve
    fun_prop
  have hlog_cont : ContinuousAt (fun s => Complex.log (wCurve a s)) t :=
    (Complex.hasDerivAt_log (wCurve_mem_slitPlane ha ht)).continuousAt.comp hw_cont
  have hgam_cont : ContinuousAt (gammaCurve a) t := by
    unfold gammaCurve
    exact Complex.continuous_exp.continuousAt.comp (hlog_cont.div_const 2)
  have hnum_cont : ContinuousAt (fun s : ℝ => Complex.I * Complex.exp ((s : ℂ) * Complex.I)) t := by
    fun_prop
  have hden_cont : ContinuousAt (fun s : ℝ => (2 : ℂ) * wCurve a s) t :=
    continuousAt_const.mul hw_cont
  have hden_ne : (2 : ℂ) * wCurve a t ≠ 0 := mul_ne_zero (by norm_num) (wCurve_ne_zero ha ht)
  exact (hgam_cont.mul (hnum_cont.div hden_cont hden_ne)).continuousWithinAt

private lemma norm_gammaDeriv {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    ‖gammaDeriv a t‖ = (1 / 2 : ℝ) * ‖wCurve a t‖ ^ (-(1 / 2 : ℝ)) := by
  have hw_pos : 0 < ‖wCurve a t‖ := norm_pos_iff.mpr (wCurve_ne_zero ha ht)
  have hgam_norm : ‖gammaCurve a t‖ = ‖wCurve a t‖ ^ (1 / 2 : ℝ) := by
    have hsq : ‖gammaCurve a t‖ ^ 2 = ‖wCurve a t‖ := by
      rw [← norm_pow, gammaCurve_sq ha ht]
    rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  unfold gammaDeriv
  rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I,
    norm_mul, Complex.norm_ofNat, hgam_norm]
  have hrpow : ‖wCurve a t‖ ^ (1 / 2 : ℝ) / ‖wCurve a t‖ = ‖wCurve a t‖ ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => rhs; rw [← Real.rpow_one ‖wCurve a t‖]
    rw [← Real.rpow_sub hw_pos]
    norm_num
  calc ‖wCurve a t‖ ^ (1 / 2 : ℝ) * (1 / (2 * ‖wCurve a t‖))
      = (1 / 2 : ℝ) * (‖wCurve a t‖ ^ (1 / 2 : ℝ) / ‖wCurve a t‖) := by ring
    _ = (1 / 2 : ℝ) * ‖wCurve a t‖ ^ (-(1 / 2 : ℝ)) := by rw [hrpow]

private noncomputable def lemniscateIntegral (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖wCurve a t‖ ^ (-(1 / 2 : ℝ)))

private theorem lemniscateLength_X_sq_sub_eq_lintegral {a : ℝ} (ha : 0 ≤ a) :
    Erdos114.lemniscateLength (X ^ 2 - C (a : ℂ)) = lemniscateIntegral a := by
  set Spos : Set ℂ := gammaCurve a '' Ioo (-Real.pi) Real.pi
  set Sneg : Set ℂ := (fun t => -gammaCurve a t) '' Ioo (-Real.pi) Real.pi
  set F : Set ℂ := {z : ℂ | z ^ 2 = (a : ℂ) - 1}
  have hsub1 : Spos ∪ Sneg ⊆ Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · change ‖(X ^ 2 - C (a : ℂ)).eval (gammaCurve a t)‖ = 1
      simp only [eval_sub, eval_pow, eval_X, eval_C, gammaCurve_sq ha ht, wCurve, add_sub_cancel_left,
        Complex.norm_exp_ofReal_mul_I]
    · change ‖(X ^ 2 - C (a : ℂ)).eval (-gammaCurve a t)‖ = 1
      simp only [eval_sub, eval_pow, eval_X, eval_C, neg_sq, gammaCurve_sq ha ht, wCurve,
        add_sub_cancel_left, Complex.norm_exp_ofReal_mul_I]
  have hsub2 : Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) ⊆ (Spos ∪ Sneg) ∪ F := by
    intro z hz
    change ‖(X ^ 2 - C (a : ℂ)).eval z‖ = 1 at hz
    simp only [eval_sub, eval_pow, eval_X, eval_C] at hz
    set u : ℂ := z ^ 2 - (a : ℂ)
    have hnu : ‖u‖ = 1 := hz
    have hu_eq : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hnu, Complex.ofReal_one, one_mul] at h
      exact h
    by_cases harg : u.arg = Real.pi
    · right
      change z ^ 2 = (a : ℂ) - 1
      rw [harg, Complex.exp_pi_mul_I] at hu_eq
      linear_combination -hu_eq
    · left
      have ht : u.arg ∈ Ioo (-Real.pi) Real.pi :=
        ⟨Complex.neg_pi_lt_arg u, lt_of_le_of_ne (Complex.arg_le_pi u) harg⟩
      have hzsq : z ^ 2 = gammaCurve a u.arg ^ 2 := by
        rw [gammaCurve_sq ha ht, wCurve, hu_eq]
        ring
      have hfac : (z - gammaCurve a u.arg) * (z + gammaCurve a u.arg) = 0 := by
        linear_combination hzsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl ⟨u.arg, ht, (eq_of_sub_eq_zero h1).symm⟩
      · exact Or.inr ⟨u.arg, ht, (eq_neg_of_add_eq_zero_left h2).symm⟩
  have hF_fin : F.Finite := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((a : ℂ) - 1) (by norm_num : 0 < 2)
    have hFsub : F ⊆ {r, -r} := by
      intro z hz
      change z ^ 2 = (a : ℂ) - 1 at hz
      have hfac : (z - r) * (z + r) = 0 := by linear_combination hz - hr
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (eq_of_sub_eq_zero h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    exact ((Set.finite_singleton (-r)).insert r).subset hFsub
  have hF_zero : (μH[1] : Measure ℂ) F = 0 := hausdorffMeasure_one_finite_eq_zero hF_fin
  have hdisj : Disjoint Spos Sneg := by
    rw [Set.disjoint_left]
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have h1 := gammaCurve_re_pos ha hs
    have h2 := gammaCurve_re_pos ha ht
    have hre := congrArg Complex.re hst
    simp only [Complex.neg_re] at hre
    linarith
  have hSpos_meas : MeasurableSet Spos := by
    have hcont : ContinuousOn (gammaCurve a) (Ioo (-Real.pi) Real.pi) :=
      fun t ht => (gammaCurve_hasDerivAt ha ht).continuousAt.continuousWithinAt
    rw [show Spos = ⋃ n : ℕ, gammaCurve a ''
        Icc (-(Real.pi - 1 / ((n : ℝ) + 1))) (Real.pi - 1 / ((n : ℝ) + 1)) by
      dsimp only [Spos]; rw [Ioo_neg_pi_pi_eq_iUnion_Icc, Set.image_iUnion]]
    refine MeasurableSet.iUnion fun n => ?_
    have hsub : Icc (-(Real.pi - 1 / ((n : ℝ) + 1))) (Real.pi - 1 / ((n : ℝ) + 1)) ⊆
        Ioo (-Real.pi) Real.pi := by
      intro t ht
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (isCompact_Icc.image_of_continuousOn (hcont.mono hsub)).measurableSet
  have hSneg_eq : Sneg = (IsometryEquiv.neg ℂ) ⁻¹' Spos := by
    ext z
    simp only [Sneg, Spos, Set.mem_preimage, Set.mem_image, IsometryEquiv.neg_apply]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, by linear_combination -h⟩
  have hSneg_meas : MeasurableSet Sneg := by
    rw [hSneg_eq]
    exact hSpos_meas.preimage (IsometryEquiv.neg ℂ).continuous.measurable
  have hSneg_len : (μH[1] : Measure ℂ) Sneg = (μH[1] : Measure ℂ) Spos := by
    rw [hSneg_eq, IsometryEquiv.hausdorffMeasure_preimage]
  have hlen_union : Erdos114.lemniscateLength (X ^ 2 - C (a : ℂ)) =
      (μH[1] : Measure ℂ) (Spos ∪ Sneg) := by
    unfold Erdos114.lemniscateLength
    refine le_antisymm ?_ (measure_mono hsub1)
    calc (μH[1] : Measure ℂ) (Erdos114.lemniscate (X ^ 2 - C (a : ℂ)))
        ≤ (μH[1] : Measure ℂ) ((Spos ∪ Sneg) ∪ F) := measure_mono hsub2
      _ ≤ (μH[1] : Measure ℂ) (Spos ∪ Sneg) + (μH[1] : Measure ℂ) F := measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (Spos ∪ Sneg) := by rw [hF_zero, add_zero]
  have hSpos_len : (μH[1] : Measure ℂ) Spos =
      ∫⁻ t in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖wCurve a t‖ ^ (-(1 / 2 : ℝ))) := by
    rw [hausdorffMeasure_one_image_Ioo_eq_lintegral (gammaCurve_injOn ha)
      (fun t ht => gammaCurve_hasDerivAt ha ht) (gammaDeriv_continuousOn ha)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [norm_gammaDeriv ha ht]
  rw [hlen_union, measure_union hdisj hSneg_meas, hSneg_len, ← two_mul, hSpos_len]
  unfold lemniscateIntegral
  rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

-- ============================================================================
-- Section 3: Power-series monotonicity on [0, 1)
-- ============================================================================

private noncomputable def binomCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => binomCoeff k * (-(1 / 4 : ℝ) - (k : ℝ)) / ((k : ℝ) + 1)

private lemma abs_binomCoeff_le_one : ∀ k : ℕ, |binomCoeff k| ≤ 1
  | 0 => by simp [binomCoeff]
  | k + 1 => by
      have ih := abs_binomCoeff_le_one k
      unfold binomCoeff
      rw [abs_div, abs_mul]
      have hden_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [abs_of_pos hden_pos]
      have hnum : |-(1 / 4 : ℝ) - (k : ℝ)| = (k : ℝ) + 1 / 4 := by
        rw [show -(1 / 4 : ℝ) - (k : ℝ) = -((k : ℝ) + 1 / 4) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [hnum]
      rw [div_le_one hden_pos]
      nlinarith [abs_nonneg (binomCoeff k)]

private lemma binomCoeff_rec_complex (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * (binomCoeff (k + 1) : ℂ) + (k : ℂ) * (binomCoeff k : ℂ) =
      -(1 / 4 : ℂ) * (binomCoeff k : ℂ) := by
  have hR : ((k + 1 : ℕ) : ℝ) * binomCoeff (k + 1) + (k : ℝ) * binomCoeff k =
      -(1 / 4 : ℝ) * binomCoeff k := by
    change ((k + 1 : ℕ) : ℝ) * (binomCoeff k * (-(1 / 4 : ℝ) - (k : ℝ)) / ((k : ℝ) + 1)) +
        (k : ℝ) * binomCoeff k = -(1 / 4 : ℝ) * binomCoeff k
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hC := congrArg (fun x : ℝ => (x : ℂ)) hR
  simpa using hC

private lemma summable_nat_mul_rpow_pred {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun k : ℕ => (k : ℝ) * R ^ (k - 1)) := by
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · apply summable_of_ne_finset_zero (s := {1})
    intro k hk
    have hk1 : k ≠ 1 := by simpa using hk
    rcases k with _ | _ | m
    · simp
    · exact (hk1 rfl).elim
    · simp
  · rw [← summable_nat_add_iff 1]
    let ρ : ℝ := (R + 1) / 2
    have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
    have hRlt : R < ρ := by dsimp only [ρ]; linarith
    let r : ℝ := R / ρ
    have hr_pos : 0 < r := div_pos hRpos hρ0
    have hr_lt : r < 1 := (div_lt_one hρ0).mpr hRlt
    let ε : ℝ := r⁻¹ - 1
    have hε : 0 < ε := by
      have : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt
      dsimp only [ε]; linarith
    have hbound : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * R ^ k ≤ (1 + 1 / ε) * ρ ^ k := by
      intro k
      have hbern : 1 + (k : ℝ) * ε ≤ (1 + ε) ^ k := one_add_mul_le_pow (by linarith) k
      have h1e : 1 + ε = r⁻¹ := by dsimp only [ε]; ring
      rw [h1e, inv_pow] at hbern
      have hk_le : (k : ℝ) ≤ (1 / ε) * (r ^ k)⁻¹ := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]
        linarith
      have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
      have hmul : ((k : ℝ) + 1) * r ^ k ≤ 1 + 1 / ε := by
        have h1 : (k : ℝ) * r ^ k ≤ 1 / ε := by
          have := mul_le_mul_of_nonneg_right hk_le (le_of_lt hrk_pos)
          rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hrk_pos), mul_one] at this
        have h2 : r ^ k ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr_lt)
        linarith
      have hRpow : R ^ k = r ^ k * ρ ^ k := by
        dsimp only [r]
        rw [← mul_pow, div_mul_cancel₀ _ (ne_of_gt hρ0)]
      push_cast
      rw [hRpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmul (pow_nonneg (le_of_lt hρ0) k)
    refine Summable.of_nonneg_of_le (fun k => by positivity) hbound ?_
    exact (summable_geometric_of_lt_one (le_of_lt hρ0) hρ1).mul_left (1 + 1 / ε)

private noncomputable def powerSeriesF (z : ℂ) (r : ℝ) : ℂ :=
  ∑' k : ℕ, (binomCoeff k : ℂ) * ((r : ℂ) * z) ^ k

private lemma summable_powerSeriesF_term {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : |r| < 1) :
    Summable (fun k : ℕ => (binomCoeff k : ℂ) * ((r : ℂ) * z) ^ k) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => |r| ^ k)
    (summable_geometric_of_lt_one (abs_nonneg r) hr) fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, hz, mul_one]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg r) k) (abs_binomCoeff_le_one k)

private lemma powerSeriesF_pow_four_mul {z : ℂ} (hz : ‖z‖ = 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (powerSeriesF z a) ^ 4 * (1 + (a : ℂ) * z) = 1 := by
  let R : ℝ := (a + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have haR : a < R := by dsimp only [R]; linarith
  let g : ℕ → ℝ → ℂ := fun k s => (binomCoeff k : ℂ) * ((s : ℂ) * z) ^ k
  let g' : ℕ → ℝ → ℂ := fun k s => (k : ℂ) * (binomCoeff k : ℂ) * z * ((s : ℂ) * z) ^ (k - 1)
  have hg_deriv : ∀ k : ℕ, ∀ s ∈ Ioo (-R) R, HasDerivAt (g k) (g' k s) s := by
    intro k s _
    rcases k with _ | m
    · simpa [g, g', binomCoeff] using hasDerivAt_const s (1 : ℂ)
    · have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
      have hpow := hlin.pow (m + 1)
      have hmul := hpow.const_mul (binomCoeff (m + 1) : ℂ)
      refine hmul.congr_deriv ?_
      dsimp only [g']
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have hg'_bound : ∀ k : ℕ, ∀ s ∈ Ioo (-R) R, ‖g' k s‖ ≤ (k : ℝ) * R ^ (k - 1) := by
    intro k s hs
    have habs : |s| ≤ R := le_of_lt (abs_lt.mpr hs)
    dsimp only [g']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      hz, mul_one, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one]
    have h1 : (k : ℝ) * |binomCoeff k| ≤ (k : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg k) (abs_binomCoeff_le_one k)
    have h2 : |s| ^ (k - 1) ≤ R ^ (k - 1) := pow_le_pow_left₀ (abs_nonneg s) habs (k - 1)
    exact mul_le_mul h1 h2 (pow_nonneg (abs_nonneg s) _) (Nat.cast_nonneg k)
  have hsum_u : Summable (fun k : ℕ => (k : ℝ) * R ^ (k - 1)) :=
    summable_nat_mul_rpow_pred (le_of_lt hR0) hR1
  have hsum_0 : Summable (fun k : ℕ => g k 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    have hk0 : k ≠ 0 := by simpa using hk
    simp [g, zero_pow hk0]
  have hF_deriv : ∀ r ∈ Ioo (-R) R, HasDerivAt (powerSeriesF z) (∑' k : ℕ, g' k r) r := by
    intro r hr
    exact hasDerivAt_tsum_of_isPreconnected hsum_u isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound ⟨by linarith, hR0⟩ hsum_0 hr
  have hode : ∀ r ∈ Ioo (-R) R,
      (1 + (r : ℂ) * z) * (∑' k : ℕ, g' k r) = -(1 / 4 : ℂ) * z * powerSeriesF z r := by
    intro r hr
    have hsum_g' : Summable (fun k : ℕ => g' k r) :=
      Summable.of_norm_bounded hsum_u (fun k => hg'_bound k r hr)
    have hshift : (∑' k : ℕ, g' k r) =
        ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (binomCoeff (k + 1) : ℂ) * z * ((r : ℂ) * z) ^ k := by
      rw [hsum_g'.tsum_eq_zero_add]
      simp [g']
    have hsum_shift : Summable (fun k : ℕ =>
        ((k + 1 : ℕ) : ℂ) * (binomCoeff (k + 1) : ℂ) * z * ((r : ℂ) * z) ^ k) := by
      refine (hsum_g'.comp_injective Nat.succ_injective).congr fun k => ?_
      dsimp only [g', Function.comp_apply]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hmul_rz : (r : ℂ) * z * (∑' k : ℕ, g' k r) =
        ∑' k : ℕ, (k : ℂ) * (binomCoeff k : ℂ) * z * ((r : ℂ) * z) ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rcases k with _ | m
      · simp [g']
      · dsimp only [g']
        simp only [Nat.add_sub_cancel]
        rw [pow_succ']
        ring
    have hsum_mul : Summable (fun k : ℕ =>
        (k : ℂ) * (binomCoeff k : ℂ) * z * ((r : ℂ) * z) ^ k) := by
      have h := hsum_g'.mul_left ((r : ℂ) * z)
      refine h.congr fun k => ?_
      rcases k with _ | m
      · simp [g']
      · dsimp only [g']
        simp only [Nat.add_sub_cancel]
        rw [pow_succ']
        ring
    calc (1 + (r : ℂ) * z) * (∑' k : ℕ, g' k r)
        = (∑' k : ℕ, g' k r) + (r : ℂ) * z * (∑' k : ℕ, g' k r) := by ring
      _ = (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (binomCoeff (k + 1) : ℂ) * z * ((r : ℂ) * z) ^ k) +
          (∑' k : ℕ, (k : ℂ) * (binomCoeff k : ℂ) * z * ((r : ℂ) * z) ^ k) := by
          rw [hmul_rz, hshift]
      _ = ∑' k : ℕ, (((k + 1 : ℕ) : ℂ) * (binomCoeff (k + 1) : ℂ) +
            (k : ℂ) * (binomCoeff k : ℂ)) * z * ((r : ℂ) * z) ^ k := by
          rw [← hsum_shift.tsum_add hsum_mul]
          refine tsum_congr fun k => by ring
      _ = ∑' k : ℕ, (-(1 / 4 : ℂ) * z) * ((binomCoeff k : ℂ) * ((r : ℂ) * z) ^ k) := by
          refine tsum_congr fun k => ?_
          rw [binomCoeff_rec_complex]
          ring
      _ = -(1 / 4 : ℂ) * z * powerSeriesF z r := by
          rw [tsum_mul_left]; rfl
  let H : ℝ → ℂ := fun r => (powerSeriesF z r) ^ 4 * (1 + (r : ℂ) * z)
  have hH_deriv : ∀ r ∈ Set.uIcc 0 a, HasDerivAt H 0 r := by
    intro r hr
    rw [Set.uIcc_of_le ha0] at hr
    have hr_mem : r ∈ Ioo (-R) R := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hF := hF_deriv r hr_mem
    have h1 := hF.pow 4
    have h2 : HasDerivAt (fun x : ℝ => 1 + (x : ℂ) * z) z r := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const z).const_add 1
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    have hode_r := hode r hr_mem
    change ((4 : ℕ) : ℂ) * powerSeriesF z r ^ (4 - 1) * (∑' k : ℕ, g' k r) * (1 + (r : ℂ) * z) +
        powerSeriesF z r ^ 4 * z = 0
    have hstep : ((4 : ℕ) : ℂ) * powerSeriesF z r ^ (4 - 1) * (∑' k : ℕ, g' k r) * (1 + (r : ℂ) * z) +
        powerSeriesF z r ^ 4 * z =
        4 * powerSeriesF z r ^ 3 * ((1 + (r : ℂ) * z) * (∑' k : ℕ, g' k r)) +
        powerSeriesF z r ^ 4 * z := by
      norm_num; ring
    rw [hstep, hode_r]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (by simp)
  rw [intervalIntegral.integral_zero] at hint
  have hHa : H a = H 0 := sub_eq_zero.mp hint.symm
  have hF0 : powerSeriesF z 0 = 1 := by
    unfold powerSeriesF
    rw [tsum_eq_single 0]
    · simp [binomCoeff]
    · intro k hk
      simp [zero_pow hk]
  have hH0 : H 0 = 1 := by
    simp [H, hF0]
  rw [hH0] at hHa
  exact hHa

private lemma norm_powerSeriesF_sq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (t : ℝ) :
    ‖powerSeriesF (Complex.exp ((t : ℂ) * Complex.I)) a‖ ^ 2 =
      ‖wCurve a t‖ ^ (-(1 / 2 : ℝ)) := by
  set z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hid := powerSeriesF_pow_four_mul hz ha0 ha1
  have hnorm_id : ‖powerSeriesF z a‖ ^ 4 * ‖1 + (a : ℂ) * z‖ = 1 := by
    have h := congrArg norm hid
    simpa [norm_mul, norm_pow] using h
  have hnorm_eq : ‖1 + (a : ℂ) * z‖ = ‖wCurve a t‖ := by
    have hsq1 : ‖1 + (a : ℂ) * z‖ ^ 2 = a ^ 2 + 2 * a * Real.cos t + 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (1 + (a : ℂ) * z).re = 1 + a * Real.cos t := by
        simp [z, Complex.exp_ofReal_mul_I_re]
      have him : (1 + (a : ℂ) * z).im = a * Real.sin t := by
        simp [z, Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      have hcs := Real.sin_sq_add_cos_sq t
      nlinarith
    have hsq2 : ‖wCurve a t‖ ^ 2 = a ^ 2 + 2 * a * Real.cos t + 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (wCurve a t).re = a + Real.cos t := by
        simp [wCurve, Complex.exp_ofReal_mul_I_re]
      have him : (wCurve a t).im = Real.sin t := by
        simp [wCurve, Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      have hcs := Real.sin_sq_add_cos_sq t
      nlinarith
    nlinarith [norm_nonneg (1 + (a : ℂ) * z), norm_nonneg (wCurve a t)]
  rw [hnorm_eq] at hnorm_id
  have hw_pos : 0 < ‖wCurve a t‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0, mul_zero] at hnorm_id
    norm_num at hnorm_id
  have hsq : (‖powerSeriesF z a‖ ^ 2) ^ 2 = (‖wCurve a t‖ ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [← pow_mul, show 2 * 2 = 4 by norm_num]
    conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hw_pos)]
    norm_num
    rw [Real.rpow_neg_one]
    exact eq_inv_of_mul_eq_one_left hnorm_id
  have hnn1 : 0 ≤ ‖powerSeriesF z a‖ ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ ‖wCurve a t‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hw_pos) _
  nlinarith

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast
    ring
  · have hmI : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun t => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => (m : ℂ) * (x : ℂ) * Complex.I)
          ((m : ℂ) * Complex.I) t := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * ((m : ℂ) * Complex.I))
            ((m : ℂ) * Complex.I) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ((m : ℂ) * Complex.I)
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
      have hexp := hlin.cexp.div_const ((m : ℂ) * Complex.I)
      refine hexp.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hmI]
    have hcont : Continuous (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    have hper : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hdiff : (m : ℂ) * (Real.pi : ℂ) * Complex.I =
          (m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

private lemma integral_partialSum_norm_sq (a : ℝ) (N : ℕ) :
    ∫ t in (-Real.pi)..Real.pi,
      ‖∑ k ∈ Finset.range N, (binomCoeff k : ℂ) * ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ k‖ ^ 2 =
      2 * Real.pi * ∑ k ∈ Finset.range N, (binomCoeff k) ^ 2 * a ^ (2 * k) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  let term : ℕ → ℝ → ℂ := fun k t =>
    (binomCoeff k : ℂ) * ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ k
  have hpoint : ∀ t : ℝ,
      ((‖∑ k ∈ Finset.range N, term k t‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((binomCoeff j * binomCoeff k * a ^ (j + k) : ℝ) : ℂ) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
    intro t
    have hmul_conj : ((‖∑ k ∈ Finset.range N, term k t‖ ^ 2 : ℝ) : ℂ) =
        (∑ j ∈ Finset.range N, term j t) * starRingEnd ℂ (∑ k ∈ Finset.range N, term k t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [term]
    rw [map_mul, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp_mul :
        Complex.exp ((j : ℂ) * ((t : ℂ) * Complex.I)) *
          Complex.exp ((k : ℂ) * ((t : ℂ) * -Complex.I)) =
        Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((binomCoeff j : ℂ) * ((a : ℂ) ^ j * Complex.exp ((j : ℂ) * ((t : ℂ) * Complex.I)))) *
          ((binomCoeff k : ℂ) * ((a : ℂ) ^ k * Complex.exp ((k : ℂ) * ((t : ℂ) * -Complex.I))))
        = ((binomCoeff j : ℂ) * (binomCoeff k : ℂ) * ((a : ℂ) ^ j * (a : ℂ) ^ k)) *
            (Complex.exp ((j : ℂ) * ((t : ℂ) * Complex.I)) *
              Complex.exp ((k : ℂ) * ((t : ℂ) * -Complex.I))) := by ring
      _ = ((binomCoeff j * binomCoeff k * a ^ (j + k) : ℝ) : ℂ) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
          rw [hexp_mul, ← pow_add]
          push_cast
          ring
  change ∫ t in (-Real.pi)..Real.pi, ((‖∑ k ∈ Finset.range N, term k t‖ ^ 2 : ℝ) : ℂ) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · have hinner : ∀ j ∈ Finset.range N,
        ∫ t in (-Real.pi)..Real.pi,
          ∑ k ∈ Finset.range N,
            ((binomCoeff j * binomCoeff k * a ^ (j + k) : ℝ) : ℂ) *
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) =
        ((2 * Real.pi * ((binomCoeff j) ^ 2 * a ^ (2 * j)) : ℝ) : ℂ) := by
      intro j hj
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        rw [Finset.sum_eq_single j]
        · simp only [sub_self, ↓reduceIte]
          rw [show j + j = 2 * j by omega]
          push_cast
          ring
        · intro k _ hkj
          have hsub : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          rw [if_neg hsub, mul_zero]
        · intro hj'
          exact (hj' hj).elim
      · intro k _
        exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [Finset.sum_congr rfl hinner]
    push_cast
    rw [Finset.mul_sum]
  · intro j _
    exact Continuous.intervalIntegrable (continuous_finsetSum _ fun k _ => by fun_prop) _ _

private lemma integral_norm_wCurve_rpow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∫ t in (-Real.pi)..Real.pi, ‖wCurve a t‖ ^ (-(1 / 2 : ℝ)) =
      2 * Real.pi * ∑' k : ℕ, (binomCoeff k) ^ 2 * a ^ (2 * k) := by
  let S : ℕ → ℝ → ℂ := fun N t =>
    ∑ k ∈ Finset.range N, (binomCoeff k : ℂ) * ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ k
  have hbound : ∀ N t, ‖‖S N t‖ ^ 2‖ ≤ (1 / (1 - a)) ^ 2 := by
    intro N t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hS : ‖S N t‖ ≤ 1 / (1 - a) := by
      calc ‖S N t‖
          ≤ ∑ k ∈ Finset.range N,
              ‖(binomCoeff k : ℂ) * ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, a ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg ha0, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact mul_le_of_le_one_left (pow_nonneg ha0 k) (abs_binomCoeff_le_one k)
        _ ≤ ∑' k : ℕ, a ^ k :=
            (summable_geometric_of_lt_one ha0 ha1).sum_le_tsum (Finset.range N)
              (fun k _ => pow_nonneg ha0 k)
        _ = (1 - a)⁻¹ := tsum_geometric_of_lt_one ha0 ha1
        _ = 1 / (1 - a) := by rw [one_div]
    have hnn : 0 ≤ 1 / (1 - a) := by positivity
    nlinarith [norm_nonneg (S N t)]
  have htend_lhs :
      Tendsto (fun N => ∫ t in (-Real.pi)..Real.pi, ‖S N t‖ ^ 2) atTop
        (𝓝 (∫ t in (-Real.pi)..Real.pi, ‖wCurve a t‖ ^ (-(1 / 2 : ℝ)))) := by
    have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := -Real.pi) (b := Real.pi)
      (F := fun N t => ‖S N t‖ ^ 2)
      (f := fun t => ‖wCurve a t‖ ^ (-(1 / 2 : ℝ)))
      (bound := fun _ => (1 / (1 - a)) ^ 2)
      (l := atTop)
      (Eventually.of_forall fun N =>
        (Continuous.aestronglyMeasurable (by
          dsimp only [S]
          fun_prop)))
      (Eventually.of_forall fun N => Eventually.of_forall fun t _ => hbound N t)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ => by
        rw [← norm_powerSeriesF_sq ha0 ha1 t]
        have hsum := (summable_powerSeriesF_term (Complex.norm_exp_ofReal_mul_I t)
          (by rw [abs_of_nonneg ha0]; exact ha1)).hasSum.tendsto_sum_nat
        exact (hsum.norm).pow 2)
    exact hdom
  have hsum_sq : Summable (fun k : ℕ => (binomCoeff k) ^ 2 * a ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith))
    have hc : (binomCoeff k) ^ 2 ≤ 1 := by
      have h := abs_binomCoeff_le_one k
      rw [← sq_abs]
      nlinarith [abs_nonneg (binomCoeff k)]
    rw [pow_mul]
    exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg a) k) hc
  have htend_rhs :
      Tendsto (fun N => 2 * Real.pi * ∑ k ∈ Finset.range N, (binomCoeff k) ^ 2 * a ^ (2 * k))
        atTop (𝓝 (2 * Real.pi * ∑' k : ℕ, (binomCoeff k) ^ 2 * a ^ (2 * k))) :=
    (hsum_sq.hasSum.tendsto_sum_nat).const_mul (2 * Real.pi)
  have heq : (fun N => ∫ t in (-Real.pi)..Real.pi, ‖S N t‖ ^ 2) =
      (fun N => 2 * Real.pi * ∑ k ∈ Finset.range N, (binomCoeff k) ^ 2 * a ^ (2 * k)) :=
    funext fun N => integral_partialSum_norm_sq a N
  rw [heq] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma lemniscateIntegral_eq_ofReal_tsum {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    lemniscateIntegral a =
      ENNReal.ofReal (2 * Real.pi * ∑' k : ℕ, (binomCoeff k) ^ 2 * a ^ (2 * k)) := by
  have hw_cont : ContinuousOn (fun t => ‖wCurve a t‖ ^ (-(1 / 2 : ℝ))) (Icc (-Real.pi) Real.pi) := by
    intro t _
    have hpos : 0 < ‖wCurve a t‖ := by
      have h1 : ‖wCurve a t‖ ≥ ‖Complex.exp ((t : ℂ) * Complex.I)‖ - ‖(a : ℂ)‖ := by
        have := norm_sub_norm_le (Complex.exp ((t : ℂ) * Complex.I)) (-(a : ℂ))
        simpa [wCurve, sub_neg_eq_add, add_comm] using this
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg ha0] at h1
      linarith
    have hcw : ContinuousAt (fun s => ‖wCurve a s‖) t := by
      unfold wCurve; fun_prop
    exact (hcw.rpow_const (Or.inl (ne_of_gt hpos))).continuousWithinAt
  have hint : IntegrableOn (fun t => ‖wCurve a t‖ ^ (-(1 / 2 : ℝ))) (Ioo (-Real.pi) Real.pi) volume :=
    hw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : lemniscateIntegral a =
      ENNReal.ofReal (∫ t in Ioo (-Real.pi) Real.pi, ‖wCurve a t‖ ^ (-(1 / 2 : ℝ))) := by
    unfold lemniscateIntegral
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
  rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_norm_wCurve_rpow ha0 ha1]

-- ============================================================================
-- Section 4: Comparison L(a) ≤ L(1) for all a ≥ 0
-- ============================================================================

private lemma norm_wCurve_sq (a t : ℝ) :
    ‖wCurve a t‖ ^ 2 = a ^ 2 + 2 * a * Real.cos t + 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (wCurve a t).re = a + Real.cos t := by simp [wCurve, Complex.exp_ofReal_mul_I_re]
  have him : (wCurve a t).im = Real.sin t := by simp [wCurve, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hcs := Real.sin_sq_add_cos_sq t
  nlinarith

private lemma lemniscateIntegral_le_of_ge_one {a : ℝ} (ha : 1 ≤ a) :
    lemniscateIntegral a ≤ lemniscateIntegral 1 := by
  unfold lemniscateIntegral
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hw1_pos : 0 < ‖wCurve 1 t‖ := norm_pos_iff.mpr (wCurve_ne_zero zero_le_one ht)
  have hle : ‖wCurve 1 t‖ ≤ ‖wCurve a t‖ := by
    have hcos : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    have hsq1 := norm_wCurve_sq 1 t
    have hsqa := norm_wCurve_sq a t
    have hdiff : ‖wCurve a t‖ ^ 2 - ‖wCurve 1 t‖ ^ 2 = (a - 1) * (a + 1 + 2 * Real.cos t) := by
      linarith
    have hnn : 0 ≤ (a - 1) * (a + 1 + 2 * Real.cos t) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [norm_nonneg (wCurve a t), norm_nonneg (wCurve 1 t)]
  exact Real.rpow_le_rpow_of_nonpos hw1_pos hle (by norm_num)

private lemma lemniscateIntegral_le_mul_one {b : ℝ} (hb0 : 0 < b) :
    lemniscateIntegral b ≤ ENNReal.ofReal (b ^ (-(1 / 4 : ℝ))) * lemniscateIntegral 1 := by
  unfold lemniscateIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hb0) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw1_pos : 0 < ‖wCurve 1 t‖ := norm_pos_iff.mpr (wCurve_ne_zero zero_le_one ht)
  have hge : Real.sqrt b * ‖wCurve 1 t‖ ≤ ‖wCurve b t‖ := by
    have hsqb := norm_wCurve_sq b t
    have hsq1 := norm_wCurve_sq 1 t
    have hdiff : ‖wCurve b t‖ ^ 2 - b * ‖wCurve 1 t‖ ^ 2 = (b - 1) ^ 2 := by
      rw [hsqb, hsq1]; ring
    have hsq_le : (Real.sqrt b * ‖wCurve 1 t‖) ^ 2 ≤ ‖wCurve b t‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hb0)]
      nlinarith [sq_nonneg (b - 1)]
    nlinarith [norm_nonneg (wCurve b t), Real.sqrt_nonneg b, norm_nonneg (wCurve 1 t)]
  have hprod_pos : 0 < Real.sqrt b * ‖wCurve 1 t‖ := mul_pos (Real.sqrt_pos.mpr hb0) hw1_pos
  have hrpow := Real.rpow_le_rpow_of_nonpos hprod_pos hge (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [Real.mul_rpow (Real.sqrt_nonneg b) (norm_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (le_of_lt hb0)] at hrpow
  norm_num at hrpow
  exact hrpow

private lemma lemniscateIntegral_mono_unit {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    lemniscateIntegral a ≤ lemniscateIntegral b := by
  have ha1 : a < 1 := lt_of_le_of_lt hab hb1
  have hb0 : 0 ≤ b := le_trans ha0 hab
  rw [lemniscateIntegral_eq_ofReal_tsum ha0 ha1, lemniscateIntegral_eq_ofReal_tsum hb0 hb1]
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_a : Summable (fun k : ℕ => (binomCoeff k) ^ 2 * a ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith))
    have hc : (binomCoeff k) ^ 2 ≤ 1 := by
      have h := abs_binomCoeff_le_one k; rw [← sq_abs]; nlinarith [abs_nonneg (binomCoeff k)]
    rw [pow_mul]
    exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg a) k) hc
  have hsum_b : Summable (fun k : ℕ => (binomCoeff k) ^ 2 * b ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one (sq_nonneg b) (by nlinarith))
    have hc : (binomCoeff k) ^ 2 ≤ 1 := by
      have h := abs_binomCoeff_le_one k; rw [← sq_abs]; nlinarith [abs_nonneg (binomCoeff k)]
    rw [pow_mul]
    exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg b) k) hc
  exact hsum_a.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha0 hab (2 * k)) (sq_nonneg _)) hsum_b

private lemma lemniscateIntegral_le_of_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    lemniscateIntegral a ≤ lemniscateIntegral 1 := by
  by_cases htop : lemniscateIntegral 1 = ⊤
  · rw [htop]; exact le_top
  · have hbound : ∀ᶠ b in 𝓝[<] (1 : ℝ),
        lemniscateIntegral a ≤ ENNReal.ofReal (b ^ (-(1 / 4 : ℝ))) * lemniscateIntegral 1 := by
      have hmem : Ioo (max a 0) 1 ∈ 𝓝[<] (1 : ℝ) :=
        Ioo_mem_nhdsLT (max_lt ha1 one_pos)
      filter_upwards [hmem] with b hb
      have hab : a ≤ b := le_trans (le_max_left a 0) (le_of_lt hb.1)
      have hb0 : 0 < b := lt_of_le_of_lt (le_max_right a 0) hb.1
      exact (lemniscateIntegral_mono_unit ha0 hab hb.2).trans (lemniscateIntegral_le_mul_one hb0)
    have htend_rpow : Tendsto (fun b : ℝ => b ^ (-(1 / 4 : ℝ))) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hcont : ContinuousAt (fun b : ℝ => b ^ (-(1 / 4 : ℝ))) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have htend : Tendsto
        (fun b : ℝ => ENNReal.ofReal (b ^ (-(1 / 4 : ℝ))) * lemniscateIntegral 1)
        (𝓝[<] (1 : ℝ)) (𝓝 (lemniscateIntegral 1)) := by
      have h1 : Tendsto (fun b : ℝ => ENNReal.ofReal (b ^ (-(1 / 4 : ℝ)))) (𝓝[<] (1 : ℝ))
          (𝓝 (ENNReal.ofReal 1)) := (ENNReal.continuous_ofReal.tendsto 1).comp htend_rpow
      rw [ENNReal.ofReal_one] at h1
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr htop)
    exact ge_of_tendsto htend hbound

end Erdos114R2H1

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R2.H1 := by
  intro p hp hdeg
  obtain ⟨a, ha, hlen⟩ := Erdos114R2H1.lemniscateLength_quadratic_eq p hp hdeg
  rw [hlen, Erdos114R2H1.lemniscateLength_X_sq_sub_eq_lintegral ha]
  have h1 : (X ^ 2 - 1 : ℂ[X]) = X ^ 2 - C ((1 : ℝ) : ℂ) := by simp
  rw [h1, Erdos114R2H1.lemniscateLength_X_sq_sub_eq_lintegral zero_le_one]
  rcases lt_or_ge a 1 with hlt | hge
  · exact Erdos114R2H1.lemniscateIntegral_le_of_lt_one ha hlt
  · exact Erdos114R2H1.lemniscateIntegral_le_of_ge_one hge
