import OMAStatements.S_mo_449468_c3

namespace OMA.P_mo_449468_c3

noncomputable section

open MeasureTheory Filter Set Topology OMA.S_mo_449468_c3
open scoped ENNReal

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-! Part 1: Coordinate splitting, graph Jacobian, and straightening map -/

def insertVec {m : ℕ} (i : Fin (m + 1)) (y : E m) (t : ℝ) : E (m + 1) :=
  WithLp.toLp 2 (Fin.insertNth i t y.ofLp)

def removeVec {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) : E m :=
  WithLp.toLp 2 (Fin.removeNth i x.ofLp)

lemma removeVec_insertVec {m : ℕ} (i : Fin (m + 1)) (y : E m) (t : ℝ) :
    removeVec i (insertVec i y t) = y := by
  ext j
  simp [removeVec, insertVec]

lemma insertVec_apply_self {m : ℕ} (i : Fin (m + 1)) (y : E m) (t : ℝ) :
    (insertVec i y t).ofLp i = t := by
  simp [insertVec]

lemma insertVec_apply_succAbove {m : ℕ} (i : Fin (m + 1)) (y : E m) (t : ℝ) (j : Fin m) :
    (insertVec i y t).ofLp (i.succAbove j) = y.ofLp j := by
  simp [insertVec]

lemma insertVec_removeVec {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) :
    insertVec i (removeVec i x) (x.ofLp i) = x := by
  ext k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp [insertVec]
  · intro j
    simp [insertVec, removeVec]

lemma removeVec_apply {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) (j : Fin m) :
    (removeVec i x).ofLp j = x.ofLp (i.succAbove j) := by
  simp [removeVec, Fin.removeNth]

def removeCLM {m : ℕ} (i : Fin (m + 1)) : E (m + 1) →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap
    { toFun := removeVec i
      map_add' := fun x y => by ext j; simp [removeVec, Fin.removeNth]
      map_smul' := fun c x => by ext j; simp [removeVec, Fin.removeNth] }

lemma removeCLM_apply {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) :
    removeCLM i x = removeVec i x := rfl

def splitCLE {m : ℕ} (i : Fin (m + 1)) : E (m + 1) ≃L[ℝ] E m × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (removeVec i x, x.ofLp i)
      invFun := fun p => insertVec i p.1 p.2
      left_inv := fun x => insertVec_removeVec i x
      right_inv := fun p => by ext <;> simp [removeVec_insertVec, insertVec_apply_self]
      map_add' := fun x y => by ext j <;> simp [removeVec, Fin.removeNth]
      map_smul' := fun c x => by ext j <;> simp [removeVec, Fin.removeNth] }

lemma splitCLE_apply {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) :
    splitCLE i x = (removeVec i x, x.ofLp i) := rfl

lemma splitCLE_symm_apply {m : ℕ} (i : Fin (m + 1)) (p : E m × ℝ) :
    (splitCLE i).symm p = insertVec i p.1 p.2 := rfl

lemma measurePreserving_splitCLE {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (splitCLE i) volume volume := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin (m + 1) → ℝ)) volume volume :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).symm (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i)
      volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have h3 : MeasurePreserving Prod.swap
      (volume : Measure (ℝ × (Fin m → ℝ))) (volume : Measure ((Fin m → ℝ) × ℝ)) :=
    Measure.measurePreserving_swap
  have h4 : MeasurePreserving (Prod.map (@WithLp.toLp 2 (Fin m → ℝ)) id)
      (volume : Measure ((Fin m → ℝ) × ℝ)) (volume : Measure (E m × ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin m)).prod (MeasurePreserving.id volume)
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  have heq : (Prod.map (@WithLp.toLp 2 (Fin m → ℝ)) id ∘ Prod.swap ∘
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i) ∘
      @WithLp.ofLp 2 (Fin (m + 1) → ℝ)) = ⇑(splitCLE i) := rfl
  rwa [heq] at hcomp

lemma measurePreserving_splitCLE_symm {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (splitCLE i).symm volume volume :=
  (measurePreserving_splitCLE i).symm (splitCLE i).toHomeomorph.toMeasurableEquiv

lemma inner_insertVec {m : ℕ} (i : Fin (m + 1)) (y₁ y₂ : E m) (t₁ t₂ : ℝ) :
    inner ℝ (insertVec i y₁ t₁) (insertVec i y₂ t₂) = inner ℝ y₁ y₂ + t₁ * t₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_succAbove _ i]
  simp [insertVec, mul_comm, add_comm]

lemma norm_sq_insertVec {m : ℕ} (i : Fin (m + 1)) (y : E m) (t : ℝ) :
    ‖insertVec i y t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  have h := inner_insertVec i y y t t
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  linarith

lemma norm_sq_eq_removeVec_add_sq {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) :
    ‖x‖ ^ 2 = ‖removeVec i x‖ ^ 2 + (x.ofLp i) ^ 2 := by
  simpa [insertVec_removeVec] using norm_sq_insertVec i (removeVec i x) (x.ofLp i)

lemma norm_removeVec_le {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) :
    ‖removeVec i x‖ ≤ ‖x‖ := by
  have h : ‖removeVec i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_removeVec_add_sq i x]
    nlinarith
  nlinarith [norm_nonneg (removeVec i x), norm_nonneg x]

lemma abs_coord_le_norm {m : ℕ} (i : Fin (m + 1)) (x : E (m + 1)) :
    |x.ofLp i| ≤ ‖x‖ := by
  have h : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_removeVec_add_sq i x]
    nlinarith
  nlinarith [abs_nonneg (x.ofLp i), norm_nonneg x, sq_abs (x.ofLp i)]

def graphMap {m : ℕ} (i : Fin (m + 1)) (w : E m) : E m →ₗ[ℝ] E (m + 1) where
  toFun v := insertVec i v (inner ℝ w v)
  map_add' u v := by
    ext k
    refine Fin.succAboveCases i ?_ ?_ k <;> simp [insertVec, inner_add_right]
  map_smul' c v := by
    ext k
    refine Fin.succAboveCases i ?_ ?_ k <;> simp [insertVec, inner_smul_right]

lemma normDet_graphMap {m : ℕ} (i : Fin (m + 1)) (w : E m) :
    (graphMap i w).normDet = Real.sqrt (1 + ‖w‖ ^ 2) := by
  have hsq : ((graphMap i w).normDet) ^ 2 = 1 + ‖w‖ ^ 2 := by
    let b := EuclideanSpace.basisFun (Fin m) ℝ
    have hg := LinearMap.normDet_sq_eq_det_gram (graphMap i w) b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hg
    rw [hg]
    have hmat : Matrix.gram ℝ (fun j => graphMap i w (b j)) =
        1 + Matrix.replicateCol (Fin 1) w.ofLp * Matrix.replicateRow (Fin 1) w.ofLp := by
      ext j k
      simp only [Matrix.gram_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, graphMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_insertVec]
      have hjk : inner ℝ (b j) (b k) = if j = k then (1 : ℝ) else 0 := by
        rw [b.inner_eq_ite]
      have hinner : ∀ l : Fin m, inner ℝ w (b l) = w.ofLp l := by
        intro l
        simp [b, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
      rw [hjk, hinner j, hinner k]
    rw [hmat]
    have hdet := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) w.ofLp w.ofLp
    refine hdet.trans ?_
    congr 1
    rw [dotProduct, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  have hnonneg : 0 ≤ (graphMap i w).normDet := LinearMap.normDet_nonneg _
  rw [← Real.sqrt_sq hnonneg, hsq]

def straighten {m : ℕ} (i : Fin (m + 1)) (H : E (m + 1) → ℝ) (x : E (m + 1)) : E (m + 1) :=
  x + (H x - x.ofLp i) • EuclideanSpace.single i (1 : ℝ)

lemma straighten_eq_insertVec {m : ℕ} (i : Fin (m + 1)) (H : E (m + 1) → ℝ) (x : E (m + 1)) :
    straighten i H x = insertVec i (removeVec i x) (H x) := by
  ext k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp [straighten, insertVec]
  · intro j
    have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
    simp [straighten, insertVec, removeVec, hne]

lemma contDiff_straighten {m : ℕ} (i : Fin (m + 1)) {H : E (m + 1) → ℝ} (hH : ContDiff ℝ 1 H) :
    ContDiff ℝ 1 (straighten i H) := by
  unfold straighten
  exact contDiff_id.add
    ((hH.sub (EuclideanSpace.proj i).contDiff).smul contDiff_const)

lemma hasFDerivAt_straighten {m : ℕ} (i : Fin (m + 1)) {H : E (m + 1) → ℝ} {x : E (m + 1)}
    (hH : DifferentiableAt ℝ H x) :
    HasFDerivAt (straighten i H)
      (ContinuousLinearMap.id ℝ (E (m + 1)) +
        (fderiv ℝ H x - EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : ℝ))) x := by
  unfold straighten
  exact (hasFDerivAt_id x).add
    ((hH.hasFDerivAt.sub (EuclideanSpace.proj i).hasFDerivAt).smul_const _)

lemma det_matrix_updateRow_one {n : ℕ} (i : Fin n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ k, k ≠ i → ∀ j, M k j = if k = j then 1 else 0) :
    M.det = M i i := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single i]
    · intro k _ hki
      simp [hM k hki k]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro σ _ hσ
    have hex : ∃ k : Fin n, k ≠ i ∧ σ k ≠ k := by
      by_contra h
      push_neg at h
      apply hσ
      ext k : 1
      by_cases hki : k = i
      · subst hki
        by_contra hne
        have h1 : σ (σ k) = σ k := h (σ k) hne
        exact hne (σ.injective h1)
      · exact h k hki
    obtain ⟨k, hki, hσk⟩ := hex
    have h0 : ∏ j : Fin n, M (σ j) j = 0 := by
      have : M k (σ.symm k) = 0 := by
        rw [hM k hki (σ.symm k)]
        have : k ≠ σ.symm k := by
          intro heq
          apply hσk
          conv_lhs => rw [heq]
          simp
        simp [this]
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
      simpa using this
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma det_fderiv_straighten {m : ℕ} (i : Fin (m + 1)) {H : E (m + 1) → ℝ} {x : E (m + 1)}
    (hH : DifferentiableAt ℝ H x) :
    (fderiv ℝ (straighten i H) x).det = (gradient H x).ofLp i := by
  rw [(hasFDerivAt_straighten i hH).fderiv]
  let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have hM : ∀ k j : Fin (m + 1),
      (LinearMap.toMatrix b b
        ((ContinuousLinearMap.id ℝ (E (m + 1)) +
          (fderiv ℝ H x - EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : ℝ))).toLinearMap)) k j =
      if k = i then (gradient H x).ofLp j else if k = j then 1 else 0 := by
    intro k j
    rw [LinearMap.toMatrix_apply]
    have hgrad : fderiv ℝ H x (b j) = (gradient H x).ofLp j := by
      have h1 : fderiv ℝ H x (b j) = inner ℝ (gradient H x) (b j) := by
        rw [← toDual_gradient (f := H) (x := x), InnerProductSpace.toDual_apply_apply]
      rw [h1, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, b, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
      simp
    have hproj : EuclideanSpace.proj i (b j) = if i = j then 1 else 0 := by
      change (b j).ofLp i = if i = j then 1 else 0
      simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    simp only [ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply, hgrad, hproj]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij : i = j <;> simp_all
  rw [det_matrix_updateRow_one i]
  · rw [hM i i]
    simp
  · intro k hki j
    rw [hM k j]
    simp [hki]

lemma continuous_gradient_of_contDiff {m : ℕ} {H : E (m + 1) → ℝ} (hH : ContDiff ℝ 1 H) :
    Continuous (gradient H) := by
  have h1 : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ (E (m + 1))).symm.continuous.comp h1

/-! Part 2: Local coordinate charts and local energy-shell limit -/

structure LocalChart {m : ℕ} (H : E (m + 1) → ℝ) (E₀ : ℝ) where
  i : Fin (m + 1)
  e : OpenPartialHomeomorph (E (m + 1)) (E (m + 1))
  he_coe : (e : E (m + 1) → E (m + 1)) = straighten i H
  y₀ : E m
  ρ : ℝ
  r : ℝ
  hρ : 0 < ρ
  hr : 0 < r
  h_box : (splitCLE i).symm '' (Metric.closedBall y₀ ρ ×ˢ Icc (E₀ - r) (E₀ + r)) ⊆ e.target
  h_grad : ∀ p ∈ Metric.closedBall y₀ ρ ×ˢ Icc (E₀ - r) (E₀ + r),
    (gradient H (e.symm ((splitCLE i).symm p))).ofLp i ≠ 0
  h_symm_c1 : ∀ p ∈ Metric.closedBall y₀ ρ ×ˢ Icc (E₀ - r) (E₀ + r),
    ContDiffAt ℝ 1 e.symm ((splitCLE i).symm p)

namespace LocalChart

variable {m : ℕ} {H : E (m + 1) → ℝ} {E₀ : ℝ} (c : LocalChart H E₀)

def openSet : Set (E (m + 1)) :=
  c.e.symm '' ((splitCLE c.i).symm '' (Metric.ball c.y₀ c.ρ ×ˢ Ioo (E₀ - c.r) (E₀ + c.r)))

def innerSet : Set (E (m + 1)) :=
  c.e.symm '' ((splitCLE c.i).symm '' (Metric.ball c.y₀ (c.ρ / 2) ×ˢ Ioo (E₀ - c.r / 2) (E₀ + c.r / 2)))

def graph (y : E m) : E (m + 1) :=
  c.e.symm (insertVec c.i y E₀)

lemma box_ball_subset_closed :
    Metric.ball c.y₀ c.ρ ×ˢ Ioo (E₀ - c.r) (E₀ + c.r) ⊆
      Metric.closedBall c.y₀ c.ρ ×ˢ Icc (E₀ - c.r) (E₀ + c.r) :=
  Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self

lemma openSet_subset_source : c.openSet ⊆ c.e.source := by
  rintro x ⟨z, ⟨p, hp, rfl⟩, rfl⟩
  exact c.e.map_target (c.h_box ⟨p, c.box_ball_subset_closed hp, rfl⟩)

lemma isOpen_openSet : IsOpen c.openSet := by
  have h1 : IsOpen ((splitCLE c.i).symm '' (Metric.ball c.y₀ c.ρ ×ˢ Ioo (E₀ - c.r) (E₀ + c.r))) :=
    (splitCLE c.i).symm.toHomeomorph.isOpenMap _ (Metric.isOpen_ball.prod isOpen_Ioo)
  have hsub : (splitCLE c.i).symm '' (Metric.ball c.y₀ c.ρ ×ˢ Ioo (E₀ - c.r) (E₀ + c.r)) ⊆ c.e.target :=
    (Set.image_mono c.box_ball_subset_closed).trans c.h_box
  rw [openSet, c.e.symm_image_eq_source_inter_preimage hsub]
  exact c.e.continuousOn.isOpen_inter_preimage c.e.open_source h1

lemma isOpen_innerSet : IsOpen c.innerSet := by
  have hsub0 : Metric.ball c.y₀ (c.ρ / 2) ×ˢ Ioo (E₀ - c.r / 2) (E₀ + c.r / 2) ⊆
      Metric.closedBall c.y₀ c.ρ ×ˢ Icc (E₀ - c.r) (E₀ + c.r) := by
    refine Set.prod_mono ?_ ?_
    · exact (Metric.ball_subset_ball (by linarith [c.hρ])).trans Metric.ball_subset_closedBall
    · intro t ht
      exact ⟨by linarith [ht.1, c.hr], by linarith [ht.2, c.hr]⟩
  have h1 : IsOpen ((splitCLE c.i).symm '' (Metric.ball c.y₀ (c.ρ / 2) ×ˢ Ioo (E₀ - c.r / 2) (E₀ + c.r / 2))) :=
    (splitCLE c.i).symm.toHomeomorph.isOpenMap _ (Metric.isOpen_ball.prod isOpen_Ioo)
  have hsub := (Set.image_mono hsub0).trans c.h_box
  rw [innerSet, c.e.symm_image_eq_source_inter_preimage hsub]
  exact c.e.continuousOn.isOpen_inter_preimage c.e.open_source h1

lemma innerSet_subset_openSet : c.innerSet ⊆ c.openSet := by
  refine Set.image_mono (Set.image_mono (Set.prod_mono ?_ ?_))
  · exact Metric.ball_subset_ball (by linarith [c.hρ])
  · intro t ht
    exact ⟨by linarith [ht.1, c.hr], by linarith [ht.2, c.hr]⟩

lemma innerSet_compl_nonempty : (c.innerSetᶜ).Nonempty := by
  let p : E m × ℝ := (c.y₀, E₀ + c.r)
  have hp : p ∈ Metric.closedBall c.y₀ c.ρ ×ˢ Icc (E₀ - c.r) (E₀ + c.r) :=
    ⟨Metric.mem_closedBall_self c.hρ.le, ⟨by linarith [c.hr], le_rfl⟩⟩
  refine ⟨c.e.symm ((splitCLE c.i).symm p), ?_⟩
  intro hmem
  rcases hmem with ⟨z, ⟨q, hq, rfl⟩, heq⟩
  have hz1 : (splitCLE c.i).symm q ∈ c.e.target := by
    refine c.h_box ⟨q, ?_, rfl⟩
    exact ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [c.hρ]) hq.1),
      ⟨by linarith [hq.2.1, c.hr], by linarith [hq.2.2, c.hr]⟩⟩
  have hz2 : (splitCLE c.i).symm p ∈ c.e.target := c.h_box ⟨p, hp, rfl⟩
  have heq' : (splitCLE c.i).symm q = (splitCLE c.i).symm p := c.e.symm.injOn hz1 hz2 heq
  have hqp : q = p := (splitCLE c.i).symm.injective heq'
  have : E₀ + c.r < E₀ + c.r / 2 := by
    have := hq.2.2
    rw [hqp] at this
    exact this
  linarith [c.hr]

lemma removeVec_graph {y : E m} (hy : y ∈ Metric.closedBall c.y₀ c.ρ) :
    removeVec c.i (c.graph y) = y := by
  have hp : (y, E₀) ∈ Metric.closedBall c.y₀ c.ρ ×ˢ Icc (E₀ - c.r) (E₀ + c.r) :=
    ⟨hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩
  have hz : insertVec c.i y E₀ ∈ c.e.target := c.h_box ⟨(y, E₀), hp, rfl⟩
  have hright : c.e (c.graph y) = insertVec c.i y E₀ := c.e.right_inv hz
  rw [c.he_coe, straighten_eq_insertVec] at hright
  have := congrArg (removeVec c.i) hright
  simpa [removeVec_insertVec] using this

lemma H_graph {y : E m} (hy : y ∈ Metric.closedBall c.y₀ c.ρ) :
    H (c.graph y) = E₀ := by
  have hp : (y, E₀) ∈ Metric.closedBall c.y₀ c.ρ ×ˢ Icc (E₀ - c.r) (E₀ + c.r) :=
    ⟨hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩
  have hz : insertVec c.i y E₀ ∈ c.e.target := c.h_box ⟨(y, E₀), hp, rfl⟩
  have hright : c.e (c.graph y) = insertVec c.i y E₀ := c.e.right_inv hz
  rw [c.he_coe, straighten_eq_insertVec] at hright
  have := congrArg (fun x : E (m + 1) => x.ofLp c.i) hright
  simpa [insertVec_apply_self] using this

lemma grad_ne_zero_on_openSet {x : E (m + 1)} (hx : x ∈ c.openSet) :
    (gradient H x).ofLp c.i ≠ 0 := by
  rcases hx with ⟨z, ⟨p, hp, rfl⟩, rfl⟩
  exact c.h_grad p (c.box_ball_subset_closed hp)

lemma norm_grad_pos_on_openSet {x : E (m + 1)} (hx : x ∈ c.openSet) :
    0 < ‖gradient H x‖ := by
  have h1 := c.grad_ne_zero_on_openSet hx
  exact lt_of_lt_of_le (abs_pos.mpr h1) (abs_coord_le_norm c.i _)

lemma image_openSet_inter_shell {δ : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ < c.r) :
    c.e '' (c.openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ)) =
      (splitCLE c.i).symm '' (Metric.ball c.y₀ c.ρ ×ˢ Icc E₀ (E₀ + δ)) := by
  ext z
  constructor
  · rintro ⟨x, ⟨⟨w, ⟨p, hp, rfl⟩, rfl⟩, hxH⟩, rfl⟩
    have hw : (splitCLE c.i).symm p ∈ c.e.target :=
      c.h_box ⟨p, c.box_ball_subset_closed hp, rfl⟩
    have hright : c.e (c.e.symm ((splitCLE c.i).symm p)) = (splitCLE c.i).symm p :=
      c.e.right_inv hw
    rw [hright]
    refine ⟨p, ⟨hp.1, ?_⟩, rfl⟩
    have hHp : H (c.e.symm ((splitCLE c.i).symm p)) = p.2 := by
      have := congrArg (fun v : E (m + 1) => v.ofLp c.i) hright
      rw [c.he_coe, straighten_eq_insertVec] at this
      simpa [splitCLE_symm_apply, insertVec_apply_self] using this
    simpa [hHp] using hxH
  · rintro ⟨p, hp, rfl⟩
    have hp_oo : p ∈ Metric.ball c.y₀ c.ρ ×ˢ Ioo (E₀ - c.r) (E₀ + c.r) :=
      ⟨hp.1, ⟨by linarith [hp.2.1, c.hr], by linarith [hp.2.2, hδr]⟩⟩
    have hw : (splitCLE c.i).symm p ∈ c.e.target :=
      c.h_box ⟨p, c.box_ball_subset_closed hp_oo, rfl⟩
    refine ⟨c.e.symm ((splitCLE c.i).symm p), ⟨⟨_, ⟨p, hp_oo, rfl⟩, rfl⟩, ?_⟩, c.e.right_inv hw⟩
    have hright : c.e (c.e.symm ((splitCLE c.i).symm p)) = (splitCLE c.i).symm p :=
      c.e.right_inv hw
    have hHp : H (c.e.symm ((splitCLE c.i).symm p)) = p.2 := by
      have := congrArg (fun v : E (m + 1) => v.ofLp c.i) hright
      rw [c.he_coe, straighten_eq_insertVec] at this
      simpa [splitCLE_symm_apply, insertVec_apply_self] using this
    simpa [hHp] using hp.2

lemma openSet_inter_surface :
    c.openSet ∩ H ⁻¹' {E₀} = c.graph '' Metric.ball c.y₀ c.ρ := by
  ext x
  constructor
  · rintro ⟨⟨z, ⟨p, hp, rfl⟩, rfl⟩, hxH⟩
    have hw : (splitCLE c.i).symm p ∈ c.e.target :=
      c.h_box ⟨p, c.box_ball_subset_closed hp, rfl⟩
    have hright : c.e (c.e.symm ((splitCLE c.i).symm p)) = (splitCLE c.i).symm p :=
      c.e.right_inv hw
    have hHp : H (c.e.symm ((splitCLE c.i).symm p)) = p.2 := by
      have := congrArg (fun v : E (m + 1) => v.ofLp c.i) hright
      rw [c.he_coe, straighten_eq_insertVec] at this
      simpa [splitCLE_symm_apply, insertVec_apply_self] using this
    have hp2 : p.2 = E₀ := by simpa [hHp] using hxH
    refine ⟨p.1, hp.1, ?_⟩
    simp [graph, splitCLE_symm_apply, hp2]
  · rintro ⟨y, hy, rfl⟩
    have hp : (y, E₀) ∈ Metric.ball c.y₀ c.ρ ×ˢ Ioo (E₀ - c.r) (E₀ + c.r) :=
      ⟨hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩
    exact ⟨⟨insertVec c.i y E₀, ⟨(y, E₀), hp, rfl⟩, rfl⟩, c.H_graph (Metric.ball_subset_closedBall hy)⟩

lemma graph_image_eq_preimage_inter {A : Set (E m)} (hA : A ⊆ Metric.ball c.y₀ c.ρ) :
    c.graph '' A = (removeVec c.i ⁻¹' A) ∩ (c.openSet ∩ H ⁻¹' {E₀}) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyB := hA hy
    refine ⟨?_, ?_⟩
    · simpa [Set.mem_preimage, c.removeVec_graph (Metric.ball_subset_closedBall hyB)] using hy
    · rw [c.openSet_inter_surface]
      exact ⟨y, hyB, rfl⟩
  · rintro ⟨hxA, hxS⟩
    rw [c.openSet_inter_surface] at hxS
    rcases hxS with ⟨y, hyB, rfl⟩
    refine ⟨y, ?_, rfl⟩
    simpa [Set.mem_preimage, c.removeVec_graph (Metric.ball_subset_closedBall hyB)] using hxA

lemma measurableSet_graph_image {A : Set (E m)} (hA : A ⊆ Metric.ball c.y₀ c.ρ)
    (hAm : MeasurableSet A) (hHcont : Continuous H) :
    MeasurableSet (c.graph '' A) := by
  rw [c.graph_image_eq_preimage_inter hA]
  exact ((removeCLM c.i).continuous.measurable hAm).inter
    (c.isOpen_openSet.measurableSet.inter (isClosed_singleton.preimage hHcont).measurableSet)

lemma tendsto_shell_local (hH : ContDiff ℝ 1 H) {g : E (m + 1) → ℝ} (hg : Continuous g) :
    Tendsto
      (fun δ : ℝ => (1 / δ) * ∫ x in c.openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ), g x ∂volume)
      (𝓝[>] 0)
      (𝓝 (∫ y in Metric.ball c.y₀ c.ρ,
        g (c.graph y) / |(gradient H (c.graph y)).ofLp c.i| ∂volume)) := by
  let F : E m × ℝ → ℝ := fun p =>
    g (c.e.symm ((splitCLE c.i).symm p)) / |(gradient H (c.e.symm ((splitCLE c.i).symm p))).ofLp c.i|
  let K : Set (E m × ℝ) := Metric.closedBall c.y₀ c.ρ ×ˢ Icc E₀ (E₀ + c.r)
  have hK_sub : K ⊆ Metric.closedBall c.y₀ c.ρ ×ˢ Icc (E₀ - c.r) (E₀ + c.r) :=
    Set.prod_mono Subset.rfl (fun t ht => ⟨by linarith [ht.1, c.hr], ht.2⟩)
  have hK_comp : IsCompact K := (isCompact_closedBall c.y₀ c.ρ).prod isCompact_Icc
  have hF_cont : ContinuousOn F K := by
    have hmap : ContinuousOn (fun p => c.e.symm ((splitCLE c.i).symm p)) K :=
      c.e.continuousOn_invFun.comp (splitCLE c.i).symm.continuous.continuousOn
        (fun p hp => c.h_box ⟨p, hK_sub hp, rfl⟩)
    refine (hg.comp_continuousOn hmap).div ?_ ?_
    · exact ((continuous_abs.comp ((EuclideanSpace.proj c.i).continuous.comp
        (continuous_gradient_of_contDiff hH))).comp_continuousOn hmap)
    · intro p hp
      exact abs_ne_zero.mpr (c.h_grad p (hK_sub hp))
  have hF_int_K : IntegrableOn F K volume := hF_cont.integrableOn_compact hK_comp
  have h_eq : ∀ δ : ℝ, 0 < δ → δ < c.r →
      ∫ x in c.openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ), g x ∂volume =
        ∫ y in Metric.ball c.y₀ c.ρ, ∫ t in Icc E₀ (E₀ + δ), F (y, t) ∂volume ∂volume := by
    intro δ hδ0 hδr
    let S : Set (E (m + 1)) := c.openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ)
    have hSm : MeasurableSet S :=
      c.isOpen_openSet.measurableSet.inter (isClosed_Icc.preimage hH.continuous).measurableSet
    have hSsub : S ⊆ c.e.source := Set.inter_subset_left.trans c.openSet_subset_source
    let h : E (m + 1) → ℝ := fun z => g (c.e.symm z) / |(gradient H (c.e.symm z)).ofLp c.i|
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hSm
      (f := c.e) (f' := fun x => fderiv ℝ (straighten c.i H) x)
      (fun x _ => by
        rw [c.he_coe]
        exact ((contDiff_straighten c.i hH).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (c.e.injOn.mono hSsub) h
    have h_lhs_eq : ∫ x in S, |(fderiv ℝ (straighten c.i H) x).det| • h (c.e x) ∂volume =
        ∫ x in S, g x ∂volume := by
      refine setIntegral_congr_fun hSm fun x hx => ?_
      have hxs : x ∈ c.e.source := hSsub hx
      have hleft : c.e.symm (c.e x) = x := c.e.left_inv hxs
      have hgrad_ne : (gradient H x).ofLp c.i ≠ 0 := c.grad_ne_zero_on_openSet hx.1
      rw [det_fderiv_straighten c.i (hH.differentiable one_ne_zero x)]
      simp only [h, hleft, smul_eq_mul]
      exact mul_div_cancel₀ (g x) (abs_ne_zero.mpr hgrad_ne)
    rw [← h_lhs_eq, ← hcov, c.image_openSet_inter_shell hδ0.le hδr]
    rw [(measurePreserving_splitCLE_symm c.i).setIntegral_image_emb
      (splitCLE c.i).symm.toHomeomorph.measurableEmbedding h]
    have hsubK : Metric.ball c.y₀ c.ρ ×ˢ Icc E₀ (E₀ + δ) ⊆ K :=
      Set.prod_mono Metric.ball_subset_closedBall (Icc_subset_Icc_right (by linarith))
    have hF_int : IntegrableOn F (Metric.ball c.y₀ c.ρ ×ˢ Icc E₀ (E₀ + δ)) (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using hF_int_K.mono_set hsubK
    simpa [F, Measure.volume_eq_prod] using setIntegral_prod F hF_int
  have hUC : UniformContinuousOn F K := hK_comp.uniformContinuousOn_of_continuous hF_cont
  have hB_fin : volume (Metric.ball c.y₀ c.ρ) < ⊤ := measure_ball_lt_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V : ℝ := (volume (Metric.ball c.y₀ c.ρ)).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let ε' : ℝ := ε / (V + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hUC ε' hε'
  filter_upwards [Ioo_mem_nhdsGT (lt_min c.hr hη)] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδr : δ < c.r := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδη : δ < η := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  rw [Real.dist_eq, h_eq δ hδ0 hδr]
  have hF0_int : IntegrableOn (fun y => F (y, E₀)) (Metric.ball c.y₀ c.ρ) volume := by
    have hcont0 : ContinuousOn (fun y => F (y, E₀)) (Metric.closedBall c.y₀ c.ρ) :=
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => ⟨hy, ⟨le_rfl, by linarith [c.hr]⟩⟩)
    exact (hcont0.integrableOn_compact (isCompact_closedBall c.y₀ c.ρ)).mono_set
      Metric.ball_subset_closedBall
  have h_sub_K : Metric.ball c.y₀ c.ρ ×ˢ Icc E₀ (E₀ + δ) ⊆ K :=
    Set.prod_mono Metric.ball_subset_closedBall (Icc_subset_Icc_right (by linarith))
  have hF_int : IntegrableOn F (Metric.ball c.y₀ c.ρ ×ˢ Icc E₀ (E₀ + δ)) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hF_int_K.mono_set h_sub_K
  have h_inner_int : IntegrableOn (fun y => ∫ t in Icc E₀ (E₀ + δ), F (y, t) ∂volume)
      (Metric.ball c.y₀ c.ρ) volume := by
    have hF_int' : Integrable F
        ((volume.restrict (Metric.ball c.y₀ c.ρ)).prod (volume.restrict (Icc E₀ (E₀ + δ)))) := by
      simpa [IntegrableOn, Measure.prod_restrict] using hF_int
    exact hF_int'.integral_prod_left
  have h_const_t : ∀ y ∈ Metric.ball c.y₀ c.ρ,
      (1 / δ) * (∫ t in Icc E₀ (E₀ + δ), F (y, E₀) ∂volume) = F (y, E₀) := by
    intro y _
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    field_simp
    ring
  have h_diff_eq :
      (1 / δ) * (∫ y in Metric.ball c.y₀ c.ρ, ∫ t in Icc E₀ (E₀ + δ), F (y, t) ∂volume ∂volume) -
        ∫ y in Metric.ball c.y₀ c.ρ, F (y, E₀) ∂volume =
      ∫ y in Metric.ball c.y₀ c.ρ,
        ((1 / δ) * ∫ t in Icc E₀ (E₀ + δ), (F (y, t) - F (y, E₀)) ∂volume) ∂volume := by
    rw [← integral_const_mul, ← integral_sub (h_inner_int.const_mul (1 / δ)) hF0_int]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
    have hFt_cont : ContinuousOn (fun t => F (y, t)) (Icc E₀ (E₀ + δ)) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => h_sub_K ⟨hy, ht⟩)
    have hFt_int : IntegrableOn (fun t => F (y, t)) (Icc E₀ (E₀ + δ)) volume :=
      hFt_cont.integrableOn_compact isCompact_Icc
    have hFc_int : IntegrableOn (fun _ : ℝ => F (y, E₀)) (Icc E₀ (E₀ + δ)) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    rw [integral_sub hFt_int hFc_int, mul_sub, h_const_t y hy]
  have h_goal_eq : (∫ y in Metric.ball c.y₀ c.ρ,
      g (c.graph y) / |(gradient H (c.graph y)).ofLp c.i| ∂volume) =
      ∫ y in Metric.ball c.y₀ c.ρ, F (y, E₀) ∂volume := rfl
  rw [h_goal_eq, h_diff_eq]
  have h_bound : ‖∫ y in Metric.ball c.y₀ c.ρ,
      ((1 / δ) * ∫ t in Icc E₀ (E₀ + δ), (F (y, t) - F (y, E₀)) ∂volume) ∂volume‖ ≤ ε' * V := by
    refine (norm_setIntegral_le_of_norm_le_const_ae' (C := ε') hB_fin ?_).trans (by simp [V, Measure.real])
    filter_upwards with y hy
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    have h_inner_bd : ‖∫ t in Icc E₀ (E₀ + δ), (F (y, t) - F (y, E₀)) ∂volume‖ ≤ ε' * δ := by
      have hIcc_fin : volume (Icc E₀ (E₀ + δ)) < ⊤ := by simp [Real.volume_Icc]
      refine (norm_setIntegral_le_of_norm_le_const_ae' (C := ε') hIcc_fin ?_).trans ?_
      · filter_upwards with t ht
        have hdist : dist (y, t) (y, E₀) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
            abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.2]
        have hlt := hη_uc (y, t) (h_sub_K ⟨hy, ht⟩) (y, E₀)
          ⟨Metric.ball_subset_closedBall hy, ⟨le_rfl, by linarith [c.hr]⟩⟩ hdist
        simpa [Real.dist_eq] using hlt.le
      · rw [Real.volume_real_Icc_of_le (by linarith)]
        exact le_of_eq (by ring)
    calc (1 / δ) * ‖∫ t in Icc E₀ (E₀ + δ), (F (y, t) - F (y, E₀)) ∂volume‖
        ≤ (1 / δ) * (ε' * δ) := mul_le_mul_of_nonneg_left h_inner_bd (by positivity)
      _ = ε' := by field_simp [hδ0.ne']
  calc |∫ y in Metric.ball c.y₀ c.ρ,
          ((1 / δ) * ∫ t in Icc E₀ (E₀ + δ), (F (y, t) - F (y, E₀)) ∂volume) ∂volume|
      ≤ ε' * V := by simpa [Real.norm_eq_abs] using h_bound
    _ < ε := by
      simp only [ε']
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith

end LocalChart

lemma exists_localChart {m : ℕ} {H : E (m + 1) → ℝ} (hH : ContDiff ℝ 1 H) {E₀ : ℝ}
    {x₀ : E (m + 1)} (hxH : H x₀ = E₀) (hgrad : gradient H x₀ ≠ 0) :
    ∃ c : LocalChart H E₀, x₀ ∈ c.innerSet := by
  have hex_i : ∃ i : Fin (m + 1), (gradient H x₀).ofLp i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hgrad
    ext k
    exact h k
  obtain ⟨i, hi⟩ := hex_i
  have hS : ContDiff ℝ 1 (straighten i H) := contDiff_straighten i hH
  have hdet : (fderiv ℝ (straighten i H) x₀).det ≠ 0 := by
    rw [det_fderiv_straighten i (hH.differentiable one_ne_zero x₀)]
    exact hi
  let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  let L₀_lin : E (m + 1) ≃ₗ[ℝ] E (m + 1) :=
    LinearEquiv.ofIsUnitDet (v := b) (v' := b) (f := (fderiv ℝ (straighten i H) x₀).toLinearMap)
      (by rw [LinearMap.det_toMatrix b]; exact isUnit_iff_ne_zero.mpr hdet)
  let L₀ : E (m + 1) ≃L[ℝ] E (m + 1) := L₀_lin.toContinuousLinearEquiv
  have hL₀_coe : (L₀ : E (m + 1) →L[ℝ] E (m + 1)) = fderiv ℝ (straighten i H) x₀ := by
    ext v : 1
    change (L₀_lin : E (m + 1) →ₗ[ℝ] E (m + 1)) v = (fderiv ℝ (straighten i H) x₀).toLinearMap v
    rw [LinearEquiv.coe_ofIsUnitDet]
  have hfderiv : HasFDerivAt (straighten i H) (L₀ : E (m + 1) →L[ℝ] E (m + 1)) x₀ := by
    rw [hL₀_coe]
    exact (hS.differentiable one_ne_zero x₀).hasFDerivAt
  let e : OpenPartialHomeomorph (E (m + 1)) (E (m + 1)) :=
    hS.contDiffAt.toOpenPartialHomeomorph (straighten i H) hfderiv one_ne_zero
  have he_coe : (e : E (m + 1) → E (m + 1)) = straighten i H := rfl
  have hx₀_src : x₀ ∈ e.source :=
    hS.contDiffAt.mem_toOpenPartialHomeomorph_source hfderiv one_ne_zero
  have hz₀_tgt : straighten i H x₀ ∈ e.target :=
    hS.contDiffAt.image_mem_toOpenPartialHomeomorph_target hfderiv one_ne_zero
  let Wz : Set (E (m + 1)) := e.target ∩ {z | (gradient H (e.symm z)).ofLp i ≠ 0}
  have hWz_open : IsOpen Wz := by
    have hcont : ContinuousOn (fun z => (gradient H (e.symm z)).ofLp i) e.target :=
      ((EuclideanSpace.proj i).continuous.comp (continuous_gradient_of_contDiff hH)).comp_continuousOn
        e.continuousOn_invFun
    exact hcont.isOpen_inter_preimage e.open_target isOpen_ne
  have hz₀_Wz : straighten i H x₀ ∈ Wz := by
    refine ⟨hz₀_tgt, ?_⟩
    have hleft : e.symm (straighten i H x₀) = x₀ := by
      simpa [he_coe] using e.left_inv hx₀_src
    simpa [hleft] using hi
  let y₀ : E m := removeVec i x₀
  have hsplit_z₀ : (splitCLE i).symm (y₀, E₀) = straighten i H x₀ := by
    rw [straighten_eq_insertVec, hxH, splitCLE_symm_apply]
  have hW_nhds : (splitCLE i).symm ⁻¹' Wz ∈ 𝓝 (y₀, E₀) := by
    refine (hWz_open.preimage (splitCLE i).symm.continuous).mem_nhds ?_
    simpa [hsplit_z₀] using hz₀_Wz
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp hW_nhds
  let ρ : ℝ := η / 2
  have hρ : 0 < ρ := half_pos hη
  have hρη : ρ < η := half_lt_self hη
  have hbox_sub : Metric.closedBall y₀ ρ ×ˢ Icc (E₀ - ρ) (E₀ + ρ) ⊆ (splitCLE i).symm ⁻¹' Wz := by
    intro p hp
    apply hη_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    dsimp only
    refine ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hp.1) hρη, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hp.2.1, hp.2.2, hρη]
  have h_symm_c1 : ∀ p ∈ Metric.closedBall y₀ ρ ×ˢ Icc (E₀ - ρ) (E₀ + ρ),
      ContDiffAt ℝ 1 e.symm ((splitCLE i).symm p) := by
    intro p hp
    have hmem : (splitCLE i).symm p ∈ Wz := hbox_sub hp
    let x := e.symm ((splitCLE i).symm p)
    have hdetx : (fderiv ℝ (straighten i H) x).det ≠ 0 := by
      rw [det_fderiv_straighten i (hH.differentiable one_ne_zero x)]
      exact hmem.2
    let Lx_lin : E (m + 1) ≃ₗ[ℝ] E (m + 1) :=
      LinearEquiv.ofIsUnitDet (v := b) (v' := b) (f := (fderiv ℝ (straighten i H) x).toLinearMap)
        (by rw [LinearMap.det_toMatrix b]; exact isUnit_iff_ne_zero.mpr hdetx)
    let Lx : E (m + 1) ≃L[ℝ] E (m + 1) := Lx_lin.toContinuousLinearEquiv
    have hLx_coe : (Lx : E (m + 1) →L[ℝ] E (m + 1)) = fderiv ℝ (straighten i H) x := by
      ext v : 1
      change (Lx_lin : E (m + 1) →ₗ[ℝ] E (m + 1)) v = (fderiv ℝ (straighten i H) x).toLinearMap v
      rw [LinearEquiv.coe_ofIsUnitDet]
    have hfx : HasFDerivAt e (Lx : E (m + 1) →L[ℝ] E (m + 1)) x := by
      rw [he_coe, hLx_coe]
      exact (hS.differentiable one_ne_zero x).hasFDerivAt
    exact e.contDiffAt_symm hmem.1 hfx (by rw [he_coe]; exact hS.contDiffAt)
  refine ⟨⟨i, e, he_coe, y₀, ρ, ρ, hρ, hρ, ?_, ?_, h_symm_c1⟩, ?_⟩
  · rintro z ⟨p, hp, rfl⟩
    exact (hbox_sub hp).1
  · intro p hp
    exact (hbox_sub hp).2
  · refine ⟨straighten i H x₀, ⟨(y₀, E₀), ⟨Metric.mem_ball_self (half_pos hρ),
      ⟨by linarith [hρ], by linarith [hρ]⟩⟩, hsplit_z₀⟩, ?_⟩
    simpa [he_coe] using e.left_inv hx₀_src

/-! Part 3: Area formula for C^1 graph charts and Euclidean Hausdorff measure -/

lemma euclideanHausdorffMeasure_image_le_of_lipschitzOnWith {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : NNReal} {f : X → Y} {s : Set X} (hf : LipschitzOnWith K f s) (d : ℕ) :
    (μHE[d] : Measure Y) (f '' s) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure X) s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  rw [mul_left_comm]
  gcongr
  simpa only [ENNReal.rpow_natCast] using hf.hausdorffMeasure_image_le (Nat.cast_nonneg d)

namespace LocalChart

variable {m : ℕ} {H : E (m + 1) → ℝ} {E₀ : ℝ} (c : LocalChart H E₀)

lemma contDiffAt_graph {y : E m} (hy : y ∈ Metric.closedBall c.y₀ c.ρ) :
    ContDiffAt ℝ 1 c.graph y := by
  have hp : (y, E₀) ∈ Metric.closedBall c.y₀ c.ρ ×ˢ Icc (E₀ - c.r) (E₀ + c.r) :=
    ⟨hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩
  have h1 : ContDiffAt ℝ 1 (fun u : E m => (splitCLE c.i).symm (u, E₀)) y :=
    ((splitCLE c.i).symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  exact (c.h_symm_c1 (y, E₀) hp).comp y h1

lemma fderiv_graph_eq_graphMap (hH : ContDiff ℝ 1 H) {y : E m} (hy : y ∈ Metric.ball c.y₀ c.ρ) :
    (fderiv ℝ c.graph y).toLinearMap =
      graphMap c.i
        (-((gradient H (c.graph y)).ofLp c.i)⁻¹ • removeVec c.i (gradient H (c.graph y))) := by
  have hgc : ContDiffAt ℝ 1 c.graph y := c.contDiffAt_graph (Metric.ball_subset_closedBall hy)
  have hgd : DifferentiableAt ℝ c.graph y := hgc.differentiableAt one_ne_zero
  have hrem_ev : (removeCLM c.i ∘ c.graph) =ᶠ[𝓝 y] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with u hu
    exact c.removeVec_graph (Metric.ball_subset_closedBall hu)
  have hH_ev : (H ∘ c.graph) =ᶠ[𝓝 y] fun _ => E₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with u hu
    exact c.H_graph (Metric.ball_subset_closedBall hu)
  have hd_rem : (removeCLM c.i).comp (fderiv ℝ c.graph y) = ContinuousLinearMap.id ℝ (E m) := by
    have h1 : HasFDerivAt (removeCLM c.i ∘ c.graph) ((removeCLM c.i).comp (fderiv ℝ c.graph y)) y :=
      (removeCLM c.i).hasFDerivAt.comp y hgd.hasFDerivAt
    have h2 : HasFDerivAt (removeCLM c.i ∘ c.graph) (ContinuousLinearMap.id ℝ (E m)) y :=
      (hasFDerivAt_id y).congr_of_eventuallyEq hrem_ev
    exact h1.unique h2
  have hd_H : (fderiv ℝ H (c.graph y)).comp (fderiv ℝ c.graph y) = 0 := by
    have h1 : HasFDerivAt (H ∘ c.graph) ((fderiv ℝ H (c.graph y)).comp (fderiv ℝ c.graph y)) y :=
      (hH.differentiable one_ne_zero (c.graph y)).hasFDerivAt.comp y hgd.hasFDerivAt
    have h2 : HasFDerivAt (H ∘ c.graph) (0 : E m →L[ℝ] ℝ) y :=
      (hasFDerivAt_const E₀ y).congr_of_eventuallyEq hH_ev
    exact h1.unique h2
  have hgi : (gradient H (c.graph y)).ofLp c.i ≠ 0 :=
    c.h_grad (y, E₀) ⟨Metric.ball_subset_closedBall hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩
  ext v : 1
  have hrem_v : removeVec c.i (fderiv ℝ c.graph y v) = v := by
    have := congrArg (fun L => L v) hd_rem
    simpa [removeCLM_apply] using this
  have hH_v : inner ℝ (gradient H (c.graph y)) (fderiv ℝ c.graph y v) = 0 := by
    have := congrArg (fun L => L v) hd_H
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at this
    rwa [← toDual_gradient (f := H) (x := c.graph y), InnerProductSpace.toDual_apply_apply] at this
  have hinner_split :
      inner ℝ (removeVec c.i (gradient H (c.graph y))) v +
        (gradient H (c.graph y)).ofLp c.i * (fderiv ℝ c.graph y v).ofLp c.i = 0 := by
    have h1 := inner_insertVec c.i (removeVec c.i (gradient H (c.graph y)))
      (removeVec c.i (fderiv ℝ c.graph y v))
      ((gradient H (c.graph y)).ofLp c.i) ((fderiv ℝ c.graph y v).ofLp c.i)
    rw [insertVec_removeVec, insertVec_removeVec, hrem_v] at h1
    linarith [h1, hH_v]
  have hcoord : (fderiv ℝ c.graph y v).ofLp c.i =
      inner ℝ (-((gradient H (c.graph y)).ofLp c.i)⁻¹ • removeVec c.i (gradient H (c.graph y))) v := by
    rw [inner_smul_left]
    simp only [conj_trivial, neg_mul]
    field_simp [hgi]
    linarith [hinner_split]
  calc (fderiv ℝ c.graph y) v
      = insertVec c.i (removeVec c.i (fderiv ℝ c.graph y v)) ((fderiv ℝ c.graph y v).ofLp c.i) :=
        (insertVec_removeVec c.i _).symm
    _ = insertVec c.i v
          (inner ℝ (-((gradient H (c.graph y)).ofLp c.i)⁻¹ • removeVec c.i (gradient H (c.graph y))) v) := by
        rw [hrem_v, hcoord]
    _ = graphMap c.i
          (-((gradient H (c.graph y)).ofLp c.i)⁻¹ • removeVec c.i (gradient H (c.graph y))) v := rfl

lemma normDet_fderiv_graph (hH : ContDiff ℝ 1 H) {y : E m} (hy : y ∈ Metric.ball c.y₀ c.ρ) :
    (fderiv ℝ c.graph y).toLinearMap.normDet =
      ‖gradient H (c.graph y)‖ / |(gradient H (c.graph y)).ofLp c.i| := by
  rw [c.fderiv_graph_eq_graphMap hH hy, normDet_graphMap]
  set g := gradient H (c.graph y)
  have hgi : g.ofLp c.i ≠ 0 :=
    c.h_grad (y, E₀) ⟨Metric.ball_subset_closedBall hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩
  have hsq : 1 + ‖-(g.ofLp c.i)⁻¹ • removeVec c.i g‖ ^ 2 = (‖g‖ / |g.ofLp c.i|) ^ 2 := by
    rw [norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, div_pow, sq_abs]
    rw [norm_sq_eq_removeVec_add_sq c.i g]
    field_simp [hgi]
    ring
  rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg g) (abs_nonneg _))]

lemma euclideanHausdorffMeasure_graph_image (hH : ContDiff ℝ 1 H)
    {A : Set (E m)} (hA : A ⊆ Metric.ball c.y₀ c.ρ) (hAm : MeasurableSet A) :
    (μHE[m] : Measure (E (m + 1))) (c.graph '' A) =
      ∫⁻ y in A, ENNReal.ofReal (‖gradient H (c.graph y)‖ / |(gradient H (c.graph y)).ofLp c.i|) ∂volume := by
  let J : E m → ℝ := fun y => ‖gradient H (c.graph y)‖ / |(gradient H (c.graph y)).ofLp c.i|
  let I : ℝ≥0∞ := ∫⁻ y in A, ENNReal.ofReal (J y) ∂volume
  have hB_comp : IsCompact (Metric.closedBall c.y₀ c.ρ) := isCompact_closedBall c.y₀ c.ρ
  have hgraph_cont : ContinuousOn c.graph (Metric.closedBall c.y₀ c.ρ) :=
    fun y hy => (c.contDiffAt_graph hy).continuousAt.continuousWithinAt
  have hJ_cont : ContinuousOn J (Metric.closedBall c.y₀ c.ρ) := by
    refine (continuous_norm.comp (continuous_gradient_of_contDiff hH)).comp_continuousOn hgraph_cont |>.div ?_ ?_
    · exact (continuous_abs.comp ((EuclideanSpace.proj c.i).continuous.comp
        (continuous_gradient_of_contDiff hH))).comp_continuousOn hgraph_cont
    · intro y hy
      exact abs_ne_zero.mpr (c.h_grad (y, E₀) ⟨hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩)
  have hJ_ge_one : ∀ y ∈ Metric.closedBall c.y₀ c.ρ, 1 ≤ J y := by
    intro y hy
    have hgi : 0 < |(gradient H (c.graph y)).ofLp c.i| :=
      abs_pos.mpr (c.h_grad (y, E₀) ⟨hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩)
    rw [one_le_div hgi]
    exact abs_coord_le_norm c.i _
  have hI_lt_top : I < ⊤ := by
    obtain ⟨M, hM⟩ := hB_comp.exists_bound_of_continuousOn hJ_cont
    calc I ≤ ∫⁻ _ in A, ENNReal.ofReal M ∂volume := by
          refine setLIntegral_mono' hAm fun y hy => ENNReal.ofReal_le_ofReal ?_
          exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y (Metric.ball_subset_closedBall (hA hy)))
      _ = ENNReal.ofReal M * volume A := setLIntegral_const A _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_of_le_of_lt (measure_mono hA) measure_ball_lt_top)
  have h_fderiv_cont : ContinuousOn (fderiv ℝ c.graph) (Metric.closedBall c.y₀ c.ρ) := by
    intro y hy
    exact ((c.contDiffAt_graph hy).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ENNReal.ofReal ((1 - ε) ^ (m + 1)) * I ≤ (μHE[m] : Measure (E (m + 1))) (c.graph '' A) ∧
      (μHE[m] : Measure (E (m + 1))) (c.graph '' A) ≤ ENNReal.ofReal ((1 + ε) ^ (m + 1)) * I := by
    intro ε hε0 hεhalf
    have hUC_D := hB_comp.uniformContinuousOn_of_continuous h_fderiv_cont
    have hUC_J := hB_comp.uniformContinuousOn_of_continuous hJ_cont
    obtain ⟨η₁, hη₁, hUC₁⟩ := Metric.uniformContinuousOn_iff.mp hUC_D ε hε0
    obtain ⟨η₂, hη₂, hUC₂⟩ := Metric.uniformContinuousOn_iff.mp hUC_J ε hε0
    let η : ℝ := min η₁ η₂
    have hη : 0 < η := lt_min hη₁ hη₂
    have hcover : Metric.closedBall c.y₀ c.ρ ⊆ ⋃ y ∈ Metric.closedBall c.y₀ c.ρ, Metric.ball y (η / 2) :=
      fun y hy => mem_biUnion hy (Metric.mem_ball_self (half_pos hη))
    obtain ⟨s, _hs_sub, hs_fin, hs_cov⟩ := hB_comp.elim_finite_subcover_image
      (fun y _ => Metric.isOpen_ball) hcover
    let sFin : Finset (E m) := hs_fin.toFinset
    let k := sFin.card
    let eFin : Fin k ≃ sFin := (Fintype.equivFinOfCardEq (Fintype.card_coe sFin)).symm
    let centers : Fin k → E m := fun j => (eFin j).1
    have hcov_fin : Metric.closedBall c.y₀ c.ρ ⊆ ⋃ j : Fin k, Metric.ball (centers j) (η / 2) := by
      intro y hy
      rcases mem_iUnion₂.mp (hs_cov hy) with ⟨z, hz, hyz⟩
      have hz' : z ∈ sFin := hs_fin.mem_toFinset.mpr hz
      exact mem_iUnion.mpr ⟨eFin.symm ⟨z, hz'⟩, by simpa [centers] using hyz⟩
    let P : Fin k → Set (E m) := fun j =>
      (A ∩ Metric.ball (centers j) (η / 2)) \ ⋃ (l : Fin k) (_ : l < j), Metric.ball (centers l) (η / 2)
    have hP_meas : ∀ j : Fin k, MeasurableSet (P j) := fun j =>
      (hAm.inter Metric.isOpen_ball.measurableSet).diff
        (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet)
    have hP_sub_A : ∀ j : Fin k, P j ⊆ A := fun j => sdiff_subset.trans inter_subset_left
    have hP_sub_ball : ∀ j : Fin k, P j ⊆ Metric.ball (centers j) (η / 2) :=
      fun j => sdiff_subset.trans inter_subset_right
    have hP_disj : Pairwise (Function.onFun Disjoint P) := by
      intro j₁ j₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hy₂.2 (mem_iUnion₂.mpr ⟨j₁, hlt, hy₁.1.2⟩)
      · exact hy₁.2 (mem_iUnion₂.mpr ⟨j₂, hgt, hy₂.1.2⟩)
    have hP_union : (⋃ j : Fin k, P j) = A := by
      ext y
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, hy⟩
        exact hP_sub_A j hy
      · intro hy
        have hmem : ∃ j : Fin k, y ∈ Metric.ball (centers j) (η / 2) :=
          mem_iUnion.mp (hcov_fin (Metric.ball_subset_closedBall (hA hy)))
        classical
        let j₀ : Fin k := Fin.find (fun j : Fin k => y ∈ Metric.ball (centers j) (η / 2)) hmem
        have hj₀ : y ∈ Metric.ball (centers j₀) (η / 2) := Fin.find_spec hmem
        refine mem_iUnion.mpr ⟨j₀, ⟨⟨hy, hj₀⟩, ?_⟩⟩
        intro hprev
        rcases mem_iUnion₂.mp hprev with ⟨l, hlt, hyl⟩
        exact Fin.find_min hmem hlt hyl
    have hP_piece : ∀ j : Fin k,
        ENNReal.ofReal ((1 - ε) ^ (m + 1)) * (∫⁻ y in P j, ENNReal.ofReal (J y) ∂volume) ≤
          (μHE[m] : Measure (E (m + 1))) (c.graph '' P j) ∧
        (μHE[m] : Measure (E (m + 1))) (c.graph '' P j) ≤
          ENNReal.ofReal ((1 + ε) ^ (m + 1)) * (∫⁻ y in P j, ENNReal.ofReal (J y) ∂volume) := by
      intro j
      by_cases hPj_emp : (P j).Nonempty
      · obtain ⟨y_ref, hy_ref⟩ := hPj_emp
        have hy_ref_ball : y_ref ∈ Metric.ball c.y₀ c.ρ := hA (hP_sub_A j hy_ref)
        let L : E m →L[ℝ] E (m + 1) := fderiv ℝ c.graph y_ref
        let Cj : Set (E m) := Metric.ball (centers j) (η / 2) ∩ Metric.ball c.y₀ c.ρ
        have hCj_conv : Convex ℝ Cj := (convex_ball _ _).inter (convex_ball _ _)
        have hPj_sub_Cj : P j ⊆ Cj := fun y hy => ⟨hP_sub_ball j hy, hA (hP_sub_A j hy)⟩
        have hL_rem : ∀ v : E m, removeVec c.i (L v) = v := by
          intro v
          have hgm := c.fderiv_graph_eq_graphMap hH hy_ref_ball
          have hv : L v = graphMap c.i _ v := congrArg (fun M => M v) hgm
          rw [hv]
          exact removeVec_insertVec c.i v _
        have h_lip_err : ∀ y₁ ∈ P j, ∀ y₂ ∈ P j,
            ‖(c.graph y₁ - c.graph y₂) - L (y₁ - y₂)‖ ≤ ε * ‖y₁ - y₂‖ := by
          intro y₁ hy₁ y₂ hy₂
          have hdiff : ∀ z ∈ Cj, HasFDerivWithinAt (fun u => c.graph u - L u)
              (fderiv ℝ c.graph z - L) Cj z := by
            intro z hz
            have hzd := (c.contDiffAt_graph (Metric.ball_subset_closedBall hz.2)).differentiableAt one_ne_zero
            exact (hzd.hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
          have hbd : ∀ z ∈ Cj, ‖fderiv ℝ c.graph z - L‖ ≤ ε := by
            intro z hz
            have hd_zy : dist z y_ref < η := by
              calc dist z y_ref ≤ dist z (centers j) + dist (centers j) y_ref := dist_triangle _ _ _
                _ = dist z (centers j) + dist y_ref (centers j) := by rw [dist_comm (centers j)]
                _ < η / 2 + η / 2 := add_lt_add (Metric.mem_ball.mp hz.1) (Metric.mem_ball.mp (hP_sub_ball j hy_ref))
                _ = η := add_halves η
            have hlt := hUC₁ z (Metric.ball_subset_closedBall hz.2) y_ref
              (Metric.ball_subset_closedBall hy_ref_ball) (lt_of_lt_of_le hd_zy (min_le_left _ _))
            simpa [dist_eq_norm] using hlt.le
          have hmvt := hCj_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd
            (hPj_sub_Cj hy₂) (hPj_sub_Cj hy₁)
          have heq : (c.graph y₁ - c.graph y₂) - L (y₁ - y₂) =
              (c.graph y₁ - L y₁) - (c.graph y₂ - L y₂) := by
            rw [map_sub]; abel
          rw [heq]
          exact hmvt
        have h_norm_v_le_L : ∀ v : E m, ‖v‖ ≤ ‖L v‖ := by
          intro v
          simpa [hL_rem v] using norm_removeVec_le c.i (L v)
        let K_up : NNReal := ⟨1 + ε, by linarith⟩
        let K_dn : NNReal := ⟨(1 - ε)⁻¹, inv_nonneg.mpr (by linarith)⟩
        have hKup : (K_up : ℝ) = 1 + ε := rfl
        have hKdn : (K_dn : ℝ) = (1 - ε)⁻¹ := rfl
        have h_up_lip : LipschitzOnWith K_up (fun x => c.graph (removeVec c.i x)) (L '' P j) := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
          simp only [hKup, hL_rem, dist_eq_norm]
          have h1 := h_lip_err y₁ hy₁ y₂ hy₂
          have htri : ‖c.graph y₁ - c.graph y₂‖ ≤
              ‖L (y₁ - y₂)‖ + ‖(c.graph y₁ - c.graph y₂) - L (y₁ - y₂)‖ := by
            have heq : c.graph y₁ - c.graph y₂ =
                L (y₁ - y₂) + ((c.graph y₁ - c.graph y₂) - L (y₁ - y₂)) := by abel
            conv_lhs => rw [heq]
            exact norm_add_le _ _
          have h3 : ‖y₁ - y₂‖ ≤ ‖L (y₁ - y₂)‖ := h_norm_v_le_L (y₁ - y₂)
          rw [← map_sub L y₁ y₂]
          nlinarith
        have h_dn_lip : LipschitzOnWith K_dn (fun x => L (removeVec c.i x)) (c.graph '' P j) := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
          have hy₁B := Metric.ball_subset_closedBall (hA (hP_sub_A j hy₁))
          have hy₂B := Metric.ball_subset_closedBall (hA (hP_sub_A j hy₂))
          simp only [hKdn, c.removeVec_graph hy₁B, c.removeVec_graph hy₂B, dist_eq_norm]
          have h1 := h_lip_err y₁ hy₁ y₂ hy₂
          have h3 : ‖y₁ - y₂‖ ≤ ‖L (y₁ - y₂)‖ := h_norm_v_le_L (y₁ - y₂)
          have htri : ‖L (y₁ - y₂)‖ ≤
              ‖c.graph y₁ - c.graph y₂‖ + ‖(c.graph y₁ - c.graph y₂) - L (y₁ - y₂)‖ := by
            have heq : L (y₁ - y₂) =
                (c.graph y₁ - c.graph y₂) + (L (y₁ - y₂) - (c.graph y₁ - c.graph y₂)) := by abel
            have hrev : ‖L (y₁ - y₂) - (c.graph y₁ - c.graph y₂)‖ =
                ‖(c.graph y₁ - c.graph y₂) - L (y₁ - y₂)‖ := by
              rw [← norm_neg, neg_sub]
            calc ‖L (y₁ - y₂)‖
                = ‖(c.graph y₁ - c.graph y₂) + (L (y₁ - y₂) - (c.graph y₁ - c.graph y₂))‖ := by rw [← heq]
              _ ≤ ‖c.graph y₁ - c.graph y₂‖ + ‖L (y₁ - y₂) - (c.graph y₁ - c.graph y₂)‖ := norm_add_le _ _
              _ = ‖c.graph y₁ - c.graph y₂‖ + ‖(c.graph y₁ - c.graph y₂) - L (y₁ - y₂)‖ := by rw [hrev]
          rw [← map_sub L y₁ y₂, inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < 1 - ε)]
          nlinarith
        have h_img1 : (fun x => c.graph (removeVec c.i x)) '' (L '' P j) = c.graph '' P j := by
          ext x
          simp only [mem_image, exists_exists_and_eq_and, hL_rem]
        have h_img2 : (fun x => L (removeVec c.i x)) '' (c.graph '' P j) = L '' P j := by
          ext x
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            refine ⟨y, hy, ?_⟩
            dsimp only
            rw [c.removeVec_graph (Metric.ball_subset_closedBall (hA (hP_sub_A j hy)))]
          · rintro ⟨y, hy, rfl⟩
            refine ⟨c.graph y, ⟨y, hy, rfl⟩, ?_⟩
            dsimp only
            rw [c.removeVec_graph (Metric.ball_subset_closedBall (hA (hP_sub_A j hy)))]
        have h_L_meas : (μHE[m] : Measure (E (m + 1))) (L '' P j) =
            ENNReal.ofReal (J y_ref) * volume (P j) := by
          have hfin : Module.finrank ℝ (E m) = m := finrank_euclideanSpace_fin
          have h := LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume L.toLinearMap (P j)
          rw [hfin, c.normDet_fderiv_graph hH hy_ref_ball] at h
          exact h
        have h_J_cmp : ∀ y ∈ P j, (1 - ε) * J y ≤ J y_ref ∧ J y_ref ≤ (1 + ε) * J y := by
          intro y hy
          have hd_yy : dist y y_ref < η := by
            calc dist y y_ref ≤ dist y (centers j) + dist (centers j) y_ref := dist_triangle _ _ _
              _ = dist y (centers j) + dist y_ref (centers j) := by rw [dist_comm (centers j)]
              _ < η / 2 + η / 2 := add_lt_add (Metric.mem_ball.mp (hP_sub_ball j hy)) (Metric.mem_ball.mp (hP_sub_ball j hy_ref))
              _ = η := add_halves η
          have hlt := hUC₂ y (Metric.ball_subset_closedBall (hA (hP_sub_A j hy))) y_ref
            (Metric.ball_subset_closedBall hy_ref_ball) (lt_of_lt_of_le hd_yy (min_le_right _ _))
          rw [Real.dist_eq, abs_lt] at hlt
          have h1le : 1 ≤ J y := hJ_ge_one y (Metric.ball_subset_closedBall (hA (hP_sub_A j hy)))
          constructor <;> nlinarith
        have h_int_lo : ENNReal.ofReal (1 - ε) * (∫⁻ y in P j, ENNReal.ofReal (J y) ∂volume) ≤
            ENNReal.ofReal (J y_ref) * volume (P j) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_const (P j)]
          refine setLIntegral_mono' (hP_meas j) fun y hy => ?_
          rw [← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (h_J_cmp y hy).1
        have h_int_hi : ENNReal.ofReal (J y_ref) * volume (P j) ≤
            ENNReal.ofReal (1 + ε) * (∫⁻ y in P j, ENNReal.ofReal (J y) ∂volume) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_const (P j)]
          refine setLIntegral_mono' (hP_meas j) fun y hy => ?_
          rw [← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (h_J_cmp y hy).2
        have h_up := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith h_up_lip m
        rw [h_img1, h_L_meas] at h_up
        have h_dn := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith h_dn_lip m
        rw [h_img2, h_L_meas] at h_dn
        constructor
        · have h_mul_dn : ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal (J y_ref) * volume (P j)) ≤
              (μHE[m] : Measure (E (m + 1))) (c.graph '' P j) := by
            have h1m : 0 ≤ 1 - ε := by linarith
            have hKdn : (K_dn : ℝ) = (1 - ε)⁻¹ := rfl
            have hcoef : ENNReal.ofReal ((1 - ε) ^ m) * (K_dn : ℝ≥0∞) ^ m = 1 := by
              rw [← ENNReal.ofReal_coe_nnreal, hKdn, ← ENNReal.ofReal_pow (inv_nonneg.mpr h1m),
                ← ENNReal.ofReal_mul (pow_nonneg h1m m), ← mul_pow,
                mul_inv_cancel₀ (by linarith : (1 - ε) ≠ 0), one_pow, ENNReal.ofReal_one]
            calc ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal (J y_ref) * volume (P j))
                ≤ ENNReal.ofReal ((1 - ε) ^ m) *
                    ((K_dn : ℝ≥0∞) ^ m * (μHE[m] : Measure (E (m + 1))) (c.graph '' P j)) :=
                  mul_le_mul' le_rfl h_dn
              _ = (ENNReal.ofReal ((1 - ε) ^ m) * (K_dn : ℝ≥0∞) ^ m) *
                    (μHE[m] : Measure (E (m + 1))) (c.graph '' P j) := by rw [mul_assoc]
              _ = (μHE[m] : Measure (E (m + 1))) (c.graph '' P j) := by rw [hcoef, one_mul]
          calc ENNReal.ofReal ((1 - ε) ^ (m + 1)) * (∫⁻ y in P j, ENNReal.ofReal (J y) ∂volume)
              = ENNReal.ofReal ((1 - ε) ^ m) *
                  (ENNReal.ofReal (1 - ε) * (∫⁻ y in P j, ENNReal.ofReal (J y) ∂volume)) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) m), pow_succ]
            _ ≤ ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal (J y_ref) * volume (P j)) :=
                mul_le_mul' le_rfl h_int_lo
            _ ≤ (μHE[m] : Measure (E (m + 1))) (c.graph '' P j) := h_mul_dn
        · have hKup : (K_up : ℝ) = 1 + ε := rfl
          have h_pow_up : (K_up : ℝ≥0∞) ^ m = ENNReal.ofReal ((1 + ε) ^ m) := by
            rw [← ENNReal.ofReal_coe_nnreal, hKup, ← ENNReal.ofReal_pow (by linarith)]
          calc (μHE[m] : Measure (E (m + 1))) (c.graph '' P j)
              ≤ (K_up : ℝ≥0∞) ^ m * (ENNReal.ofReal (J y_ref) * volume (P j)) := h_up
            _ = ENNReal.ofReal ((1 + ε) ^ m) * (ENNReal.ofReal (J y_ref) * volume (P j)) := by rw [h_pow_up]
            _ ≤ ENNReal.ofReal ((1 + ε) ^ m) *
                  (ENNReal.ofReal (1 + ε) * (∫⁻ y in P j, ENNReal.ofReal (J y) ∂volume)) :=
                mul_le_mul' le_rfl h_int_hi
            _ = ENNReal.ofReal ((1 + ε) ^ (m + 1)) * (∫⁻ y in P j, ENNReal.ofReal (J y) ∂volume) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) m), pow_succ]
      · rw [Set.not_nonempty_iff_eq_empty] at hPj_emp
        simp [hPj_emp]
    have h_sum_meas : (μHE[m] : Measure (E (m + 1))) (c.graph '' A) =
        ∑ j : Fin k, (μHE[m] : Measure (E (m + 1))) (c.graph '' P j) := by
      rw [← hP_union, Set.image_iUnion, measure_iUnion]
      · exact tsum_fintype _
      · intro j₁ j₂ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
        have h12 : y₁ = y₂ := by
          have hrem := congrArg (removeVec c.i) heq
          rw [c.removeVec_graph (Metric.ball_subset_closedBall (hA (hP_sub_A j₂ hy₂))),
            c.removeVec_graph (Metric.ball_subset_closedBall (hA (hP_sub_A j₁ hy₁)))] at hrem
          exact hrem.symm
        subst h12
        exact Set.disjoint_left.mp (hP_disj hne) hy₁ hy₂
      · exact fun j => c.measurableSet_graph_image ((hP_sub_A j).trans hA) (hP_meas j) hH.continuous
    have h_sum_I : I = ∑ j : Fin k, ∫⁻ y in P j, ENNReal.ofReal (J y) ∂volume := by
      change ∫⁻ y in A, ENNReal.ofReal (J y) ∂volume = _
      rw [← hP_union, lintegral_iUnion hP_meas hP_disj, tsum_fintype]
    rw [h_sum_meas, h_sum_I, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j _ => (hP_piece j).1, Finset.sum_le_sum fun j _ => (hP_piece j).2⟩
  apply le_antisymm
  · have h_tend : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ (m + 1)) * I)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((1 + 0) ^ (m + 1)) * I)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hI_lt_top.ne)
      exact (ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).pow (m + 1))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simp only [add_zero, one_pow, ENNReal.ofReal_one, one_mul] at h_tend
    refine ge_of_tendsto h_tend ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (h_eps ε hε.1 hε.2).2
  · have h_tend : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 - ε) ^ (m + 1)) * I)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((1 - 0) ^ (m + 1)) * I)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hI_lt_top.ne)
      exact (ENNReal.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow (m + 1))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simp only [sub_zero, one_pow, ENNReal.ofReal_one, one_mul] at h_tend
    refine le_of_tendsto h_tend ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (h_eps ε hε.1 hε.2).1

lemma restrict_surface_eq_map_withDensity (hH : ContDiff ℝ 1 H) :
    (μHE[m] : Measure (E (m + 1))).restrict (c.openSet ∩ H ⁻¹' {E₀}) =
      (((volume : Measure (E m)).restrict (Metric.ball c.y₀ c.ρ)).withDensity
        (fun y => ENNReal.ofReal (‖gradient H (c.graph y)‖ / |(gradient H (c.graph y)).ofLp c.i|))).map
        c.graph := by
  let J : E m → ℝ := fun y => ‖gradient H (c.graph y)‖ / |(gradient H (c.graph y)).ofLp c.i|
  let μB : Measure (E m) := (volume : Measure (E m)).restrict (Metric.ball c.y₀ c.ρ)
  let ν : Measure (E m) := μB.withDensity (fun y => ENNReal.ofReal (J y))
  have hgraph_cont : ContinuousOn c.graph (Metric.ball c.y₀ c.ρ) :=
    fun y hy => (c.contDiffAt_graph (Metric.ball_subset_closedBall hy)).continuousAt.continuousWithinAt
  have hgraph_aem : AEMeasurable c.graph ν :=
    (hgraph_cont.aemeasurable Metric.isOpen_ball.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply_of_aemeasurable hgraph_aem hs]
  let A : Set (E m) := c.graph ⁻¹' s ∩ Metric.ball c.y₀ c.ρ
  have hA_sub : A ⊆ Metric.ball c.y₀ c.ρ := inter_subset_right
  have hA_meas : MeasurableSet A := by
    have hcont_sub : Continuous (fun y : Metric.ball c.y₀ c.ρ => c.graph y.1) :=
      hgraph_cont.domRestrict
    have hpre : MeasurableSet ((fun y : Metric.ball c.y₀ c.ρ => c.graph y.1) ⁻¹' s) :=
      hcont_sub.measurable hs
    have himg := (MeasurableEmbedding.subtype_coe Metric.isOpen_ball.measurableSet).measurableSet_image.mpr hpre
    have heq : Subtype.val '' ((fun y : Metric.ball c.y₀ c.ρ => c.graph y.1) ⁻¹' s) = A := by
      ext y
      simp [A]
    rwa [heq] at himg
  have h_img_eq : c.graph '' A = s ∩ (c.openSet ∩ H ⁻¹' {E₀}) := by
    ext x
    constructor
    · rintro ⟨y, ⟨hys, hyB⟩, rfl⟩
      refine ⟨hys, ?_⟩
      rw [c.openSet_inter_surface]
      exact ⟨y, hyB, rfl⟩
    · rintro ⟨hxs, hxS⟩
      rw [c.openSet_inter_surface] at hxS
      rcases hxS with ⟨y, hyB, rfl⟩
      exact ⟨y, ⟨hxs, hyB⟩, rfl⟩
  rw [← h_img_eq, c.euclideanHausdorffMeasure_graph_image hH hA_sub hA_meas]
  have h_pre_eq : ν (c.graph ⁻¹' s) = ν A := by
    have h1 : ν (c.graph ⁻¹' s) = ν (c.graph ⁻¹' s ∩ Metric.ball c.y₀ c.ρ) := by
      have hcompl : ν (Metric.ball c.y₀ c.ρ)ᶜ = 0 := by
        apply withDensity_absolutelyContinuous _ _
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl, Set.compl_inter_self, measure_empty]
      rw [← measure_inter_add_sdiff (c.graph ⁻¹' s) Metric.isOpen_ball.measurableSet]
      have hdiff0 : ν (c.graph ⁻¹' s \ Metric.ball c.y₀ c.ρ) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl _ _) hcompl
      rw [hdiff0, add_zero]
    exact h1
  rw [h_pre_eq, withDensity_apply _ hA_meas]
  simp only [μB, Measure.restrict_restrict hA_meas, Set.inter_eq_left.mpr hA_sub]
  rfl

lemma surface_measure_lt_top (hH : ContDiff ℝ 1 H) :
    (μHE[m] : Measure (E (m + 1))) (c.openSet ∩ H ⁻¹' {E₀}) < ⊤ := by
  rw [c.openSet_inter_surface, c.euclideanHausdorffMeasure_graph_image hH Subset.rfl Metric.isOpen_ball.measurableSet]
  let J : E m → ℝ := fun y => ‖gradient H (c.graph y)‖ / |(gradient H (c.graph y)).ofLp c.i|
  have hgraph_cont : ContinuousOn c.graph (Metric.closedBall c.y₀ c.ρ) :=
    fun y hy => (c.contDiffAt_graph hy).continuousAt.continuousWithinAt
  have hJ_cont : ContinuousOn J (Metric.closedBall c.y₀ c.ρ) := by
    refine (continuous_norm.comp (continuous_gradient_of_contDiff hH)).comp_continuousOn hgraph_cont |>.div ?_ ?_
    · exact (continuous_abs.comp ((EuclideanSpace.proj c.i).continuous.comp
        (continuous_gradient_of_contDiff hH))).comp_continuousOn hgraph_cont
    · intro y hy
      exact abs_ne_zero.mpr (c.h_grad (y, E₀) ⟨hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩)
  obtain ⟨M, hM⟩ := (isCompact_closedBall c.y₀ c.ρ).exists_bound_of_continuousOn hJ_cont
  calc ∫⁻ y in Metric.ball c.y₀ c.ρ, ENNReal.ofReal (J y) ∂volume
      ≤ ∫⁻ _ in Metric.ball c.y₀ c.ρ, ENNReal.ofReal M ∂volume := by
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y (Metric.ball_subset_closedBall hy))
    _ = ENNReal.ofReal M * volume (Metric.ball c.y₀ c.ρ) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

lemma setIntegral_surface_eq (hH : ContDiff ℝ 1 H) {g : E (m + 1) → ℝ} (hg : Continuous g) :
    ∫ x in c.openSet ∩ H ⁻¹' {E₀}, g x / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) =
      ∫ y in Metric.ball c.y₀ c.ρ, g (c.graph y) / |(gradient H (c.graph y)).ofLp c.i| ∂volume := by
  let J : E m → ℝ := fun y => ‖gradient H (c.graph y)‖ / |(gradient H (c.graph y)).ofLp c.i|
  let μB : Measure (E m) := (volume : Measure (E m)).restrict (Metric.ball c.y₀ c.ρ)
  let ν : Measure (E m) := μB.withDensity (fun y => ENNReal.ofReal (J y))
  have hgraph_cont : ContinuousOn c.graph (Metric.ball c.y₀ c.ρ) :=
    fun y hy => (c.contDiffAt_graph (Metric.ball_subset_closedBall hy)).continuousAt.continuousWithinAt
  have hgraph_aem : AEMeasurable c.graph ν :=
    (hgraph_cont.aemeasurable Metric.isOpen_ball.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hJ_cont : ContinuousOn J (Metric.ball c.y₀ c.ρ) := by
    refine (continuous_norm.comp (continuous_gradient_of_contDiff hH)).comp_continuousOn hgraph_cont |>.div ?_ ?_
    · exact (continuous_abs.comp ((EuclideanSpace.proj c.i).continuous.comp
        (continuous_gradient_of_contDiff hH))).comp_continuousOn hgraph_cont
    · intro y hy
      exact abs_ne_zero.mpr (c.h_grad (y, E₀) ⟨Metric.ball_subset_closedBall hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩)
  have hJ_aem : AEMeasurable (fun y => ENNReal.ofReal (J y)) μB :=
    (ENNReal.continuous_ofReal.comp_continuousOn hJ_cont).aemeasurable Metric.isOpen_ball.measurableSet
  have hmeas_int : Measurable (fun x : E (m + 1) => g x / ‖gradient H x‖) :=
    hg.measurable.div (continuous_norm.comp (continuous_gradient_of_contDiff hH)).measurable
  rw [c.restrict_surface_eq_map_withDensity hH,
    integral_map hgraph_aem hmeas_int.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hJ_aem (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
  have hgi : (gradient H (c.graph y)).ofLp c.i ≠ 0 :=
    c.h_grad (y, E₀) ⟨Metric.ball_subset_closedBall hy, ⟨by linarith [c.hr], by linarith [c.hr]⟩⟩
  have hgn : ‖gradient H (c.graph y)‖ ≠ 0 :=
    (lt_of_lt_of_le (abs_pos.mpr hgi) (abs_coord_le_norm c.i _)).ne'
  have hJnn : 0 ≤ J y := div_nonneg (norm_nonneg _) (abs_nonneg _)
  simp only [ENNReal.toReal_ofReal hJnn, smul_eq_mul, J]
  field_simp [hgn, abs_ne_zero.mpr hgi]

lemma tendsto_shell_eq_surface (hH : ContDiff ℝ 1 H) {g : E (m + 1) → ℝ} (hg : Continuous g) :
    Tendsto
      (fun δ : ℝ => (1 / δ) * ∫ x in c.openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ), g x ∂volume)
      (𝓝[>] 0)
      (𝓝 (∫ x in c.openSet ∩ H ⁻¹' {E₀}, g x / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))))) := by
  rw [c.setIntegral_surface_eq hH hg]
  exact c.tendsto_shell_local hH hg

end LocalChart

/-! Part 4 & 5: Gluing charts, boundary approximation, and main energy-shell limit -/

lemma eventually_shell_subset_open {m : ℕ} {Γ : Set (E (m + 1))} {H : E (m + 1) → ℝ}
    (hHcont : Continuous H) {E₀ a : ℝ} (ha : 0 < a)
    (hcomp : IsCompact (closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a)))
    {W : Set (E (m + 1))} (hW : IsOpen W) (hKE : closure Γ ∩ H ⁻¹' {E₀} ⊆ W) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀, closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + δ) ⊆ W := by
  let L : Set (E (m + 1)) := (closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a)) \ W
  have hL_comp : IsCompact L := hcomp.diff hW
  by_cases hL : L.Nonempty
  · obtain ⟨x_min, hx_min, hmin⟩ := hL_comp.exists_isMinOn hL hHcont.continuousOn
    have hE_lt : E₀ < H x_min := by
      have hle : E₀ ≤ H x_min := hx_min.1.2.1
      have hne : H x_min ≠ E₀ := by
        intro heq
        exact hx_min.2 (hKE ⟨hx_min.1.1, heq⟩)
      exact lt_of_le_of_ne hle hne.symm
    refine ⟨min a (H x_min - E₀), lt_min ha (sub_pos.mpr hE_lt), fun δ hδ x hx => ?_⟩
    have hδa : δ < a := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδm : δ < H x_min - E₀ := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hx_Ka : x ∈ closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a) :=
      ⟨hx.1, hx.2.1, le_trans hx.2.2 (by linarith)⟩
    by_contra hxW
    have hxL : x ∈ L := ⟨hx_Ka, hxW⟩
    have hle : H x_min ≤ H x := hmin hxL
    linarith [hx.2.2]
  · rw [Set.not_nonempty_iff_eq_empty] at hL
    refine ⟨a, ha, fun δ hδ x hx => ?_⟩
    have hx_Ka : x ∈ closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a) :=
      ⟨hx.1, hx.2.1, le_trans hx.2.2 (by linarith [hδ.2])⟩
    by_contra hxW
    have : x ∈ L := ⟨hx_Ka, hxW⟩
    rw [hL] at this
    exact this

structure ChartCover {m : ℕ} (Γ : Set (E (m + 1))) (H : E (m + 1) → ℝ) (E₀ : ℝ) where
  k : ℕ
  charts : Fin k → LocalChart H E₀
  W₁ : Set (E (m + 1))
  hW₁_open : IsOpen W₁
  hKE_sub_W₁ : closure Γ ∩ H ⁻¹' {E₀} ⊆ W₁
  χ : Fin k → E (m + 1) → ℝ
  hχ_cont : ∀ j, Continuous (χ j)
  hχ_nonneg : ∀ j x, 0 ≤ χ j x
  hχ_le_one : ∀ j x, χ j x ≤ 1
  hχ_zero : ∀ j x, x ∉ (charts j).openSet → χ j x = 0
  hχ_sum : ∀ x ∈ W₁, ∑ j : Fin k, χ j x = 1
  hKE_sub_Usurf : closure Γ ∩ H ⁻¹' {E₀} ⊆ ⋃ j : Fin k, ((charts j).openSet ∩ H ⁻¹' {E₀})
  hU_surf_lt_top : (μHE[m] : Measure (E (m + 1))) (⋃ j : Fin k, ((charts j).openSet ∩ H ⁻¹' {E₀})) < ⊤
  c_g : ℝ
  hc_g_pos : 0 < c_g
  hc_g_le : ∀ j : Fin k, ∀ x ∈ (charts j).openSet ∩ H ⁻¹' {E₀}, c_g ≤ ‖gradient H x‖

lemma exists_chartCover {m : ℕ} {Γ : Set (E (m + 1))} {H : E (m + 1) → ℝ}
    (hH : ContDiff ℝ 1 H) {E₀ a : ℝ} (ha : 0 < a)
    (hnonempty : (interior Γ ∩ H ⁻¹' {E₀}).Nonempty)
    (hgrad : ∀ x ∈ closure Γ ∩ H ⁻¹' {E₀}, gradient H x ≠ 0)
    (hKa_comp : IsCompact (closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a))) :
    Nonempty (ChartCover Γ H E₀) := by
  let K_E : Set (E (m + 1)) := closure Γ ∩ H ⁻¹' {E₀}
  have hKE_closed : IsClosed K_E := isClosed_closure.inter (isClosed_singleton.preimage hH.continuous)
  have hKE_sub_Ka : K_E ⊆ closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a) :=
    fun x hx => by
      have hHx : H x = E₀ := hx.2
      exact ⟨hx.1, hHx.symm.le, by linarith⟩
  have hKE_comp : IsCompact K_E := hKa_comp.of_isClosed_subset hKE_closed hKE_sub_Ka
  have hKE_nonempty : K_E.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hnonempty
    exact ⟨x₀, interior_subset_closure hx₀.1, hx₀.2⟩
  have h_ex_chart : ∀ x ∈ K_E, ∃ c : LocalChart H E₀, x ∈ c.innerSet :=
    fun x hx => exists_localChart hH hx.2 (hgrad x hx)
  choose chartOf hchartOf using h_ex_chart
  have hcov_KE : K_E ⊆ ⋃ x : K_E, (chartOf x.1 x.2).innerSet :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hchartOf x hx⟩
  obtain ⟨finIdx, hfinCov⟩ := hKE_comp.elim_finite_subcover
    (fun x : K_E => (chartOf x.1 x.2).innerSet)
    (fun x : K_E => (chartOf x.1 x.2).isOpen_innerSet) hcov_KE
  let k : ℕ := finIdx.card
  let eIdx : Fin k ≃ finIdx := (Fintype.equivFinOfCardEq (Fintype.card_coe finIdx)).symm
  let charts : Fin k → LocalChart H E₀ := fun j => chartOf (eIdx j).1.1 (eIdx j).1.2
  have hcharts_cov : K_E ⊆ ⋃ j : Fin k, (charts j).innerSet := by
    intro x hx
    rcases mem_iUnion₂.mp (hfinCov hx) with ⟨y, hy, hxy⟩
    exact mem_iUnion.mpr ⟨eIdx.symm ⟨y, hy⟩, by simpa [charts] using hxy⟩
  let ψ : Fin k → E (m + 1) → ℝ := fun j x => Metric.infDist x ((charts j).innerSetᶜ)
  have hψ_cont : ∀ j, Continuous (ψ j) := fun j => Metric.continuous_infDist_pt _
  have hψ_nonneg : ∀ j x, 0 ≤ ψ j x := fun j _ => Metric.infDist_nonneg
  have hψ_zero : ∀ j x, x ∉ (charts j).innerSet → ψ j x = 0 := fun j x hx =>
    Metric.infDist_zero_of_mem hx
  have hψ_pos : ∀ j x, x ∈ (charts j).innerSet → 0 < ψ j x := by
    intro j x hx
    dsimp only [ψ]
    rw [← Metric.infDist_pos_iff_notMem_closure (charts j).innerSet_compl_nonempty,
      (charts j).isOpen_innerSet.isClosed_compl.closure_eq]
    exact fun h => h hx
  let S_pou : E (m + 1) → ℝ := fun x => ∑ j : Fin k, ψ j x
  have hS_cont : Continuous S_pou := continuous_finsetSum _ fun j _ => hψ_cont j
  have hS_pos_KE : ∀ x ∈ K_E, 0 < S_pou x := by
    intro x hx
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (hcharts_cov hx)
    exact Finset.sum_pos' (fun j _ => hψ_nonneg j x) ⟨j₀, Finset.mem_univ j₀, hψ_pos j₀ x hj₀⟩
  obtain ⟨x_smin, hx_smin, hsmin⟩ := hKE_comp.exists_isMinOn hKE_nonempty hS_cont.continuousOn
  let c_pou : ℝ := S_pou x_smin / 2
  have hc_pou : 0 < c_pou := half_pos (hS_pos_KE x_smin hx_smin)
  let W₁ : Set (E (m + 1)) := {x | c_pou < S_pou x}
  have hW₁_open : IsOpen W₁ := isOpen_lt continuous_const hS_cont
  have hKE_sub_W₁ : K_E ⊆ W₁ := fun x hx => by
    have : S_pou x_smin ≤ S_pou x := hsmin hx
    show S_pou x_smin / 2 < S_pou x
    linarith [hS_pos_KE x_smin hx_smin]
  let χ : Fin k → E (m + 1) → ℝ := fun j x => ψ j x / max (S_pou x) c_pou
  have hχ_cont : ∀ j, Continuous (χ j) := fun j =>
    (hψ_cont j).div (hS_cont.max continuous_const) fun x => (lt_of_lt_of_le hc_pou (le_max_right _ _)).ne'
  have hχ_nonneg : ∀ j x, 0 ≤ χ j x := fun j x =>
    div_nonneg (hψ_nonneg j x) (le_trans hc_pou.le (le_max_right _ _))
  have hχ_le_one : ∀ j x, χ j x ≤ 1 := by
    intro j x
    rw [div_le_one (lt_of_lt_of_le hc_pou (le_max_right _ _))]
    exact (Finset.single_le_sum (fun l _ => hψ_nonneg l x) (Finset.mem_univ j)).trans (le_max_left _ _)
  have hχ_zero : ∀ j x, x ∉ (charts j).openSet → χ j x = 0 := by
    intro j x hx
    have hx' : x ∉ (charts j).innerSet := fun h => hx ((charts j).innerSet_subset_openSet h)
    simp [χ, hψ_zero j x hx']
  have hχ_sum : ∀ x ∈ W₁, ∑ j : Fin k, χ j x = 1 := by
    intro x hx
    have hmax : max (S_pou x) c_pou = S_pou x := max_eq_left (le_of_lt hx)
    have hSpos : S_pou x ≠ 0 := (lt_trans hc_pou hx).ne'
    simp only [χ, hmax, ← Finset.sum_div, S_pou]
    exact div_self hSpos
  have hU_surf_lt_top : (μHE[m] : Measure (E (m + 1))) (⋃ j : Fin k, ((charts j).openSet ∩ H ⁻¹' {E₀})) < ⊤ := by
    calc (μHE[m] : Measure (E (m + 1))) (⋃ j : Fin k, ((charts j).openSet ∩ H ⁻¹' {E₀}))
        ≤ ∑ j : Fin k, (μHE[m] : Measure (E (m + 1))) ((charts j).openSet ∩ H ⁻¹' {E₀}) :=
          measure_iUnion_fintype_le _ _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun j _ => (charts j).surface_measure_lt_top hH
  have hKE_sub_Usurf : K_E ⊆ ⋃ j : Fin k, ((charts j).openSet ∩ H ⁻¹' {E₀}) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcharts_cov hx)
    exact mem_iUnion.mpr ⟨j, (charts j).innerSet_subset_openSet hj, hx.2⟩
  have hgrad_lower_ex : ∃ c_g : ℝ, 0 < c_g ∧ ∀ j : Fin k, ∀ x ∈ (charts j).openSet ∩ H ⁻¹' {E₀},
      c_g ≤ ‖gradient H x‖ := by
    have h_each : ∀ j : Fin k, ∃ c_j : ℝ, 0 < c_j ∧ ∀ x ∈ (charts j).openSet ∩ H ⁻¹' {E₀},
        c_j ≤ ‖gradient H x‖ := by
      intro j
      let cj := charts j
      have hB_comp : IsCompact (Metric.closedBall cj.y₀ cj.ρ) := isCompact_closedBall _ _
      have hB_ne : (Metric.closedBall cj.y₀ cj.ρ).Nonempty := ⟨cj.y₀, Metric.mem_closedBall_self cj.hρ.le⟩
      have hcont_g : ContinuousOn (fun y => ‖gradient H (cj.graph y)‖) (Metric.closedBall cj.y₀ cj.ρ) :=
        (continuous_norm.comp (continuous_gradient_of_contDiff hH)).comp_continuousOn
          (fun y hy => (cj.contDiffAt_graph hy).continuousAt.continuousWithinAt)
      obtain ⟨y_min, hy_min, hmin⟩ := hB_comp.exists_isMinOn hB_ne hcont_g
      have hpos : 0 < ‖gradient H (cj.graph y_min)‖ := by
        have hgi := cj.h_grad (y_min, E₀) ⟨hy_min, ⟨by linarith [cj.hr], by linarith [cj.hr]⟩⟩
        exact lt_of_lt_of_le (abs_pos.mpr hgi) (abs_coord_le_norm cj.i _)
      refine ⟨‖gradient H (cj.graph y_min)‖, hpos, fun x hx => ?_⟩
      rw [cj.openSet_inter_surface] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact hmin (Metric.ball_subset_closedBall hy)
    choose c_j hc_j_pos hc_j_le using h_each
    by_cases hk0 : k = 0
    · refine ⟨1, zero_lt_one, fun j => absurd j.isLt (by omega)⟩
    · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
      let Sfin : Finset ℝ := Finset.univ.image c_j
      have hSfin_ne : Sfin.Nonempty := Finset.univ_nonempty.image c_j
      refine ⟨Sfin.min' hSfin_ne, ?_, fun j x hx => ?_⟩
      · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (Finset.min'_mem Sfin hSfin_ne)
        rw [← hj₀]
        exact hc_j_pos j₀
      · exact le_trans (Finset.min'_le Sfin (c_j j) (Finset.mem_image_of_mem c_j (Finset.mem_univ j)))
          (hc_j_le j x hx)
  obtain ⟨c_g, hc_g_pos, hc_g_le⟩ := hgrad_lower_ex
  exact ⟨⟨k, charts, W₁, hW₁_open, hKE_sub_W₁, χ, hχ_cont, hχ_nonneg, hχ_le_one, hχ_zero, hχ_sum,
    hKE_sub_Usurf, hU_surf_lt_top, c_g, hc_g_pos, hc_g_le⟩⟩

namespace ChartCover

variable {m : ℕ} {Γ : Set (E (m + 1))} {H : E (m + 1) → ℝ} {E₀ : ℝ}

lemma integrableOn_surface (C : ChartCover Γ H E₀) (hΓ : MeasurableSet Γ) (hH : ContDiff ℝ 1 H)
    {a : ℝ} (ha : 0 < a) (hKa_comp : IsCompact (closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a)))
    {g : E (m + 1) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x => g x / ‖gradient H x‖) (energySurface Γ H E₀) (μHE[m] : Measure (E (m + 1))) := by
  let K_E : Set (E (m + 1)) := closure Γ ∩ H ⁻¹' {E₀}
  have hKE_closed : IsClosed K_E := isClosed_closure.inter (isClosed_singleton.preimage hH.continuous)
  have hKE_comp : IsCompact K_E :=
    hKa_comp.of_isClosed_subset hKE_closed (fun x hx => by
      have hHx : H x = E₀ := hx.2
      exact ⟨hx.1, hHx.symm.le, by linarith⟩)
  have hSurf_sub_KE : energySurface Γ H E₀ ⊆ K_E := fun x hx => ⟨subset_closure hx.1, hx.2⟩
  have hSurf_meas : MeasurableSet (energySurface Γ H E₀) :=
    hΓ.inter (isClosed_singleton.preimage hH.continuous).measurableSet
  have hSurf_fin : (μHE[m] : Measure (E (m + 1))) (energySurface Γ H E₀) < ⊤ :=
    lt_of_le_of_lt (measure_mono (hSurf_sub_KE.trans C.hKE_sub_Usurf)) C.hU_surf_lt_top
  obtain ⟨Mg, hMg⟩ := hKE_comp.exists_bound_of_continuousOn hg.continuousOn
  have hmg : Measurable (fun x => g x / ‖gradient H x‖) :=
    hg.measurable.div (continuous_norm.comp (continuous_gradient_of_contDiff hH)).measurable
  refine IntegrableOn.of_bound hSurf_fin hmg.aestronglyMeasurable (Mg / C.c_g) ?_
  filter_upwards [ae_restrict_mem hSurf_meas] with x hx
  have hden : C.c_g ≤ ‖gradient H x‖ := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (C.hKE_sub_Usurf (hSurf_sub_KE hx))
    exact C.hc_g_le j x hj
  rw [norm_div, norm_norm]
  exact div_le_div₀ (le_trans (norm_nonneg _) (hMg x (hSurf_sub_KE hx))) (hMg x (hSurf_sub_KE hx)) C.hc_g_pos hden

lemma shell_limit_interior (C : ChartCover Γ H E₀) (hΓ : MeasurableSet Γ) (hH : ContDiff ℝ 1 H)
    {a : ℝ} (ha : 0 < a) (hKa_comp : IsCompact (closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a)))
    {g : E (m + 1) → ℝ} (hg : Continuous g) (hg_zero : ∀ x, x ∉ interior Γ → g x = 0) :
    Tendsto (fun δ : ℝ => (1 / δ) * ∫ x in energyShell Γ H E₀ δ, g x ∂volume)
      (𝓝[>] 0)
      (𝓝 (∫ x in energySurface Γ H E₀, g x / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))))) := by
  have hSurf_sub_KE : energySurface Γ H E₀ ⊆ closure Γ ∩ H ⁻¹' {E₀} :=
    fun x hx => ⟨subset_closure hx.1, hx.2⟩
  have hSurf_meas : MeasurableSet (energySurface Γ H E₀) :=
    hΓ.inter (isClosed_singleton.preimage hH.continuous).measurableSet
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := eventually_shell_subset_open hH.continuous ha hKa_comp
    C.hW₁_open C.hKE_sub_W₁
  have h_sum_lim :
      Tendsto (fun δ : ℝ => ∑ j : Fin C.k, (1 / δ) * ∫ x in (C.charts j).openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ), C.χ j x * g x ∂volume)
        (𝓝[>] 0)
        (𝓝 (∑ j : Fin C.k, ∫ x in (C.charts j).openSet ∩ H ⁻¹' {E₀}, (C.χ j x * g x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))))) :=
    tendsto_finsetSum Finset.univ fun j _ => (C.charts j).tendsto_shell_eq_surface hH ((C.hχ_cont j).mul hg)
  have h_rhs_eq :
      ∑ j : Fin C.k, ∫ x in (C.charts j).openSet ∩ H ⁻¹' {E₀}, (C.χ j x * g x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) =
        ∫ x in energySurface Γ H E₀, g x / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) := by
    have h_chart_to_Surf : ∀ j : Fin C.k,
        ∫ x in (C.charts j).openSet ∩ H ⁻¹' {E₀}, (C.χ j x * g x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) =
          ∫ x in energySurface Γ H E₀, (C.χ j x * g x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) := by
      intro j
      rw [← integral_indicator ((C.charts j).isOpen_openSet.measurableSet.inter (isClosed_singleton.preimage hH.continuous).measurableSet),
        ← integral_indicator hSurf_meas]
      congr 1; ext x
      by_cases hxH : H x = E₀
      · by_cases hxΓ : x ∈ Γ
        · by_cases hxO : x ∈ (C.charts j).openSet
          · simp [energySurface, hxΓ, hxO, hxH]
          · simp [energySurface, hxΓ, hxO, hxH, C.hχ_zero j x hxO]
        · have hx_nint : x ∉ interior Γ := fun h => hxΓ (interior_subset h)
          simp [energySurface, hxΓ, hxH, hg_zero x hx_nint]
      · simp [energySurface, hxH]
    simp_rw [h_chart_to_Surf]
    have h_int_j : ∀ j : Fin C.k,
        IntegrableOn (fun x => (C.χ j x * g x) / ‖gradient H x‖) (energySurface Γ H E₀) (μHE[m] : Measure (E (m + 1))) :=
      fun j => C.integrableOn_surface hΓ hH ha hKa_comp (g := fun x => C.χ j x * g x) ((C.hχ_cont j).mul hg)
    rw [← integral_finsetSum Finset.univ fun j _ => h_int_j j]
    refine setIntegral_congr_fun hSurf_meas fun x hx => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, C.hχ_sum x (C.hKE_sub_W₁ (hSurf_sub_KE hx)), one_mul]
  rw [h_rhs_eq] at h_sum_lim
  refine h_sum_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha hδ₁_pos)] with δ hδ
  have hδa : δ < a := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ1 : δ < δ₁ := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hshell_meas : MeasurableSet (energyShell Γ H E₀ δ) :=
    hΓ.inter (isClosed_Icc.preimage hH.continuous).measurableSet
  have hshell_sub_W₁ : energyShell Γ H E₀ δ ⊆ C.W₁ :=
    fun x hx => hδ₁_sub δ ⟨hδ.1, hδ1⟩ ⟨subset_closure hx.1, hx.2⟩
  have hshell_sub_Ka : energyShell Γ H E₀ δ ⊆ closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a) :=
    fun x hx => ⟨subset_closure hx.1, hx.2.1, le_trans hx.2.2 (by linarith)⟩
  have h_chart_to_shell : ∀ j : Fin C.k,
      ∫ x in (C.charts j).openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ), C.χ j x * g x ∂volume =
        ∫ x in energyShell Γ H E₀ δ, C.χ j x * g x ∂volume := by
    intro j
    rw [← integral_indicator ((C.charts j).isOpen_openSet.measurableSet.inter (isClosed_Icc.preimage hH.continuous).measurableSet),
      ← integral_indicator hshell_meas]
    congr 1; ext x
    by_cases hxH : H x ∈ Icc E₀ (E₀ + δ)
    · by_cases hxΓ : x ∈ Γ
      · by_cases hxO : x ∈ (C.charts j).openSet
        · simp [energyShell, hxΓ, hxO, hxH]
        · simp [energyShell, hxΓ, hxO, hxH, C.hχ_zero j x hxO]
      · have hx_nint : x ∉ interior Γ := fun h => hxΓ (interior_subset h)
        simp [energyShell, hxΓ, hxH, hg_zero x hx_nint]
    · simp [energyShell, hxH]
  simp_rw [h_chart_to_shell, ← Finset.mul_sum]
  congr 1
  have h_int_j : ∀ j : Fin C.k, IntegrableOn (fun x => C.χ j x * g x) (energyShell Γ H E₀ δ) volume :=
    fun j => (((C.hχ_cont j).mul hg).continuousOn.integrableOn_compact hKa_comp).mono_set hshell_sub_Ka
  rw [← integral_finsetSum Finset.univ fun j _ => h_int_j j]
  refine setIntegral_congr_fun hshell_meas fun x hx => ?_
  rw [← Finset.sum_mul, C.hχ_sum x (hshell_sub_W₁ hx), one_mul]

lemma shell_limit_general (C : ChartCover Γ H E₀) (hΓ : MeasurableSet Γ) (hH : ContDiff ℝ 1 H)
    {a : ℝ} (ha : 0 < a) (hKa_comp : IsCompact (closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a)))
    (hfront : (μHE[m] : Measure (E (m + 1))) (frontier Γ ∩ H ⁻¹' {E₀}) = 0)
    {f : E (m + 1) → ℝ} (hf : Continuous f) :
    Tendsto (fun δ : ℝ => (1 / δ) * ∫ x in energyShell Γ H E₀ δ, f x ∂volume)
      (𝓝[>] 0)
      (𝓝 (∫ x in energySurface Γ H E₀, f x / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))))) := by
  let K_E : Set (E (m + 1)) := closure Γ ∩ H ⁻¹' {E₀}
  have hKE_closed : IsClosed K_E := isClosed_closure.inter (isClosed_singleton.preimage hH.continuous)
  have hKE_sub_Ka : K_E ⊆ closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a) :=
    fun x hx => by
      have hHx : H x = E₀ := hx.2
      exact ⟨hx.1, hHx.symm.le, by linarith⟩
  have hSurf_sub_KE : energySurface Γ H E₀ ⊆ K_E := fun x hx => ⟨subset_closure hx.1, hx.2⟩
  have hSurf_meas : MeasurableSet (energySurface Γ H E₀) :=
    hΓ.inter (isClosed_singleton.preimage hH.continuous).measurableSet
  let U_surf : Set (E (m + 1)) := ⋃ j : Fin C.k, ((C.charts j).openSet ∩ H ⁻¹' {E₀})
  let μ_cov : Measure (E (m + 1)) := (μHE[m] : Measure (E (m + 1))).restrict U_surf
  have : IsFiniteMeasure μ_cov := ⟨by simpa [μ_cov] using C.hU_surf_lt_top⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M_raw, hM_raw⟩ := hKa_comp.exists_bound_of_continuousOn hf.continuousOn
  let M : ℝ := max M_raw 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_le_M : ∀ x ∈ closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a), |f x| ≤ M :=
    fun x hx => le_trans (by simpa [Real.norm_eq_abs] using hM_raw x hx) (le_max_left _ _)
  let F : Set (E (m + 1)) := frontier Γ ∩ H ⁻¹' {E₀}
  have hμcov_F : μ_cov F = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hfront.le) bot_le
  let C_err : ℝ := M * ((C.k : ℝ) + 1) / C.c_g
  have hC_err_pos : 0 < C_err := div_pos (mul_pos hM_pos (by positivity)) C.hc_g_pos
  let ε_m : ℝ := ε / (4 * C_err)
  have hε_m_pos : 0 < ε_m := div_pos hε (by linarith)
  have hlt_F : μ_cov F < ENNReal.ofReal ε_m := by
    rw [hμcov_F]; exact ENNReal.ofReal_pos.mpr hε_m_pos
  obtain ⟨O, hFO, hO_open, hμO_lt⟩ := Set.exists_isOpen_lt_of_lt F (ENNReal.ofReal ε_m) hlt_F
  have h_disj1 : Disjoint (interior Γ)ᶜ (K_E \ O) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hx_not_fr : x ∉ frontier Γ := fun h => hx2.2 (hFO ⟨h, hx2.1.2⟩)
    exact hx1 (by by_contra hni; exact hx_not_fr ⟨hx2.1.1, hni⟩)
  obtain ⟨α₀, hα₀_0, hα₀_1, hα₀_01⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl (hKE_closed.sdiff hO_open) h_disj1
  let V_in : Set (E (m + 1)) := {x | (1 / 2 : ℝ) < α₀ x}
  have hVin_open : IsOpen V_in := isOpen_lt continuous_const α₀.continuous
  have h_disj2 : Disjoint Oᶜ (K_E \ V_in) := by
    rw [Set.disjoint_left]
    intro x hxO hxKV
    have h1 : α₀ x = 1 := hα₀_1 ⟨hxKV.1, hxO⟩
    exact hxKV.2 (by show (1 / 2 : ℝ) < α₀ x; rw [h1]; norm_num)
  obtain ⟨β₀, hβ₀_0, hβ₀_1, hβ₀_01⟩ := exists_continuous_zero_one_of_isClosed
    hO_open.isClosed_compl (hKE_closed.sdiff hVin_open) h_disj2
  let W₂ : Set (E (m + 1)) := {x | (1 / 2 : ℝ) < α₀ x + β₀ x}
  have hW₂_open : IsOpen W₂ := isOpen_lt continuous_const (α₀.continuous.add β₀.continuous)
  have hKE_sub_W₂ : K_E ⊆ W₂ := by
    intro x hx
    by_cases hxV : x ∈ V_in
    · show (1 / 2 : ℝ) < α₀ x + β₀ x
      have h1 : (1 / 2 : ℝ) < α₀ x := hxV
      have h2 : 0 ≤ β₀ x := (hβ₀_01 x).1
      linarith
    · show (1 / 2 : ℝ) < α₀ x + β₀ x
      have h1 : 0 ≤ α₀ x := (hα₀_01 x).1
      have h2 : β₀ x = 1 := hβ₀_1 ⟨hx, hxV⟩
      linarith
  let α : E (m + 1) → ℝ := fun x => α₀ x / max (α₀ x + β₀ x) (1 / 2)
  let β : E (m + 1) → ℝ := fun x => β₀ x / max (α₀ x + β₀ x) (1 / 2)
  have hα_cont : Continuous α :=
    α₀.continuous.div ((α₀.continuous.add β₀.continuous).max continuous_const)
      fun x => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne'
  have hβ_cont : Continuous β :=
    β₀.continuous.div ((α₀.continuous.add β₀.continuous).max continuous_const)
      fun x => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne'
  have hα_zero : ∀ x, x ∉ interior Γ → α x = 0 := fun x hx => by simp [α, hα₀_0 hx]
  have hβ_nonneg : ∀ x, 0 ≤ β x := fun x =>
    div_nonneg (hβ₀_01 x).1 (le_trans (by norm_num) (le_max_right _ _))
  have hβ_le_one : ∀ x, β x ≤ 1 := by
    intro x
    rw [div_le_one (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _))]
    exact (le_add_of_nonneg_left (hα₀_01 x).1).trans (le_max_left _ _)
  have hβ_zero : ∀ x, x ∉ O → β x = 0 := fun x hx => by simp [β, hβ₀_0 hx]
  have hαβ_sum : ∀ x ∈ W₂, α x + β x = 1 := by
    intro x hx
    have hmax : max (α₀ x + β₀ x) (1 / 2) = α₀ x + β₀ x := max_eq_left (le_of_lt hx)
    have hpos : α₀ x + β₀ x ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx).ne'
    simp only [α, β, hmax, ← add_div]
    exact div_self hpos
  have hμO_toReal : (μ_cov O).toReal < ε_m := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hμO_lt
    simpa [ENNReal.toReal_ofReal hε_m_pos.le] using h1
  have hCerr_mul : C_err * ε_m = ε / 4 := by
    simp only [ε_m]
    field_simp [hC_err_pos.ne']
  -- 1. Convergence of α * f
  have h_αf_ev : ∀ᶠ δ in 𝓝[>] 0,
      |(1 / δ) * (∫ x in energyShell Γ H E₀ δ, α x * f x ∂volume) -
        ∫ x in energySurface Γ H E₀, (α x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))| < ε / 4 := by
    have hlim := C.shell_limit_interior hΓ hH ha hKa_comp (hα_cont.mul hf) (fun x hx => by simp [hα_zero x hx])
    filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / 4) (by linarith)] with δ hδ
    simpa [Real.dist_eq] using hδ
  -- 2. Convergence of upper bound for β via charts
  have h_β_chart_bound :
      ∑ j : Fin C.k, ∫ x in (C.charts j).openSet ∩ H ⁻¹' {E₀}, (C.χ j x * β x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) ≤
        (C.k : ℝ) * (C.c_g⁻¹ * (μ_cov O).toReal) := by
    calc ∑ j : Fin C.k, ∫ x in (C.charts j).openSet ∩ H ⁻¹' {E₀}, (C.χ j x * β x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))
        ≤ ∑ _j : Fin C.k, C.c_g⁻¹ * (μ_cov O).toReal := by
          refine Finset.sum_le_sum fun j _ => ?_
          let S_j := (C.charts j).openSet ∩ H ⁻¹' {E₀}
          have hSj_meas : MeasurableSet S_j :=
            (C.charts j).isOpen_openSet.measurableSet.inter (isClosed_singleton.preimage hH.continuous).measurableSet
          have h_eq_O : ∫ x in S_j, (C.χ j x * β x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) =
              ∫ x in S_j ∩ O, (C.χ j x * β x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) := by
            rw [← integral_indicator hSj_meas, ← integral_indicator (hSj_meas.inter hO_open.measurableSet)]
            congr 1; ext x
            by_cases hxO : x ∈ O
            · by_cases hxS : x ∈ S_j
              · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem (Set.mem_inter hxS hxO)]
              · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem (fun h => hxS h.1)]
            · by_cases hxS : x ∈ S_j
              · rw [Set.indicator_of_mem hxS, Set.indicator_of_notMem (fun h => hxO h.2), hβ_zero x hxO, mul_zero, zero_div]
              · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem (fun h => hxS h.1)]
          rw [h_eq_O]
          have hSjO_fin : (μHE[m] : Measure (E (m + 1))) (S_j ∩ O) < ⊤ :=
            lt_of_le_of_lt (measure_mono inter_subset_left) ((C.charts j).surface_measure_lt_top hH)
          have hbd : ‖∫ x in S_j ∩ O, (C.χ j x * β x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))‖ ≤
              C.c_g⁻¹ * ((μHE[m] : Measure (E (m + 1))) (S_j ∩ O)).toReal := by
            refine (norm_setIntegral_le_of_norm_le_const_ae' (C := C.c_g⁻¹) hSjO_fin ?_).trans (by simp [Measure.real])
            filter_upwards with x hx
            have hnn : 0 ≤ (C.χ j x * β x) / ‖gradient H x‖ :=
              div_nonneg (mul_nonneg (C.hχ_nonneg j x) (hβ_nonneg x)) (norm_nonneg _)
            rw [Real.norm_of_nonneg hnn, div_eq_mul_inv]
            calc (C.χ j x * β x) * ‖gradient H x‖⁻¹
                ≤ (1 * 1) * C.c_g⁻¹ :=
                  mul_le_mul
                    (mul_le_mul (C.hχ_le_one j x) (hβ_le_one x) (hβ_nonneg x) zero_le_one)
                    (inv_anti₀ C.hc_g_pos (C.hc_g_le j x hx.1))
                    (inv_nonneg.mpr (norm_nonneg _))
                    (by norm_num)
              _ = C.c_g⁻¹ := by ring
          have hmeas_le : ((μHE[m] : Measure (E (m + 1))) (S_j ∩ O)).toReal ≤ (μ_cov O).toReal := by
            refine ENNReal.toReal_mono (measure_ne_top μ_cov O) ?_
            rw [Measure.restrict_apply hO_open.measurableSet, Set.inter_comm O U_surf]
            exact measure_mono (Set.inter_subset_inter_left O (subset_iUnion (fun l : Fin C.k => (C.charts l).openSet ∩ H ⁻¹' {E₀}) j))
          calc ∫ x in S_j ∩ O, (C.χ j x * β x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))
              ≤ ‖∫ x in S_j ∩ O, (C.χ j x * β x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))‖ := le_abs_self _
            _ ≤ C.c_g⁻¹ * ((μHE[m] : Measure (E (m + 1))) (S_j ∩ O)).toReal := hbd
            _ ≤ C.c_g⁻¹ * (μ_cov O).toReal := mul_le_mul_of_nonneg_left hmeas_le (inv_nonneg.mpr C.hc_g_pos.le)
      _ = (C.k : ℝ) * (C.c_g⁻¹ * (μ_cov O).toReal) := by simp [Finset.sum_const]
  have h_β_lim_lt :
      M * (∑ j : Fin C.k, ∫ x in (C.charts j).openSet ∩ H ⁻¹' {E₀}, (C.χ j x * β x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))) <
        ε / 4 := by
    have hnn_term : (0 : ℝ) ≤ C.c_g⁻¹ * (μ_cov O).toReal :=
      mul_nonneg (inv_nonneg.mpr C.hc_g_pos.le) ENNReal.toReal_nonneg
    calc M * (∑ j : Fin C.k, ∫ x in (C.charts j).openSet ∩ H ⁻¹' {E₀}, (C.χ j x * β x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))))
        ≤ M * ((C.k : ℝ) * (C.c_g⁻¹ * (μ_cov O).toReal)) := by gcongr
      _ ≤ M * (((C.k : ℝ) + 1) * (C.c_g⁻¹ * (μ_cov O).toReal)) := by nlinarith
      _ = C_err * (μ_cov O).toReal := by simp only [C_err]; ring
      _ < C_err * ε_m := mul_lt_mul_of_pos_left hμO_toReal hC_err_pos
      _ = ε / 4 := hCerr_mul
  have h_β_ev : ∀ᶠ δ in 𝓝[>] 0,
      M * (∑ j : Fin C.k, (1 / δ) * ∫ x in (C.charts j).openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ), C.χ j x * β x ∂volume) < ε / 2 := by
    have hlim := (tendsto_finsetSum Finset.univ fun j _ =>
      (C.charts j).tendsto_shell_eq_surface hH (g := fun x => C.χ j x * β x) ((C.hχ_cont j).mul hβ_cont)).const_mul M
    filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / 4) (by linarith)] with δ hδ
    rw [Real.dist_eq, abs_lt] at hδ
    linarith [hδ.2, h_β_lim_lt]
  -- 3. Surface remainder bound for β * f
  have h_surf_rem :
      |∫ x in energySurface Γ H E₀, (β x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))| < ε / 4 := by
    have h_eq_O : ∫ x in energySurface Γ H E₀, (β x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) =
        ∫ x in energySurface Γ H E₀ ∩ O, (β x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) := by
      rw [← integral_indicator hSurf_meas, ← integral_indicator (hSurf_meas.inter hO_open.measurableSet)]
      congr 1; ext x
      by_cases hxO : x ∈ O
      · by_cases hxS : x ∈ energySurface Γ H E₀
        · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem (Set.mem_inter hxS hxO)]
        · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem (fun h => hxS h.1)]
      · by_cases hxS : x ∈ energySurface Γ H E₀
        · rw [Set.indicator_of_mem hxS, Set.indicator_of_notMem (fun h => hxO h.2), hβ_zero x hxO, zero_mul, zero_div]
        · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem (fun h => hxS h.1)]
    rw [h_eq_O]
    have hSurfO_fin : (μHE[m] : Measure (E (m + 1))) (energySurface Γ H E₀ ∩ O) < ⊤ :=
      lt_of_le_of_lt (measure_mono (inter_subset_left.trans (hSurf_sub_KE.trans C.hKE_sub_Usurf))) C.hU_surf_lt_top
    have hbd : ‖∫ x in energySurface Γ H E₀ ∩ O, (β x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))‖ ≤
        (M / C.c_g) * ((μHE[m] : Measure (E (m + 1))) (energySurface Γ H E₀ ∩ O)).toReal := by
      refine (norm_setIntegral_le_of_norm_le_const_ae' (C := M / C.c_g) hSurfO_fin ?_).trans (by simp [Measure.real])
      filter_upwards with x hx
      rw [norm_div, norm_mul, norm_norm, Real.norm_of_nonneg (hβ_nonneg x), Real.norm_eq_abs]
      have hden : C.c_g ≤ ‖gradient H x‖ := by
        obtain ⟨j, hj⟩ := mem_iUnion.mp (C.hKE_sub_Usurf (hSurf_sub_KE hx.1))
        exact C.hc_g_le j x hj
      have hnum : β x * |f x| ≤ M := by
        calc β x * |f x| ≤ 1 * M := by
              gcongr
              · exact hβ_le_one x
              · exact hf_le_M x (hKE_sub_Ka (hSurf_sub_KE hx.1))
          _ = M := one_mul M
      exact div_le_div₀ hM_pos.le hnum C.hc_g_pos hden
    have hmeas_le : ((μHE[m] : Measure (E (m + 1))) (energySurface Γ H E₀ ∩ O)).toReal ≤ (μ_cov O).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top μ_cov O) ?_
      rw [Measure.restrict_apply hO_open.measurableSet, Set.inter_comm O U_surf]
      exact measure_mono (Set.inter_subset_inter_left O (hSurf_sub_KE.trans C.hKE_sub_Usurf))
    have hMC_le : M / C.c_g ≤ C_err := by
      apply div_le_div_of_nonneg_right _ C.hc_g_pos.le
      nlinarith [Nat.cast_nonneg (α := ℝ) C.k, hM_pos]
    calc |∫ x in energySurface Γ H E₀ ∩ O, (β x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))|
        ≤ (M / C.c_g) * ((μHE[m] : Measure (E (m + 1))) (energySurface Γ H E₀ ∩ O)).toReal := by
          simpa [Real.norm_eq_abs] using hbd
      _ ≤ (M / C.c_g) * (μ_cov O).toReal := mul_le_mul_of_nonneg_left hmeas_le (div_nonneg hM_pos.le C.hc_g_pos.le)
      _ ≤ C_err * (μ_cov O).toReal := mul_le_mul_of_nonneg_right hMC_le ENNReal.toReal_nonneg
      _ < C_err * ε_m := mul_lt_mul_of_pos_left hμO_toReal hC_err_pos
      _ = ε / 4 := hCerr_mul
  -- 4. Combine for small δ > 0
  obtain ⟨δ_w, hδ_w_pos, hδ_w_sub⟩ := eventually_shell_subset_open hH.continuous ha hKa_comp
    (C.hW₁_open.inter hW₂_open) (fun x hx => ⟨C.hKE_sub_W₁ hx, hKE_sub_W₂ hx⟩)
  filter_upwards [h_αf_ev, h_β_ev, Ioo_mem_nhdsGT (lt_min ha hδ_w_pos)] with δ hαf hβ_bd hδ
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ < a := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδw : δ < δ_w := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hshell_meas : MeasurableSet (energyShell Γ H E₀ δ) :=
    hΓ.inter (isClosed_Icc.preimage hH.continuous).measurableSet
  have hshell_sub_Ka : energyShell Γ H E₀ δ ⊆ closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a) :=
    fun x hx => ⟨subset_closure hx.1, hx.2.1, le_trans hx.2.2 (by linarith)⟩
  have hshell_sub_W : energyShell Γ H E₀ δ ⊆ C.W₁ ∩ W₂ :=
    fun x hx => hδ_w_sub δ ⟨hδ0, hδw⟩ ⟨subset_closure hx.1, hx.2⟩
  have h_split_shell :
      ∫ x in energyShell Γ H E₀ δ, f x ∂volume =
        (∫ x in energyShell Γ H E₀ δ, α x * f x ∂volume) +
        (∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume) := by
    have h1 : IntegrableOn (fun x => α x * f x) (energyShell Γ H E₀ δ) volume :=
      ((hα_cont.mul hf).continuousOn.integrableOn_compact hKa_comp).mono_set hshell_sub_Ka
    have h2 : IntegrableOn (fun x => β x * f x) (energyShell Γ H E₀ δ) volume :=
      ((hβ_cont.mul hf).continuousOn.integrableOn_compact hKa_comp).mono_set hshell_sub_Ka
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun hshell_meas fun x hx => ?_
    rw [← add_mul, hαβ_sum x (hshell_sub_W hx).2, one_mul]
  have h_split_surf :
      ∫ x in energySurface Γ H E₀, f x / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) =
        (∫ x in energySurface Γ H E₀, (α x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))) +
        (∫ x in energySurface Γ H E₀, (β x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))) := by
    have h1 : IntegrableOn (fun x => (α x * f x) / ‖gradient H x‖) (energySurface Γ H E₀) (μHE[m] : Measure (E (m + 1))) :=
      C.integrableOn_surface hΓ hH ha hKa_comp (g := fun x => α x * f x) (hα_cont.mul hf)
    have h2 : IntegrableOn (fun x => (β x * f x) / ‖gradient H x‖) (energySurface Γ H E₀) (μHE[m] : Measure (E (m + 1))) :=
      C.integrableOn_surface hΓ hH ha hKa_comp (g := fun x => β x * f x) (hβ_cont.mul hf)
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun hSurf_meas fun x hx => ?_
    rw [← add_div, ← add_mul, hαβ_sum x (hKE_sub_W₂ (hSurf_sub_KE hx)), one_mul]
  have h_shell_rem :
      |(1 / δ) * ∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume| < ε / 2 := by
    have h1 : |∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume| ≤
        M * ∫ x in energyShell Γ H E₀ δ, β x ∂volume := by
      have hint_β : IntegrableOn β (energyShell Γ H E₀ δ) volume :=
        (hβ_cont.continuousOn.integrableOn_compact hKa_comp).mono_set hshell_sub_Ka
      calc |∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume|
          ≤ ∫ x in energyShell Γ H E₀ δ, |β x * f x| ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ x in energyShell Γ H E₀ δ, M * β x ∂volume := by
            refine setIntegral_mono_on (((hβ_cont.mul hf).abs.continuousOn.integrableOn_compact hKa_comp).mono_set hshell_sub_Ka)
              (hint_β.const_mul M) hshell_meas fun x hx => ?_
            rw [abs_mul, abs_of_nonneg (hβ_nonneg x), mul_comm M]
            exact mul_le_mul_of_nonneg_left (hf_le_M x (hshell_sub_Ka hx)) (hβ_nonneg x)
        _ = M * ∫ x in energyShell Γ H E₀ δ, β x ∂volume := integral_const_mul M _
    have h2 : ∫ x in energyShell Γ H E₀ δ, β x ∂volume ≤
        ∑ j : Fin C.k, ∫ x in (C.charts j).openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ), C.χ j x * β x ∂volume := by
      have h_sum_eq : ∫ x in energyShell Γ H E₀ δ, β x ∂volume =
          ∑ j : Fin C.k, ∫ x in energyShell Γ H E₀ δ, C.χ j x * β x ∂volume := by
        have hint_j : ∀ j : Fin C.k, IntegrableOn (fun x => C.χ j x * β x) (energyShell Γ H E₀ δ) volume :=
          fun j => (((C.hχ_cont j).mul hβ_cont).continuousOn.integrableOn_compact hKa_comp).mono_set hshell_sub_Ka
        rw [← integral_finsetSum Finset.univ fun j _ => hint_j j]
        refine setIntegral_congr_fun hshell_meas fun x hx => ?_
        rw [← Finset.sum_mul, C.hχ_sum x (hshell_sub_W hx).1, one_mul]
      rw [h_sum_eq]
      refine Finset.sum_le_sum fun j _ => ?_
      have h_inter : ∫ x in energyShell Γ H E₀ δ, C.χ j x * β x ∂volume =
          ∫ x in energyShell Γ H E₀ δ ∩ (C.charts j).openSet, C.χ j x * β x ∂volume := by
        rw [← integral_indicator hshell_meas,
          ← integral_indicator (hshell_meas.inter (C.charts j).isOpen_openSet.measurableSet)]
        congr 1; ext x
        by_cases hxO : x ∈ (C.charts j).openSet
        · by_cases hxS : x ∈ energyShell Γ H E₀ δ
          · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem (Set.mem_inter hxS hxO)]
          · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem (fun h => hxS h.1)]
        · by_cases hxS : x ∈ energyShell Γ H E₀ δ
          · rw [Set.indicator_of_mem hxS, Set.indicator_of_notMem (fun h => hxO h.2), C.hχ_zero j x hxO, zero_mul]
          · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem (fun h => hxS h.1)]
      rw [h_inter]
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun x => mul_nonneg (C.hχ_nonneg j x) (hβ_nonneg x))
        (Eventually.of_forall fun x hx => ⟨hx.2, hx.1.2⟩)
      have hKj : IsCompact ((C.charts j).e.symm '' ((splitCLE (C.charts j).i).symm ''
          (Metric.closedBall (C.charts j).y₀ (C.charts j).ρ ×ˢ Icc (E₀ - (C.charts j).r) (E₀ + (C.charts j).r)))) := by
        have h1c : IsCompact ((splitCLE (C.charts j).i).symm ''
            (Metric.closedBall (C.charts j).y₀ (C.charts j).ρ ×ˢ Icc (E₀ - (C.charts j).r) (E₀ + (C.charts j).r))) :=
          ((isCompact_closedBall _ _).prod isCompact_Icc).image (splitCLE (C.charts j).i).symm.continuous
        exact h1c.image_of_continuousOn ((C.charts j).e.continuousOn_invFun.mono (C.charts j).h_box)
      have hsub_Kj : (C.charts j).openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ) ⊆
          (C.charts j).e.symm '' ((splitCLE (C.charts j).i).symm ''
            (Metric.closedBall (C.charts j).y₀ (C.charts j).ρ ×ˢ Icc (E₀ - (C.charts j).r) (E₀ + (C.charts j).r))) :=
        inter_subset_left.trans (Set.image_mono (Set.image_mono (C.charts j).box_ball_subset_closed))
      exact (((C.hχ_cont j).mul hβ_cont).continuousOn.integrableOn_compact hKj).mono_set hsub_Kj
    calc |(1 / δ) * ∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume|
        = (1 / δ) * |∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume| := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hδ0)]
      _ ≤ (1 / δ) * (M * ∫ x in energyShell Γ H E₀ δ, β x ∂volume) := by gcongr
      _ ≤ (1 / δ) * (M * ∑ j : Fin C.k, ∫ x in (C.charts j).openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ), C.χ j x * β x ∂volume) := by gcongr
      _ = M * ∑ j : Fin C.k, (1 / δ) * ∫ x in (C.charts j).openSet ∩ H ⁻¹' Icc E₀ (E₀ + δ), C.χ j x * β x ∂volume := by
          rw [← Finset.mul_sum]; ring
      _ < ε / 2 := hβ_bd
  rw [Real.dist_eq, h_split_shell, h_split_surf, mul_add]
  have h_tri :
      ((1 / δ) * ∫ x in energyShell Γ H E₀ δ, α x * f x ∂volume +
          (1 / δ) * ∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume) -
        (∫ x in energySurface Γ H E₀, (α x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) +
          ∫ x in energySurface Γ H E₀, (β x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))) =
      ((1 / δ) * ∫ x in energyShell Γ H E₀ δ, α x * f x ∂volume -
          ∫ x in energySurface Γ H E₀, (α x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))) +
      ((1 / δ) * ∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume) -
      (∫ x in energySurface Γ H E₀, (β x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))) := by ring
  rw [h_tri]
  have h_abs1 := abs_sub
    (((1 / δ) * ∫ x in energyShell Γ H E₀ δ, α x * f x ∂volume -
        ∫ x in energySurface Γ H E₀, (α x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))) +
      ((1 / δ) * ∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume))
    (∫ x in energySurface Γ H E₀, (β x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))))
  have h_abs2 := abs_add_le
    ((1 / δ) * ∫ x in energyShell Γ H E₀ δ, α x * f x ∂volume -
      ∫ x in energySurface Γ H E₀, (α x * f x) / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))))
    ((1 / δ) * ∫ x in energyShell Γ H E₀ δ, β x * f x ∂volume)
  linarith

end ChartCover

lemma shell_limit_succ (m : ℕ) (Γ : Set (E (m + 1))) (hΓ : MeasurableSet Γ)
    (H : E (m + 1) → ℝ) (hH : ContDiff ℝ 1 H) (E₀ : ℝ)
    (hnonempty : (interior Γ ∩ H ⁻¹' {E₀}).Nonempty)
    (hgrad : ∀ x ∈ closure Γ ∩ H ⁻¹' {E₀}, gradient H x ≠ 0)
    (hcomp_ex : ∃ a : ℝ, 0 < a ∧ IsCompact (closure Γ ∩ H ⁻¹' Icc E₀ (E₀ + a)))
    (hfront : (μHE[m] : Measure (E (m + 1))) (frontier Γ ∩ H ⁻¹' {E₀}) = 0) :
    0 < liouvilleMeasure Γ H E₀ Set.univ ∧
    liouvilleMeasure Γ H E₀ Set.univ < ⊤ ∧
    IsProbabilityMeasure (microcanonicalMeasure Γ H E₀) ∧
    microcanonicalMeasure Γ H E₀ (energySurface Γ H E₀)ᶜ = 0 ∧
    ∀ f : E (m + 1) → ℝ, Continuous f →
      (∫ x, f x ∂(liouvilleMeasure Γ H E₀) =
        ∫ x in energySurface Γ H E₀, f x / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1)))) ∧
      Tendsto (fun δ : ℝ => (1 / δ) * ∫ x in energyShell Γ H E₀ δ, f x ∂volume)
        (𝓝[>] 0) (𝓝 (∫ x, f x ∂(liouvilleMeasure Γ H E₀))) ∧
      Tendsto (fun δ : ℝ => (liouvilleMeasure Γ H E₀ Set.univ).toReal⁻¹ *
          ((1 / δ) * ∫ x in energyShell Γ H E₀ δ, f x ∂volume))
        (𝓝[>] 0) (𝓝 (∫ x, f x ∂(microcanonicalMeasure Γ H E₀))) ∧
      Tendsto (fun δ : ℝ => (∫ x in energyShell Γ H E₀ δ, f x ∂volume) /
          (volume (energyShell Γ H E₀ δ)).toReal)
        (𝓝[>] 0) (𝓝 (∫ x, f x ∂(microcanonicalMeasure Γ H E₀))) := by
  obtain ⟨a, ha, hKa_comp⟩ := hcomp_ex
  obtain ⟨C⟩ := exists_chartCover hH ha hnonempty hgrad hKa_comp
  have hSurf_sub_KE : energySurface Γ H E₀ ⊆ closure Γ ∩ H ⁻¹' {E₀} :=
    fun x hx => ⟨subset_closure hx.1, hx.2⟩
  have hSurf_meas : MeasurableSet (energySurface Γ H E₀) :=
    hΓ.inter (isClosed_singleton.preimage hH.continuous).measurableSet
  -- Finiteness of liouvilleMeasure Γ H E₀
  have hLiouv_lt_top : liouvilleMeasure Γ H E₀ Set.univ < ⊤ := by
    simp only [liouvilleMeasure, Nat.add_sub_cancel, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    calc ∫⁻ x in energySurface Γ H E₀, ENNReal.ofReal ‖gradient H x‖⁻¹ ∂(μHE[m] : Measure (E (m + 1)))
        ≤ ∫⁻ x in energySurface Γ H E₀, ENNReal.ofReal C.c_g⁻¹ ∂(μHE[m] : Measure (E (m + 1))) := by
          refine setLIntegral_mono' hSurf_meas fun x hx => ENNReal.ofReal_le_ofReal ?_
          obtain ⟨j, hj⟩ := mem_iUnion.mp (C.hKE_sub_Usurf (hSurf_sub_KE hx))
          exact inv_anti₀ C.hc_g_pos (C.hc_g_le j x hj)
      _ = ENNReal.ofReal C.c_g⁻¹ * (μHE[m] : Measure (E (m + 1))) (energySurface Γ H E₀) :=
          setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_of_le_of_lt (measure_mono (hSurf_sub_KE.trans C.hKE_sub_Usurf)) C.hU_surf_lt_top)
  -- Positivity of liouvilleMeasure Γ H E₀
  have hLiouv_pos : 0 < liouvilleMeasure Γ H E₀ Set.univ := by
    obtain ⟨x₀, hx₀_int, hx₀_H⟩ := hnonempty
    obtain ⟨c₀, hc₀_mem⟩ := exists_localChart hH hx₀_H (hgrad x₀ ⟨interior_subset_closure hx₀_int, hx₀_H⟩)
    have hx₀_surf : x₀ ∈ c₀.openSet ∩ H ⁻¹' {E₀} := ⟨c₀.innerSet_subset_openSet hc₀_mem, hx₀_H⟩
    rw [c₀.openSet_inter_surface] at hx₀_surf
    obtain ⟨y₀', hy₀'_ball, hy₀'_eq⟩ := hx₀_surf
    have hcont_g : ContinuousAt c₀.graph y₀' :=
      (c₀.contDiffAt_graph (Metric.ball_subset_closedBall hy₀'_ball)).continuousAt
    have hnhds : c₀.graph ⁻¹' interior Γ ∈ 𝓝 y₀' :=
      hcont_g.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa [hy₀'_eq] using hx₀_int))
    have hnhds2 : c₀.graph ⁻¹' interior Γ ∩ Metric.ball c₀.y₀ c₀.ρ ∈ 𝓝 y₀' :=
      Filter.inter_mem hnhds (Metric.isOpen_ball.mem_nhds hy₀'_ball)
    obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds2
    have hball_sub_B : Metric.ball y₀' ε₀ ⊆ Metric.ball c₀.y₀ c₀.ρ :=
      hε₀_sub.trans inter_subset_right
    have hgraph_sub_Surf : c₀.graph '' Metric.ball y₀' ε₀ ⊆ energySurface Γ H E₀ := by
      rintro x ⟨y, hy, rfl⟩
      exact ⟨interior_subset (hε₀_sub hy).1, c₀.H_graph (Metric.ball_subset_closedBall (hball_sub_B hy))⟩
    have hgrad_upper_ex : ∃ M_g : ℝ, 0 < M_g ∧ ∀ y ∈ Metric.closedBall c₀.y₀ c₀.ρ,
        ‖gradient H (c₀.graph y)‖ ≤ M_g := by
      have hcont_norm : ContinuousOn (fun y => ‖gradient H (c₀.graph y)‖) (Metric.closedBall c₀.y₀ c₀.ρ) :=
        (continuous_norm.comp (continuous_gradient_of_contDiff hH)).comp_continuousOn
          (fun y hy => (c₀.contDiffAt_graph hy).continuousAt.continuousWithinAt)
      obtain ⟨M, hM⟩ := (isCompact_closedBall c₀.y₀ c₀.ρ).exists_bound_of_continuousOn hcont_norm
      refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy => ?_⟩
      exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y hy)).trans (le_max_left _ _)
    obtain ⟨M_g, hMg_pos, hMg_le⟩ := hgrad_upper_ex
    have hmeas_pos : 0 < (μHE[m] : Measure (E (m + 1))) (c₀.graph '' Metric.ball y₀' ε₀) := by
      rw [c₀.euclideanHausdorffMeasure_graph_image hH hball_sub_B Metric.isOpen_ball.measurableSet]
      have h1 : volume (Metric.ball y₀' ε₀) ≤
          ∫⁻ y in Metric.ball y₀' ε₀,
            ENNReal.ofReal (‖gradient H (c₀.graph y)‖ / |(gradient H (c₀.graph y)).ofLp c₀.i|) ∂volume := by
        rw [← one_mul (volume (Metric.ball y₀' ε₀)), ← setLIntegral_const]
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ?_
        have hgi : 0 < |(gradient H (c₀.graph y)).ofLp c₀.i| :=
          abs_pos.mpr (c₀.h_grad (y, E₀) ⟨Metric.ball_subset_closedBall (hball_sub_B hy),
            ⟨by linarith [c₀.hr], by linarith [c₀.hr]⟩⟩)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_div hgi).mpr (abs_coord_le_norm c₀.i _))
      exact lt_of_lt_of_le (Metric.measure_ball_pos volume y₀' hε₀_pos) h1
    simp only [liouvilleMeasure, Nat.add_sub_cancel, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have h_low : ENNReal.ofReal M_g⁻¹ * (μHE[m] : Measure (E (m + 1))) (c₀.graph '' Metric.ball y₀' ε₀) ≤
        ∫⁻ x in energySurface Γ H E₀, ENNReal.ofReal ‖gradient H x‖⁻¹ ∂(μHE[m] : Measure (E (m + 1))) := by
      calc ENNReal.ofReal M_g⁻¹ * (μHE[m] : Measure (E (m + 1))) (c₀.graph '' Metric.ball y₀' ε₀)
          = ∫⁻ _ in c₀.graph '' Metric.ball y₀' ε₀, ENNReal.ofReal M_g⁻¹ ∂(μHE[m] : Measure (E (m + 1))) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in c₀.graph '' Metric.ball y₀' ε₀, ENNReal.ofReal ‖gradient H x‖⁻¹ ∂(μHE[m] : Measure (E (m + 1))) := by
            refine setLIntegral_mono' (c₀.measurableSet_graph_image hball_sub_B Metric.isOpen_ball.measurableSet hH.continuous) ?_
            rintro _ ⟨y, hy, rfl⟩
            apply ENNReal.ofReal_le_ofReal
            have hpos : 0 < ‖gradient H (c₀.graph y)‖ := by
              have hgi := c₀.h_grad (y, E₀) ⟨Metric.ball_subset_closedBall (hball_sub_B hy),
                ⟨by linarith [c₀.hr], by linarith [c₀.hr]⟩⟩
              exact lt_of_lt_of_le (abs_pos.mpr hgi) (abs_coord_le_norm c₀.i _)
            exact inv_anti₀ hpos (hMg_le y (Metric.ball_subset_closedBall (hball_sub_B hy)))
        _ ≤ ∫⁻ x in energySurface Γ H E₀, ENNReal.ofReal ‖gradient H x‖⁻¹ ∂(μHE[m] : Measure (E (m + 1))) :=
            lintegral_mono_set hgraph_sub_Surf
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hMg_pos)).ne' hmeas_pos.ne') h_low
  have hμ_prob : IsProbabilityMeasure (microcanonicalMeasure Γ H E₀) := by
    refine ⟨?_⟩
    simp only [microcanonicalMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hLiouv_pos.ne' hLiouv_lt_top.ne
  have hμ_supp : microcanonicalMeasure Γ H E₀ (energySurface Γ H E₀)ᶜ = 0 := by
    simp only [microcanonicalMeasure, liouvilleMeasure, Measure.smul_apply, smul_eq_mul]
    have h0 : (((μHE[m] : Measure (E (m + 1))).restrict (energySurface Γ H E₀)).withDensity
        (fun x => ENNReal.ofReal ‖gradient H x‖⁻¹)) (energySurface Γ H E₀)ᶜ = 0 := by
      apply withDensity_absolutelyContinuous _ _
      rw [Measure.restrict_apply hSurf_meas.compl, Set.compl_inter_self, measure_empty]
    simp [h0]
  have h_int_liouville : ∀ f : E (m + 1) → ℝ,
      ∫ x, f x ∂(liouvilleMeasure Γ H E₀) =
        ∫ x in energySurface Γ H E₀, f x / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) := by
    intro f
    have hmeas_d : Measurable (fun x : E (m + 1) => ENNReal.ofReal ‖gradient H x‖⁻¹) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_norm.comp (continuous_gradient_of_contDiff hH)).measurable.inv)
    simp only [liouvilleMeasure, Nat.add_sub_cancel]
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _)), smul_eq_mul, inv_mul_eq_div]
  refine ⟨hLiouv_pos, hLiouv_lt_top, hμ_prob, hμ_supp, fun f hf => ?_⟩
  have h1 : ∫ x, f x ∂(liouvilleMeasure Γ H E₀) =
      ∫ x in energySurface Γ H E₀, f x / ‖gradient H x‖ ∂(μHE[m] : Measure (E (m + 1))) :=
    h_int_liouville f
  have h2 : Tendsto (fun δ : ℝ => (1 / δ) * ∫ x in energyShell Γ H E₀ δ, f x ∂volume)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂(liouvilleMeasure Γ H E₀))) := by
    rw [h1]
    exact C.shell_limit_general hΓ hH ha hKa_comp hfront hf
  have h_micro_int : ∫ x, f x ∂(microcanonicalMeasure Γ H E₀) =
      (liouvilleMeasure Γ H E₀ Set.univ).toReal⁻¹ * ∫ x, f x ∂(liouvilleMeasure Γ H E₀) := by
    simp only [microcanonicalMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have h3 : Tendsto (fun δ : ℝ => (liouvilleMeasure Γ H E₀ Set.univ).toReal⁻¹ *
      ((1 / δ) * ∫ x in energyShell Γ H E₀ δ, f x ∂volume))
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂(microcanonicalMeasure Γ H E₀))) := by
    rw [h_micro_int]
    exact h2.const_mul _
  have h4 : Tendsto (fun δ : ℝ => (∫ x in energyShell Γ H E₀ δ, f x ∂volume) /
      (volume (energyShell Γ H E₀ δ)).toReal)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂(microcanonicalMeasure Γ H E₀))) := by
    have h_vol_lim : Tendsto (fun δ : ℝ => (1 / δ) * (volume (energyShell Γ H E₀ δ)).toReal)
        (𝓝[>] 0) (𝓝 (liouvilleMeasure Γ H E₀ Set.univ).toReal) := by
      have hconst := C.shell_limit_general hΓ hH ha hKa_comp hfront (f := fun _ => (1 : ℝ)) continuous_const
      rw [← h_int_liouville] at hconst
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one] at hconst
      exact hconst
    have hZ_pos : 0 < (liouvilleMeasure Γ H E₀ Set.univ).toReal :=
      ENNReal.toReal_pos hLiouv_pos.ne' hLiouv_lt_top.ne
    have hdiv := h2.div h_vol_lim hZ_pos.ne'
    have hlim_eq : (∫ x, f x ∂(liouvilleMeasure Γ H E₀)) / (liouvilleMeasure Γ H E₀ Set.univ).toReal =
        ∫ x, f x ∂(microcanonicalMeasure Γ H E₀) := by
      rw [h_micro_int, inv_mul_eq_div]
    rw [hlim_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_ne : (1 / δ : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hδ)
    exact mul_div_mul_left _ _ hδ_ne
  exact ⟨h1, h2, h3, h4⟩

end

end OMA.P_mo_449468_c3

theorem OMA.solution : type_of% @OMA.S_mo_449468_c3.main := by
  intro n hn Γ hΓ H hH E₀ hne hgrad hcomp hfront
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using
    OMA.P_mo_449468_c3.shell_limit_succ m Γ hΓ H hH E₀ hne hgrad hcomp hfront
