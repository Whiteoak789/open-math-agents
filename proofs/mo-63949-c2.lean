import OMAStatements.S_mo_63949_c2
-- Problem: mo-63949-c2
-- Upstream: open-math-agents statements/mo-63949-c2.lean (declaration OMA.S_mo_63949_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Explicit Fréchet Hessian of the Euclidean distance function, Cauchy-Schwarz positive semidefiniteness, strict positive definiteness for non-collinear displacements, and collinear degeneracy. -/
namespace OMA.P1
open OMA.S_mo_63949_c2

private lemma hasFDerivAt_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p z : E) (hz : z ≠ p) :
    HasFDerivAt (fun w => ‖w - p‖) (‖z - p‖⁻¹ • innerSL ℝ (z - p)) z := by
  have hne : z - p ≠ 0 := sub_ne_zero.mpr hz
  have hnp : 0 < ‖z - p‖ := norm_pos_iff.mpr hne
  have h1 : HasFDerivAt (fun w : E => w - p) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const p
  have hsq : HasFDerivAt (fun w : E => ‖w - p‖ ^ 2) ((2 : ℕ) • innerSL ℝ (z - p)) z := by
    have := h1.norm_sq
    simpa using this
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖z - p‖ ^ 2))) (‖z - p‖ ^ 2) :=
    Real.hasDerivAt_sqrt (by positivity)
  have hcomp : HasFDerivAt (fun w : E => Real.sqrt (‖w - p‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖z - p‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ (z - p))) z :=
    hsqrt.comp_hasFDerivAt z hsq
  have hfun : (fun w : E => Real.sqrt (‖w - p‖ ^ 2)) = fun w : E => ‖w - p‖ := by
    ext w; exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq (norm_nonneg _)] at hcomp
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    smul_eq_mul]
  field_simp [ne_of_gt hnp]

private lemma fderiv_norm_sub_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p x : E) (hx : x ≠ p) :
    (fun z => fderiv ℝ (fun w => ‖w - p‖) z) =ᶠ[nhds x]
      (fun z => ‖z - p‖⁻¹ • innerSL ℝ (z - p)) := by
  have hopen : IsOpen ({z : E | z ≠ p}) := isOpen_ne
  filter_upwards [hopen.mem_nhds hx] with z hz
  exact (hasFDerivAt_norm_sub p z hz).fderiv

private lemma hessDist_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p x : E) (hx : x ≠ p) (u v : E) :
    hessDist p x u v =
      ‖x - p‖⁻¹ * (inner ℝ u v - ‖x - p‖⁻¹ ^ 2 * inner ℝ (x - p) u * inner ℝ (x - p) v) := by
  unfold hessDist
  rw [(fderiv_norm_sub_eventuallyEq p x hx).fderiv_eq]
  have hne : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hnorm_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr hne
  have hnorm_ne : ‖x - p‖ ≠ 0 := ne_of_gt hnorm_pos
  have hf : HasFDerivAt (fun z => ‖z - p‖) (‖x - p‖⁻¹ • innerSL ℝ (x - p)) x :=
    hasFDerivAt_norm_sub p x hx
  have hinv : HasFDerivAt (fun z => ‖z - p‖⁻¹)
      (-(‖x - p‖ ^ 2)⁻¹ • (‖x - p‖⁻¹ • innerSL ℝ (x - p))) x :=
    (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt x hf
  have hg : HasFDerivAt (fun z => innerSL ℝ (z - p)) (innerSL ℝ) x := by
    have hsub : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const p
    have hc := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp x hsub
    simpa [Function.comp_def] using hc
  have hsmul := hinv.fun_smul hg
  rw [hsmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, neg_mul]
  change _ = _
  rw [show ((innerSL ℝ) u) v = inner ℝ u v from rfl]
  field_simp [hnorm_ne]
  ring

private lemma hessDist_self_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p x v : E) (hx : x ≠ p) :
    0 ≤ hessDist p x v v := by
  rw [hessDist_eq p x hx v v]
  have hne : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hnp : 0 < ‖x - p‖ := norm_pos_iff.mpr hne
  have hcs : |inner ℝ (x - p) v| ≤ ‖x - p‖ * ‖v‖ := abs_real_inner_le_norm (x - p) v
  have hsq : inner ℝ (x - p) v ^ 2 ≤ ‖x - p‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 : |inner ℝ (x - p) v| ^ 2 ≤ (‖x - p‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow] at h1
    exact h1
  have hinner : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  rw [hinner]
  have h1 : ‖x - p‖⁻¹ ^ 2 * inner ℝ (x - p) v * inner ℝ (x - p) v ≤ ‖v‖ ^ 2 := by
    have hmul : ‖x - p‖⁻¹ ^ 2 * (inner ℝ (x - p) v ^ 2) ≤ ‖x - p‖⁻¹ ^ 2 * (‖x - p‖ ^ 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hcancel : ‖x - p‖⁻¹ ^ 2 * (‖x - p‖ ^ 2 * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by
      field_simp [ne_of_gt hnp]
    linarith [show ‖x - p‖⁻¹ ^ 2 * inner ℝ (x - p) v * inner ℝ (x - p) v =
      ‖x - p‖⁻¹ ^ 2 * (inner ℝ (x - p) v ^ 2) by ring]
  exact mul_nonneg (by positivity) (by linarith)

private lemma hessDist_self_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p x v : E) (hx : x ≠ p) :
    hessDist p x v v = 0 → ∃ c : ℝ, v = c • (x - p) := by
  intro h0
  rw [hessDist_eq p x hx v v] at h0
  have hne : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hnp : 0 < ‖x - p‖ := norm_pos_iff.mpr hne
  have hinv_ne : ‖x - p‖⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hnp)
  have hbr : inner ℝ v v - ‖x - p‖⁻¹ ^ 2 * inner ℝ (x - p) v * inner ℝ (x - p) v = 0 :=
    (mul_eq_zero.mp h0).resolve_left hinv_ne
  let c : ℝ := ‖x - p‖⁻¹ ^ 2 * inner ℝ (x - p) v
  refine ⟨c, ?_⟩
  have hnorm0 : ‖v - c • (x - p)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq (x - p)]
    simp only [real_inner_comm v (x - p), conj_trivial, c]
    field_simp [ne_of_gt hnp] at hbr ⊢
    rw [real_inner_comm (x - p) v]
    linarith
  have hnorm : ‖v - c • (x - p)‖ = 0 := sq_eq_zero_iff.mp hnorm0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

theorem sol_aux :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      (∀ (p x : E), x ≠ p →
        (∀ u v : E, hessDist p x u v =
          ‖x - p‖⁻¹ * (inner ℝ u v - ‖x - p‖⁻¹ ^ 2 * inner ℝ (x - p) u * inner ℝ (x - p) v)) ∧
        (∀ v : E, hessDist p x (x - p) v = 0)) ∧
      (∀ (n : ℕ) (x : E) (pts : Fin n → E), (∀ i, pts i ≠ x) →
        let b : E → E → ℝ := fun u v => ∑ i : Fin n, hessDist (pts i) x u v
        (∀ v : E, 0 ≤ b v v) ∧
        ((∃ i j : Fin n, LinearIndependent ℝ ![x - pts i, x - pts j]) →
          (∀ v : E, v ≠ 0 → 0 < b v v) ∧ (∀ v : E, (∀ u : E, b v u = 0) → v = 0)) ∧
        ((∃ w : E, w ≠ 0 ∧ ∀ i : Fin n, ∃ c : ℝ, x - pts i = c • w) →
          ∃ w : E, w ≠ 0 ∧ ∀ u : E, b w u = 0)) := by
  intro E _ _
  have hpart1 : ∀ (p x : E), x ≠ p →
      (∀ u v : E, hessDist p x u v =
        ‖x - p‖⁻¹ * (inner ℝ u v - ‖x - p‖⁻¹ ^ 2 * inner ℝ (x - p) u * inner ℝ (x - p) v)) ∧
      (∀ v : E, hessDist p x (x - p) v = 0) := by
    intro p x hx
    refine ⟨hessDist_eq p x hx, fun v => ?_⟩
    rw [hessDist_eq p x hx (x - p) v, real_inner_self_eq_norm_sq]
    have hnp : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    field_simp [hnp]
    ring
  refine ⟨hpart1, fun n x pts hpts => ?_⟩
  intro b
  have hb_nn : ∀ v : E, 0 ≤ b v v := fun v =>
    Finset.sum_nonneg fun i _ => hessDist_self_nonneg (pts i) x v (Ne.symm (hpts i))
  refine ⟨hb_nn, ?_, ?_⟩
  · rintro ⟨i, j, hli⟩
    have hpos : ∀ v : E, v ≠ 0 → 0 < b v v := by
      intro v hv
      have hge := hb_nn v
      rcases eq_or_lt_of_le hge with h0 | hlt
      · exfalso
        have hall : ∀ k ∈ (Finset.univ : Finset (Fin n)), hessDist (pts k) x v v = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
            hessDist_self_nonneg (pts k) x v (Ne.symm (hpts k)))).mp h0.symm
        obtain ⟨ci, hci⟩ := hessDist_self_eq_zero_iff (pts i) x v (Ne.symm (hpts i))
          (hall i (Finset.mem_univ i))
        obtain ⟨cj, hcj⟩ := hessDist_self_eq_zero_iff (pts j) x v (Ne.symm (hpts j))
          (hall j (Finset.mem_univ j))
        have hrel : ci • (x - pts i) + (-cj) • (x - pts j) = 0 := by
          rw [neg_smul, ← hci, ← hcj, add_neg_cancel]
        have hsum : ∑ k : Fin 2, (![ci, -cj] k) • (![x - pts i, x - pts j] k) = 0 := by
          simpa [Fin.sum_univ_two] using hrel
        have hci0 : ci = 0 := by
          have := Fintype.linearIndependent_iff.mp hli ![ci, -cj] hsum 0
          simpa using this
        rw [hci0, zero_smul] at hci
        exact hv hci
      · exact hlt
    refine ⟨hpos, fun v hv => ?_⟩
    by_contra hne
    exact ne_of_gt (hpos v hne) (hv v)
  · rintro ⟨w, hw_ne, hcol⟩
    refine ⟨w, hw_ne, fun u => ?_⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨c, hc⟩ := hcol i
    have hne : x ≠ pts i := Ne.symm (hpts i)
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hc
      exact sub_ne_zero.mpr hne hc
    have h0 := (hpart1 (pts i) x hne).2 u
    rw [hessDist_eq (pts i) x hne (x - pts i) u] at h0
    rw [hessDist_eq (pts i) x hne w u]
    have hmul : c * (‖x - pts i‖⁻¹ *
        (inner ℝ w u - ‖x - pts i‖⁻¹ ^ 2 * inner ℝ (x - pts i) w * inner ℝ (x - pts i) u)) = 0 := by
      rw [← h0, hc]
      simp only [inner_smul_left, inner_smul_right, conj_trivial]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left hc_ne


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_63949_c2.main := OMA.P1.sol_aux
