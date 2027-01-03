import OMAStatements.S_mo_384866_c2
import Mathlib

open OMA.S_mo_384866_c2 Filter Topology Matrix

namespace VHS

variable {n : ℕ}

lemma H_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

lemma H_convex : Convex ℝ H := convex_halfSpace_im_gt 0

/-- uniform lower bound for a compact family of linearly independent frames -/
lemma frame_bound {r : ℕ} (e : Fin r → ℝ → V n) (he : ∀ i, ContinuousOn (e i) (Set.Icc 0 1))
    (hli : ∀ s ∈ Set.Icc (0 : ℝ) 1, LinearIndependent ℂ fun i => e i s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c : Fin r → ℂ, κ * ‖c‖ ≤ ‖∑ i, c i • e i s‖ := by
  let K : Set (ℝ × (Fin r → ℂ)) := Set.Icc 0 1 ×ˢ Metric.sphere 0 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  let G : ℝ × (Fin r → ℂ) → ℝ := fun p => ‖∑ i, p.2 i • e i p.1‖
  have hc : ContinuousOn G K := by
    refine ContinuousOn.norm (continuousOn_finsetSum _ fun i _ => ?_)
    have h1 : ContinuousOn (fun p : ℝ × (Fin r → ℂ) => p.2 i) K := by fun_prop
    have h2 : ContinuousOn (fun p : ℝ × (Fin r → ℂ) => e i p.1) K :=
      (he i).comp continuousOn_fst (fun p hp => hp.1)
    exact h1.smul h2
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun s hs c => ?_⟩
    by_cases hc0 : c = 0
    · simp [hc0]
    · exfalso
      have : ((s, ((‖c‖ : ℂ)⁻¹) • c) : ℝ × (Fin r → ℂ)) ∈ K := by
        refine ⟨hs, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hc0)]
      rw [h] at this; exact this
  · obtain ⟨⟨s0, c0⟩, hm, hmin⟩ := hK.exists_isMinOn h hc
    refine ⟨‖∑ i, c0 i • e i s0‖, ?_, fun s hs c => ?_⟩
    · rw [norm_pos_iff]
      intro h0
      have := Fintype.linearIndependent_iff.1 (hli s0 hm.1) c0 h0
      have h1 : c0 = 0 := funext this
      have h2 := hm.2
      rw [mem_sphere_zero_iff_norm] at h2
      simp only [h1, norm_zero] at h2
      exact zero_ne_one h2
    · by_cases hc0 : c = 0
      · simp [hc0]
      have hn : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have h1 : ((s, ((‖c‖ : ℂ)⁻¹) • c) : ℝ × (Fin r → ℂ)) ∈ K := by
        refine ⟨hs, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ hn.ne']
      have h2 : G (s0, c0) ≤ G (s, ((‖c‖ : ℂ)⁻¹) • c) := hmin h1
      simp only [G] at h2
      have h3 : ∑ i, (((‖c‖ : ℂ)⁻¹) • c) i • e i s = ((‖c‖ : ℂ)⁻¹) • ∑ i, c i • e i s := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_assoc]
      rw [h3, norm_smul, norm_inv, Complex.norm_real, norm_norm] at h2
      calc _ ≤ (‖c‖⁻¹ * ‖∑ i, c i • e i s‖) * ‖c‖ := mul_le_mul_of_nonneg_right h2 hn.le
        _ = _ := by field_simp

/-- A functional killing the fibre at one end kills it along a segment. -/
lemma annihilate {r : ℕ} {U : Set ℂ} (hU : IsOpen U) (e : Fin r → ℂ → V n)
    (he : ∀ i, DifferentiableOn ℂ (e i) U)
    (hli : ∀ τ ∈ U, LinearIndependent ℂ fun i => e i τ)
    (hd : ∀ i, ∀ τ ∈ U, deriv (e i) τ ∈ Submodule.span ℂ (Set.range fun i => e i τ))
    (x y : ℂ) (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s * (y - x) ∈ U)
    (l : V n →ₗ[ℂ] ℂ) (hl : ∀ i, l (e i x) = 0) : ∀ i, l (e i y) = 0 := by
  let γ : ℝ → ℂ := fun s => x + s * (y - x)
  have hγ : Continuous γ := by fun_prop
  have hγd : ∀ s : ℝ, HasDerivAt γ (y - x) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    exact ((h1.mul_const (y - x)).const_add x).congr_deriv (by ring)
  obtain ⟨κ, hκ, hκ'⟩ := frame_bound (fun i s => e i (γ s))
    (fun i => (he i).continuousOn.comp hγ.continuousOn hseg) (fun s hs => hli _ (hseg s hs))
  -- bound for the derivatives
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv (e i) (γ s)‖ ≤ M := by
    have h1 : ∀ i, ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv (e i) (γ s)‖ ≤ M := by
      intro i
      have h2 : ContinuousOn (deriv (e i)) U := ((he i).deriv hU).continuousOn
      exact isCompact_Icc.exists_bound_of_continuousOn (h2.comp hγ.continuousOn hseg)
    choose M hM using h1
    refine ⟨∑ i, |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i s hs => ?_⟩
    exact ((hM i s hs).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨M, hM0, hM⟩ := hM
  let L : V n →L[ℂ] ℂ := LinearMap.toContinuousLinearMap l
  have hL : ∀ v, L v = l v := fun _ => rfl
  let g : ℝ → (Fin r → ℂ) := fun s i => L (e i (γ s))
  let g' : ℝ → (Fin r → ℂ) := fun s i => L ((y - x) • deriv (e i) (γ s))
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    refine hasDerivAt_pi.2 fun i => ?_
    have h1 : HasDerivAt (e i) (deriv (e i) (γ s)) (γ s) :=
      ((he i).differentiableAt (hU.mem_nhds (hseg s hs))).hasDerivAt
    have h2 := h1.scomp s (hγd s)
    exact ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h2)
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖g' s‖ ≤ (r * (‖y - x‖ * (M / κ))) * ‖g s‖ + 0 := by
    intro s hs
    have hs' := Set.Ico_subset_Icc_self hs
    rw [add_zero, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hd i _ (hseg s hs'))
    have h1 : ‖c‖ ≤ M / κ := by
      rw [le_div_iff₀ hκ, mul_comm]
      refine (hκ' s hs' c).trans ?_
      rw [hc]; exact hM i s hs'
    have h2 : g' s i = (y - x) * ∑ j, c j * g s j := by
      simp only [g', g]
      rw [map_smul, smul_eq_mul, show deriv (e i) (γ s) = ∑ j, c j • e j (γ s) from hc.symm, map_sum]
      simp
    rw [h2, norm_mul]
    have h3 : ‖∑ j, c j * g s j‖ ≤ r * (M / κ * ‖g s‖) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ j ∈ Finset.univ, ‖c j * g s j‖ ≤ M / κ * ‖g s‖ := fun j _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm c j).trans h1) (norm_le_pi_norm (g s) j) (norm_nonneg _)
          (by positivity)
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      simp
    calc ‖y - x‖ * ‖∑ j, c j * g s j‖ ≤ ‖y - x‖ * (r * (M / κ * ‖g s‖)) := by gcongr
      _ = _ := by ring
  have h0 : ‖g 0‖ ≤ 0 := by
    have : g 0 = 0 := by
      funext i; simp only [g, γ, hL]; simp [hl i]
    rw [this, norm_zero]
  have hfin := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g')
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) h0 hbound 1 (by simp)
  rw [gronwallBound_ε0_δ0] at hfin
  have h1 : g 1 = 0 := norm_le_zero_iff.1 hfin
  intro i
  have h2 := congrFun h1 i
  simp only [g, γ, hL] at h2
  simpa using h2

lemma locally_const {F : ℂ → Submodule ℂ (V n)}
    (hol : ∀ τ₀ ∈ H, ∃ U : Set ℂ, IsOpen U ∧ τ₀ ∈ U ∧ U ⊆ H ∧
      ∃ (r : ℕ) (e : Fin r → ℂ → V n), (∀ i, DifferentiableOn ℂ (e i) U) ∧
      ∀ τ ∈ U, LinearIndependent ℂ (fun i => e i τ) ∧
        Submodule.span ℂ (Set.range fun i => e i τ) = F τ)
    (hd : DerivIn F F) (x : ℂ) (hx : x ∈ H) : ∃ ε > 0, ∀ y ∈ Metric.ball x ε, F y = F x := by
  obtain ⟨U, hU, hxU, hUH, r, e, he, hfr⟩ := hol x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s * (y - x) ∈ U := by
    intro s hs
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hy
  have hyU : y ∈ U := hball hy
  have hmem : ∀ i, ∀ τ ∈ U, e i τ ∈ F τ := fun i τ hτ => by
    rw [← (hfr τ hτ).2]; exact Submodule.subset_span ⟨i, rfl⟩
  have hle : F y ≤ F x := by
    intro v hv
    by_contra hvx
    obtain ⟨l, hlv, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvx inferInstance
    have h1 : ∀ i, l (e i x) = 0 := fun i => by
      have : l (e i x) ∈ (F x).map l := Submodule.mem_map_of_mem (hmem i x hxU)
      rw [hl] at this; simpa using this
    have h2 := annihilate hU e he (fun τ hτ => (hfr τ hτ).1)
      (fun i τ hτ => by rw [(hfr τ hτ).2]; exact hd U (e i) hU hUH (he i) (hmem i) τ hτ)
      x y hseg l h1
    have h3 : F y ≤ LinearMap.ker l := by
      rw [← (hfr y hyU).2, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; exact h2 i
    exact hlv (h3 hv)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [← (hfr y hyU).2, ← (hfr x hxU).2, finrank_span_eq_card (hfr y hyU).1,
    finrank_span_eq_card (hfr x hxU).1]

lemma const_on {F : ℂ → Submodule ℂ (V n)}
    (h : ∀ x ∈ H, ∃ ε > 0, ∀ y ∈ Metric.ball x ε, F y = F x) : ∀ x ∈ H, ∀ y ∈ H, F x = F y := by
  intro x hx y hy
  haveI : PreconnectedSpace H := isPreconnected_iff_preconnectedSpace.1 H_convex.isPreconnected
  have h1 : IsLocallyConstant (fun z : H => F z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨ε, hε, h2⟩ := h z z.2
    filter_upwards [Metric.ball_mem_nhds z hε] with w hw
    exact h2 w hw
  exact h1.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-! ### Finite order -/

/-- complexified matrix -/
noncomputable def cx (T : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℂ := T.map (Int.cast : ℤ → ℂ)

lemma cx_mul (A B : Matrix (Fin n) (Fin n) ℤ) : cx (A * B) = cx A * cx B :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

lemma cx_one : cx (1 : Matrix (Fin n) (Fin n) ℤ) = 1 :=
  Matrix.map_one (Int.cast : ℤ → ℂ) Int.cast_zero Int.cast_one

lemma star_cx (A : Matrix (Fin n) (Fin n) ℤ) (v : V n) : star (cx A *ᵥ v) = cx A *ᵥ star v := by
  funext i
  simp [cx, mulVec, dotProduct]

lemma form_cx {T Q : Matrix (Fin n) (Fin n) ℤ} (h : T.transpose * Q * T = Q) (u v : V n) :
    form Q (cx T *ᵥ u) (cx T *ᵥ v) = form Q u v := by
  have h1 : (cx T).transpose * cx Q * cx T = cx Q := by
    have : (cx T).transpose = cx T.transpose := rfl
    rw [this, ← cx_mul, ← cx_mul, h]
  have e : ∀ u v, form Q u v = u ⬝ᵥ cx Q *ᵥ v := fun _ _ => rfl
  rw [e, e]
  conv_rhs => rw [← h1]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]

/-- vectors with bounded orbit -/
def Bd (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (V n) where
  carrier := {v | ∃ C : ℝ, ∀ m : ℕ, ‖(A ^ m) *ᵥ v‖ ≤ C}
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun m => by rw [mulVec_add]; exact (norm_add_le _ _).trans (add_le_add (hC m) (hD m))⟩
  zero_mem' := ⟨0, fun m => by simp⟩
  smul_mem' := by
    rintro c a ⟨C, hC⟩
    exact ⟨‖c‖ * C, fun m => by rw [mulVec_smul, norm_smul]; gcongr; exact hC m⟩

lemma piece_bounded (A : Matrix (Fin n) (Fin n) ℂ) (W : Submodule ℂ (V n)) (q : V n → ℝ)
    (hq : Continuous q) (hh : ∀ (c : ℝ) v, q ((c : ℂ) • v) = c ^ 2 * q v)
    (hinv : ∀ v, q (A *ᵥ v) = q v) (hW : ∀ v ∈ W, A *ᵥ v ∈ W) (hpos : ∀ v ∈ W, v ≠ 0 → 0 < q v) :
    W ≤ Bd A := by
  intro v hv
  have hmem : ∀ m : ℕ, (A ^ m) *ᵥ v ∈ W ∧ q ((A ^ m) *ᵥ v) = q v := by
    intro m
    induction m with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact ⟨hW _ ih.1, (hinv _).trans ih.2⟩
  let K : Set (V n) := Metric.sphere 0 1 ∩ W
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right W.closed_of_finiteDimensional
  have hunit : ∀ u ∈ W, u ≠ 0 → (((‖u‖⁻¹ : ℝ) : ℂ)) • u ∈ K := by
    intro u hu hu0
    refine ⟨?_, W.smul_mem _ hu⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
  by_cases hv0 : v = 0
  · rw [hv0]; exact (Bd A).zero_mem
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn ⟨_, hunit v hv hv0⟩ hq.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hu.1; rw [mem_sphere_zero_iff_norm, norm_zero] at this; exact zero_ne_one this
  have hκ := hpos u hu.2 hu0
  refine ⟨q v / q u + 1, fun m => ?_⟩
  obtain ⟨h1, h2⟩ := hmem m
  set w := (A ^ m) *ᵥ v
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]; have := hpos v hv hv0; positivity
  have h3 : q u ≤ q (((‖w‖⁻¹ : ℝ) : ℂ) • w) := hmin (hunit w h1 hw0)
  rw [hh, h2] at h3
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h4 : ‖w‖ ^ 2 ≤ q v / q u := by
    rw [le_div_iff₀ hκ]
    calc ‖w‖ ^ 2 * q u ≤ ‖w‖ ^ 2 * (‖w‖⁻¹ ^ 2 * q v) := by gcongr
      _ = q v := by field_simp
  nlinarith [sq_nonneg (‖w‖ - 1)]

lemma finite_order_of_bounded (T : GL (Fin n) ℤ) (h : Bd (cx T.val) = ⊤) : ∃ N : ℕ, 0 < N ∧ T ^ N = 1 := by
  have hpow : ∀ m : ℕ, cx (T ^ m).val = (cx T.val) ^ m := by
    intro m
    induction m with
    | zero => simp [cx_one]
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, cx_mul, ih]
  have h1 : ∀ j : Fin n, ∃ C : ℝ, ∀ m : ℕ, ‖(cx T.val ^ m) *ᵥ (Pi.single j 1 : V n)‖ ≤ C := by
    intro j
    have : (Pi.single j 1 : V n) ∈ Bd (cx T.val) := by rw [h]; trivial
    exact this
  choose C hC using h1
  have h2 : ∀ m : ℕ, ∀ i j, |((T ^ m).val i j : ℤ)| ≤ ⌈C j⌉ := by
    intro m i j
    have h3 := (norm_le_pi_norm _ i).trans (hC j m)
    rw [← hpow, mulVec_single_one] at h3
    have h4 : ((|(T ^ m).val i j| : ℤ) : ℝ) ≤ C j := by
      have : ‖(((T ^ m).val i j : ℤ) : ℂ)‖ ≤ C j := h3
      rw [Complex.norm_intCast] at this
      exact_mod_cast this
    exact_mod_cast h4.trans (Int.le_ceil _)
  have hfin : (Set.range fun m : ℕ => (T ^ m).val).Finite := by
    refine (Set.Finite.pi' (ι := Fin n) (t := fun i => {row : Fin n → ℤ | ∀ j, row j ∈ Set.Icc (-⌈C j⌉) ⌈C j⌉})
      (fun i => Set.Finite.pi' fun j => Set.finite_Icc _ _)).subset ?_
    rintro _ ⟨m, rfl⟩ i j
    exact abs_le.1 (h2 m i j)
  have hfin2 : (Submonoid.powers T : Set (GL (Fin n) ℤ)).Finite := by
    refine Set.Finite.of_finite_image (f := fun A : GL (Fin n) ℤ => A.val) (hfin.subset ?_)
      (fun a _ b _ h => Units.ext h)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, rfl⟩
  obtain ⟨N, hN, h5⟩ := isOfFinOrder_iff_pow_eq_one.1 (finite_powers.1 hfin2)
  exact ⟨N, hN, h5⟩

lemma i_mem : Complex.I ∈ H := by simp [H]

lemma finite_order {k : ℕ} {T : GL (Fin n) ℤ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {F : ℤ → ℂ → Submodule ℂ (V n)} (hV : IsVHS k T Q F)
    (hc : ∀ p, ∀ τ ∈ H, ∀ τ' ∈ H, F p τ = F p τ') : ∃ N : ℕ, 0 < N ∧ T ^ N = 1 := by
  refine finite_order_of_bounded T ?_
  have hT : ∀ p, ∀ v ∈ F p Complex.I, cx T.val *ᵥ v ∈ F p Complex.I := by
    intro p v hv
    rw [hc p Complex.I i_mem (Complex.I + 1) (by simp [H]), hV.monodromy _ i_mem]
    exact ⟨v, hv, rfl⟩
  have hpiece : ∀ p, F p Complex.I ⊓ conj (F (k - p) Complex.I) ≤ Bd (cx T.val) := by
    intro p
    refine piece_bounded (cx T.val) _ (fun u => (Complex.I ^ (2 * p - (k : ℤ)) * form Q u (star u)).re)
      ?_ ?_ ?_ ?_ ?_
    · unfold form
      refine Complex.continuous_re.comp (continuous_const.mul ?_)
      refine Continuous.dotProduct continuous_id ?_
      exact Continuous.matrix_mulVec continuous_const continuous_star
    · intro c v
      have : form Q ((c : ℂ) • v) (star ((c : ℂ) • v)) = ((c ^ 2 : ℝ) : ℂ) * form Q v (star v) := by
        unfold form
        rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
        simp; ring
      rw [this, mul_left_comm, Complex.re_ofReal_mul]
    · intro v
      rw [star_cx, form_cx hV.invariant]
    · rintro v ⟨h1, h2⟩
      refine ⟨hT p v h1, ?_⟩
      change star (cx T.val *ᵥ v) ∈ F (k - p) Complex.I
      rw [star_cx]; exact hT _ _ h2
    · rintro v ⟨h1, h2⟩ h0
      exact hV.pos _ i_mem p v h1 h2 h0
  have hall : ∀ j : ℕ, F ((k : ℤ) + 1 - j) Complex.I ≤ Bd (cx T.val) := by
    intro j
    induction j with
    | zero => rw [hV.bot _ i_mem _ (by simp)]; exact bot_le
    | succ j ih =>
      intro u hu
      set p : ℤ := (k : ℤ) + 1 - (j + 1 : ℕ) with hp
      have hp1 : (k : ℤ) + 1 - j = p + 1 := by rw [hp]; push_cast; ring
      rw [hp1] at ih
      have h1 := (hV.compl _ i_mem (p + 1)).sup_eq_top
      have h2 : u ∈ F (p + 1) Complex.I ⊔ conj (F (k + 1 - (p + 1)) Complex.I) := by rw [h1]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h2
      refine (Bd _).add_mem (ih ha) (hpiece p ⟨?_, ?_⟩)
      · have := (F p Complex.I).sub_mem hu (hV.anti _ i_mem p ha)
        rwa [add_sub_cancel_left] at this
      · rwa [show (k : ℤ) + 1 - (p + 1) = k - p by ring] at hb
  have := hall (k + 1)
  rw [hV.top _ i_mem _ (by push_cast; linarith)] at this
  exact top_le_iff.1 this

/-! ### The example -/

/-- the line spanned by `(1, i)` -/
def L : Submodule ℂ (V 2) where
  carrier := {v | v 1 = Complex.I * v 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; rw [ha, hb]; ring
  zero_mem' := by simp
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; rw [hv]; ring

noncomputable def FF (a : ℕ) (p : ℤ) (_ : ℂ) : Submodule ℂ (V 2) :=
  if p ≤ a then ⊤ else if p = a + 1 then L else ⊥

def QQ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

lemma form_QQ (u v : V 2) : form QQ u v = u 0 * v 1 - u 1 * v 0 := by
  simp [form, QQ, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma mem_L (v : V 2) : v ∈ L ↔ v 1 = Complex.I * v 0 := Iff.rfl

lemma deriv_const (W : Submodule ℂ (V n)) : DerivIn (fun _ => W) (fun _ => W) := by
  intro U s hU _ hs hmem τ hτ
  have h1 : HasDerivAt s (deriv s τ) τ := (hs.differentiableAt (hU.mem_nhds hτ)).hasDerivAt
  have hcl : IsClosed (W : Set (V n)) := W.closed_of_finiteDimensional
  refine hcl.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h1) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hτ)] with z hz
  rw [slope_def_module]
  exact W.smul_mem _ (W.sub_mem (hmem z hz) (hmem τ hτ))

lemma deriv_mono {F G G' : ℂ → Submodule ℂ (V n)} (h : DerivIn F G) (hG : ∀ τ, G τ ≤ G' τ) :
    DerivIn F G' := fun U s hU hUH hs hm τ hτ => hG τ (h U s hU hUH hs hm τ hτ)

lemma compl_L : IsCompl L (conj L) := by
  have hI := Complex.I_mul_I
  have hc : ∀ v : V 2, v ∈ conj L ↔ v 1 = -Complex.I * v 0 := by
    intro v
    change star v ∈ L ↔ _
    rw [mem_L]
    simp only [Pi.star_apply]
    constructor
    · intro h
      have := congrArg star h
      simpa using this
    · intro h; rw [h]; simp
  constructor
  · rw [Submodule.disjoint_def]
    intro v h1 h2
    rw [mem_L] at h1; rw [hc] at h2
    have h3 : Complex.I * v 0 = 0 := by linear_combination (h2 - h1) / 2
    have h4 : v 0 = 0 := by simpa using h3
    funext i; fin_cases i
    · exact h4
    · simpa [h4] using h1
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    rw [Submodule.mem_sup]
    refine ⟨![(v 0 - Complex.I * v 1) / 2, Complex.I * ((v 0 - Complex.I * v 1) / 2)], ?_,
      ![(v 0 + Complex.I * v 1) / 2, -Complex.I * ((v 0 + Complex.I * v 1) / 2)], ?_, ?_⟩
    · rw [mem_L]; simp
    · rw [hc]; simp
    · funext i; fin_cases i
      · simp; ring
      · simp; linear_combination (-v 1) * hI

lemma conj_top : conj (⊤ : Submodule ℂ (V n)) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro v; exact Submodule.mem_top

lemma conj_bot : conj (⊥ : Submodule ℂ (V n)) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  have : star v = 0 := hv
  simpa using this

lemma example_vhs (a : ℕ) : IsVHS (2 * a + 1) (-1 : GL (Fin 2) ℤ) QQ (FF a) where
  top τ _ p hp := by rw [FF, if_pos (by omega)]
  bot τ _ p hp := by
    push_cast at hp
    rw [FF, if_neg (by omega), if_neg (by omega)]
  anti τ _ p := by
    unfold FF
    split_ifs <;> first | exact le_top | exact bot_le | omega
  compl τ _ p := by
    push_cast
    unfold FF
    rcases lt_trichotomy p (a + 1) with h | h | h
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), conj_bot]; exact isCompl_top_bot
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos (by omega)]; exact compl_L
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), conj_top]; exact isCompl_bot_top
  holo p τ₀ hτ := by
    refine ⟨H, H_open, hτ, subset_rfl, Module.finrank ℂ (FF a p 0),
      fun i _ => (Module.finBasis ℂ (FF a p 0) i : V 2), fun i => differentiableOn_const _, fun τ _ => ⟨?_, ?_⟩⟩
    · exact (Module.finBasis ℂ (FF a p 0)).linearIndependent.map' (FF a p 0).subtype (Submodule.ker_subtype _)
    · have h1 : (Set.range fun i => (Module.finBasis ℂ (FF a p 0) i : V 2)) =
          (FF a p 0).subtype '' Set.range (Module.finBasis ℂ (FF a p 0)) := by
        rw [← Set.range_comp]; rfl
      rw [h1, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]
      rfl
  trans p := by
    refine deriv_mono (deriv_const (FF a p 0)) fun τ => ?_
    unfold FF
    split_ifs <;> first | exact le_top | exact bot_le | omega
  monodromy τ _ p := by
    have h0 : ((-1 : GL (Fin 2) ℤ).val.map (Int.cast : ℤ → ℂ)).mulVecLin = -LinearMap.id := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mulVecLin, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply]
    rw [h0]
    change FF a p τ = (FF a p τ).map (-LinearMap.id)
    ext v
    rw [Submodule.mem_map]
    constructor
    · intro h; exact ⟨-v, (FF a p τ).neg_mem h, by simp⟩
    · rintro ⟨w, hw, rfl⟩; exact (FF a p τ).neg_mem hw
  symm := by
    rw [pow_succ, pow_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [QQ]
  invariant := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [QQ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  orth τ _ p u hu v hv := by
    push_cast at hv
    unfold FF at hu hv
    rw [form_QQ]
    rcases lt_trichotomy p (a + 1) with h | h | h
    · rw [if_neg (by omega), if_neg (by omega)] at hv
      have : v = 0 := by simpa using hv
      simp [this]
    · rw [if_neg (by omega), if_pos h] at hu
      rw [if_neg (by omega), if_pos (by omega)] at hv
      rw [mem_L] at hu hv
      rw [hu, hv]; ring
    · rw [if_neg (by omega), if_neg (by omega)] at hu
      have : u = 0 := by simpa using hu
      simp [this]
  pos τ _ p u hu hv h0 := by
    push_cast at hv ⊢
    unfold FF at hu hv
    rw [form_QQ]
    have hsq : ∀ z : ℂ, z ≠ 0 → 0 < z.re * z.re + z.im * z.im := by
      intro z hz
      have := Complex.normSq_pos.2 hz
      rwa [Complex.normSq_apply] at this
    rcases lt_trichotomy p a with h | h | h
    · rw [if_neg (by omega), if_neg (by omega)] at hv
      exact absurd (by simpa using hv) h0
    · rw [if_neg (by omega), if_pos (by omega), mem_L] at hv
      have h1 : u 1 = -Complex.I * u 0 := by simpa using congrArg star hv
      have h2 : u 0 ≠ 0 := by
        intro h2; apply h0; funext i; fin_cases i
        · exact h2
        · simpa [h2] using h1
      have h3 := hsq _ h2
      rw [show 2 * p - (2 * (a : ℤ) + 1) = -1 by omega, _root_.zpow_neg_one, hv, h1, Complex.inv_I]
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im]
      linarith
    · by_cases h' : p = a + 1
      · rw [if_neg (by omega), if_pos h', mem_L] at hu
        have h2 : u 0 ≠ 0 := by
          intro h2; apply h0; funext i; fin_cases i
          · exact h2
          · simpa [h2] using hu
        have h3 := hsq _ h2
        have h1 : (star u) 1 = -Complex.I * star (u 0) := by
          rw [Pi.star_apply, hu]; simp
        rw [show 2 * p - (2 * (a : ℤ) + 1) = 1 by omega, zpow_one, h1, hu]
        simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
          Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re,
          Complex.conj_im]
        linarith
      · rw [if_neg (by omega), if_neg h'] at hu
        exact absurd (by simpa using hu) h0

end VHS

open VHS in
theorem OMA.solution : type_of% @OMA.S_mo_384866_c2.main := by
  refine ⟨fun n k T Q F hV hG => ?_, fun a => ⟨-1, QQ, FF a, example_vhs a, ?_, ?_⟩⟩
  · have hc : ∀ p, ∀ τ ∈ H, ∀ τ' ∈ H, F p τ = F p τ' := fun p =>
      const_on (locally_const (hV.holo p) (hG p))
    exact ⟨hc, finite_order hV hc⟩
  · exact fun p => deriv_const (FF a p 0)
  · intro h
    have := congrArg (fun A : GL (Fin 2) ℤ => A.val 0 0) h
    simp at this
