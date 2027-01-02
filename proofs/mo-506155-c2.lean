import OMAStatements.S_mo_506155_c2
import Mathlib

-- Credit: @bigdegenenergy

/-! New: in part 1 the norm is `‖w • u‖` with the weight `w s = exp (-2 M s) * (b - s)`, which vanishes at the right end `b`, and `q = 1 / 2`. The same estimate `K` with
weight `exp (-2 M s)` gives the fixed point. `Q` (closed graph and open mapping) gives parts 2 and 3, and also shows that the norm of part 1 is not complete.
In part 3, `f s y = L * min ‖y‖ (max 0 (‖v s‖ - δ)) • e`: if `s k → v` uniformly, then `T (s k) = T v` for large `k`, so `N (s k) → 0` forces `‖v‖ ≤ δ`. -/

open OMA.S_mo_506155_c2 Set Filter Topology Real intervalIntegral ContinuousMap Function

def W {V : Type*} (_ : V → ℝ) := V

theorem O {V : Type*} [AddCommGroup V] [Module ℝ V] {N : V → ℝ} (n : IsNorm N) u : 0 ≤ N u := by
  have a := n.2.1 (-1) u
  have b := n.2.1 0 0
  have := n.1 u (-u)
  simp at *
  linarith

theorem Q {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {N : V → ℝ} (n : IsNorm N) (c : IsCompleteNorm N) (g : ∀ (s : ℕ → V) v, Tendsto s atTop (𝓝 v) → Tendsto (fun n ↦ N (s n)) atTop (𝓝 0) → v = 0) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u, c * ‖u‖ ≤ N u ∧ N u ≤ C * ‖u‖ := by
  let _ : AddCommGroup (W N) := inferInstanceAs (AddCommGroup V)
  let _ : Module ℝ (W N) := inferInstanceAs (Module ℝ V)
  let _ : Norm (W N) := ⟨N⟩
  have o : NormedSpace.Core ℝ (W N) := { norm_nonneg := O (V := V) n, norm_smul := n.2.1, norm_triangle := n.1, norm_eq_zero_iff u := ⟨n.2.2 u, fun h ↦ h ▸ (by simpa using n.2.1 0 0 : N 0 = 0)⟩ }
  let _ := NormedAddCommGroup.ofCore o
  let _ := NormedSpace.ofCore o
  have : CompleteSpace (W N) := Metric.complete_of_cauchySeq_tendsto fun s h ↦ by
    simp_rw [Metric.cauchySeq_iff, dist_eq_norm] at h
    exact (c s h).imp fun _ ↦ tendsto_iff_norm_sub_tendsto_zero.2
  let i : V ≃ₗ[ℝ] W N := LinearEquiv.refl ℝ V
  let k := i.toContinuousLinearEquivOfContinuous (i.toLinearMap.continuous_of_seq_closed_graph fun s x (y : V) h k ↦
    (sub_eq_zero.1 (g _ _ (h.sub_const y) (tendsto_iff_norm_sub_tendsto_zero.1 k))).symm)
  have ⟨C, p, q⟩ := (k : V →L[ℝ] W N).bound
  have ⟨D, r, t⟩ := (k.symm : W N →L[ℝ] V).bound
  exact ⟨D⁻¹, C, inv_pos.2 r, p, fun u ↦ ⟨(inv_mul_le_iff₀ r).2 (t (k u)), q u⟩⟩

abbrev X (a h : ℝ) (E) [TopologicalSpace E] := C(Icc a (a + h), E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a h L : ℝ} (hh : 0 < h) {f : Icc a (a + h) → E → E} (hf : Continuous (uncurry f)) (y₀ : E) (u v : X a h E)

include hf in
theorem G : Continuous fun s ↦ f (projIcc a (a + h) (le_add_of_nonneg_right hh.le) s) (u (projIcc a (a + h) (le_add_of_nonneg_right hh.le) s)) :=
  (hf.comp (continuous_id.prodMk u.continuous)).Icc_extend'

noncomputable def T : X a h E :=
  ⟨picard hh.le f y₀ u, continuous_const.add ((continuous_primitive (fun _ _ ↦ (G hh hf u).intervalIntegrable _ _) a).comp continuous_subtype_val)⟩

noncomputable def w (L : ℝ) (g : X a h ℝ) : X a h ℝ := ⟨fun s ↦ exp (-(2 * L * s)) * g s, by fun_prop⟩

theorem K (hL : 0 < L) (l : ∀ s y z, ‖f s y - f s z‖ ≤ L * ‖y - z‖) (g : X a h ℝ) (r : ∀ s t, s ≤ t → 0 ≤ g t ∧ g t ≤ g s) : ‖w L g • (T hh hf y₀ u - T hh hf y₀ v)‖ ≤ 1 / 2 * ‖w L g • (u - v)‖ := by
  refine (norm_le _ (by positivity)).2 fun t ↦ ?_
  change ‖w L g t • (y₀ + _ - (y₀ + _))‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← integral_sub ((G hh hf u).intervalIntegrable _ _) ((G hh hf v).intervalIntegrable _ _), ← intervalIntegral.integral_smul]
  refine (norm_integral_le_of_norm_le (g := fun s ↦ L * ‖w L g • (u - v)‖ * exp (2 * L * (s - t))) t.2.1 (.of_forall fun s i ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  · have j : s ∈ Icc a (a + h) := ⟨i.1.le, i.2.trans t.2.2⟩
    rw [projIcc_of_mem _ j]
    have R := r ⟨s, j⟩ t i.2
    have M := (w L g • (u - v)).norm_coe_le_norm ⟨s, j⟩
    have B := l ⟨s, j⟩ (u ⟨s, j⟩) (v ⟨s, j⟩)
    have := R.1.trans R.2
    simp [w, norm_smul, abs_of_nonneg, R.1, this] at M ⊢
    calc _ ≤ exp (-(2 * L * t)) * g ⟨s, j⟩ * (L * ‖u ⟨s, j⟩ - v ⟨s, j⟩‖) := by gcongr; exact R.2
      _ = L * (exp (-(2 * L * s)) * g ⟨s, j⟩ * ‖u ⟨s, j⟩ - v ⟨s, j⟩‖) * exp (2 * L * (s - t)) := by
        rw [show -(2 * L * t) = -(2 * L * s) + 2 * L * (s - t) by ring, exp_add]
        ring
      _ ≤ _ := by gcongr
  · simp [mul_sub, hL.ne']
    field_simp
    simp [mul_add]
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_506155_c2.main := by
  intro E _ _ _ _ a h L hh hL
  have ⟨e, he⟩ := exists_norm_eq E zero_le_one
  let b : Icc a (a + h) := ⟨a + h, by simp [hh.le]⟩
  refine ⟨?_, fun N n c H ↦ Q n c fun s v i j ↦ ?_, fun hL N n c H ↦ Q n c fun s v i j ↦ ?_⟩
  · have ⟨M, o⟩ := exists_gt L
    have p := hL.trans_lt o
    let g : X a h ℝ := ⟨fun s ↦ a + h - s, by fun_prop⟩
    have r (s t : Icc a (a + h)) (i : s ≤ t) : 0 ≤ g t ∧ g t ≤ g s := by
      have := t.2.2
      have : (s : ℝ) ≤ t := i
      simp [g]
      grind
    have c (w : X a h ℝ) : Continuous fun x : X a h E ↦ w • x := continuous_of_continuous_uncurry _ (by simp [uncurry_def]; fun_prop)
    have n : IsNorm fun u : X a h E ↦ ‖w M g • u‖ := ⟨fun u v ↦ by simpa using norm_add_le (w M g • u) (w M g • v), fun c u ↦ by
      change ‖w M g • c • u‖ = _
      rw [show w M g • c • u = c • w M g • u by ext; simp [smul_comm (w M g _)], norm_smul, norm_eq_abs], fun u i ↦ by
      have : Iic b ⊆ {s | u s = 0} := closure_Iio' (a := b) ⟨⟨a, by simp [hh.le]⟩, lt_add_of_pos_right a hh⟩ ▸ closure_minimal (fun s j ↦ by
        have := DFunLike.congr_fun (norm_eq_zero.1 i) s
        have j : (s : ℝ) < a + h := j
        simp [w, g, sub_eq_zero, j.ne'] at this
        exact this) (isClosed_eq (by fun_prop) (by fun_prop))
      ext s
      exact this s.2.2⟩
    have m : ¬EquivSup fun u : X a h E ↦ ‖w M g • u‖ := fun ⟨c, _, i, _, j⟩ ↦ by
      have z s : 0 ≤ w M g s := mul_nonneg (exp_pos _).le (r s s le_rfl).1
      let u : X a h E := ⟨fun s ↦ (c / (w M g s + c)) • e, by fun_prop (disch := exact fun s ↦ by linarith [z s])⟩
      have B := u.norm_coe_le_norm b
      rw [show u b = e by simp [u, w, g, b, i.ne'], he] at B
      have := (j u).1.trans_lt ((norm_lt_iff _ i).2 fun s ↦ by
        have := z s
        simp only [u, smul_apply', coe_mk, norm_smul, he, mul_one]
        rw [norm_of_nonneg this, norm_of_nonneg (by positivity), mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith)
      nlinarith
    refine ⟨_, 1 / 2, n, m, fun q ↦ m (Q n q fun s v i j ↦ n.2.2 v (tendsto_nhds_unique (((c _).norm.tendsto v).comp i) j)), by simp, by norm_num, fun f y₀ hf l ↦ ?_⟩
    let T := T hh hf y₀
    have k (g : X a h ℝ) r u v : ‖w M g • (T u - T v)‖ ≤ 1 / 2 * ‖w M g • (u - v)‖ := K hh hf y₀ u v p (fun s y z ↦ (l s y z).trans (mul_le_mul_of_nonneg_right o.le (norm_nonneg _))) g r
    have I (g : X a h ℝ) (r : ∀ s t, s ≤ t → 0 ≤ g t ∧ g t ≤ g s) j u v : ‖w M g • (T^[j] u - T^[j] v)‖ ≤ (1 / 2) ^ j * ‖w M g • (u - v)‖ := by
      induction j with
      | zero => simp
      | succ j i =>
        rw [iterate_succ_apply', iterate_succ_apply', pow_succ]
        linarith [k g r (T^[j] u) (T^[j] v)]
    let q : X a h ℝ := 1
    have d c (x : X a h E) : w c q • w (-c) q • x = x := by
      ext s
      simp [w, q, smul_smul, ← exp_add]
    have S : ContractingWith (1 / 2) fun x ↦ w M q • T (w (-M) q • x) := ⟨by norm_num, .of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm, smul_sub, d] using k q (by simp [q]) (w (-M) q • x) (w (-M) q • y)⟩
    have ⟨y, t⟩ : ∃ y, T y = y := ⟨w (-M) q • S.fixedPoint _, by simpa [neg_neg M ▸ d (-M)] using congrArg (w (-M) q • ·) S.fixedPoint_isFixedPt⟩
    refine ⟨T, fun _ ↦ rfl, k g r, y, t, fun z i ↦ ?_, fun u ↦ ⟨?_, fun j ↦ ?_⟩⟩
    · have := k g r z y
      rw [i, t] at this
      exact sub_eq_zero.1 (n.2.2 _ (by linarith [norm_nonneg (w M g • (z - y))]))
    · have := ((c (w (-M) q)).tendsto 0).comp (squeeze_zero_norm (fun j ↦ I q (by simp [q]) j u y) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (one_half_lt_one (α := ℝ))).mul_const _))
      simpa [comp_def, neg_neg M ▸ d (-M), iterate_fixed t, tendsto_sub_nhds_zero_iff] using this
    · have A := norm_sub_le (w M g • (T u - y)) (w M g • (T u - u))
      have B := k g r u y
      rw [t] at B
      rw [← smul_sub, sub_sub_sub_cancel_left] at A
      refine (iterate_fixed t j ▸ I g r j u y).trans ?_
      rw [show (1 / 2 : ℝ) ^ j / (1 - 1 / 2) = (1 / 2) ^ j * 2 by ring, mul_assoc]
      gcongr
      linarith
  · ext t
    have ⟨C, H⟩ := H t
    exact tendsto_nhds_unique (((continuous_eval_const t).tendsto v).comp i) (squeeze_zero_norm (fun k ↦ H (s k)) (by simpa using j.const_mul C))
  · by_contra z
    have ⟨x, z⟩ := DFunLike.ne_iff.1 z
    have y := half_pos (norm_pos_iff.2 z)
    have ⟨T, t, q, o, H⟩ := H (fun s y ↦ (L * min ‖y‖ (max 0 (‖v s‖ - ‖v x‖ / 2))) • e) 0 (by fun_prop) fun s y z ↦ by
      rw [← sub_smul, ← mul_sub, norm_smul, he, mul_one, norm_mul, norm_of_nonneg hL.le]
      gcongr
      exact (abs_min_sub_min_le_max ..).trans (by simp [abs_norm_sub_norm_le])
    have A : ∀ᶠ k in atTop, N (T v - T 0) ≤ N (s k) := (i.eventually (Metric.ball_mem_nhds v y)).mono fun k j ↦ by
      have E r : min ‖s k r‖ (max 0 (‖v r‖ - ‖v x‖ / 2)) = min ‖v r‖ (max 0 (‖v r‖ - ‖v x‖ / 2)) := by
        rw [dist_comm, dist_eq_norm] at j
        have : ‖v r - s k r‖ ≤ _ := (v - s k).norm_coe_le_norm r
        grind [norm_sub_norm_le (v r) (s k r), norm_nonneg (s k r), norm_nonneg (v r)]
      rw [← (by ext; simp [t, picard, E] : T (s k) = T v)]
      have := sub_zero (s k) ▸ H (s k) 0
      nlinarith [O n (s k)]
    have B := DFunLike.congr_fun (n.2.2 _ (le_antisymm (ge_of_tendsto j A) (O n _))) b
    simp [t, picard, b, intervalIntegral.integral_smul_const, show e ≠ 0 by rintro rfl; simp at he, hL.ne'] at B
    refine B.not_gt (integral_pos (by linarith) ?_ (fun _ _ ↦ by positivity) ⟨x, x.2, ?_⟩)
    · fun_prop
    · simpa using z
