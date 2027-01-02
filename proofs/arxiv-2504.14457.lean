import OMAStatements.S_arxiv_2504_14457

open MeasureTheory

private lemma int_rpow0 {p u : ℝ} (hp : -1 < p) :
    (∫ x in (0 : ℝ)..u, x ^ p) = u ^ (p + 1) / (p + 1) := by
  rw [integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

private lemma int_right {p s t : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun r : ℝ => (r - s) ^ p) volume s t ∧
      (∫ r in s..t, (r - s) ^ p) = (t - s) ^ (p + 1) / (p + 1) :=
  ⟨by simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - s) hp).comp_sub_right s,
   by rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ p), sub_self, int_rpow0 hp]⟩

private lemma split_k {p s t : ℝ} (hp : -1 < p) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    IntervalIntegrable (fun r : ℝ => |s - r| ^ p) volume 0 t ∧
      (∫ r in (0 : ℝ)..t, |s - r| ^ p) = s ^ (p + 1) / (p + 1) + (t - s) ^ (p + 1) / (p + 1) := by
  have hl_eq : Set.EqOn (fun r : ℝ => (s - r) ^ p) (fun r : ℝ => |s - r| ^ p) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs.1]; intro r hr; dsimp; rw [abs_of_nonneg (sub_nonneg.2 hr.2)]
  have hr_eq : Set.EqOn (fun r : ℝ => (r - s) ^ p) (fun r : ℝ => |s - r| ^ p) (Set.uIcc s t) := by
    rw [Set.uIcc_of_le hs.2]; intro r hr; dsimp; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr.1)]
  have hl_int : IntervalIntegrable (fun r : ℝ => (s - r) ^ p) volume 0 s := by
    simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) hp).comp_sub_left s).symm
  have hl := hl_int.congr (hl_eq.mono Set.uIoc_subset_uIcc)
  have hr := (int_right (s := s) (t := t) hp).1.congr (hr_eq.mono Set.uIoc_subset_uIcc)
  refine ⟨hl.trans hr, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, ← intervalIntegral.integral_congr hl_eq,
    ← intervalIntegral.integral_congr hr_eq, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ p),
    sub_self, sub_zero, int_rpow0 hp, (int_right hp).2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_14457.main := by
  refine ⟨fun H t hH _ _ => by simpa using int_rpow0 (u := t) (p := 2 * H - 1) (by linarith), ?_⟩
  intro H t hH _ ht
  set p : ℝ := 2 * H - 2
  have hp : -1 < p := by dsimp [p]; linarith
  refine ⟨fun s hs => (split_k hp hs).1, ?_⟩
  have hU : (∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ p) = ∫ s in (0 : ℝ)..t, (t - s) ^ (p + 1) / (p + 1) :=
    intervalIntegral.integral_congr fun s _ => (int_right hp).2
  have hF : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ p) =
      ∫ s in (0 : ℝ)..t, s ^ (p + 1) / (p + 1) + (t - s) ^ (p + 1) / (p + 1) :=
    intervalIntegral.integral_congr fun s hs => (split_k hp (Set.uIcc_of_le ht.le ▸ hs)).2
  have hR : (∫ s in (0 : ℝ)..t, (t - s) ^ (p + 1) / (p + 1)) = ∫ s in (0 : ℝ)..t, s ^ (p + 1) / (p + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p + 1) / (p + 1)), sub_self, sub_zero]
  have hC : Continuous (fun s : ℝ => s ^ (p + 1) / (p + 1)) := (Real.continuous_rpow_const (by linarith)).div_const _
  have hCR : Continuous (fun s : ℝ => (t - s) ^ (p + 1) / (p + 1)) := hC.comp (continuous_const.sub continuous_id)
  constructor
  · rw [hF, hU, intervalIntegral.integral_add (hC.intervalIntegrable 0 t) (hCR.intervalIntegrable 0 t), hR]; ring
  · rw [hU, hR, intervalIntegral.integral_div, int_rpow0 (by linarith),
      show p + 1 + 1 = 2 * H by dsimp [p]; ring, show p + 1 = 2 * H - 1 by dsimp [p]; ring]
    field_simp [show H ≠ 0 by linarith, show 2 * H - 1 ≠ 0 by linarith]
