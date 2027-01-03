import OMAStatements.S_mo_154167

-- Credit: @joaonevess (#81591) and @AssamTx (#232215) for the preceding Lean proofs.
-- Source: https://mathoverflow.net/questions/154167
-- See also Stefan Rigger's answer https://mathoverflow.net/a/472809.

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_154167

theorem OMA.solution : type_of% @OMA.S_mo_154167.main := by
  intro Ω _ P _ X _ μ _ hconv p hp hQ
  set F := cdf μ
  have hFm := monotone_cdf μ
  set q := quantile F p
  have hC {a b} (hab : a < b) : ∃ x ∈ Ioo a b, ContinuousAt F x := by
    obtain ⟨x, hx1, hx2⟩ := (hFm.countable_not_continuousAt.dense_compl ℝ).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.2 hab)
    exact ⟨x, hx2, not_not.1 hx1⟩
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨x1, ⟨h1a, h1b⟩, hc1⟩ := hC (sub_lt_self q hε)
  obtain ⟨x2, ⟨h2a, h2b⟩, hc2⟩ := hC (lt_add_of_pos_right q hε)
  have hF1 : F x1 < p := by
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hp.1)).exists
    exact lt_of_not_ge fun h => h1b.not_ge (csInf_le ⟨b, fun x hx => (hFm.reflect_lt (hb.trans_le hx)).le⟩ h)
  have hF2 : p < F x2 := by
    obtain ⟨r, hr, hq⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT hp.2)).and
      ((hQ.eventually (Iio_mem_nhds h2a)).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨u, hu⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hr.2)).exists
    obtain ⟨y, hy, hy2⟩ := exists_lt_of_csInf_lt ⟨u, hu.le⟩ hq
    exact hr.1.trans_le (hy.trans (hFm hy2.le))
  have h1 := (tendstoInMeasure_iff_dist.1 (hconv x1 hc1)) (p - F x1) (sub_pos.2 hF1)
  have h2 := (tendstoInMeasure_iff_dist.1 (hconv x2 hc2)) (F x2 - p) (sub_pos.2 hF2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2)
    (fun _ => bot_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra! h
  rw [mem_union, not_or] at h
  simp only [mem_ofPred_eq, not_le, Real.dist_eq] at h
  have h1' := (abs_lt.1 (show |empCdf X n ω x1 - F x1| < p - F x1 by linarith [h.1])).2
  have h2' := (abs_lt.1 (show |empCdf X n ω x2 - F x2| < F x2 - p by linarith [h.2])).1
  have hEm : Monotone (empCdf X n ω) := fun x y hxy => div_le_div_of_nonneg_right
    (Nat.cast_le.2 (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans hxy⟩)) (Nat.cast_nonneg _)
  have lb : ∀ x ∈ {x | p ≤ empCdf X n ω x}, x1 ≤ x := fun x hx =>
    (hEm.reflect_lt ((by linarith : empCdf X n ω x1 < p).trans_le hx)).le
  have hS : x2 ∈ {x | p ≤ empCdf X n ω x} := by dsimp; linarith
  have hle1 := csInf_le ⟨x1, lb⟩ hS
  have hle2 := le_csInf ⟨x2, hS⟩ lb
  simp only [mem_ofPred_eq, Real.dist_eq, quantile] at hω
  exact (abs_lt.2 ⟨by linarith, by linarith⟩).not_ge hω
