import OMAStatements.S_arxiv_2104_11686
open MeasureTheory Set intervalIntegral Filter OMA.S_arxiv_2104_11686

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := fun σ hσ hfin p z hp hz => by
  let F := (hfin z).toFinset
  have mF j : j ∈ F ↔ σ j < z := by simp [F]
  have hL : (∑' j, (max (z - σ j) 0) ^ p) = ∑ j ∈ F, (z - σ j) ^ p := by
    rw [tsum_eq_sum (s := F)]
    · exact Finset.sum_congr rfl fun j hj => by rw [max_eq_left (by linarith [(mF j).1 hj])]
    · intro j hj; rw [max_eq_right (by linarith [(mF j).not.1 hj]), Real.zero_rpow hp.ne']
  have hg : IntervalIntegrable (fun t => (z - t) ^ (p - 1)) volume 0 z := by
    simpa using (intervalIntegrable_rpow' (r := p - 1) (by linarith) (a := z) (b := 0)).comp_sub_left z
  have hc : EqOn (fun t => (z - t) ^ (p - 1) * spectralCount σ t)
      (fun t => ∑ j ∈ F, indicator (Ioi (σ j)) (fun t => (z - t) ^ (p - 1)) t) (uIcc 0 z) := fun t ht => by
    rw [uIcc_of_le hz.le] at ht; dsimp only; unfold spectralCount
    rw [tsum_eq_sum (s := F), Finset.mul_sum]
    · exact Finset.sum_congr rfl fun j _ => by simp only [indicator_apply, mem_Ioi]; split_ifs <;> ring
    · intro j hj; rw [if_neg (by linarith [ht.2, (mF j).not.1 hj])]
  rw [integral_congr hc, integral_finset_sum fun j _ => hg.mono_fun (hg.def'.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun t => norm_indicator_le_norm_self _ _), hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (mF j).1 hj
  rw [integral_of_le hz.le, setIntegral_indicator measurableSet_Ioi,
    show Ioc 0 z ∩ Ioi (σ j) = Ioc (σ j) z by ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨(hσ j).trans_lt h1, h2⟩, h1⟩⟩,
    ← integral_of_le hj'.le]
  have hs := integral_comp_sub_left (fun x : ℝ => x ^ (p - 1)) z (a := σ j) (b := z)
  simp only [sub_self] at hs
  rw [hs, integral_rpow (.inl (by linarith)), show p - 1 + 1 = p by ring, Real.zero_rpow hp.ne', sub_zero]; field_simp
