-- Credit: @zhibuzhibu
import OMAStatements.S_mo_80910
open Set OMA.S_mo_80910 Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro h
  obtain ⟨p, hp, hp0, hp1, hpD, hpL⟩ := h slitPlane ∅
    ⟨isOpen_slitPlane, (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected, ⟨1, one_mem_slitPlane⟩⟩
    (empty_subset _) (by simp [NullProjections]) (-3 + I) (-3 - I)
    (by norm_num [mem_slitPlane_iff]) (by norm_num [mem_slitPlane_iff]) 1 (by norm_num)
  have hz : (0 : ℝ) ∈ Icc ((p 1).im) ((p 0).im) := by norm_num [hp0, hp1]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) (continuous_im.comp_continuousOn hp) hz
  have hpos : 0 < (p t).re := (mem_slitPlane_iff.1 (hpD t ht).1).resolve_right fun hi => hi ht0
  have hd : dist (-3 + I : ℂ) (-3 - I) = 2 := by rw [dist_eq, show (-3 + I : ℂ) - (-3 - I) = 2 * I by ring, norm_mul]; norm_num
  have hle : edist (p t) (p 0) ≤ ENNReal.ofReal 3 := (eVariationOn.edist_le p ht (by norm_num)).trans (by simpa only [hd, show (2 : ℝ) + 1 = 3 by norm_num] using hpL)
  have hsm : dist (p t) (p 0) ≤ 3 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 (by simpa only [edist_dist] using hle)
  have hnm : ‖p t - (-3 + I)‖ ≤ 3 := by simpa only [hp0, dist_eq_norm] using hsm
  have hre : (p t).re + 3 ≤ ‖p t - (-3 + I)‖ := by simpa using re_le_norm (p t - (-3 + I))
  linarith only [hpos, hnm, hre]
