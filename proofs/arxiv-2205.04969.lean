import OMAStatements.S_arxiv_2205_04969

open OMA.S_arxiv_2205_04969 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_04969.main := by
  intro a b q ha hb hq
  have hq2 : 0 < q - 2 := by linarith
  have hd : 0 < q * b := by positivity
  set c : ℝ := (2 * a / (q * b)) ^ (1 / (q - 2))
  set f : ℝ → ℝ := fun s => a * s ^ 2 - b * s ^ q
  have hx : 0 < 2 * a / (q * b) := by positivity
  have hc : 0 < c := Real.rpow_pos_of_pos hx _
  have hcp' : q * b * c ^ (q - 2) = 2 * a := by
    rw [show c ^ (q - 2) = 2 * a / (q * b) by
      rw [← Real.rpow_mul hx.le, one_div_mul_cancel hq2.ne', Real.rpow_one]]
    field_simp
  have hder (t : ℝ) : HasDerivAt f (a * (2 * t ^ (2 - 1 : ℕ)) - b * (q * t ^ (q - 1))) t :=
    ((hasDerivAt_pow 2 t).const_mul a).sub
      ((Real.hasDerivAt_rpow_const (x := t) (p := q) (Or.inr (by linarith))).const_mul b)
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  have hdf (t : ℝ) (ht : 0 < t) : deriv f t = t * (2 * a - q * b * t ^ (q - 2)) := by
    rw [(hder t).deriv, show t ^ (q - 1) = t ^ (q - 2) * t by
      rw [show q - 1 = q - 2 + 1 by ring, Real.rpow_add ht, Real.rpow_one]]
    norm_num; ring
  have hp (t : ℝ) (ht : 0 < t) (hlt : t < c) : 0 < deriv f t := by
    rw [hdf t ht]; apply mul_pos ht
    have := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht.le hlt hq2) hd; linarith
  have hn (t : ℝ) (hlt : c < t) : deriv f t < 0 := by
    have ht := hc.trans hlt; rw [hdf t ht]; apply mul_neg_of_pos_of_neg ht
    have := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hc.le hlt hq2) hd; linarith
  have hm := strictMonoOn_of_deriv_pos (convex_Ioc 0 c) hcont.continuousOn
    fun t ht => by rw [interior_Ioc] at ht; exact hp t ht.1 ht.2
  have ha' := strictAntiOn_of_deriv_neg (convex_Ici c) hcont.continuousOn
    fun t ht => by rw [interior_Ici] at ht; exact hn t ht
  refine ⟨hp, hn, fun t ht hne => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hl | hl
    · exact hm ⟨ht, hl.le⟩ ⟨hc, le_rfl⟩ hl
    · exact ha' (Set.mem_Ici.2 le_rfl) hl.le hl
  · set e : ℝ := 2 / (q - 2); set u : ℝ := q / (q - 2)
    have heu : u = 1 + e := by dsimp [u, e]; field_simp; ring
    have hpow (r : ℝ) : (2 * a / (q * b)) ^ r = (2 / q) ^ r * a ^ r / b ^ r := by
      rw [show 2 * a / (q * b) = (2 / q) * a / b by field_simp,
        Real.div_rpow (by positivity) hb.le, Real.mul_rpow (by positivity) ha.le]
    have hc2 : c ^ 2 = (2 / q) ^ e * a ^ e / b ^ e := by
      rw [← Real.rpow_two, ← Real.rpow_mul hx.le, show 1 / (q - 2) * 2 = e by dsimp [e]; ring, hpow]
    have hcq : c ^ q = (2 / q) ^ u * a ^ u / b ^ u := by
      rw [← Real.rpow_mul hx.le, show 1 / (q - 2) * q = u by dsimp [u]; ring, hpow]
    have hbe0 : b ^ e ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    change a * c ^ 2 - b * c ^ q = ((2 / q) ^ e - (2 / q) ^ u) * a ^ u * b ^ (-2 / (q - 2))
    rw [hc2, hcq, heu, Real.rpow_add ha, Real.rpow_one, Real.rpow_add hb, Real.rpow_one,
      show (-2 : ℝ) / (q - 2) = -e by dsimp [e]; ring, Real.rpow_neg hb.le]
    field_simp
