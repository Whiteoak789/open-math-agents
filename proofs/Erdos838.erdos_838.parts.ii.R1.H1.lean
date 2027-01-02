import OMAReductions.R_Erdos838_erdos_838_parts_ii_R1

-- Credit: @Oceanswave
/-! Unit-circle non-trilinear witness, dyadic exponential Cauchy pinching, and `Nat.log 2 / logb 2 → 1`
transfer for `Erdos838.erdos_838.parts.ii.R1.H1`. -/

section
open Filter EuclideanGeometry

private lemma exists_nonTrilinear (n : ℕ) :
    {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      Erdos838.numConvexSubsets P = m}.Nonempty := by
  obtain ⟨P, hP, hc⟩ := ((isPreconnected_sphere (E := ℝ²)
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1).infinite_of_nontrivial
      ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq], !₂[0, 1], by simp [EuclideanSpace.norm_eq],
        by simp⟩).exists_subset_card_eq n
  exact ⟨_, P, hc, fun p hp q hq r hr hpq hqr hpr => affineIndependent_iff_not_collinear_set.mp
    (Cospherical.affineIndependent_of_mem_of_ne (s := (P : Set ℝ²)) ⟨0, 1, fun _ h => hP h⟩
      hp hq hr hpq hpr hqr), rfl⟩

theorem OMA.solution : OMA.R_Erdos838_erdos_838_parts_ii_R1.H1 := by
  intro h2
  let v : ℕ → ℝ := fun n => Real.logb 2 (Erdos838.f n) / (Nat.log 2 n : ℝ) ^ 2
  have hv : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨p, q, N, hq, hN, hstep⟩ := h2 (k + 1) k.succ_pos
    have trap : ∀ n ≥ N, v n ∈ Set.Icc ((p : ℝ) / q) (p / q + 1 / (k + 1)) := by
      intro n hn
      have : 0 < Nat.log 2 n := Nat.log_pos one_lt_two (by omega)
      obtain ⟨P, hc, hnt, he : _ = Erdos838.f n⟩ := Nat.sInf_mem (exists_nonTrilinear n)
      obtain ⟨hlow, Q, hQc, hQnt, hup⟩ := hstep n hn
      have hlow := he ▸ hlow P hc hnt
      replace hup := (Nat.pow_le_pow_left (Erdos838.f_le hQc hQnt) _).trans hup
      have h0 : 0 < Erdos838.f n :=
        (pow_pos_iff (by omega : q ≠ 0)).mp ((Nat.two_pow_pos _).trans_le hlow)
      have a := Real.logb_le_logb_of_le one_lt_two (by positivity) (Nat.cast_le (α := ℝ).mpr hlow)
      have b := Real.logb_le_logb_of_le one_lt_two (by positivity) (Nat.cast_le (α := ℝ).mpr hup)
      simp [Real.logb_pow] at a b
      constructor <;> (try rw [div_add_div]) <;> (try rw [div_le_div_iff₀]) <;>
        first | positivity | linarith
    exact ⟨N, fun m hm n hn =>
      (Real.dist_le_of_mem_Icc (trap m hm) (trap n hn)).trans_lt (by simpa using hk)⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨L / Real.log 2, ?_⟩
  have := (hL.div_const (Real.log 2)).mul ((tendsto_nat_floor_div_atTop.comp
    ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)).pow 2)
  rw [one_pow, mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have : (Nat.log 2 n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.log_pos one_lt_two hn).ne'
  have h : ⌊Real.logb 2 n⌋₊ = Nat.log 2 n := Real.natFloor_logb_natCast 2 n
  simp only [Function.comp, v, h]
  unfold Real.logb
  field_simp
end
