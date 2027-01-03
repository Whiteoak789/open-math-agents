import OMAStatements.S_mo_426154

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_426154.main := by
  have hnosq {c : ℂ} (hc : c ≠ 0) : ∀ n (a₀ a₁ : Polynomial ℂ), a₀ ≠ 0 → a₀.natDegree < n →
      a₁ ^ 2 ≠ a₀ ^ 2 * (X ^ 2 + C c) := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-c) two_pos
    have hr0 : r ≠ 0 := by rintro rfl; simp_all
    have hfac : X ^ 2 + C c = (X - C r) * (X + C r) := by
      rw [show C c = -(C r ^ 2) by rw [← map_pow, hr, map_neg, neg_neg]]; ring
    intro n; induction n with
    | zero => intros; omega
    | succ n ih =>
      intro a₀ a₁ ha₀ hdeg heq
      have h1 : a₁.eval r = 0 := by
        have := congrArg (eval r) heq; simp [hr] at this; exact this
      obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr h1
      have he1 : (X - C r) * q₁ ^ 2 = a₀ ^ 2 * (X + C r) :=
        mul_left_cancel₀ (X_sub_C_ne_zero r) (by
          calc (X - C r) * ((X - C r) * q₁ ^ 2) = ((X - C r) * q₁) ^ 2 := by ring
            _ = a₁ ^ 2 := by rw [← hq₁]
            _ = a₀ ^ 2 * (X ^ 2 + C c) := heq
            _ = (X - C r) * (a₀ ^ 2 * (X + C r)) := by rw [hfac]; ring)
      have h0 : a₀.eval r = 0 := by
        have := congrArg (eval r) he1; simp at this; exact this.resolve_right hr0
      obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr h0
      have hq₀0 : q₀ ≠ 0 := by rintro rfl; simp_all
      have hq₀d : q₀.natDegree < n := by
        have := congrArg natDegree hq₀
        rw [natDegree_mul (X_sub_C_ne_zero r) hq₀0, natDegree_X_sub_C] at this; omega
      exact ih q₀ q₁ hq₀0 hq₀d <| mul_left_cancel₀ (X_sub_C_ne_zero r) <| by
        rw [he1, hq₀, hfac]; ring
  refine ⟨(1, 0, -X ^ 2), fun k => (1, 0, -(X ^ 2 + C ((1 : ℂ) / (k + 1)))), 2,
    fun _ => Or.inl (by simp),
    ⟨1, X, 1, -X, 1, 1, one_ne_zero, one_ne_zero, Or.inl one_ne_zero, Or.inl one_ne_zero,
      by ring, by ring, by ring⟩,
    fun _ _ => Or.inl (by simp), fun k => ?_, fun ε hε => ?_, fun k h => ?_⟩
  · simp only [OMA.S_mo_426154.morDeg, natDegree_one, natDegree_zero, natDegree_neg]
    have : (X ^ 2 + C ((1 : ℂ) / (k + 1))).natDegree ≤ 2 := by compute_degree
    omega
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk z => ⟨by simp [hε], by simp [hε], ?_⟩⟩
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have hnorm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg hk_pos.le]
    simp only [eval_neg, eval_add, eval_pow, eval_X, eval_C]
    rw [show -(z ^ 2 + (1 : ℂ) / (k + 1)) - -(z ^ 2) = -((1 : ℂ) / (k + 1)) by ring,
      norm_neg, norm_div, norm_one, hnorm, div_lt_iff₀ hk_pos]
    have : 1 / ε < (k : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ k + 1))
    have := (div_lt_iff₀ hε).mp this
    linarith
  · obtain ⟨a₀, a₁, b₀, b₁, c₁, c₂, hc₁, hc₂, _, _, h1, h2, h3⟩ := h
    have ha₀ : a₀ ≠ 0 := by rintro rfl; simp_all
    have hb₀ : b₀ ≠ 0 := by rintro rfl; simp_all
    have hsq : a₁ ^ 2 = a₀ ^ 2 * (X ^ 2 + C ((1 : ℂ) / (k + 1))) :=
      mul_left_cancel₀ (mul_ne_zero hc₁ hb₀) (by
        linear_combination a₁ * h2 - a₀ * h3 - a₀ * (X ^ 2 + C ((1 : ℂ) / (k + 1))) * h1)
    have hc_ne : ((1 : ℂ) / (k + 1)) ≠ 0 := div_ne_zero one_ne_zero fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    exact hnosq hc_ne (a₀.natDegree + 1) a₀ a₁ ha₀ (Nat.lt_succ_self _) hsq
