import OMAStatements.S_arxiv_2609_31617

open OMA.S_arxiv_2609_31617
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31617.main := by
  intro I lam σ τ H φ hI_open hI_ord hH hH_pos hlam hσ hτ hστ hφ hODE hφσ hdφσ hφτ hφ_pos
  have hIcc : Set.Icc σ τ ⊆ I := hI_ord.out hσ hτ
  let W (s : ℝ) := deriv φ s ^ 2 - φ s * deriv (deriv φ) s
  let W' (s : ℝ) := deriv φ s ^ 2 - φ s * (H s * deriv φ s - lam * φ s)
  let g (s : ℝ) := Real.exp (-∫ t in σ..s, H t) * W s
  have hgd (s : ℝ) (hs : s ∈ I) : HasDerivAt g (-Real.exp (-∫ t in σ..s, H t) * deriv H s * φ s * deriv φ s) s := by
    have h1 := ((intervalIntegral.integral_hasDerivAt_right
      (hH.continuousOn.mono (hI_ord.uIcc_subset hσ hs)).intervalIntegrable
      ((hH.continuousOn.stronglyMeasurableAtFilter hI_open) s hs)
      (hH.continuousOn.continuousAt (hI_open.mem_nhds hs))).neg).exp
    have hφa := ((hφ.differentiableOn (by simp)).differentiableAt (hI_open.mem_nhds hs)).hasDerivAt
    have hdφa := ((hφ.deriv_of_isOpen hI_open le_rfl).differentiableOn_one.differentiableAt (hI_open.mem_nhds hs)).hasDerivAt
    have hHa := (hH.differentiableOn_one.differentiableAt (hI_open.mem_nhds hs)).hasDerivAt
    have hW' : HasDerivAt W' (2 * deriv φ s * deriv (deriv φ) s -
        (deriv φ s * (H s * deriv φ s - lam * φ s) + φ s * (deriv H s * deriv φ s + H s * deriv (deriv φ) s - lam * deriv φ s))) s :=
      ((hdφa.fun_pow 2).fun_sub (hφa.fun_mul ((hHa.fun_mul hdφa).fun_sub (hφa.const_mul lam)))).congr_deriv (by norm_num)
    have hW : HasDerivAt W (H s * W s - deriv H s * φ s * deriv φ s) s :=
      (hW'.congr_of_eventuallyEq (by
        filter_upwards [hI_open.mem_nhds hs] with y hy
        simp only [W, W']; rw [show deriv (deriv φ) y = H y * deriv φ y - lam * φ y by linarith [hODE y hy]])).congr_deriv
        (by dsimp [W]; rw [show deriv (deriv φ) s = H s * deriv φ s - lam * φ s by linarith [hODE s hs]]; ring)
    exact (h1.fun_mul hW).congr_deriv (by simp only [Pi.neg_apply]; ring)
  intro s hs; change 0 < W s; by_contra! hWle
  obtain ⟨s₁, hs₁, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hστ.le)
    fun t ht => (hgd t (hIcc ht)).continuousAt.continuousWithinAt
  have hgσ : g σ = 1 := by simp [g, W, intervalIntegral.integral_same, hφσ, hdφσ]
  have hgτ : 0 ≤ g τ := by simp only [g, W, hφτ, zero_mul, sub_zero]; positivity
  have hgs : g s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hWle
  obtain ⟨u, hu, humin, hgu⟩ : ∃ u ∈ Set.Ioo σ τ, IsMinOn g (Set.Icc σ τ) u ∧ g u ≤ 0 := by
    by_cases hlt : g s₁ < 0
    · exact ⟨s₁, ⟨lt_of_le_of_ne hs₁.1 fun e => by rw [← e, hgσ] at hlt; linarith,
        lt_of_le_of_ne hs₁.2 fun e => by rw [e] at hlt; linarith⟩, hmin, hlt.le⟩
    · have heq : g s = g s₁ := le_antisymm (hgs.trans (not_lt.1 hlt)) (hmin ⟨hs.1.le, hs.2.le⟩)
      exact ⟨s, hs, fun t ht => heq.symm ▸ hmin ht, hgs⟩
  have huI : u ∈ I := hIcc ⟨hu.1.le, hu.2.le⟩
  have hd0 := (humin.isLocalMin (Icc_mem_nhds hu.1 hu.2)).hasDerivAt_eq_zero (hgd u huI)
  have hexp : 0 < Real.exp (-∫ t in σ..u, H t) := Real.exp_pos _
  have hdφ0 : deriv φ u = 0 := (mul_eq_zero.1 hd0).resolve_left
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hexp.ne') (hH_pos u huI).ne') (hφ_pos u hu).ne')
  have hd2 : deriv (deriv φ) u = -lam * φ u := by have := hODE u huI; rw [hdφ0, mul_zero, sub_zero] at this; linarith
  have : 0 < g u := mul_pos hexp (by simp only [W, hdφ0, hd2]; nlinarith [sq_pos_of_pos (hφ_pos u hu)])
  linarith
