import OMAStatements.S_mo_486745
open OMA.S_mo_486745 Real Set

-- Credit: @pankajarm
theorem OMA.solution : type_of% @OMA.S_mo_486745.main := fun Q ρ p γ _ _ hQ hp hρ t ht => by
  simp only [W₁] at hQ ⊢
  let g (s : ℝ) := exp s • (F (ρ s) - F p)
  have hd (s : ℝ) (hs : s ∈ Ici 0) : HasDerivWithinAt g (exp s • (F (Q (ρ s)) - F (Q p))) (Ici 0) s :=
    (((hasDerivAt_exp s).hasDerivWithinAt (s := Ici 0)).smul ((hρ s hs).sub_const (F p))).congr_deriv <| by
      rw [hp, ← smul_add]; congr 1; abel
  have k := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (δ := ‖g 0‖) (K := γ) (ε := 0)
    (fun x hx => (hd x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun x hx => (hd x hx.1).mono (Ici_subset_Ici.2 hx.1)) le_rfl (fun x _ => by
      rw [norm_smul, norm_smul, norm_eq_abs, abs_of_pos (exp_pos x), add_zero]
      have h := hQ (ρ x) p; rw [hp] at h ⊢
      nlinarith [mul_le_mul_of_nonneg_left h (exp_pos x).le]) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at k
  simp only [g, norm_smul, norm_eq_abs, abs_of_pos (exp_pos _), exp_zero, abs_one, one_mul] at k
  rw [show exp ((γ - 1) * t) = exp (γ * t) / exp t by rw [← exp_sub]; ring_nf, mul_div_assoc', le_div_iff₀ (exp_pos t)]
  linarith
