import OMAStatements.S_mo_229860

theorem OMA.solution : type_of% @OMA.S_mo_229860.main := by
  refine ⟨?_, ?_, ?_, fun ε => ?_⟩
  · intro A _ a b h1 h2
    have h : (a + b) * (a + b) = a * b + b * a := by rw [add_mul, mul_add, mul_add, h1, h2, zero_add, add_zero]
    exact ⟨h, by change (a + b) * (a + b) * a = a * ((a + b) * (a + b)); rw [h, add_mul, mul_add, mul_assoc b a a, h1, ← mul_assoc a a b, h1, mul_zero, zero_mul, add_zero, zero_add, mul_assoc],
      by change (a + b) * (a + b) * b = b * ((a + b) * (a + b)); rw [h, add_mul, mul_add, mul_assoc a b b, h2, ← mul_assoc b b a, h2, mul_zero, zero_mul, add_zero, zero_add, mul_assoc]⟩
  · intro E _ _ a b hadj u
    have h : (inner ℂ (a (b u) + b (a u)) u).re = ‖b u‖ ^ 2 + ‖a u‖ ^ 2 := by
      rw [inner_add_left, Complex.add_re, hadj (b u) u, ← inner_conj_symm (b (a u)) u, ← hadj u (a u), Complex.conj_re, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; norm_cast
    exact ⟨h, by rw [h]; exact ⟨fun h0 => ⟨norm_eq_zero.1 (by nlinarith [sq_nonneg ‖b u‖, sq_nonneg ‖a u‖]), norm_eq_zero.1 (by nlinarith [sq_nonneg ‖b u‖, sq_nonneg ‖a u‖])⟩, fun ⟨h1, h2⟩ => by simp [h1, h2]⟩⟩
  · intro K _ V₀ V₁ _ _ _ _ _ _ D Ds _
    have := LinearMap.finrank_range_add_finrank_ker D
    have := Submodule.finrank_quotient_add_finrank (LinearMap.range D); omega
  · have kn (c : ℂ) (hc : c ≠ 0) : Module.finrank ℂ (LinearMap.ker (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))) = 0 := by rw [LinearMap.ker_smul _ _ hc, LinearMap.ker_id, finrank_bot]
    by_cases hε : ε = 0
    · subst hε; exact ⟨by rw [map_zero]; exact sub_self _, fun _ => by rw [zero_smul, LinearMap.ker_zero, finrank_top, Module.finrank_self], fun h => absurd rfl h⟩
    · exact ⟨by rw [kn ε hε, kn _ (by simpa using hε)]; rfl, fun h => absurd h hε, fun _ => kn ε hε⟩
