import OMAStatements.S_mo_144285_c2

/-!
Normalised reflection invariance for the blow-up of P^2_Z at a closed point of P^2_{F_p}.
Both sides simplify algebraically to t / ((1 - p * t) * (1 - p^2 * t)).
-/

theorem OMA.solution : type_of% @OMA.S_mo_144285_c2.main := by
  intro p t hp ht hm hmr
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ht0 : t ≠ 0 := ht.ne'
  simp only [OMA.S_mo_144285_c2.zetaQuotient, OMA.S_mo_144285_c2.goodDenominator,
    OMA.S_mo_144285_c2.modelDenominator, OMA.S_mo_144285_c2.eulerDenominator,
    OMA.S_mo_144285_c2.reflect, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, pow_zero, pow_one, mul_one, one_mul] at hm hmr ⊢
  have h1 : 1 - t ≠ 0 := fun h => hm (by rw [h]; ring)
  have h2 : 1 - (p : ℚ) * t ≠ 0 := fun h => hm (by rw [h]; ring)
  have h3 : 1 - (p : ℚ) ^ 2 * t ≠ 0 := fun h => hm (by rw [h]; ring)
  have hr1 : 1 - 1 / ((p : ℚ) ^ 3 * t) ≠ 0 := fun h => hmr (by rw [h]; ring)
  have hr2 : 1 - (p : ℚ) * (1 / ((p : ℚ) ^ 3 * t)) ≠ 0 := fun h => hmr (by rw [h]; ring)
  have hr3 : 1 - (p : ℚ) ^ 2 * (1 / ((p : ℚ) ^ 3 * t)) ≠ 0 := fun h => hmr (by rw [h]; ring)
  have h2' : (p : ℚ) * t - 1 ≠ 0 := fun h => h2 (by linarith)
  have h3' : (p : ℚ) ^ 2 * t - 1 ≠ 0 := fun h => h3 (by linarith)
  have hpt3 : (p : ℚ) ^ 3 * t - 1 ≠ 0 := by
    intro h; apply hr1; field_simp [hp0, ht0]; linarith
  have hL :
      t * (((1 - t) * ((1 - (p : ℚ) * t) * (1 - (p : ℚ) ^ 2 * t))) /
        ((1 - (p : ℚ) * t) * ((1 - (p : ℚ) ^ 2 * t) *
          ((1 - t) * ((1 - (p : ℚ) * t) * (1 - (p : ℚ) ^ 2 * t)))))) =
      t / ((1 - (p : ℚ) * t) * (1 - (p : ℚ) ^ 2 * t)) := by
    field_simp [h1, h2, h3]
  have hR :
      (1 / ((p : ℚ) ^ 3 * t)) *
        (((1 - 1 / ((p : ℚ) ^ 3 * t)) *
            ((1 - (p : ℚ) * (1 / ((p : ℚ) ^ 3 * t))) *
              (1 - (p : ℚ) ^ 2 * (1 / ((p : ℚ) ^ 3 * t))))) /
          ((1 - (p : ℚ) * (1 / ((p : ℚ) ^ 3 * t))) *
            ((1 - (p : ℚ) ^ 2 * (1 / ((p : ℚ) ^ 3 * t))) *
              ((1 - 1 / ((p : ℚ) ^ 3 * t)) *
                ((1 - (p : ℚ) * (1 / ((p : ℚ) ^ 3 * t))) *
                  (1 - (p : ℚ) ^ 2 * (1 / ((p : ℚ) ^ 3 * t)))))))) =
      (1 / ((p : ℚ) ^ 3 * t)) /
        ((1 - (p : ℚ) * (1 / ((p : ℚ) ^ 3 * t))) *
          (1 - (p : ℚ) ^ 2 * (1 / ((p : ℚ) ^ 3 * t)))) := by
    field_simp [hp0, ht0, hr1, hr2, hr3, h2', h3', hpt3]
  rw [hL, hR]
  have hden1 : 1 - (p : ℚ) * (1 / ((p : ℚ) ^ 3 * t)) = ((p : ℚ) ^ 2 * t - 1) / ((p : ℚ) ^ 2 * t) := by
    field_simp [hp0, ht0]
  have hden2 : 1 - (p : ℚ) ^ 2 * (1 / ((p : ℚ) ^ 3 * t)) = ((p : ℚ) * t - 1) / ((p : ℚ) * t) := by
    field_simp [hp0, ht0]
  rw [hden1, hden2]
  field_simp [hp0, ht0, h2, h3, h2', h3']
  ring
