import OMAStatements.S_mo_144285_c2

theorem OMA.solution : type_of% @OMA.S_mo_144285_c2.main := by
  intro p t hp ht h1 h2
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ht0 : t ≠ 0 := ht.ne'
  rw [OMA.S_mo_144285_c2.zetaQuotient, OMA.S_mo_144285_c2.zetaQuotient,
    ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff h1 h2]
  simp only [OMA.S_mo_144285_c2.goodDenominator, OMA.S_mo_144285_c2.modelDenominator,
    OMA.S_mo_144285_c2.eulerDenominator, OMA.S_mo_144285_c2.reflect,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  field_simp
  ring
