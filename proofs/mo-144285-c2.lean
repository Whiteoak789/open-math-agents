import OMAStatements.S_mo_144285_c2

open OMA.S_mo_144285_c2

theorem OMA.solution : type_of% @OMA.S_mo_144285_c2.main := by
  intro p t hp ht h hr
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  simp only [zetaQuotient, ← mul_div_assoc, div_eq_div_iff h hr]
  simp only [goodDenominator, modelDenominator, eulerDenominator,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, pow_zero, pow_one, one_mul, mul_one, reflect]
  field_simp [ne_of_gt hpq, ne_of_gt ht] <;> ring
