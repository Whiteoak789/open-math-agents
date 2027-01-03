import OMAStatements.S_arxiv_2310_02413
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02413.main := by
  intro r hr s hs hdeg
  have hr0 : r ≠ 0 := by omega
  obtain ⟨x0, hx0⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.1 hdeg)
  set q : ℂ[X] := X - C x0
  have hqp : Prime q := prime_X_sub_C x0
  set P : Ideal ℂ[X] := Ideal.span {q}
  have hPp : P.IsPrime := (Ideal.span_singleton_prime hqp.ne_zero).2 hqp
  have hmon : ((X : (ℂ[X])[X]) ^ r - C s).Monic := monic_X_pow_sub_C s hr0
  have hnd : ((X : (ℂ[X])[X]) ^ r - C s).natDegree = r := natDegree_X_pow_sub_C
  refine IsEisensteinAt.irreducible (𝓟 := P) (hmon.isEisensteinAt_of_mem_of_notMem hPp.ne_top ?_ ?_) hPp hmon.isPrimitive (by omega)
  · intro n hn; rw [hnd] at hn; rw [coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [if_neg hr0.symm, zero_sub]; exact P.neg_mem_iff.2 (Ideal.mem_span_singleton.2 (dvd_iff_isRoot.2 hx0))
    · simp only [if_neg (by omega : n ≠ r), if_neg (by omega : n ≠ 0), sub_zero]; exact P.zero_mem
  · rw [coeff_sub, coeff_X_pow, coeff_C, if_neg hr0.symm, if_pos rfl, zero_sub, (P ^ 2).neg_mem_iff,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact fun h => hqp.not_isUnit (hs.squarefree q (by rwa [← pow_two]))
