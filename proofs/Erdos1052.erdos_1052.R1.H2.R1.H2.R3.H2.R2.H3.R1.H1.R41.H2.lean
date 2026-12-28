import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd : p + 1 ∣ 2 * n := by
    simpa [hfac, add_comm] using (Finset.dvd_prod_of_mem _ hp).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn).dvd
  refine (Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1)).resolve_right fun ⟨r, hr, hrd, ho⟩ => ?_
  have := hpp.eq_one_or_self_of_dvd 2
  have := hpp.two_le
  have := hr.two_le
  have := Nat.odd_iff.1 ho
  have := hmin r (Nat.mem_primeFactors.2 ⟨hr, (hr.dvd_mul.1 (hrd.trans hd)).resolve_left fun h => by have := Nat.le_of_dvd two_pos h; omega, hn.2.ne'⟩) (by omega)
  obtain ⟨_ | _ | k, hk⟩ := hrd <;> [omega; omega; nlinarith]
