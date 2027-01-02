import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn q hq
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  have hqd : q ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hs]
    exact Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hq) 2
  obtain ⟨r, hr, h⟩ := ((Nat.prime_of_mem_primeFactors hq).prime.dvd_finset_prod_iff _).mp hqd
  exact ⟨r, hr, by rwa [add_comm] at h⟩
