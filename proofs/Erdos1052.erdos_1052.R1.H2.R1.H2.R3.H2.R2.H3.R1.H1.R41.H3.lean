import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R41

-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R3.H2.R14.H1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hp := Nat.prime_of_mem_primeFactors hP
  obtain ⟨r, hr, hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 (by rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]; exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2)
  by_cases h2 : r = 2
  · subst h2; left; rwa [Nat.factorization_def n Nat.prime_two, add_comm] at hd
  have hrp := Nat.prime_of_mem_primeFactors hr
  have := hmax r hr
  have := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  refine .inr ⟨r, hr, h2, not_lt.1 fun c => ?_, hd⟩
  rw [show n.factorization r = 1 by omega, pow_one] at hd
  have := hp.eq_one_or_self_of_dvd 2
  have := hrp.eq_one_or_self_of_dvd 2
  have := hrp.two_le
  obtain ⟨_ | _ | k, hk⟩ := hd <;> [omega; omega; nlinarith]
