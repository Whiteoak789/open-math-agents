import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @PythonProgrammer77

/-- Each distinct prime contributes a factor of at least two. -/
private theorem prime_count_bound {n : ℕ} (hn : 0 < n) : 2 ^ n.primeFactors.card ≤ n := by
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod' fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi _ hcard
  have h : 2 ^ 10 ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ n.primeFactors.card by omega)).trans
      (prime_count_bound (by omega))
  omega
