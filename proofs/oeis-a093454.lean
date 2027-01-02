import OMAStatements.S_oeis_a093454

open OMA.S_oeis_a093454

private lemma two_pow_dvd_fact : ∀ m, 2 ^ m ∣ (2 * m).factorial
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ']
    exact mul_dvd_mul ⟨m + 1, by omega⟩ (dvd_mul_of_dvd_right (two_pow_dvd_fact m) _)

private lemma lt_two_pow : ∀ m, 8 ≤ m → m * (2 * m + 1) < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a093454.main) := by
  intro hfin
  obtain ⟨k, hk⟩ := hfin.bddAbove
  set m := k + 8
  have hnot : ¬ (2 * m).factorial ∣ blockLcm (2 * m) := by
    intro hd
    have nz : ∀ x ∈ block (2 * m), x ≠ 0 := fun x hx => by simp [block] at hx; omega
    have hfac := (Nat.prime_two.pow_dvd_iff_le_factorization (Finset.lcm_ne_zero_iff.2 nz)).1
      ((two_pow_dvd_fact m).trans hd)
    unfold blockLcm at hfac
    rw [Finset.factorization_lcm nz] at hfac
    have hsup : (block (2 * m)).sup (fun x => x.factorization 2) ≤ m - 1 := by
      refine Finset.sup_le fun x hx => ?_
      by_contra! h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (nz x hx))
        ((Nat.prime_two.pow_dvd_iff_le_factorization (nz x hx)).2 (show m ≤ x.factorization 2 by omega))
      have hx2 := (Finset.mem_Icc.1 hx).2
      have hlt := lt_two_pow m (by omega)
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)] at hx2
      omega
    omega
  have := hk ⟨by omega, hnot⟩
  omega
