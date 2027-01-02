import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R2_H1_R1

-- The converse to extracting a prime power from a strict increase of psi.
private theorem psi_lt_of_prime_power {a b n : ℕ} (hn : IsPrimePow n)
    (ha : a < n) (hb : n ≤ b) : Chebyshev.psi (a : ℝ) < Chebyshev.psi (b : ℝ) := by
  have hadd := Finset.sum_Ioc_consecutive
    (fun i : ℕ => ArithmeticFunction.vonMangoldt i) (Nat.zero_le a) (ha.le.trans hb)
  have hpos : 0 < ∑ i ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt i :=
    Finset.sum_pos' (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      ⟨n, Finset.mem_Ioc.mpr ⟨ha, hb⟩, ArithmeticFunction.vonMangoldt_pos_iff.mpr hn⟩
  simp only [Chebyshev.psi, Nat.floor_natCast]
  rw [← hadd]
  exact lt_add_of_pos_right _ hpos

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro x _ hx
  subst x
  have h5 : IsPrimePow 5 :=
    (isPrimePow_nat_iff 5).mpr ⟨5, 1, by decide, by decide, by decide⟩
  exact psi_lt_of_prime_power h5 (by decide) (by decide)
