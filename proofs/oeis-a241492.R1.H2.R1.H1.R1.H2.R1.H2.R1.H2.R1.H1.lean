import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a241492.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241492.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ p q e t : ℕ, 300 < p → p ≤ 600 → 1000 < p → p.Prime → q.Prime → 3 < q → p-1=2*e*q →     e=2^t → 15 ≤ t → p ∣ Nat.gcd (2^e - 1) (3^e + 1) →     (∃ u : ZMod p, u^e = -1 ∧ ∃ j<2*e, Odd j ∧ (u-u^j)^2=2*(u+u^j)) →     ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧         ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q e t _ hp hp2
  omega
