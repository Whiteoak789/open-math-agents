import OMAStatements.S_oeis_a266072
open PowerSeries OMA.S_oeis_a266072

theorem OMA.solution : type_of% @OMA.S_oeis_a266072.main := by
  have upd (l c r : Bool) : update l c r = (!l && !c) := by cases l <;> cases c <;> cases r <;> decide
  have cs (n : ℕ) (i : ℤ) : cell (n + 1) i = (!cell n (i - 1) && !cell n i) := by simp only [cell, upd]
  have cp (k : ℕ) : (∀ i, cell (2 * k) i = decide (i = k)) ∧ (∀ i, cell (2 * k + 1) i = !(decide (i = k) || decide (i = k + 1))) := by
    induction k with
    | zero => exact ⟨fun _ => rfl, fun i => by rw [cs]; change (!decide (i - 1 = 0) && !decide (i = 0)) = _; by_cases h1 : i = 0 <;> by_cases h2 : i - 1 = 0 <;> simp [h1] <;> omega⟩
    | succ k ih =>
      have h2 i : cell (2 * (k + 1)) i = decide (i = ((k + 1 : ℕ) : ℤ)) := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, cs, ih.2, ih.2]; by_cases a : i = k + 1 <;> simp [a] <;> omega
      exact ⟨h2, fun i => by rw [cs, h2, h2]; push_cast; by_cases a : i - 1 = k + 1 <;> by_cases b : i = k + 1 <;> simp [a, b] <;> omega⟩
  have ac (n : ℕ) : a n = (n : ℤ) - (-1 : ℤ) ^ n * ((n : ℤ) - 1) := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> unfold a
    · simp_rw [(cp k).1, show ∀ j : ℕ, decide (((j : ℤ) - ((2 * k : ℕ) : ℤ)) = k) = decide (j = 3 * k) from fun j => by simp only [decide_eq_decide]; push_cast; omega, decide_eq_true_eq]
      rw [Finset.sum_ite_eq']; simp [show 3 * k ∈ Finset.range (2 * (2 * k) + 1) by simp; omega]
    · simp_rw [(cp k).2]
      have pt (j : ℕ) : (if (!(decide (((j : ℤ) - ((2 * k + 1 : ℕ) : ℤ)) = k) || decide (((j : ℤ) - ((2 * k + 1 : ℕ) : ℤ)) = k + 1))) = true then (1 : ℤ) else 0)
          = 1 - (if j = 3 * k + 1 then 1 else 0) - (if j = 3 * k + 2 then 1 else 0) := by
        push_cast; by_cases a : j = 3 * k + 1 <;> by_cases b : j = 3 * k + 2 <;> simp [a, b] <;> omega
      simp_rw [pt]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [show 3 * k + 1 ∈ Finset.range (2 * (2 * k + 1) + 1) by simp; omega, show 3 * k + 2 ∈ Finset.range (2 * (2 * k + 1) + 1) by simp; omega]
      rw [Odd.neg_one_pow ⟨k, by ring⟩]; push_cast; ring
  refine ⟨ac, fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩; rw [ac, ac, ac]; simp only [Nat.reduceSubDiff, pow_add]; push_cast; ring_nf, ?_⟩
  rw [show ((-1 + X ^ 2) ^ 2 : ℚ⟦X⟧) = 1 - 2 * X ^ 2 + X ^ 4 by ring]
  ext n; rcases n with _ | _ | _ | _ | n <;> simp [mul_sub, mul_add, ← mul_assoc, coeff_mul_C, ← map_ofNat C, coeff_X, ac, pow_succ] <;> ring
