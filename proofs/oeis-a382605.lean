import OMAStatements.S_oeis_a382605
open OMA.S_oeis_a382605

theorem OMA.solution : type_of% @OMA.S_oeis_a382605.main := fun n hn => by
  have ht (k : ℕ) : 2 * total k = k * (k + 1) := by
    induction k with | zero => simp [total] | succ k ih => rw [total, mul_add, ih]; ring
  have sq (x : ℕ) : x ^ 2 % 4 ≤ 1 := by rw [Nat.pow_mod]; have := Nat.mod_lt x (by decide : 0 < 4); interval_cases x % 4 <;> decide
  have hb (h : Even (total n)) : folds n ∧ inA154708 n := by
    obtain ⟨r, hr⟩ := h
    have d : n * (n + 1) % 4 = 0 := by rw [← ht]; omega
    rw [Nat.mul_mod] at d
    have c : n = 4 * (n / 4) ∨ n = 4 * (n / 4) + 3 := by
      by_contra! bad
      rcases (by omega : n % 4 = 1 ∨ n % 4 = 2) with e | e <;> rw [e, show (n + 1) % 4 = n % 4 + 1 by omega, e] at d <;> contradiction
    generalize n / 4 = m at c
    rcases c with rfl | rfl
    · exact ⟨⟨m, 3 * m, by omega, by omega, by nlinarith only [ht m, ht (3 * m), ht (4 * m)]⟩, ⟨3 * m + 1, 5 * m + 1, by omega, by omega, by ring⟩⟩
    · exact ⟨⟨m, 3 * m + 2, by omega, by omega, by nlinarith only [ht m, ht (3 * m + 2), ht (4 * m + 3)]⟩, ⟨3 * m + 2, 5 * m + 4, by omega, by omega, by ring⟩⟩
  have e : folds n ↔ Even (total n) := ⟨fun ⟨i, j, _, _, h⟩ => ⟨total j - total i, by omega⟩, fun h => (hb h).1⟩
  exact ⟨e, e.trans ⟨fun h => (hb h).2, fun ⟨b, c, _, _, h⟩ => by rw [← ht] at h; have := sq b; have := sq c; exact ⟨total n / 2, by omega⟩⟩⟩
