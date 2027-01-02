import OMAStatements.S_oeis_a034178

-- Problem: A034178, Bryant's, Barrera's and Arndt's descriptions of the number of
-- representations n = a^2 - b^2 with a > b >= 0.
-- Credit: @ShoQo
-- Proof: bijections between {(a, b)}, {(m, j)}, the divisors d = m and the squares k = b^2.

open OMA.S_oeis_a034178

theorem OMA.solution : type_of% @OMA.S_oeis_a034178.main :=
by
  intro n hn
  have hT : {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ^ 2 + 2 * p.1 * p.2 = n}.ncard = a n := by
    refine Set.BijOn.ncard_eq (f := fun p => (p.1 + p.2, p.2)) ⟨?_, ?_, ?_⟩
    · rintro ⟨m, j⟩ ⟨hm : 0 < m, rfl⟩
      exact ⟨by simp only; omega, by ring⟩
    · rintro ⟨m, j⟩ - ⟨m', j'⟩ - h
      simp at h ⊢; omega
    · rintro ⟨x, y⟩ ⟨hlt : y < x, h : x ^ 2 = y ^ 2 + n⟩
      obtain ⟨m, rfl⟩ : ∃ m, x = m + y := ⟨x - y, by omega⟩
      exact ⟨(m, y), ⟨show 0 < m by omega, show m ^ 2 + 2 * m * y = n by linarith⟩, rfl⟩
  refine ⟨?_, ?_, hT.symm⟩
  · rw [← hT]
    refine Set.BijOn.ncard_eq (f := Prod.fst) ⟨?_, ?_, ?_⟩
    · rintro ⟨m, j⟩ ⟨hm, rfl⟩
      have e : m ^ 2 + 2 * m * j = m * (m + 2 * j) := by ring
      refine ⟨⟨_, e⟩, by nlinarith, m + j, ?_⟩
      rw [e, Nat.mul_div_cancel_left _ hm]; ring
    · rintro ⟨m, j⟩ ⟨hm, h⟩ ⟨_, j'⟩ ⟨-, h'⟩ (rfl : m = _)
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos two_pos hm)
        (Nat.add_left_cancel (h.trans h'.symm)))
    · rintro d ⟨⟨e, rfl⟩, h, r, hr⟩
      have d0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
      rw [Nat.mul_div_cancel_left e d0] at hr
      have := Nat.le_of_mul_le_mul_left h d0
      refine ⟨(d, r - d), ⟨d0, ?_⟩, rfl⟩
      obtain rfl : e = d + 2 * (r - d) := by omega
      simp; ring
  · refine Set.BijOn.ncard_eq (f := fun p => p.2 ^ 2) ⟨?_, ?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨-, h : x ^ 2 = y ^ 2 + n⟩
      refine ⟨x + y, ?_⟩
      simp [← h, add_comm]
    · rintro ⟨x, y⟩ ⟨-, h⟩ ⟨x', y'⟩ ⟨-, h'⟩ e
      obtain rfl := Nat.pow_left_injective two_ne_zero e
      obtain rfl := Nat.pow_left_injective two_ne_zero (h.trans h'.symm)
      rfl
    · rintro k ⟨m, h⟩
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
      have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (k + n))
      have : (m : ℝ) ≠ 0 := h ▸ by positivity
      push_cast at h h2
      have S : ∀ (j : ℕ) (c : ℤ), √j * (2 * m) = c → IsSquare j := fun j c e => by_contra fun d =>
        irrational_sqrt_natCast_iff.2 d ⟨c / (2 * m), by push_cast; rw [← e]; field_simp⟩
      obtain ⟨y, hy⟩ := S k (m ^ 2 - n) (by push_cast; rw [← h]; linear_combination h1 - h2)
      obtain ⟨x, hx⟩ := S (k + n) (m ^ 2 + n) (by push_cast; rw [← h]; linear_combination h2 - h1)
      refine ⟨(x, y), ⟨Nat.mul_self_lt_mul_self_iff.1 (by omega : y * y < x * x), ?_⟩, by rw [hy]; exact sq y⟩
      simp only [sq, ← hx, ← hy]
