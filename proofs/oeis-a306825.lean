import OMAStatements.S_oeis_a306825
open OMA.S_oeis_a306825

theorem OMA.solution : type_of% @OMA.S_oeis_a306825.main := by
  have gr (n : ℕ) : 0 ≤ U n ∧ U n + 1 ≤ U (n + 1) := by
    induction n with | zero => decide | succ n ih => change _ ∧ _ ≤ 4 * U (n + 1) - U n; omega
  have addU (m n : ℕ) : U (m + n + 1) = U (m + 1) * U (n + 1) - U m * U n := by
    induction n using Nat.twoStepInduction with
    | zero => change U (m + 1) = U (m + 1) * 1 - U m * 0; ring
    | one => change 4 * U (m + 1) - U m = U (m + 1) * 4 - U m * 1; ring
    | more n h0 h1 =>
      change 4 * U (m + (n + 1) + 1) - U (m + n + 1) = _
      rw [h0, h1]; change _ = U (m + 1) * (4 * U (n + 2) - U (n + 1)) - U m * (4 * U (n + 1) - U n); ring
  have key (p : ℕ) (hp : p.Prime) : ¬ ∃ q : ℕ, q.Prime ∧ a p = q := fun ⟨q, hq, h⟩ => by
    have hU : U p = (q : ℤ) := by
      rw [a, hp.divisors, Finset.prod_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
        ArithmeticFunction.moebius_apply_one, show U 1 = 1 from rfl] at h; simp at h; exact_mod_cast h
    have ⟨x, y, hx, hy, hxy⟩ : ∃ x y : ℤ, 2 ≤ x ∧ 2 ≤ y ∧ U p = x * y := by
      rcases hp.eq_two_or_odd' with rfl | ⟨m, rfl⟩
      · exact ⟨2, 2, le_rfl, le_rfl, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hp.two_le; omega : m ≠ 0)
      have ⟨h1, h2⟩ := gr k; have : U (k + 2) = 4 * U (k + 1) - U k := rfl
      exact ⟨U (k + 2) - U (k + 1), U (k + 2) + U (k + 1), by omega, by omega, by rw [show 2 * (k + 1) + 1 = (k + 1) + (k + 1) + 1 by omega, addU]; ring⟩
    have hpr := Nat.prime_iff_prime_int.1 hq; rw [← hU, hxy] at hpr
    rcases hpr.irreducible.isUnit_or_isUnit rfl with h | h <;> simp [Int.isUnit_iff] at h <;> omega
  have he : {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ a p = q} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p h => key p h.1 h.2
  exact ⟨by simp [he], key⟩
