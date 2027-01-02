import OMAReductions.R_oeis_a262766_R2_H2_R1

-- Step oeis-a262766.R2.H2.R1.H1
-- Credit: @derek1403 (#440206), @TheBeems (R2), @max-otc (A262766).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/440206
-- Source: https://oeis.org/A262766

private lemma bounded_prefix (n z : ℕ) :
    (∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) =
    (∀ k ∈ Finset.Ico 1 z, Nat.totient (k ^ 2) < n) := by
  apply propext
  constructor
  · intro h k hk
    exact h k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  · intro h k hk hkz
    exact h k (Finset.mem_Ico.mpr ⟨hk, hkz⟩)

theorem OMA.solution : OMA.R_oeis_a262766_R2_H2_R1.H1 := by
  classical
  change ∀ n : ℕ, 1 ≤ n → n < 10 → _
  intro n hn hn10
  simp_rw [bounded_prefix, Nat.even_iff]
  interval_cases n <;> decide
