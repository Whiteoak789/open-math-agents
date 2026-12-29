import OMAReductions.R_oeis_a261304_R1_H2_R1_H2_R1

-- Step oeis-a261304.R1.H2.R1.H2.R1.H1
-- Credit: @Whiteoak789
-- Extends the approach of the merged proof of oeis-a261304.R1.H2.R1.H1.

open OMA.S_oeis_a261304 (a)

private def nextA (n x : ℕ) : ℕ :=
  Int.natAbs ((x : ℤ) - (Nat.gcd x (4 * n + 3) : ℤ))

private def runA : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, n, x => runA k (n + 1) (nextA n x)

private lemma a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = nextA n (a n) := by
  rw [a]
  simp [show n ≠ 0 by omega, nextA]

private lemma runA_eq (k n : ℕ) (hn : 1 ≤ n) : runA k n (a n) = a (n + k) := by
  induction k generalizing n with
  | zero => simp [runA]
  | succ k ih =>
    rw [runA, ← a_succ n hn, ih (n + 1) (by omega)]
    congr 1
    omega

-- Store the remaining zero locations and verify each segment.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, x =>
    (!(decide (x = 0)) || decide (n = 314)) && scan k (n + 1) (nextA n x)

private lemma scan_sound (k n : ℕ) (hn : 1 ≤ n) (h : scan k n (a n) = true) :
    ∀ j, j < k → a (n + j) = 0 → n + j = 314 := by
  induction k generalizing n with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj hz
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at h
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hz ⊢
      rcases h.1 with h1 | h1
      · exact (h1 hz).elim
      · exact h1
    | succ j =>
      have h2 : scan k (n + 1) (a (n + 1)) = true := by
        rw [a_succ n hn]
        exact h.2
      have := ih (n + 1) (by omega) h2 j (by omega) (by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz)
      omega

private def checkBound : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, x =>
    decide (1259 ≤ nextA n x + n) && checkBound k (n + 1) (nextA n x)

private lemma checkBound_sound (k n : ℕ) (hn : 1 ≤ n)
    (h : checkBound k n (a n) = true) :
    ∀ j, j < k → 1259 ≤ a (n + j + 1) + (n + j) := by
  induction k generalizing n with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    simp only [checkBound, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero =>
      simpa [a_succ n hn] using h.1
    | succ j =>
      have h2 : checkBound k (n + 1) (a (n + 1)) = true := by
        rw [a_succ n hn]
        exact h.2
      have := ih (n + 1) (by omega) h2 j (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert :
    scan 300 301 (runA 300 1 1) = true ∧
    checkBound 944 315 (runA 314 1 1) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a261304_R1_H2_R1_H2_R1.H1 := by
  intro s n hlo hhi hs hsn hz _ _ _
  have a1 : a 1 = 1 := by decide
  have e300 : runA 300 1 1 = a 301 := by
    have h := runA_eq 300 1 (by omega)
    rw [a1] at h
    exact h
  have e314 : runA 314 1 1 = a 315 := by
    have h := runA_eq 314 1 (by omega)
    rw [a1] at h
    exact h
  have c1 := cert.1
  have c2 := cert.2
  rw [e300] at c1
  rw [e314] at c2
  have hzero := scan_sound 300 301 (by omega) c1 (s - 301) (by omega)
  have es : s = 314 := by
    have := hzero (by simpa [show 301 + (s - 301) = s by omega] using hz)
    omega
  subst s
  by_cases hn : n < 1259
  · have hb := checkBound_sound 944 315 (by omega) c2 (n - 315) (by omega)
    have e : 315 + (n - 315) = n := by omega
    rw [e] at hb
    omega
  · omega
