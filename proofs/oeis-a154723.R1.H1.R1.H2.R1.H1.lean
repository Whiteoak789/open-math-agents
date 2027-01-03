import OMAReductions.R_oeis_a154723_R1_H1_R1_H2_R1

-- Step oeis-a154723.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a154723.R1.H1.R1.H2.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ n : ℕ, 3001 < n → n ≤ 6002 → n % 3 = 2 →     ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

-- For every n with 3001 < n ≤ 6002 and n % 3 = 2, a kernel search finds primes n-1-d and n+1+d
-- (d < 232), verifying the conjecture of https://oeis.org/A154723 on this range.

namespace OMA.P_oeis_a154723_R1_H1_R1_H2_R1_H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/oeis-a154723.R1.H1.R1.H1.lean#L6-L46 (via LTS Wiki)
-- Credit: @survexman (https://github.com/lefttosolve2/open-math-agents/pull/366618), adapted to the next range.
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 390625. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with ((h | h) | h) | h <;> exact G h1 h
/-- Row test: `n % 3 ≠ 2`, or primes `n - 1 - d` and `n + 1 + d` with `d < n`, `d < 232`. -/
def r (n : ℕ) : Bool :=
  n % 3 != 2 || (List.range 232).any fun d => Nat.blt d n && pb (n - 1 - d) && pb (n + 1 + d)

set_option maxRecDepth 10000 in
lemma T0 : ((List.range 500).all fun k => r (3003 + k)) = true := by decide +kernel
set_option maxRecDepth 10000 in
lemma T1 : ((List.range 500).all fun k => r (3503 + k)) = true := by decide +kernel
set_option maxRecDepth 10000 in
lemma T2 : ((List.range 500).all fun k => r (4003 + k)) = true := by decide +kernel
set_option maxRecDepth 10000 in
lemma T3 : ((List.range 500).all fun k => r (4503 + k)) = true := by decide +kernel
set_option maxRecDepth 10000 in
lemma T4 : ((List.range 500).all fun k => r (5003 + k)) = true := by decide +kernel
set_option maxRecDepth 10000 in
lemma T5 : ((List.range 500).all fun k => r (5503 + k)) = true := by decide +kernel
lemma T (n : ℕ) (h1 : 3002 ≤ n) (h2 : n < 6003) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  by_cases h0 : n = 3002
  · subst h0; decide +kernel
  by_cases g0 : n < 3503
  · exact key _ _ T0 (by omega) (by omega)
  by_cases g1 : n < 4003
  · exact key _ _ T1 (by omega) (by omega)
  by_cases g2 : n < 4503
  · exact key _ _ T2 (by omega) (by omega)
  by_cases g3 : n < 5003
  · exact key _ _ T3 (by omega) (by omega)
  by_cases g4 : n < 5503
  · exact key _ _ T4 (by omega) (by omega)
  exact key _ _ T5 (by omega) (by omega)

end OMA.P_oeis_a154723_R1_H1_R1_H2_R1_H1

open OMA.P_oeis_a154723_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a154723_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 h3
  have hr := T n (by omega) (by omega)
  simp only [r, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at hr
  rcases hr with h | ⟨d, -, ⟨a, b⟩, c⟩
  · exact absurd h3 h
  · exact ⟨n - 1 - d, n + 1 + d, Or.inr (L b), Or.inr (L c), by omega, by omega, by omega⟩
