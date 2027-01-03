import OMAReductions.R_oeis_a151800_R1_H1_R1_H2_R1

-- Step oeis-a151800.R1.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification of Thomas Ordowski's next-prime bound (https://oeis.org/A151800) for record gaps at primes 305 < p <= 610.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381336 (via LTS Wiki)
-- Credit: @cenyejinxi
/-!
The only strict prime gap record in (305, 610] is at p = 523 (gap 18 to 541).
Every other prime in the range has a gap at most as large as an earlier record
(14 at 113, or 18 at 523), which is certified by explicit prime chains.
For p = 523 the bound follows from the rational exponent 85/84.
-/

namespace A151800RangeB

open OMA.S_oeis_a151800

private lemma a_le_of_prime {n q : ℕ} (h : n < q) (hq : q.Prime) : a n ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (n + 1)) ⟨h, hq⟩

/-- Record case: `a p ≤ ap < p ^ (m / k) ≤ p ^ (p ^ (1 / p))`. -/
private lemma bound_of_rat {p : ℕ} (ap m k : ℕ)
    (h : 1 < p ∧ 0 < k ∧ p < ap ∧ ap.Prime ∧ ap ^ k < p ^ m ∧ m ^ p ≤ p * k ^ p) :
    ((a p - p : ℕ) : ℝ) < (p : ℝ) ^ ((p : ℝ) ^ ((1 : ℝ) / p)) - p := by
  obtain ⟨hp, hk, h0, hq, h1, h2⟩ := h
  have := a_le_of_prime h0 hq
  have h3 : (m : ℝ) / k ≤ (p : ℝ) ^ ((1 : ℝ) / p) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos, Real.rpow_natCast, div_pow, div_le_iff₀] <;>
      first | exact_mod_cast h2 | positivity
  have h4 : (ap : ℝ) < (p : ℝ) ^ ((m : ℝ) / k) := by
    rw [div_eq_mul_inv, Real.rpow_natCast_mul, Real.lt_rpow_inv_iff_of_pos, Real.rpow_natCast] <;>
      first | exact_mod_cast h1 | positivity
  have h5 : ((a p - p : ℕ) : ℝ) + p ≤ ap := by exact_mod_cast (by omega : a p - p + p ≤ ap)
  linarith [Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hp.le) h3]

/-- `Chain g b x l`: every entry of `l` is a prime at most `g` above the previous entry
(the first one at most `g` above `x`), and the last entry is at least `b`. -/
private def Chain (g b : ℕ) : ℕ → List ℕ → Bool
  | x, [] => decide (b ≤ x)
  | x, y :: l => decide (y.Prime ∧ y ≤ x + g) && Chain g b y l

private lemma le_of_chain {g b p : ℕ} (l : List ℕ) :
    ∀ x, Chain g b x l = true → x ≤ p → p < b → a p ≤ p + g := by
  induction l with
  | nil => intro x h h1 h2; simp [Chain] at h; omega
  | cons y l ih =>
    rintro x hC h1 h2
    simp only [Chain, Bool.and_eq_true, decide_eq_true_eq] at hC
    obtain ⟨⟨hy, h⟩, hl⟩ := hC
    by_cases hp : p < y
    · exact (a_le_of_prime hp hy).trans (by omega)
    · exact ih y hl (by omega) h2

/-- Non-record case: the gap at `p` is at most the record gap `g` at `q < p`. -/
private lemma not_record {b p : ℕ} (q g : ℕ) (l : List ℕ)
    (hC : 5 ≤ q ∧ q.Prime ∧ Chain g b q l = true) (hg : ∀ m, q < m → m < q + g → ¬ m.Prime)
    (h1 : q < p) (h2 : p < b)
    (hrec : ∀ q, 5 ≤ q → q < p → q.Prime → a q - q < a p - p) : False := by
  have : q + g ≤ a q := (Nat.le_find_iff _ _).2 fun m hm h => hg m h.1 hm h.2
  have := le_of_chain l q hC.2.2 h1.le h2
  have := hrec q hC.1 h1 hC.2.1
  omega

theorem solve : OMA.R_oeis_a151800_R1_H1_R1_H2_R1.H1 := by
  intro p _ h610 _ hrec
  by_cases h : p < 523
  · exact (not_record 113 14 [127, 139, 151, 163, 173, 181, 193, 199, 211, 223, 233, 241, 251, 263, 277, 283, 293, 307, 317, 331, 337, 349, 359, 373, 383, 397, 409, 421, 433, 443, 457, 467, 479, 491, 503, 509, 523]
      (by decide +kernel) (by intro m _ _; interval_cases m <;> norm_num) (by omega) h hrec).elim
  by_cases h : p = 523
  · subst h
    exact bound_of_rat 541 85 84 (by decide +kernel)
  exact (not_record 523 18 [541, 557, 571, 587, 601, 619]
    (by decide +kernel) (by intro m _ _; interval_cases m <;> norm_num) (by omega)
    (by omega : p < 619) hrec).elim

end A151800RangeB

theorem OMA.solution : OMA.R_oeis_a151800_R1_H1_R1_H2_R1.H1 := A151800RangeB.solve
