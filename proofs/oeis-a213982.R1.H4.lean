import OMAReductions.R_oeis_a213982_R1
import Mathlib

-- Step oeis-a213982.R1.H4: hypothesis H4 of reduction oeis-a213982.R1
-- Credit: @Cube-Oakley
-- H4 := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,   let p := Nat.nth Nat.Prime   let g := fun i : ℕ => (p i : ℝ) - p (i-1)   δ * (N * Real.log N) ≤ ∑ n ∈ Finset.Icc 1 N, max 0 (g n - g (max 1 (n-1)))

-- Classical result of P. Erdos and P. Turan, On some new questions on the distribution of prime numbers,
-- Bull. Amer. Math. Soc. 54 (1948), 371-378: https://doi.org/10.1090/S0002-9904-1948-09010-3
-- Proof via the Selberg upper-bound sieve for nearly equally spaced prime triples.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/oeis-a308728.lean#L21-L1152 (via LTS Wiki)
-- Credit: @julianibarz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Erdos16.erdos_16.variant.romanoff.R1.H2.lean#L27-L1152 (via LTS Wiki)
-- Credit: @senamakel
-- The Mertens and abstract residue sieve lemmas are reused under Apache 2.0.

section PrimePairAnalytic

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨mertens1Const + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := mertens2NatConst + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' second theorem**, existential form. -/
theorem mertens2 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C :=
  ⟨mertens2Const, abs_sum_inv_sub_log_log_le⟩

theorem log_one_sub_inv_bounds {p : ℕ} (hp : p.Prime) :
    -(1 / (p : ℝ)) - Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        Real.log (1 - 1 / (p : ℝ)) ∧
      Real.log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at h
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

/-- **Mertens' third theorem**, explicit form. For real `z ≥ 2`,
`exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp (mertens2Const) / log z`
with `c = mertens2Const + primePowerConst / log 2`. -/
theorem prod_one_sub_inv_bounds (z : ℝ) (hz : 2 ≤ z) :
    Real.exp (-(mertens2Const + primePowerConst / Real.log 2)) / Real.log z ≤
        ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ Real.exp mertens2Const / Real.log z := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hne : ∀ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    intro h; linarith
  have hPpos : 0 < ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP := Real.log_prod (s := Nat.primesLE ⌊z⌋₊) (f := fun p => (1 - 1 / (p : ℝ))) hne
  have hup : Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) ≤
      -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p := by
    rw [hlogP, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p hp => (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).2
  have hlo : -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p - primePowerConst / Real.log 2 ≤
      Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) := by
    rw [hlogP]
    have hK := sum_log_div_mul_sub_one_le (Nat.primesLE ⌊z⌋₊)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK' : ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        primePowerConst / Real.log 2 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hK hl2.le
    have hs := Finset.sum_le_sum (s := Nat.primesLE ⌊z⌋₊) fun p hp =>
      (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hs
    linarith
  have hM := abs_sum_inv_sub_log_log_le z hz
  rw [abs_le] at hM
  have hexp : ∀ t : ℝ, Real.exp t / Real.log z = Real.exp (t - Real.log (Real.log z)) := by
    intro t
    rw [Real.exp_sub, Real.exp_log hlz]
  rw [hexp, hexp, ← Real.exp_log hPpos]
  constructor
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]

/-- **Mertens' third theorem**, existential form: there are constants `0 < c₁` and `c₂` with
`c₁ / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ c₂ / log z` for all real `z ≥ 2`. -/
theorem mertens3 : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℝ, 2 ≤ z →
    c₁ / Real.log z ≤ ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ c₂ / Real.log z :=
  ⟨_, _, Real.exp_pos _, Real.exp_pos _, prod_one_sub_inv_bounds⟩


end OMALib.Mertens


open scoped Classical
open Finset

namespace OMALib.Sieve

variable {ι : Type*} [DecidableEq ι]

/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => hFun_pos hg0 hg1 (hS hp)

/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract

/-! ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp.pos, ← ih hS']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-! ## Selberg's sieve for residue conditions -/

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast (hQ p hp).pos)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => (hQ p (hS.1 hp)).one_lt.le

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

theorem card_levelFamily_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS hT
      have h1 := Nat.primeFactors_prod (s := S) fun p hp => hQ p (hS.1 hp)
      have h2 := Nat.primeFactors_prod (s := T) fun p hp => hQ p (hT.1 hp)
      simp only at h
      rw [← h1, ← h2, h])
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have key := selberg_residue N Q hQ C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => (hQ p (h₁'.1 (mem_inter.mp hp).1)).pos)
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

end OMALib.Sieve
end PrimePairAnalytic

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6328de3dc3320166ddd1ec894d7a2937304fdb6/proofs/mo-229275.R1.H1.R1.H2.R1.H1.lean#L1157-L1560 (via LTS Wiki)
-- Credit: @kumagi (https://github.com/lefttosolve2/open-math-agents/pull/379491)
namespace TupleSieve

open Finset Filter OMALib.Sieve
open scoped Classical Topology
noncomputable section

-- The first moment of log d for the untruncated sieve weights.
lemma moment (g : ℕ → ℝ) (Q : Finset ℕ) (hg : ∀ p ∈ Q, g p < 1) :
    ∑ S ∈ Q.powerset, (∏ p ∈ S, hFun g p) * ∑ p ∈ S, Real.log p =
    (∏ p ∈ Q, (1 + hFun g p)) * ∑ p ∈ Q, g p * Real.log p := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q hq ih =>
    have hq1 : g q < 1 := hg q (mem_insert_self _ _)
    have hmul : (1 + hFun g q) * g q = hFun g q := by
      have h := (sub_pos.mpr hq1).ne'
      unfold hFun
      field_simp
      ring
    specialize ih fun p hp => hg p (mem_insert_of_mem hp)
    rw [sum_powerset_insert hq, ih, prod_insert hq, sum_insert hq]
    have aux : (∑ S ∈ Q.powerset,
        (∏ p ∈ insert q S, hFun g p) * ∑ p ∈ insert q S, Real.log p) =
        hFun g q * (Real.log q * (∏ p ∈ Q, (1 + hFun g p)) +
          (∏ p ∈ Q, (1 + hFun g p)) * ∑ p ∈ Q, g p * Real.log p) := by
      rw [← ih, prod_one_add, mul_sum, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro S hS
      have hqS : q ∉ S := fun h => hq (mem_powerset.mp hS h)
      rw [prod_insert hqS, sum_insert hqS]
      ring
    rw [aux]
    linear_combination - (∏ p ∈ Q, (1 + hFun g p)) * Real.log q * hmul

lemma half (g : ℕ → ℝ) (Q : Finset ℕ) (z : ℕ) (hz : 2 ≤ z)
    (hQ : ∀ p ∈ Q, p.Prime) (hg : ∀ p ∈ Q, 0 < g p) (hg' : ∀ p ∈ Q, g p < 1)
    (hm : 2 * ∑ p ∈ Q, g p * Real.log p ≤ Real.log z) :
    (∏ p ∈ Q, (1 + hFun g p)) ≤ 2 * selbergG g (levelFamily Q z) := by
  have hz' : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hl := Real.log_pos hz'
  have ht : 0 ≤ ∏ p ∈ Q, (1 + hFun g p) :=
    prod_nonneg fun p hp => add_nonneg zero_le_one (hFun_pos hg hg' hp).le
  have key : (∏ p ∈ Q, (1 + hFun g p)) * Real.log z ≤
      selbergG g (levelFamily Q z) * Real.log z +
        (∏ p ∈ Q, (1 + hFun g p)) * ∑ p ∈ Q, g p * Real.log p := by
    rw [← moment g Q hg', prod_one_add, selbergG, levelFamily, sum_filter,
      sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro S hS
    have sub := mem_powerset.mp hS
    have hw := (prod_hFun_pos hg hg' sub).le
    split
    · exact le_add_of_nonneg_right (mul_nonneg hw (sum_nonneg fun p hp =>
        Real.log_nonneg (by exact_mod_cast (hQ p (sub hp)).one_lt.le)))
    · next hn =>
      rw [zero_mul, zero_add]
      apply mul_le_mul_of_nonneg_left _ hw
      have hn' : (z : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
        exact_mod_cast le_of_not_gt hn
      rw [Nat.cast_prod] at hn'
      have hl' := Real.log_le_log (by linarith : 0 < (z:ℝ)) hn'
      rwa [Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hQ p (sub hp)).ne_zero)] at hl'
  apply le_of_mul_le_mul_right _ hl
  linarith only [key, mul_le_mul_of_nonneg_left hm ht]

lemma level_bound (g : ℕ → ℝ) (y k : ℕ) (hy : 4 ≤ y) (hk : 1 ≤ k)
    (hg : ∀ p ∈ y.primesLE, 0 < g p) (hg' : ∀ p ∈ y.primesLE, g p < 1)
    (hk' : ∀ p ∈ y.primesLE, g p ≤ k / (p:ℝ)) :
    1 ≤ 2 * selbergG g (levelFamily y.primesLE (y^(4*k))) *
      ∏ p ∈ y.primesLE, (1 - g p) := by
  have hz : 2 ≤ y ^ (4*k) := le_trans (by omega : 2 ≤ y) (Nat.le_self_pow (by omega) y)
  have hy' : (4 : ℝ) ≤ y := by exact_mod_cast hy
  have hm : 2 * ∑ p ∈ y.primesLE, g p * Real.log p ≤ Real.log (↑(y^(4*k)) : ℝ) := by
    have a : (∑ p ∈ y.primesLE, g p * Real.log p) ≤
        (k:ℝ) * ∑ p ∈ y.primesLE, Real.log p / p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast
        (Nat.prime_of_mem_primesLE hp).one_lt.le)
      exact (mul_le_mul_of_nonneg_right (hk' p hp) hl).trans_eq (by ring)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hh := (OMALib.Mertens.sum_log_div_le_nat y).trans
      (add_le_add le_rfl (Real.log_le_log (by norm_num) hy'))
    linarith only [a, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]
  calc
    (1:ℝ) = (∏ p ∈ y.primesLE, (1 + hFun g p)) * ∏ p ∈ y.primesLE, (1 - g p) := by
      rw [← prod_mul_distrib]
      symm
      apply prod_eq_one
      intro p hp
      have hh := (sub_pos.mpr (hg' p hp)).ne'
      unfold hFun
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (half g _ _ hz (fun _ hp => Nat.prime_of_mem_primesLE hp) hg hg' hm)
      (prod_nonneg fun p hp => (sub_pos.mpr (hg' p hp)).le)

def residues (S : Finset ℕ) (p : ℕ) := S.image fun a : ℕ => (a : ZMod p)
def bad (S : Finset ℕ) (p n : ℕ) : Prop := -(n : ZMod p) ∈ residues S p
def density (S : Finset ℕ) (p : ℕ) := ((residues S p).card : ℝ) / p
def W (L : ℕ) (S : Finset ℕ) : ℝ :=
  1 + |∏ p ∈ L.primesLE, (1 - density S p) / (1 - 1 / (p:ℝ))^S.card|

lemma one_le_W (L : ℕ) (S : Finset ℕ) : 1 ≤ W L S :=
  le_add_of_nonneg_right (abs_nonneg _)

lemma omega_bad (S : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    omega (bad S) p = (residues S p).card := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  unfold omega
  apply card_bij (fun (n : ℕ) _ => -(n : ZMod p))
  · exact fun _ h => (mem_filter.mp h).2
  · intro a ha b hb he
    have h := congrArg ZMod.val (neg_injective he)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1),
         ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] at h
  · intro a ha
    refine ⟨(-a).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩, ?_⟩
    · simpa only [bad, ZMod.natCast_zmod_val, neg_neg] using ha
    · rw [ZMod.natCast_zmod_val, neg_neg]

lemma avoids {S : Finset ℕ} {n y : ℕ} (hn : y < n)
    (ht : ∀ a ∈ S, (n + a).Prime) (q : ℕ) (hq : q ∈ y.primesLE) : ¬bad S q n := by
  intro h
  obtain ⟨a, ha, he⟩ := mem_image.mp h
  have hd : q ∣ n + a := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, he, add_neg_cancel]
  have hq' := Nat.prime_of_mem_primesLE hq
  have hle := Nat.le_of_mem_primesLE hq
  rcases (Nat.dvd_prime (ht a ha)).mp hd with hh | hh
  · exact hq'.ne_one hh
  · omega

lemma density_pos {S : Finset ℕ} (hs : S.Nonempty) {q : ℕ} (hq : q.Prime) :
    0 < density S q :=
  div_pos (by exact_mod_cast card_pos.mpr (hs.image (fun a : ℕ => (a : ZMod q))))
    (by exact_mod_cast hq.pos)

lemma inv_pos' {q : ℕ} (hq : q.Prime) : 0 < 1 - 1 / (q : ℝ) :=
  sub_pos.mpr ((div_lt_one (by exact_mod_cast hq.pos : (0:ℝ) < q)).2 (by exact_mod_cast hq.one_lt))

-- Removing the factors beyond L can only increase the normalized product.
lemma product_bound (y L : ℕ) (hy : L ≤ y) (S : Finset ℕ) (hs : ∀ a ∈ S, a ≤ L)
    (hg : ∀ p ∈ y.primesLE, density S p < 1) :
    (∏ p ∈ y.primesLE, (1 - density S p)) ≤
      W L S * (∏ p ∈ y.primesLE, (1 - 1 / (p : ℝ))) ^ S.card := by
  have H (q : ℕ) (hq : q ∈ y.primesLE) := inv_pos' (Nat.prime_of_mem_primesLE hq)
  rw [← div_le_iff₀ (pow_pos (prod_pos H) S.card), ← prod_pow, ← prod_div_distrib]
  unfold W
  refine le_trans ?_ ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  apply prod_le_prod_of_subset_of_le_one (Nat.primesLE_mono hy)
  · exact fun p hp => div_nonneg (sub_nonneg.mpr (hg p hp).le) (pow_pos (H p hp) _).le
  · intro p hp hpL
    have hprime := Nat.prime_of_mem_primesLE hp
    have hL : L < p := lt_of_not_ge fun h => hpL (Nat.mem_primesLE.mpr ⟨h, hprime⟩)
    have hc : (residues S p).card = S.card := by
      apply card_image_of_injOn
      intro a ha b hb he
      have hh := congrArg ZMod.val he
      rwa [ZMod.val_natCast_of_lt ((hs a ha).trans_lt hL),
           ZMod.val_natCast_of_lt ((hs b hb).trans_lt hL)] at hh
    rw [div_le_one (pow_pos (H p hp) _), density, hc]
    have h₀ : -2 ≤ -(1 / (p : ℝ)) := by linarith [H p hp]
    simpa only [mul_neg, mul_one_div, ← sub_eq_add_neg] using one_add_mul_le_pow h₀ S.card

def tuples (S : Finset ℕ) (x : ℕ) := x.primesLE.filter (fun n => ∀ a ∈ S, (n+a).Prime)

lemma sift (x y L : ℕ) (hy : 4 ≤ y) (hL : L ≤ y) (S : Finset ℕ)
    (hs : ∀ a ∈ S, a ≤ L) (hne : S.Nonempty) :
    ((tuples S x).card : ℝ) ≤ (y:ℝ) + 1 + ((y:ℝ)^(4*S.card))^4 +
      2 * ((x:ℝ)+1) * W L S * (∏ p ∈ y.primesLE, (1 - 1 / (p:ℝ)))^S.card := by
  let z := y ^ (4 * S.card)
  let A := (range (x+1)).filter (fun n => ∀ p ∈ y.primesLE, ¬bad S p n)
  have he (n : ℕ) (hn : n ∈ tuples S x) (hny : y < n) :
      ∀ p ∈ y.primesLE, ¬bad S p n := avoids hny (mem_filter.mp hn).2
  have hc : ((tuples S x).card : ℝ) ≤ (y:ℝ) + 1 + A.card := by
    have hsub : tuples S x ⊆ range (y+1) ∪ A := by
      intro n hn
      rcases le_or_gt n y with h | h
      · exact mem_union_left _ (mem_range.mpr (by omega))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_of_mem_primesLE (mem_filter.mp hn).1)), he n hn h⟩)
    have hb := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at hb
    exact_mod_cast hb
  have hW : 0 ≤ W L S := zero_le_one.trans (one_le_W _ _)
  have hM : 0 ≤ ∏ p ∈ y.primesLE, (1 - 1 / (p:ℝ)) :=
    (prod_pos fun p hp => inv_pos' (Nat.prime_of_mem_primesLE hp)).le
  by_cases h : ∃ n ∈ tuples S x, y < n
  case neg =>
    have hsub : tuples S x ⊆ range (y+1) := fun n hn =>
      mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun hh => h ⟨n, hn, hh⟩))
    have hb := card_le_card hsub
    rw [card_range] at hb
    exact le_trans (by exact_mod_cast hb : ((tuples S x).card : ℝ) ≤ (y:ℝ) + 1)
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨n, hn, hny⟩ := h
  have hp (p : ℕ) (h : p ∈ y.primesLE) := Nat.prime_of_mem_primesLE h
  have hz : 2 ≤ z := le_trans (by omega : 2 ≤ y)
    (Nat.le_self_pow (by have := card_pos.mpr hne; omega) y)
  have pos (p : ℕ) (h : p ∈ y.primesLE) := density_pos hne (hp p h)
  have someRoom (p : ℕ) (hh : p ∈ y.primesLE) : (residues S p).card < p := by
    haveI : NeZero p := ⟨(hp p hh).ne_zero⟩
    have hlt := card_lt_univ_of_notMem (s := residues S p) (x := -(n : ZMod p)) (he n hn hny p hh)
    simpa only [ZMod.card, card_univ] using hlt
  have lt (p : ℕ) (h : p ∈ y.primesLE) : density S p < 1 :=
    (div_lt_one (by exact_mod_cast (hp p h).pos : (0:ℝ) < p)).2 (by exact_mod_cast someRoom p h)
  have hz' : 1 ≤ 2 * selbergG (density S) (levelFamily y.primesLE z) *
      ∏ p ∈ y.primesLE, (1 - density S p) := by
    apply level_bound _ _ _ hy (card_pos.mpr hne) pos lt
    intro p h
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (show (residues S p).card ≤ S.card from card_image_le)) (by positivity)
  have ht := selberg_residue_level (x+1) z hz y.primesLE hp (bad S)
    (fun p t => by simp only [bad, ZMod.natCast_mod])
    (fun p h => by rw [omega_bad _ _ (hp p h)]; exact card_pos.mpr (hne.image _))
    (fun p h => by rw [omega_bad _ _ (hp p h)]; exact someRoom p h)
  rw [selbergG_congr levelFamily_subset (g' := density S)
    (fun p h => by rw [omega_bad _ _ (hp p h)]; rfl)] at ht
  have hG := one_le_selbergG pos lt levelFamily_subset (empty_mem_levelFamily hz)
  have hGp : 0 < selbergG (density S) (levelFamily y.primesLE z) :=
    zero_lt_one.trans_le hG
  have hb : (↑(x+1 : ℕ) : ℝ) / selbergG (density S) (levelFamily y.primesLE z) ≤
      2 * ((x:ℝ) + 1) * W L S * (∏ p ∈ y.primesLE, (1 - 1 / (p:ℝ))) ^ S.card := by
    rw [div_le_iff₀ hGp, Nat.cast_add, Nat.cast_one]
    have hm := hz'.trans (mul_le_mul_of_nonneg_left (product_bound y L hL S hs lt)
      (by positivity))
    simpa only [mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ x+1 by positivity)
  have hA := ht.trans (add_le_add_left hb _)
  change (A.card : ℝ) ≤ _ at hA
  dsimp only [z] at hA
  rw [Nat.cast_pow] at hA
  linarith only [hc, hA]

lemma small_log (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * Real.log (n:ℝ) ≤ n := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := C)).mul ht
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with n hn hn'
  rw [← mul_div_assoc, div_le_one (by positivity)] at hn
  exact hn

lemma pi_lower : ∀ᶠ x : ℕ in atTop,
    (x:ℝ) ≤ 4 * (Nat.primeCounting x:ℝ) * Real.log x := by
  filter_upwards [small_log 8, eventually_ge_atTop 2] with x hx hx'
  have h2 : (2:ℝ) ≤ x := by exact_mod_cast hx'
  have hs : Real.log ((x:ℝ)+1) ≤ 2 * Real.log x := by
    refine le_trans (Real.log_le_log (by positivity) (show (x:ℝ)+1 ≤ (x:ℝ)^2 by nlinarith)) ?_
    rw [Real.log_pow]
    norm_num
  have hb := (div_le_iff₀ (Real.log_pos (by linarith : 1 < (x:ℝ)))).mp
    (Chebyshev.pi_ge x)
  have hl : (1:ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hb, hx, hs, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) x)]

-- One scale for all patterns in the window. No asymptotic for primes is needed.
lemma scales (B k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ x : ℕ in atTop, ∃ y : ℕ, 4 ≤ y ∧
      (y:ℝ) ^ (32*k) ≤ x ∧ 2 * ((B:ℝ)+1) * Real.log x ≤ y ∧
      Real.log x ≤ (2 * (32*k : ℝ)) * Real.log y := by
  let c := 32*k
  have hc : c ≠ 0 := by unfold c; omega
  have ht : Tendsto (Nat.nthRoot c) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b^c)] with n hn
    exact (Nat.le_nthRoot_iff hc).mpr hn
  filter_upwards [ht.eventually_ge_atTop 4, ht.eventually
      (small_log (2 * ((B:ℝ)+1) * (2 * c))), eventually_gt_atTop 0] with x hy hsmall hx
  let y := Nat.nthRoot c x
  have hy' : (4:ℝ) ≤ y := by exact_mod_cast hy
  have ht' : x < (y + 1)^c := Nat.lt_pow_nthRoot_add_one hc x
  have hlog : Real.log x ≤ (2 * (c:ℝ)) * Real.log y := by
    calc
      _ ≤ Real.log (((y:ℝ) ^ 2)^c) := by
        apply Real.log_le_log (by positivity)
        exact (show (x:ℝ) ≤ ((y:ℝ)+1)^c by exact_mod_cast ht'.le).trans
          (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
      _ = _ := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · exact_mod_cast (show y^c ≤ x from Nat.pow_nthRoot_le (.inl hc))
  · apply (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * ((B:ℝ) + 1))).trans
    rw [← mul_assoc]
    exact hsmall
  · simpa only [c, Nat.cast_mul, Nat.cast_ofNat] using hlog

lemma error_bound {r : ℕ} {a l y x : ℝ} (hy : 4 ≤ y) (ha : 0 ≤ a)
    (hay : a ≤ y) (hl : 0 ≤ l) (hly : l ≤ y)
    (hxy : y ^ (32 * (r+1)) ≤ x) :
    a ^ r * (y+1+(y^(4*(r+1)))^4) * l ≤ 3 * x := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hys : y ≤ y ^ (4 * (r+1) * 4) := by
    simpa only [pow_one] using pow_le_pow_right₀ hy1 (by omega : 1 ≤ 4 * (r+1) * 4)
  rw [← pow_mul]
  calc
    _ ≤ y^r * (3 * y^(4*(r+1)*4)) * y := by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ ha hay r) (by linarith)
        (by positivity) (by positivity)) hly hl (by positivity)
    _ = 3 * y^(r + 4*(r+1)*4 + 1) := by rw [pow_succ, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hy1 (by omega : r + 4*(r+1)*4 + 1 ≤ 32*(r+1))).trans hxy)
      (by norm_num)

lemma main_bound {r : ℕ} {a l m d b : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hm : 0 ≤ m) (hb : 1 ≤ b) (hal : a ≤ b*l) (hd : l*m ≤ d) :
    a ^ r * m ^ (r+1) * l ≤ (b*d)^(r+1) := by
  have hb0 : 0 ≤ b := by linarith
  calc
    _ ≤ (b*l)^r * m^(r+1) * (b*l) := by
        gcongr
        exact le_mul_of_one_le_left hl hb
    _ = (b * (l*m)) ^ (r+1) := by
        rw [← mul_assoc b l m, mul_pow (b*l) m, pow_succ (b*l)]
        ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd hb0) _

def population (x : ℕ) (D : Finset ℕ) :=
  x.primesLE.filter fun p => ∀ a ∈ D, Nat.Prime (p+a)

lemma population_eq (x : ℕ) (D : Finset ℕ) :
    population x D = tuples (insert 0 D) x := by
  ext n
  simp only [population, tuples, mem_filter, forall_mem_insert, Nat.add_zero]
  exact ⟨fun h => ⟨h.1, Nat.prime_of_mem_primesLE h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

def window (B x : ℕ) := ⌊(B:ℝ) * Real.log x⌋₊

lemma eventually_bound (B r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ D ∈ (Icc 1 (window B x)).powersetCard r,
      ((window B x:ℝ)+1)^r * ((population x D).card:ℝ) ≤
        C * Nat.primeCounting x * W (2*(window B x+1)) (insert 0 D) := by
  obtain ⟨_, M, _, hM, hMe⟩ := OMALib.Mertens.mertens3
  let R : ℝ := 2 * (32*((r:ℝ)+1)) * M
  let K := (((B:ℝ) + 1) * R)^(r+1)
  have hR : 0 ≤ R := by unfold R; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨4 * (3 + 4*K), by positivity, ?_⟩
  filter_upwards [pi_lower, scales B (r+1) (by omega), eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with x hpi hy hx hlog
  change 1 ≤ Real.log (x:ℝ) at hlog
  have hlog0 : 0 < Real.log x := by linarith
  obtain ⟨y, hy, hyx, hyB, hylog⟩ := hy
  have hy' : (4:ℝ) ≤ y := by exact_mod_cast hy
  have hylog' := Real.log_pos (show (1:ℝ) < y by linarith)
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  let H := window B x
  let L := 2*(H+1)
  have ha : (H:ℝ)+1 ≤ ((B:ℝ)+1) * Real.log x := by
    have hh : (H:ℝ) ≤ (B:ℝ) * Real.log x := Nat.floor_le (by positivity)
    linarith
  have hly : L ≤ y := by
    have hl : 2 * ((H:ℝ)+1) ≤ y := by linarith
    exact_mod_cast hl
  let m := ∏ p ∈ y.primesLE, (1 - 1 / (p:ℝ))
  have hm : 0 ≤ m := (prod_pos fun p hp => inv_pos' (Nat.prime_of_mem_primesLE hp)).le
  have hm' : Real.log x * m ≤ R := by
    have mb := (hMe y (by linarith)).2
    rw [Nat.floor_natCast] at mb
    change m ≤ _ at mb
    apply (mul_le_mul_of_nonneg_right hylog hm).trans
    rw [mul_assoc, mul_comm (Real.log y)]
    push_cast
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hylog').mp mb) (by positivity)
  have major : ((H:ℝ)+1)^r * m^(r+1) * Real.log x ≤ K :=
    main_bound (by positivity) hlog0.le hm (by simp) ha hm'
  have err := error_bound (a := (H:ℝ)+1) (l := Real.log x) hy' (by positivity)
    (by linarith) hlog0.le (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B) hlog0.le]) hyx
  intro D hD
  obtain ⟨hd, hc⟩ := mem_powersetCard.mp hD
  have h0 : 0 ∉ D := fun hh => (by simpa using (mem_Icc.mp (hd hh)).1 : False)
  have hs (a : ℕ) (ha' : a ∈ insert 0 D) : a ≤ L := by
    rcases mem_insert.mp ha' with rfl | hh
    · exact Nat.zero_le _
    · have hhh : a ≤ H := (mem_Icc.mp (hd hh)).2
      unfold L
      omega
  let w := W L (insert 0 D)
  have hw : 1 ≤ w := one_le_W _ _
  have hw0 : 0 ≤ w := by linarith
  have hsift := sift x y L hy hly _ hs (insert_nonempty _ _)
  rw [← population_eq, card_insert_of_notMem h0, hc] at hsift
  apply le_of_mul_le_mul_right _ hlog0
  calc
    _ ≤ ((H:ℝ)+1)^r * (((y:ℝ)+1+((y:ℝ)^(4*(r+1)))^4) +
        2 * ((x:ℝ)+1) * w * m^(r+1)) * Real.log x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsift (by positivity)) hlog0.le
    _ = ((H:ℝ)+1)^r * ((y:ℝ)+1+((y:ℝ)^(4*(r+1)))^4) * Real.log x +
        (2*((x:ℝ)+1)*w) * (((H:ℝ)+1)^r * m^(r+1) * Real.log x) := by ring
    _ ≤ 3 * (x:ℝ) * w + (4 * (x:ℝ) * w) * K :=
      add_le_add (err.trans (le_mul_of_one_le_right (by positivity) hw))
        (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hw0) major
          (by positivity) (by positivity))
    _ = (3 + 4*K) * (x:ℝ) * w := by ring
    _ ≤ (3 + 4*K) * (4 * (Nat.primeCounting x:ℝ) * Real.log x) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by positivity)) hw0
    _ = 4 * (3 + 4*K) * (Nat.primeCounting x:ℝ) * w * Real.log x := by ring

end
end TupleSieve

namespace A213982Gaps
open Finset Filter TupleSieve
open scoped Classical
noncomputable section

-- Multiplicative majorant of the singular series.
def tm (c : ℝ) (n p : ℕ) : ℝ := if p ∣ n then c / p else 0

def wt (c : ℝ) (Q : Finset ℕ) (n : ℕ) : ℝ := ∏ p ∈ Q, (1 + tm c n p)

lemma tm_nonneg {c : ℝ} (hc : 0 ≤ c) (n p : ℕ) : 0 ≤ tm c n p := by
  unfold tm; split_ifs <;> positivity

lemma one_le_wt {c : ℝ} (hc : 0 ≤ c) (Q : Finset ℕ) (n : ℕ) : 1 ≤ wt c Q n :=
  one_le_prod fun p _ => le_add_of_nonneg_right (tm_nonneg hc n p)

lemma wt_nonneg {c : ℝ} (hc : 0 ≤ c) (Q : Finset ℕ) (n : ℕ) : 0 ≤ wt c Q n :=
  zero_le_one.trans (one_le_wt hc Q n)

lemma prod_tm (c : ℝ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (n : ℕ) :
    ∏ p ∈ T, tm c n p = if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, c / (p : ℝ) else 0 := by
  by_cases h : (∏ p ∈ T, p) ∣ n
  · rw [if_pos h]
    apply prod_congr rfl
    intro p hp
    rw [tm, if_pos ((dvd_prod_of_mem (fun p => p) hp).trans h)]
  · rw [if_neg h]
    have hne : ∃ p ∈ T, ¬ p ∣ n := by
      by_contra hne
      push Not at hne
      exact h (Finset.prod_primes_dvd n (fun p hp => (hT p hp).prime) hne)
    obtain ⟨p, hp, hn⟩ := hne
    exact prod_eq_zero hp (by rw [tm, if_neg hn])

lemma euler_le {c : ℝ} (hc : 0 ≤ c) (L : ℕ) :
    ∏ p ∈ L.primesLE, (1 + c * ((p : ℝ) ^ 2)⁻¹) ≤ Real.exp (2 * c) := by
  refine (Real.prod_one_add_le_exp_sum _ fun _ => by positivity).trans (Real.exp_le_exp.mpr ?_)
  rw [← mul_sum, mul_comm 2 c]
  apply mul_le_mul_of_nonneg_left _ hc
  have hsub : L.primesLE ⊆ Ioo 0 (L + 1) := fun p hp =>
    mem_Ioo.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp)⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (L + 1)

lemma sum_wt_le {c : ℝ} (hc : 0 ≤ c) (L H : ℕ) :
    ∑ n ∈ Ioc 0 H, wt c L.primesLE n ≤ H * Real.exp (2 * c) := by
  have hQ : ∀ T ∈ L.primesLE.powerset, ∀ p ∈ T, p.Prime :=
    fun T hT p hp => Nat.prime_of_mem_primesLE (mem_powerset.mp hT hp)
  unfold wt
  simp only [prod_one_add]
  rw [sum_comm]
  have h1 : ∀ T ∈ L.primesLE.powerset,
      ∑ n ∈ Ioc 0 H, ∏ p ∈ T, tm c n p ≤ H * ∏ p ∈ T, c * ((p : ℝ) ^ 2)⁻¹ := by
    intro T hT
    rw [sum_congr rfl fun n _ => prod_tm c (hQ T hT) n, ← sum_filter, sum_const,
      Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
    have e : ∏ p ∈ T, c * ((p : ℝ) ^ 2)⁻¹ =
        (∏ p ∈ T, c / (p : ℝ)) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← prod_div_distrib]
      apply prod_congr rfl
      intro p _
      ring
    rw [e]
    calc ((H / ∏ p ∈ T, p : ℕ) : ℝ) * ∏ p ∈ T, c / (p : ℝ)
        ≤ ((H : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * ∏ p ∈ T, c / (p : ℝ) :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (prod_nonneg fun _ _ => by positivity)
      _ = _ := by ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, ← prod_one_add]
  exact mul_le_mul_of_nonneg_left (euler_le hc L) (Nat.cast_nonneg _)

-- Local factors.
lemma inv_aux {u : ℝ} (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2) : 1 ≤ (1 + 16 * u) * (1 - u) ^ 3 := by
  have h1 : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith
  have h2 : 1 ≤ ((1 + 2 * u) * (1 - u)) ^ 3 := one_le_pow₀ h1
  have h3 : (1 + 2 * u) ^ 3 ≤ 1 + 16 * u := by
    have : u ^ 2 ≤ u / 2 := by nlinarith
    have : u ^ 3 ≤ u / 4 := by nlinarith
    nlinarith
  rw [mul_pow] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _))

lemma cube_aux {u : ℝ} (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2) : (1 + 16 * u) ^ 3 ≤ 1 + 2000 * u := by
  have : u ^ 2 ≤ u / 2 := by nlinarith
  have : u ^ 3 ≤ u / 4 := by nlinarith
  nlinarith

lemma inv_le_half {p : ℕ} (hp : p.Prime) : 1 / (p : ℝ) ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

lemma wt_cube_le (L n : ℕ) : wt 16 L.primesLE n ^ 3 ≤ wt 2000 L.primesLE n := by
  unfold wt
  rw [← prod_pow]
  apply Finset.prod_le_prod
  · intro p _; exact pow_nonneg (add_nonneg zero_le_one (tm_nonneg (by norm_num) _ _)) _
  · intro p hp
    unfold tm
    split_ifs
    · have := cube_aux (u := 1 / (p : ℝ)) (by positivity)
        (inv_le_half (Nat.prime_of_mem_primesLE hp))
      simpa only [mul_one_div] using this
    · norm_num

def loc (S : Finset ℕ) (p : ℕ) : ℝ := (1 - density S p) / (1 - 1 / (p:ℝ))^S.card

lemma density_le_one (S : Finset ℕ) {p : ℕ} (hp : p.Prime) : density S p ≤ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hle : (residues S p).card ≤ p := by simpa using card_le_univ (residues S p)
  exact (div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hle)

lemma loc_nonneg (S : Finset ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ loc S p :=
  div_nonneg (sub_nonneg.mpr (density_le_one S hp)) (pow_pos (inv_pos' hp) _).le

lemma loc_le_one {S : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (h : (residues S p).card = S.card) : loc S p ≤ 1 := by
  have H := inv_pos' hp
  unfold loc
  rw [div_le_one (pow_pos H _), density, h]
  have h₀ : -2 ≤ -(1 / (p : ℝ)) := by linarith
  simpa only [mul_neg, mul_one_div, ← sub_eq_add_neg] using one_add_mul_le_pow h₀ S.card

lemma loc_le {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hc : S.card = 3) :
    loc S p ≤ 1 + 16 / (p : ℝ) := by
  have H := inv_pos' hp
  have h0 : 0 ≤ density S p := by unfold density; positivity
  unfold loc
  rw [hc, div_le_iff₀ (pow_pos H _)]
  have := inv_aux (u := 1 / (p : ℝ)) (by positivity) (inv_le_half hp)
  rw [mul_one_div] at this
  linarith

def tri (a b : ℕ) : Finset ℕ := insert 0 {a, a + b}

lemma pair_card {a b : ℕ} (hb : 0 < b) : ({a, a + b} : Finset ℕ).card = 2 :=
  card_pair (by omega)

lemma tri_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (tri a b).card = 3 := by
  unfold tri
  rw [card_insert_of_notMem, pair_card hb]
  simp only [mem_insert, mem_singleton]; omega

lemma dvd_sub_of_cast {p u v : ℕ} (h : (u : ZMod p) = v) : p ∣ v - u := by
  rcases le_total u v with hle | hle
  · exact ((ZMod.natCast_eq_natCast_iff u v p).mp h).dvd'
  · rw [Nat.sub_eq_zero_of_le hle]; exact dvd_zero _

lemma collide {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (residues (tri a b) p).card ≠ (tri a b).card) : p ∣ a ∨ p ∣ b ∨ p ∣ a + b := by
  have hlt : (residues (tri a b) p).card < (tri a b).card := lt_of_le_of_ne card_image_le h
  obtain ⟨u, hu, v, hv, hne, he⟩ := exists_ne_map_eq_of_card_image_lt hlt
  have h1 := dvd_sub_of_cast he
  have h2 := dvd_sub_of_cast he.symm
  simp only [tri, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    try simp only [Nat.sub_zero, Nat.add_sub_cancel_left] at h1 h2
  all_goals
    first | exact absurd rfl hne | tauto

lemma one_le_fac (n p : ℕ) : 1 ≤ 1 + tm 16 n p :=
  le_add_of_nonneg_right (tm_nonneg (by norm_num) _ _)

lemma fac_eq {n p : ℕ} (h : p ∣ n) : 1 + tm 16 n p = 1 + 16 / (p : ℝ) := by
  rw [tm, if_pos h]

lemma max3 {x y z w : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : w ≤ x ∨ w ≤ y ∨ w ≤ z) : w ≤ x * y * z := by
  have hxy : x ≤ x * y := le_mul_of_one_le_right (by linarith) hy
  have hyx : y ≤ x * y := le_mul_of_one_le_left (by linarith) hx
  have h3 : x * y ≤ x * y * z := le_mul_of_one_le_right (by linarith) hz
  have h4 : z ≤ x * y * z := le_mul_of_one_le_left (by linarith) (by linarith)
  rcases h with h | h | h <;> linarith

lemma loc_le_tm {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) :
    loc (tri a b) p ≤ (1 + tm 16 a p) * (1 + tm 16 b p) * (1 + tm 16 (a + b) p) := by
  apply max3 (one_le_fac _ _) (one_le_fac _ _) (one_le_fac _ _)
  by_cases h : (residues (tri a b) p).card = (tri a b).card
  · exact Or.inl ((loc_le_one hp h).trans (one_le_fac _ _))
  · have hl := loc_le hp (tri_card ha hb)
    rcases collide ha hb h with h | h | h
    · left; rwa [fac_eq h]
    · right; left; rwa [fac_eq h]
    · right; right; rwa [fac_eq h]

lemma amgm {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  have key : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → v ≤ u → w ≤ u → u * v * w ≤ u ^ 3 := by
    intro u v w hu hv hw h1 h2
    calc u * v * w ≤ u * u * u := by gcongr
      _ = u ^ 3 := by ring
  have px : 0 ≤ x ^ 3 := by positivity
  have py : 0 ≤ y ^ 3 := by positivity
  have pz : 0 ≤ z ^ 3 := by positivity
  rcases le_total y x with h | h
  · rcases le_total z x with h' | h'
    · linarith [key x y z hx hy hz h h']
    · linarith [key z x y hz hx hy h' (h.trans h')]
  · rcases le_total z y with h' | h'
    · linarith [key y x z hy hx hz h h']
    · linarith [key z x y hz hx hy (h.trans h') h']

def G (L n : ℕ) : ℝ := wt 2000 L.primesLE n

lemma G_nonneg (L n : ℕ) : 0 ≤ G L n := wt_nonneg (by norm_num) _ _

lemma W_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (L : ℕ) :
    W L (tri a b) ≤ 1 + (G L a + G L b + G L (a + b)) := by
  unfold W
  apply add_le_add le_rfl
  change |∏ p ∈ L.primesLE, loc (tri a b) p| ≤ _
  have hpr : ∀ p ∈ L.primesLE, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  rw [abs_of_nonneg (prod_nonneg fun p hp => loc_nonneg _ (hpr p hp))]
  refine (Finset.prod_le_prod (fun p hp => loc_nonneg _ (hpr p hp))
    (fun p hp => loc_le_tm ha hb (hpr p hp))).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib]
  have h16 : (0 : ℝ) ≤ 16 := by norm_num
  exact (amgm (wt_nonneg h16 _ a) (wt_nonneg h16 _ b) (wt_nonneg h16 _ (a + b))).trans
    (add_le_add (add_le_add (wt_cube_le L a) (wt_cube_le L b)) (wt_cube_le L (a + b)))

-- Pairs of nearby gaps.
def P (H E : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 H ×ˢ Ioc 0 H).filter fun ab => ab.1 + ab.2 ≤ H ∧ ab.1 ≤ ab.2 + E ∧ ab.2 ≤ ab.1 + E

lemma mem_P {H E : ℕ} {ab : ℕ × ℕ} :
    ab ∈ P H E ↔ 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 ≤ H ∧ ab.1 ≤ ab.2 + E ∧ ab.2 ≤ ab.1 + E := by
  simp only [P, mem_filter, mem_product, mem_Ioc]
  omega

lemma sum_fib (H E : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (f : ℕ × ℕ → ℕ)
    (hf : ∀ ab ∈ P H E, f ab ∈ Ioc 0 H)
    (hinj : ∀ u ∈ P H E, ∀ v ∈ P H E, f u = f v → u.1 + v.2 = v.1 + u.2 → u = v) :
    ∑ ab ∈ P H E, g (f ab) ≤ (2 * E + 1) * ∑ n ∈ Ioc 0 H, g n := by
  rw [← sum_fiberwise_of_maps_to' hf g, mul_sum]
  apply sum_le_sum
  intro n _
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hg n)
  have : ((P H E).filter fun ab => f ab = n).card ≤ (range (2 * E + 1)).card := by
    apply card_le_card_of_injOn (fun ab => ab.1 + E - ab.2)
    · intro ab hab
      have := mem_P.mp (mem_filter.mp (mem_coe.mp hab)).1
      simp only [coe_range, Set.mem_Iio]
      omega
    · intro u hu v hv he
      obtain ⟨hu1, hu2⟩ := mem_filter.mp (mem_coe.mp hu)
      obtain ⟨hv1, hv2⟩ := mem_filter.mp (mem_coe.mp hv)
      have := mem_P.mp hu1
      have := mem_P.mp hv1
      simp only at he
      exact hinj u hu1 v hv1 (hu2.trans hv2.symm) (by omega)
  rw [card_range] at this
  exact_mod_cast this

lemma sum_W_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ L H E : ℕ,
    ∑ ab ∈ P H E, W L (tri ab.1 ab.2) ≤ K * (2 * E + 1) * H := by
  refine ⟨1 + 3 * Real.exp (2 * 2000), by positivity, ?_⟩
  intro L H E
  have s0 := sum_fib H E (fun _ => 1) (fun _ => zero_le_one) Prod.fst
    (fun ab h => by have := mem_P.mp h; rw [mem_Ioc]; omega)
    (fun u _ v _ h1 h2 => Prod.ext h1 (by omega))
  have s1 := sum_fib H E (G L) (G_nonneg L) Prod.fst
    (fun ab h => by have := mem_P.mp h; rw [mem_Ioc]; omega)
    (fun u _ v _ h1 h2 => Prod.ext h1 (by omega))
  have s2 := sum_fib H E (G L) (G_nonneg L) Prod.snd
    (fun ab h => by have := mem_P.mp h; rw [mem_Ioc]; omega)
    (fun u _ v _ h1 h2 => Prod.ext (by omega) h1)
  have s3 := sum_fib H E (G L) (G_nonneg L) (fun ab => ab.1 + ab.2)
    (fun ab h => by have := mem_P.mp h; rw [mem_Ioc]; omega)
    (fun u _ v _ h1 h2 => Prod.ext (by omega) (by omega))
  have sG : ∑ n ∈ Ioc 0 H, G L n ≤ H * Real.exp (2 * 2000) := sum_wt_le (by norm_num) L H
  have sG' := mul_le_mul_of_nonneg_left sG (show (0 : ℝ) ≤ 2 * E + 1 by positivity)
  simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] at s0
  calc ∑ ab ∈ P H E, W L (tri ab.1 ab.2)
      ≤ ∑ ab ∈ P H E, (1 + (G L ab.1 + G L ab.2 + G L (ab.1 + ab.2))) :=
        sum_le_sum fun ab h => W_le (mem_P.mp h).1 (mem_P.mp h).2.1 L
    _ ≤ (2 * E + 1) * H + 3 * ((2 * E + 1) * (H * Real.exp (2 * 2000))) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
        linarith
    _ = _ := by ring

-- Prime gaps.
def pr (i : ℕ) : ℕ := Nat.nth Nat.Prime i

def gap (i : ℕ) : ℕ := pr (i + 1) - pr i

lemma pr_mono : StrictMono pr := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma gap_pos (i : ℕ) : 0 < gap i := Nat.sub_pos_of_lt (pr_mono (Nat.lt_succ_self i))

lemma pr_add (i : ℕ) : pr i + gap i = pr (i + 1) :=
  Nat.add_sub_cancel' (pr_mono (Nat.lt_succ_self i)).le

lemma gap_cast (i : ℕ) : (gap i : ℝ) = (pr (i + 1) : ℝ) - pr i :=
  Nat.cast_sub (pr_mono (Nat.lt_succ_self i)).le

lemma sum_gap (M : ℕ) : ∑ i ∈ range M, gap i + pr 0 = pr M := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ← pr_add M]; omega

def dif (i : ℕ) : ℝ := (gap (i + 1) : ℝ) - gap i

lemma sum_dif (M : ℕ) : ∑ i ∈ range M, dif i = (gap M : ℝ) - gap 0 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih, dif]; ring

lemma abs_eq (t : ℝ) : |t| = 2 * max 0 t - t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_right h]; ring
  · rw [abs_of_nonpos h, max_eq_left h]; ring

lemma tv_le (M : ℕ) : ∑ i ∈ range M, |dif i| ≤ 2 * ∑ i ∈ range M, max 0 (dif i) + gap 0 := by
  simp only [abs_eq]
  rw [sum_sub_distrib, ← mul_sum, sum_dif]
  have : (0 : ℝ) ≤ gap M := Nat.cast_nonneg _
  linarith

def close (H E i : ℕ) : Prop := (gap i, gap (i + 1)) ∈ P H E

lemma close_le (H E M x : ℕ) (hx : pr M ≤ x) :
    ((range M).filter (close H E)).card ≤ ∑ ab ∈ P H E, (population x {ab.1, ab.1 + ab.2}).card := by
  have hinj : Function.Injective fun i => (pr i, (gap i, gap (i + 1))) :=
    fun i j h => pr_mono.injective (congrArg Prod.fst h)
  rw [← card_image_of_injective _ hinj]
  refine le_trans (card_le_card (t := (P H E).biUnion fun ab =>
    (population x {ab.1, ab.1 + ab.2}).image fun q => (q, ab)) ?_) ?_
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
    refine mem_biUnion.mpr ⟨_, hi2, mem_image.mpr ⟨pr i, ?_, rfl⟩⟩
    have hle : pr i ≤ x := (pr_mono.monotone (mem_range.mp hi1).le).trans hx
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, Nat.prime_nth_prime i⟩, ?_⟩
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · rw [pr_add]; exact Nat.prime_nth_prime _
    · rw [← add_assoc, pr_add, pr_add]; exact Nat.prime_nth_prime _
  · exact card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le)

-- Each pair of consecutive gaps is long, uneven, or close.
lemma point (H E i : ℕ) :
    ((H : ℝ) + 1) * (E + 1) ≤ (E + 1) * ((gap i : ℝ) + gap (i + 1)) + (H + 1) * |dif i| +
      (H + 1) * (E + 1) * (if close H E i then 1 else 0) := by
  have hH : (0 : ℝ) ≤ H + 1 := by positivity
  have hE : (0 : ℝ) ≤ E + 1 := by positivity
  have h0 : (0 : ℝ) ≤ (E + 1) * ((gap i : ℝ) + gap (i + 1)) := by positivity
  have h1 : (0 : ℝ) ≤ (H + 1) * |dif i| := by positivity
  by_cases hc : close H E i
  · rw [if_pos hc]; linarith
  rw [if_neg hc, mul_zero, add_zero]
  by_cases hl : H < gap i + gap (i + 1)
  · have : (H : ℝ) + 1 ≤ (gap i : ℝ) + gap (i + 1) := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_left this hE
    linarith
  · have hd : (E : ℝ) + 1 ≤ |dif i| := by
      have hn : gap i + E < gap (i + 1) ∨ gap (i + 1) + E < gap i := by
        by_contra hn
        exact hc (mem_P.mpr ⟨gap_pos i, gap_pos (i + 1), by simp only; omega,
          by simp only; omega, by simp only; omega⟩)
      unfold dif
      rcases hn with hn | hn
      · have : (gap i : ℝ) + E + 1 ≤ gap (i + 1) := by exact_mod_cast hn
        exact le_abs.mpr (Or.inl (by linarith))
      · have : (gap (i + 1) : ℝ) + E + 1 ≤ gap i := by exact_mod_cast hn
        exact le_abs.mpr (Or.inr (by linarith))
    have := mul_le_mul_of_nonneg_left hd hH
    linarith

lemma total (H E M : ℕ) :
    ((H : ℝ) + 1) * (E + 1) * M ≤ (E + 1) * (2 * pr (M + 1)) + (H + 1) * ∑ i ∈ range M, |dif i| +
      (H + 1) * (E + 1) * ((range M).filter (close H E)).card := by
  have h := sum_le_sum fun i (_ : i ∈ range M) => point H E i
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum, sum_boole] at h
  have hs : ∑ i ∈ range M, (gap i + gap (i + 1)) ≤ 2 * pr (M + 1) := by
    rw [sum_add_distrib]
    have a1 := sum_gap M
    have a2 := sum_gap (M + 1)
    rw [sum_range_succ'] at a2
    have := pr_add M
    omega
  have hs' : ∑ i ∈ range M, ((gap i : ℝ) + gap (i + 1)) ≤ 2 * pr (M + 1) := by exact_mod_cast hs
  have := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ E + 1 by positivity)
  linarith

lemma pi_pr (N : ℕ) : Nat.primeCounting (pr N) = N + 1 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime N + 1) = N + 1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime N)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq N)

-- Pure arithmetic for the final estimate.
lemma arith {N H E l x T V c R g0 : ℝ} (hN : 8 ≤ N) (hH : 0 ≤ H) (hE : 0 ≤ E) (hl : 0 < l)
    (hR : 0 < R) (hHl : 64 * l ≤ H + 1) (hx : x ≤ 8 * N * l)
    (hc : (H + 1) * c ≤ R / 16 * (2 * E + 1) * N) (hER : R * E ≤ H + 1) (hRH : R ≤ H + 1)
    (hRE : H + 1 ≤ R * (E + 1))
    (htot : (H + 1) * (E + 1) * (N - 1) ≤ (E + 1) * (2 * x) + (H + 1) * T + (H + 1) * (E + 1) * c)
    (hT : T ≤ 2 * V + g0) (hg : g0 * R ≤ 4 * N * l) :
    2 / R * (N * l) ≤ V := by
  have hH1 : 0 < H + 1 := by linarith
  have hE1 : 0 < E + 1 := by linarith
  have hN0 : 0 ≤ N := by linarith
  have b1 : 2 * x ≤ (H + 1) * (N / 4) := by nlinarith
  have b2 : c ≤ N / 4 := by
    apply le_of_mul_le_mul_left _ hH1
    have : R / 16 * (2 * E + 1) ≤ (H + 1) / 4 := by nlinarith
    nlinarith
  have b3 : (E + 1) * (N / 4) ≤ T := by
    apply le_of_mul_le_mul_left _ hH1
    have c1 := mul_le_mul_of_nonneg_left b1 hE1.le
    have c2 := mul_le_mul_of_nonneg_left b2 (mul_pos hH1 hE1).le
    have c3 : (H + 1) * (E + 1) * (3 * N / 4) ≤ (H + 1) * (E + 1) * (N - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hH1 hE1).le
    linarith
  have b4 : 16 * N * l ≤ (2 * V + g0) * R := by
    have d1 := mul_le_mul_of_nonneg_right (b3.trans hT) hR.le
    have d2 : 64 * l * (N / 4) ≤ R * (E + 1) * (N / 4) :=
      mul_le_mul_of_nonneg_right (hHl.trans hRE) (by linarith)
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hR]
  nlinarith

lemma close_bound {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {N H E : ℕ} (hN : 1 ≤ N)
    (hW : ∑ ab ∈ P H E, W (2 * (H + 1)) (tri ab.1 ab.2) ≤ K * (2 * E + 1) * H)
    (hS : ∀ D ∈ (Icc 1 H).powersetCard 2,
      ((H : ℝ) + 1) ^ 2 * ((population (pr N) D).card : ℝ) ≤
        C * Nat.primeCounting (pr N) * W (2 * (H + 1)) (insert 0 D)) :
    ((H : ℝ) + 1) * ((range (N - 1)).filter (close H E)).card ≤
      2 * C * K * (2 * E + 1) * N := by
  rw [pi_pr] at hS
  push_cast at hS
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcnt := close_le H E (N - 1) (pr N) (pr_mono.monotone (Nat.sub_le _ _))
  have hper : ∀ ab ∈ P H E, ((H : ℝ) + 1) ^ 2 * ((population (pr N) {ab.1, ab.1 + ab.2}).card : ℝ)
      ≤ C * (N + 1) * W (2 * (H + 1)) (tri ab.1 ab.2) := by
    intro ab hab
    obtain ⟨h1, h2, h3, _⟩ := mem_P.mp hab
    apply hS
    refine mem_powersetCard.mpr ⟨?_, pair_card h2⟩
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rw [mem_Icc]; omega
  have hsum := sum_le_sum hper
  rw [← mul_sum, ← mul_sum] at hsum
  have hcnt' := (Nat.cast_le (α := ℝ)).mpr hcnt
  rw [Nat.cast_sum] at hcnt'
  have hH1 : (0 : ℝ) < H + 1 := by positivity
  apply le_of_mul_le_mul_left _ hH1
  calc ((H : ℝ) + 1) * ((H + 1) * ((range (N - 1)).filter (close H E)).card)
      = ((H : ℝ) + 1) ^ 2 * ((range (N - 1)).filter (close H E)).card := by ring
    _ ≤ ((H : ℝ) + 1) ^ 2 * ∑ ab ∈ P H E, ((population (pr N) {ab.1, ab.1 + ab.2}).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcnt' (by positivity)
    _ ≤ _ := hsum
    _ ≤ C * (2 * N) * (K * (2 * E + 1) * (H + 1)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC) _ _ (by positivity)
        · exact hW.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        · exact sum_nonneg fun _ _ => zero_le_one.trans (one_le_W _ _)
    _ = _ := by ring

lemma main_gaps : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    δ * (N * Real.log N) ≤ ∑ i ∈ range (N - 1), max 0 (dif i) := by
  obtain ⟨C, hC, hS⟩ := eventually_bound 64 2
  obtain ⟨K, hK, hW⟩ := sum_W_le
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 32 * C * K + 1 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hRK : 2 * C * K ≤ R / 16 := by rw [hRdef]; linarith
  refine ⟨2 / R, by positivity, ?_⟩
  have ht : Tendsto pr atTop atTop := pr_mono.tendsto_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (pr N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [ht.eventually hS, ht.eventually pi_lower, hlog.eventually_ge_atTop (R + 1),
    eventually_ge_atTop 8, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      ((gap 0 : ℝ) * R)] with N hS hpi hl hN hg
  rw [pi_pr] at hpi
  push_cast at hpi
  have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hl0 : 0 < Real.log (pr N) := by linarith
  have hwin : 64 * Real.log (pr N) ≤ (window 64 (pr N) : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (((64 : ℕ) : ℝ) * Real.log (pr N))
    unfold window
    push_cast at this ⊢
    exact this.le
  have hcb := close_bound hC hK (N := N) (by omega) (E := ⌊((window 64 (pr N) : ℝ) + 1) / R⌋₊)
    (hW _ _ _) hS
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = ⌊((window 64 (pr N) : ℝ) + 1) / R⌋₊ := ⟨_, rfl⟩
  rw [← hEdef] at hcb
  generalize window 64 (pr N) = H at *
  have hER : R * E ≤ H + 1 := by
    have := Nat.floor_le (show 0 ≤ ((H : ℝ) + 1) / R by positivity)
    rw [← hEdef, le_div_iff₀ hR] at this
    linarith
  have hRE : (H : ℝ) + 1 ≤ R * (E + 1) := by
    have := Nat.lt_floor_add_one (((H : ℝ) + 1) / R)
    rw [← hEdef, div_lt_iff₀ hR] at this
    linarith
  have htot := total H E (N - 1)
  rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega), Nat.cast_one] at htot
  have hcb' : ((H : ℝ) + 1) * ((range (N - 1)).filter (close H E)).card ≤
      R / 16 * (2 * E + 1) * N := hcb.trans (by gcongr)
  have hfin := arith hN8 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl0 hR hwin
    (by nlinarith) hcb' hER (by linarith) hRE htot (tv_le (N - 1)) (by nlinarith)
  refine le_trans ?_ hfin
  have hle : (N : ℝ) ≤ pr N := by
    exact_mod_cast (Nat.le_add_right N 2).trans (Nat.add_two_le_nth_prime N)
  have := Real.log_le_log (by linarith) hle
  gcongr

lemma reindex (M : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range M, f (i + 2) ≤ ∑ n ∈ Icc 1 (M + 1), f n ∨ f 1 < 0 := by
  rcases lt_or_ge (f 1) 0 with h | h
  · exact Or.inr h
  left
  have : Icc 1 (M + 1) = insert 1 ((range M).image (· + 2)) := by
    ext n
    simp only [mem_Icc, mem_insert, mem_image, mem_range]
    constructor
    · intro hn
      rcases eq_or_lt_of_le hn.1 with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr ⟨n - 2, by omega, by omega⟩
    · rintro (rfl | ⟨i, hi, rfl⟩) <;> omega
  rw [this, sum_insert (by simp), sum_image (fun i _ j _ h => by simpa using h)]
  linarith

lemma link (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ range (N - 1), max 0 (dif i) ≤
      ∑ n ∈ Icc 1 N, max 0 (((Nat.nth Nat.Prime n : ℝ) - Nat.nth Nat.Prime (n - 1)) -
        ((Nat.nth Nat.Prime (max 1 (n - 1)) : ℝ) - Nat.nth Nat.Prime (max 1 (n - 1) - 1))) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine le_trans (le_of_eq ?_) ((reindex M _).resolve_right (not_lt.mpr (le_max_left _ _)))
  apply sum_congr rfl
  intro i _
  have e1 : i + 2 - 1 = i + 1 := rfl
  have e2 : max 1 (i + 1) = i + 1 := max_eq_right (by omega)
  rw [dif, gap_cast, gap_cast, e1, e2]
  rfl

end
end A213982Gaps

theorem OMA.solution : OMA.R_oeis_a213982_R1.H4 := by
  obtain ⟨δ, hδ, h⟩ := A213982Gaps.main_gaps
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, Filter.eventually_ge_atTop 1] with N hN h1
  exact hN.trans (A213982Gaps.link N h1)
