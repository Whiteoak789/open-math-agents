import OMAReductions.R_oeis_a087788_R1
import Mathlib

-- Step oeis-a087788.R1.H2: hypothesis H2 of reduction oeis-a087788.R1
-- Credit: @Cube-Oakley
-- H2 := ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop,     ∀ a b c : ℕ, 0 < a → a < b → b < c → a.Coprime b → a.Coprime c → b.Coprime c →     (↑(a*b*c) : ℝ) ≤ Real.log X ^ 18 →     (↑((Icc 1 X).filter fun g => a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧         a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b) ∧         (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime).card : ℝ) *       (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ)) ≤ C / (↑(a*b*c) : ℝ)^(7/6:ℝ)

-- Classical upper-bound sieve for prime values of linear forms (Brun 1919; Selberg 1947;
-- Halberstam and Richert, Sieve Methods, 1974). See https://en.wikipedia.org/wiki/Selberg_sieve
-- Context: Granville and Pomerance, Two contradictory conjectures concerning Carmichael numbers,
-- Math. Comp. 71 (2002), 883-908.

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6328de3dc3320166ddd1ec894d7a2937304fdb6/proofs/mo-229275.R1.H1.R1.H2.R1.H1.lean#L1157-L1254 (via LTS Wiki)
-- Credit: @kumagi (https://github.com/lefttosolve2/open-math-agents/pull/379491)
-- Reused here: moment and half. Adapted below: level_bound' restricts level_bound to a subset of primes.
namespace A087788Sieve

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


lemma level_bound' (g : ℕ → ℝ) (y k : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ y.primesLE)
    (hy : 4 ≤ y) (hk : 1 ≤ k)
    (hg : ∀ p ∈ Q, 0 < g p) (hg' : ∀ p ∈ Q, g p < 1)
    (hk' : ∀ p ∈ Q, g p ≤ k / (p:ℝ)) :
    1 ≤ 2 * selbergG g (levelFamily Q (y^(4*k))) *
      ∏ p ∈ Q, (1 - g p) := by
  have hz : 2 ≤ y ^ (4*k) := le_trans (by omega : 2 ≤ y) (Nat.le_self_pow (by omega) y)
  have hy' : (4 : ℝ) ≤ y := by exact_mod_cast hy
  have hm : 2 * ∑ p ∈ Q, g p * Real.log p ≤ Real.log (↑(y^(4*k)) : ℝ) := by
    have a : (∑ p ∈ Q, g p * Real.log p) ≤
        (k:ℝ) * ∑ p ∈ Q, Real.log p / p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast
        (Nat.prime_of_mem_primesLE (hQ hp)).one_lt.le)
      exact (mul_le_mul_of_nonneg_right (hk' p hp) hl).trans_eq (by ring)
    have b : (∑ p ∈ Q, Real.log p / p) ≤ ∑ p ∈ y.primesLE, Real.log p / p :=
      sum_le_sum_of_subset_of_nonneg hQ fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hh := b.trans ((OMALib.Mertens.sum_log_div_le_nat y).trans
      (add_le_add le_rfl (Real.log_le_log (by norm_num) hy')))
    linarith only [a, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]
  calc
    (1:ℝ) = (∏ p ∈ Q, (1 + hFun g p)) * ∏ p ∈ Q, (1 - g p) := by
      rw [← prod_mul_distrib]
      symm
      apply prod_eq_one
      intro p hp
      have hh := (sub_pos.mpr (hg' p hp)).ne'
      unfold hFun
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (half g _ _ hz (fun _ hp => Nat.prime_of_mem_primesLE (hQ hp)) hg hg' hm)
      (prod_nonneg fun p hp => (sub_pos.mpr (hg' p hp)).le)

lemma inv_pos' {q : ℕ} (hq : q.Prime) : 0 < 1 - 1 / (q : ℝ) :=
  sub_pos.mpr ((div_lt_one (by exact_mod_cast hq.pos : (0:ℝ) < q)).2 (by exact_mod_cast hq.one_lt))

-- Local loss for a prime excluded from the sieve.
def fac (q : ℕ) : ℝ := ((1 - 1 / (q:ℝ))⁻¹)^3

def wt (D : ℕ) : ℝ := ∏ q ∈ D.primeFactors, fac q

def good (y D : ℕ) : Finset ℕ := y.primesLE.filter fun q => ¬ q ∣ D

def dens (q : ℕ) : ℝ := 3 / (q:ℝ)

lemma half_le {p : ℕ} (hp : p.Prime) : 1 / 2 ≤ 1 - 1 / (p:ℝ) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : 1 / (p:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  linarith

lemma one_le_fac {p : ℕ} (hp : p.Prime) : 1 ≤ fac p := by
  apply one_le_pow₀
  rw [one_le_inv₀ (inv_pos' hp)]
  have : 0 ≤ 1 / (p:ℝ) := by positivity
  linarith

lemma fac_le {p : ℕ} (hp : p.Prime) : fac p ≤ 8 := by
  have h : (1 - 1 / (p:ℝ))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (inv_pos' hp) (by norm_num)]
    have := half_le hp
    linarith
  have h0 : 0 ≤ (1 - 1 / (p:ℝ))⁻¹ := (inv_pos.mpr (inv_pos' hp)).le
  calc fac p ≤ (2:ℝ)^3 := pow_le_pow_left₀ h0 h 3
    _ = 8 := by norm_num

lemma one_le_wt (D : ℕ) : 1 ≤ wt D :=
  one_le_prod fun _ hq => one_le_fac (Nat.prime_of_mem_primeFactors hq)

lemma good_sub (y D : ℕ) : good y D ⊆ y.primesLE := filter_subset _ _

lemma good_gt {y D q : ℕ} (h6 : 6 ∣ D) (hq : q ∈ good y D) : 3 < q := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hq
  have hp := Nat.prime_of_mem_primesLE h1
  by_contra h
  have := hp.two_le
  apply h2
  refine dvd_trans ?_ h6
  interval_cases q <;> norm_num

lemma dens_pos {q : ℕ} (hq : 3 < q) : 0 < dens q := by
  have : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold dens; positivity

lemma dens_lt {q : ℕ} (hq : 3 < q) : dens q < 1 := by
  have : (3:ℝ) < q := by exact_mod_cast hq
  unfold dens
  rw [div_lt_one (by linarith)]; exact this

lemma prod_good_le (y D : ℕ) (h6 : 6 ∣ D) (hD : D ≠ 0) :
    (∏ q ∈ good y D, (1 - dens q)) ≤ wt D * (∏ q ∈ y.primesLE, (1 - 1 / (q:ℝ)))^3 := by
  have hpr : ∀ q ∈ y.primesLE, q.Prime := fun q hq => Nat.prime_of_mem_primesLE hq
  have h1 : (∏ q ∈ good y D, (1 - dens q)) ≤ ∏ q ∈ good y D, (1 - 1 / (q:ℝ))^3 := by
    apply Finset.prod_le_prod
    · exact fun q hq => (sub_pos.mpr (dens_lt (good_gt h6 hq))).le
    · intro q hq
      have H := inv_pos' (hpr q (good_sub y D hq))
      have h₀ : -2 ≤ -(1 / (q : ℝ)) := by linarith
      have := one_add_mul_le_pow h₀ 3
      rw [sub_eq_add_neg (1:ℝ) (1 / (q:ℝ))]
      unfold dens
      push_cast at this
      have e : 3 / (q:ℝ) = 3 * (1 / (q:ℝ)) := by ring
      rw [e]
      linarith
  have hsplit := prod_filter_mul_prod_filter_not y.primesLE (fun q => q ∣ D)
    (fun q => (1 - 1 / (q:ℝ))^3)
  have hB : (y.primesLE.filter fun q => q ∣ D) ⊆ D.primeFactors := by
    intro q hq
    obtain ⟨a, b⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hpr q a, b, hD⟩
  have h2 : (∏ q ∈ y.primesLE.filter (fun q => q ∣ D), fac q) ≤ wt D :=
    prod_le_prod_of_subset_of_one_le hB
      (fun q hq => zero_le_one.trans (one_le_fac (hpr q (mem_filter.mp hq).1)))
      (fun q hq _ => one_le_fac (Nat.prime_of_mem_primeFactors hq))
  have h3 : (∏ q ∈ y.primesLE.filter (fun q => q ∣ D), fac q) *
      (∏ q ∈ y.primesLE.filter (fun q => q ∣ D), (1 - 1 / (q:ℝ))^3) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro q hq
    rw [fac, ← mul_pow, inv_mul_cancel₀ (inv_pos' (hpr q (mem_filter.mp hq).1)).ne', one_pow]
  have hM : 0 ≤ (∏ q ∈ y.primesLE, (1 - 1 / (q:ℝ)))^3 :=
    pow_nonneg (prod_nonneg fun q hq => (inv_pos' (hpr q hq)).le) _
  refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 hM))
  rw [← prod_pow, ← hsplit, ← mul_assoc, h3, one_mul]
  rfl

-- Sieve bound for any condition with exactly three forbidden classes at each good prime.
lemma sift3 (N y D : ℕ) (hy : 4 ≤ y) (h6 : 6 ∣ D) (hD : D ≠ 0) (C : ℕ → ℕ → Prop)
    (hper : ∀ q t, C q t ↔ C q (t % q)) (hω : ∀ q ∈ good y D, omega C q = 3) :
    (((range N).filter (fun t => ∀ q ∈ good y D, ¬ C q t)).card : ℝ) ≤
      2 * (N:ℝ) * wt D * (∏ q ∈ y.primesLE, (1 - 1 / (q:ℝ)))^3 + ((y:ℝ)^(4*3))^4 := by
  have hp : ∀ q ∈ good y D, q.Prime := fun q hq => Nat.prime_of_mem_primesLE (good_sub y D hq)
  have pos : ∀ q ∈ good y D, 0 < dens q := fun q hq => dens_pos (good_gt h6 hq)
  have lt : ∀ q ∈ good y D, dens q < 1 := fun q hq => dens_lt (good_gt h6 hq)
  have hz : 2 ≤ y ^ (4*3) := le_trans (by omega : 2 ≤ y) (Nat.le_self_pow (by omega) y)
  have hz' := level_bound' dens y 3 (good y D) (good_sub y D) hy (by norm_num) pos lt
    (fun q _ => by simp [dens])
  have ht := selberg_residue_level N (y^(4*3)) hz (good y D) hp C hper
    (fun q hq => by rw [hω q hq]; norm_num)
    (fun q hq => by rw [hω q hq]; exact good_gt h6 hq)
  rw [selbergG_congr levelFamily_subset (g' := dens)
    (fun q hq => by rw [hω q hq]; simp [dens])] at ht
  have hGp : 0 < selbergG dens (levelFamily (good y D) (y^(4*3))) :=
    zero_lt_one.trans_le (one_le_selbergG pos lt levelFamily_subset (empty_mem_levelFamily hz))
  have hb : (N:ℝ) / selbergG dens (levelFamily (good y D) (y^(4*3))) ≤
      2 * (N:ℝ) * wt D * (∏ q ∈ y.primesLE, (1 - 1 / (q:ℝ)))^3 := by
    rw [div_le_iff₀ hGp]
    have hm := hz'.trans (mul_le_mul_of_nonneg_left (prod_good_le y D h6 hD) (by positivity))
    calc (N:ℝ) = N * 1 := by ring
      _ ≤ N * (2 * selbergG dens (levelFamily (good y D) (y^(4*3))) *
          (wt D * (∏ q ∈ y.primesLE, (1 - 1 / (q:ℝ)))^3)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  rw [Nat.cast_pow] at ht
  convert ht.trans (add_le_add hb le_rfl) using 3

-- Subpolynomial growth of the weight.
lemma bern_aux {u v : ℝ} (n : ℕ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hn : (n:ℝ) * u ≤ 1/2) (hv : 2 ≤ v) :
    (1 - u)⁻¹ ^ n ≤ v := by
  have h2 : -2 ≤ -u := by linarith
  have h3 := one_add_mul_le_pow h2 n
  have h4 : (1/2:ℝ) ≤ (1 - u)^n := by
    rw [sub_eq_add_neg]
    linarith
  rw [inv_pow, inv_le_comm₀ (by linarith) (by linarith)]
  calc v⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hv
    _ ≤ _ := h4

lemma pow_aux {u v : ℝ} (a b n : ℕ) (e : a * b = n) (h : u⁻¹ ^ n ≤ v) : (u⁻¹ ^ a) ^ b ≤ v := by
  rwa [← pow_mul, e]

def cst (q : ℕ) : ℝ := if q < 200 then 8 else 1

lemma one_le_cst (q : ℕ) : 1 ≤ cst q := by
  unfold cst; split_ifs <;> norm_num

lemma cst_aux {f c v : ℝ} (n : ℕ) (hf : 0 ≤ f) (hfc : f ≤ c) (hv : 1 ≤ v) : f ^ n ≤ c ^ n * v :=
  (pow_le_pow_left₀ hf hfc n).trans (le_mul_of_one_le_right (pow_nonneg (hf.trans hfc) n) hv)

lemma fac_pow_le {q : ℕ} (hq : q.Prime) : fac q ^ 24 ≤ cst q ^ 24 * q := by
  unfold cst
  split_ifs with h
  · exact cst_aux 24 (zero_le_one.trans (one_le_fac hq)) (fac_le hq)
      (by exact_mod_cast hq.one_lt.le)
  · rw [one_pow, one_mul]
    have hp' : (200:ℝ) ≤ q := by exact_mod_cast (not_lt.mp h)
    have hpos : (0:ℝ) < q := by linarith
    have h1 : ((72:ℕ):ℝ) * (1 / (q:ℝ)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hpos]; push_cast; linarith
    exact pow_aux 3 24 72 rfl
      (bern_aux 72 (by positivity) ((div_le_one hpos).mpr (by linarith)) h1 (by linarith))

lemma cst_prod_le (S : Finset ℕ) : ∏ p ∈ S, cst p ≤ ∏ p ∈ range 200, cst p := by
  have e : ∏ p ∈ S, cst p = ∏ p ∈ S.filter (· < 200), cst p := by
    rw [prod_filter]
    apply prod_congr rfl
    intro p _
    unfold cst; split_ifs <;> rfl
  rw [e]
  apply prod_le_prod_of_subset_of_one_le
  · intro p hp; exact mem_range.mpr (mem_filter.mp hp).2
  · intro p _; linarith [one_le_cst p]
  · intro p _ _; exact one_le_cst p

lemma wt_aux {W A P D s : ℝ} (n : ℕ) (hn : n ≠ 0) (hA : 1 ≤ A) (hs : 0 ≤ s)
    (hW : W ^ n ≤ A ^ n * P) (hP : P ≤ D) (hD : D ≤ 6 * s ^ n) : W ≤ 6 * A * s := by
  apply le_of_pow_le_pow_left₀ hn (by positivity)
  have hA0 : 0 ≤ A ^ n := pow_nonneg (by linarith) n
  calc W ^ n ≤ A ^ n * P := hW
    _ ≤ A ^ n * (6 * s ^ n) := mul_le_mul_of_nonneg_left (hP.trans hD) hA0
    _ ≤ A ^ n * (6 ^ n * s ^ n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn) (pow_nonneg hs n)) hA0
    _ = _ := by rw [mul_pow, mul_pow]; ring

lemma wt_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : ℕ) (s : ℝ), D ≠ 0 → 0 ≤ s → (D:ℝ) ≤ 6 * s ^ 24 →
    wt D ≤ K * s := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∏ p ∈ range 200, cst p := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ one_le_prod fun p _ => one_le_cst p
  refine ⟨6 * A, by linarith, ?_⟩
  intro D s hD hs hDs
  have hpr : ∀ q ∈ D.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  refine wt_aux (P := ∏ q ∈ D.primeFactors, (q:ℝ)) 24 (by norm_num) hA1 hs ?_ ?_ hDs
  · unfold wt
    rw [← prod_pow]
    refine (Finset.prod_le_prod (fun q hq => pow_nonneg (zero_le_one.trans (one_le_fac (hpr q hq))) _)
      (fun q hq => fac_pow_le (hpr q hq))).trans ?_
    rw [prod_mul_distrib, prod_pow, hA]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans (one_le_prod fun p _ => one_le_cst p)) (cst_prod_le _) 24)
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (Nat.prod_primeFactors_dvd D)

-- Roots of the three linear forms.
def hit (d r a q t : ℕ) : Prop := q ∣ (r + d * t) * a + 1

def bad3 (r a b c q t : ℕ) : Prop :=
  hit (a*b*c) r a q t ∨ hit (a*b*c) r b q t ∨ hit (a*b*c) r c q t

def dsc (a b c : ℕ) : ℕ := 6 * (a*b*c) * ((b-a) * (c-a) * (c-b))

lemma hit_iff (d r a q t : ℕ) :
    hit d r a q t ↔ ((r : ZMod q) + d * t) * a + 1 = 0 := by
  rw [hit, ← ZMod.natCast_eq_zero_iff]; push_cast; rfl

lemma hit_per (d r a q t : ℕ) : hit d r a q t ↔ hit d r a q (t % q) := by
  rw [hit_iff, hit_iff, ZMod.natCast_mod]

lemma bad3_per (r a b c q t : ℕ) : bad3 r a b c q t ↔ bad3 r a b c q (t % q) := by
  unfold bad3
  rw [← hit_per, ← hit_per, ← hit_per]

lemma cast_ne {q a : ℕ} (h : ¬ q ∣ a) : (a : ZMod q) ≠ 0 :=
  fun e => h ((ZMod.natCast_eq_zero_iff a q).mp e)

lemma root_exists {d r a q : ℕ} (hq : q.Prime) (hd : ¬ q ∣ d) (ha : ¬ q ∣ a) :
    ∃ t < q, hit d r a q t := by
  have : Fact q.Prime := ⟨hq⟩
  have hd' := cast_ne hd
  have ha' := cast_ne ha
  let z : ZMod q := (-(a : ZMod q)⁻¹ - r) * (d : ZMod q)⁻¹
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  rw [hit_iff, ZMod.natCast_zmod_val]
  have e1 : (d : ZMod q) * z = -(a : ZMod q)⁻¹ - r := by
    simp only [z]; rw [mul_comm, inv_mul_cancel_right₀ hd']
  rw [e1, add_sub_cancel, neg_mul, inv_mul_cancel₀ ha', neg_add_cancel]

lemma root_unique {d r a q t u : ℕ} (hq : q.Prime) (hd : ¬ q ∣ d) (ha : ¬ q ∣ a)
    (ht : t < q) (hu : u < q) (h1 : hit d r a q t) (h2 : hit d r a q u) : t = u := by
  have : Fact q.Prime := ⟨hq⟩
  rw [hit_iff] at h1 h2
  have e := mul_right_cancel₀ (cast_ne ha) (add_right_cancel (h1.trans h2.symm))
  have e' := mul_left_cancel₀ (cast_ne hd) (add_left_cancel e)
  have := congrArg ZMod.val e'
  rwa [ZMod.val_natCast_of_lt ht, ZMod.val_natCast_of_lt hu] at this

lemma root_ne {d r a b q t : ℕ} (hab : a ≤ b) (hn : ¬ q ∣ b - a)
    (h1 : hit d r a q t) (h2 : hit d r b q t) : False := by
  rw [hit_iff] at h1 h2
  apply hn
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hab]
  linear_combination (b : ZMod q) * h1 - (a : ZMod q) * h2

lemma omega_bad3 {r a b c q : ℕ} (hab : a < b) (hbc : b < c) (hq : q.Prime)
    (hn : ¬ q ∣ dsc a b c) : omega (bad3 r a b c) q = 3 := by
  have nd : ∀ e, e ∣ dsc a b c → ¬ q ∣ e := fun e he h => hn (h.trans he)
  have hd : ¬ q ∣ a*b*c := nd _ ⟨6 * ((b-a) * (c-a) * (c-b)), by unfold dsc; ring⟩
  have ha : ¬ q ∣ a := fun h => hd (h.trans ⟨b*c, by ring⟩)
  have hb : ¬ q ∣ b := fun h => hd (h.trans ⟨a*c, by ring⟩)
  have hc : ¬ q ∣ c := fun h => hd (h.trans ⟨a*b, by ring⟩)
  have n1 : ¬ q ∣ b - a := nd _ ⟨6 * (a*b*c) * ((c-a) * (c-b)), by unfold dsc; ring⟩
  have n2 : ¬ q ∣ c - a := nd _ ⟨6 * (a*b*c) * ((b-a) * (c-b)), by unfold dsc; ring⟩
  have n3 : ¬ q ∣ c - b := nd _ ⟨6 * (a*b*c) * ((b-a) * (c-a)), by unfold dsc; ring⟩
  obtain ⟨t1, l1, h1⟩ := root_exists (r := r) hq hd ha
  obtain ⟨t2, l2, h2⟩ := root_exists (r := r) hq hd hb
  obtain ⟨t3, l3, h3⟩ := root_exists (r := r) hq hd hc
  unfold omega
  rw [card_eq_three]
  refine ⟨t1, t2, t3, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact root_ne hab.le n1 h1 h2
  · rintro rfl; exact root_ne (hab.trans hbc).le n2 h1 h3
  · rintro rfl; exact root_ne hbc.le n3 h2 h3
  · ext t
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ht, h | h | h⟩
      · exact Or.inl (root_unique hq hd ha ht l1 h h1)
      · exact Or.inr (Or.inl (root_unique hq hd hb ht l2 h h2))
      · exact Or.inr (Or.inr (root_unique hq hd hc ht l3 h h3))
    · rintro (rfl | rfl | rfl)
      · exact ⟨l1, Or.inl h1⟩
      · exact ⟨l2, Or.inr (Or.inl h2)⟩
      · exact ⟨l3, Or.inr (Or.inr h3)⟩

lemma dsc_pos {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) : 0 < dsc a b c := by
  have : 0 < b := by omega
  have : 0 < c := by omega
  have : 0 < b - a := by omega
  have : 0 < c - a := by omega
  have : 0 < c - b := by omega
  unfold dsc; positivity

lemma six_dvd_dsc (a b c : ℕ) : 6 ∣ dsc a b c := ⟨(a*b*c) * ((b-a) * (c-a) * (c-b)), by unfold dsc; ring⟩

lemma dsc_le {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) : dsc a b c ≤ 6 * (a*b*c)^4 := by
  have hc : c ≤ a*b*c := Nat.le_mul_of_pos_left c (Nat.mul_pos ha (by omega))
  calc dsc a b c ≤ 6 * (a*b*c) * ((a*b*c) * (a*b*c) * (a*b*c)) := by
        unfold dsc
        gcongr <;> omega
    _ = _ := by ring

lemma not_hit {d r a q t y : ℕ} (hq : q.Prime) (hqy : q ≤ y) (hd : 0 < d) (ha : 0 < a)
    (ht : y < t) (hp : ((r + d * t) * a + 1).Prime) : ¬ hit d r a q t := by
  intro h
  have h1 : t ≤ d * t := Nat.le_mul_of_pos_left t hd
  have h2 : r + d * t ≤ (r + d * t) * a := Nat.le_mul_of_pos_right _ ha
  rcases (Nat.dvd_prime hp).mp h with e | e
  · exact hq.ne_one e
  · omega

lemma idx_le {g d X : ℕ} (hd : 0 < d) (h : g^3*d ≤ X) : g / d ≤ Nat.nthRoot 3 (X / d) / d := by
  apply Nat.div_le_div_right
  rw [Nat.le_nthRoot_iff (by norm_num), Nat.le_div_iff_mul_le hd]
  exact h

lemma idx_bound (d X : ℕ) (hd : 0 < d) :
    (Nat.nthRoot 3 (X / d) / d)^3 * d^4 ≤ X := by
  have h1 : Nat.nthRoot 3 (X / d) / d * d ≤ Nat.nthRoot 3 (X / d) := Nat.div_mul_le_self _ _
  have h2 : Nat.nthRoot 3 (X / d) ^ 3 ≤ X / d := Nat.pow_nthRoot_le (.inl (by norm_num))
  calc (Nat.nthRoot 3 (X / d) / d)^3 * d^4 = (Nat.nthRoot 3 (X / d) / d * d)^3 * d := by ring
    _ ≤ X / d * d := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h1 3).trans h2)
    _ ≤ X := Nat.div_mul_le_self _ _

-- Count on one progression.
lemma count3 {a b c g0 X y : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hy : 4 ≤ y)
    (S : Finset ℕ)
    (hS : ∀ g ∈ S, g^3*(a*b*c) ≤ X ∧ g ≡ g0 [MOD a*b*c] ∧
      (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime) :
    (S.card : ℝ) ≤ (y:ℝ) + 1 + ((y:ℝ)^(4*3))^4 +
      2 * (((Nat.nthRoot 3 (X / (a*b*c)) / (a*b*c) : ℕ) : ℝ) + 1) * wt (dsc a b c) *
        (∏ q ∈ y.primesLE, (1 - 1 / (q:ℝ)))^3 := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < a*b*c := by positivity
  set N := Nat.nthRoot 3 (X / (a*b*c)) / (a*b*c) with hN
  have hs := sift3 (N+1) y (dsc a b c) hy (six_dvd_dsc a b c) (dsc_pos ha hab hbc).ne'
    (bad3 (g0 % (a*b*c)) a b c) (bad3_per _ _ _ _)
    (fun q hq => omega_bad3 hab hbc (Nat.prime_of_mem_primesLE (good_sub _ _ hq))
      (mem_filter.mp hq).2)
  let A := (range (N+1)).filter (fun t => ∀ q ∈ good y (dsc a b c),
        ¬ bad3 (g0 % (a*b*c)) a b c q t)
  have hcard : S.card ≤ y + 1 + A.card := by
    refine le_trans (card_le_card_of_injOn (t := range (y+1) ∪ A) (fun g => g / (a*b*c)) ?_ ?_)
      ((card_union_le (range (y+1)) _).trans (by rw [card_range]))
    · intro g hg
      obtain ⟨hX, hm, p1, p2, p3⟩ := hS g hg
      have hm' : g % (a*b*c) = g0 % (a*b*c) := hm
      have e : g0 % (a*b*c) + a*b*c * (g / (a*b*c)) = g := by rw [← hm', Nat.mod_add_div]
      rw [mem_coe, mem_union]
      rcases le_or_gt (g / (a*b*c)) y with h | h
      · exact Or.inl (mem_range.mpr (Nat.lt_succ_of_le h))
      · refine Or.inr (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (idx_le hd hX)), ?_⟩)
        intro q hq hbad
        have hq1 := Nat.prime_of_mem_primesLE (good_sub _ _ hq)
        have hq2 := Nat.le_of_mem_primesLE (good_sub _ _ hq)
        rw [← e] at p1 p2 p3
        rcases hbad with hbad | hbad | hbad
        · exact not_hit hq1 hq2 hd ha h p1 hbad
        · exact not_hit hq1 hq2 hd hb h p2 hbad
        · exact not_hit hq1 hq2 hd hc h p3 hbad
    · intro g hg g' hg' e
      have m1 : g % (a*b*c) = g0 % (a*b*c) := (hS g hg).2.1
      have m2 : g' % (a*b*c) = g0 % (a*b*c) := (hS g' hg').2.1
      simp only at e
      rw [← Nat.mod_add_div g (a*b*c), ← Nat.mod_add_div g' (a*b*c), m1, m2, e]
  have hcard' := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcard'
  rw [Nat.cast_add, Nat.cast_one] at hs
  have := hcard'.trans (add_le_add le_rfl hs)
  linarith

lemma small_pow_log (C : ℝ) (n : ℕ) : ∀ᶠ y : ℕ in atTop, C * Real.log (y:ℝ) ^ n ≤ y := by
  have ht : Tendsto (fun y : ℕ => Real.log (y:ℝ) ^ n / y) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := n)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := C)).mul ht
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with y hn hn'
  rw [← mul_div_assoc, div_le_one (by positivity)] at hn
  exact hn

lemma err3 {y x L e : ℝ} (hy : 4 ≤ y) (hL : 0 ≤ L) (hLy : L ≤ y) (he : 0 ≤ e) (hey : e ≤ y^2)
    (hyx : y ^ 96 ≤ x) : (y + 1 + (y^(4*3))^4) * L^3 * e ≤ 3 * x := by
  have hy1 : 1 ≤ y := by linarith
  have hys : y ≤ y ^ 48 := by
    simpa only [pow_one] using pow_le_pow_right₀ hy1 (by norm_num : 1 ≤ 48)
  have e48 : (y^(4*3))^4 = y^48 := by rw [← pow_mul]
  rw [e48]
  have h3 : y + 1 + y^48 ≤ 3 * y^48 := by linarith
  calc (y + 1 + y^48) * L^3 * e ≤ (3 * y^48) * y^3 * y^2 := by gcongr
    _ = 3 * y^53 := by ring
    _ ≤ 3 * x := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hy1 (by norm_num : 53 ≤ 96)).trans hyx) (by norm_num)

lemma combine {cnt E N W m L R s K M : ℝ} (hL : 0 ≤ L) (hN : 1 ≤ N) (hW : 0 ≤ W) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hc : cnt ≤ E + 2 * (N + 1) * W * m^3) (hE : E * L^3 * s^7 ≤ 3 * R)
    (hWK : W ≤ K * s) (hNR : (N * s^8)^3 ≤ R^3) (hM : L * m ≤ M) :
    cnt * L^3 * s^7 ≤ (3 + 4 * K * M^3) * R := by
  have hN0 : 0 ≤ N := by linarith
  have hNR' : N * s^8 ≤ R := le_of_pow_le_pow_left₀ (by norm_num) hR hNR
  have h1 : N * W * s^7 ≤ K * R := by
    calc N * W * s^7 ≤ N * (K * s) * s^7 := by gcongr
      _ = K * (N * s^8) := by ring
      _ ≤ K * R := mul_le_mul_of_nonneg_left hNR' hK
  have h2 : (L * m)^3 ≤ M^3 := pow_le_pow_left₀ (by positivity) hM 3
  calc cnt * L^3 * s^7 ≤ (E + 2 * (N + N) * W * m^3) * L^3 * s^7 := by
        gcongr
        refine hc.trans ?_
        gcongr
    _ = E * L^3 * s^7 + 4 * (N * W * s^7) * (L * m)^3 := by ring
    _ ≤ 3 * R + 4 * (K * R) * M^3 := by gcongr
    _ = _ := by ring

lemma root_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : n ≠ 0) : (x ^ (1 / (n:ℝ))) ^ n = x := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow hx hn

lemma final_form {cnt L R s C : ℝ} (hR : 0 < R) (hs : 0 < s)
    (h : cnt * L^3 * s^7 ≤ C * R) : cnt * (L^3 / R) ≤ C / s^7 := by
  rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hR]
  exact h

lemma root_tendsto (c : ℕ) (hc : c ≠ 0) : Tendsto (Nat.nthRoot c) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b^c)] with n hn
  exact (Nat.le_nthRoot_iff hc).mpr hn

lemma log_root_le (c n : ℕ) (hc : c ≠ 0) (hn : 2 ≤ Nat.nthRoot c n) :
    Real.log n ≤ 2 * c * Real.log (Nat.nthRoot c n) := by
  have hy' : (2:ℝ) ≤ Nat.nthRoot c n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by
    have : 2^c ≤ n := (Nat.le_nthRoot_iff hc).mp hn
    exact_mod_cast lt_of_lt_of_le (by positivity) this
  have ht' : n < (Nat.nthRoot c n + 1)^c := Nat.lt_pow_nthRoot_add_one hc n
  calc
    _ ≤ Real.log ((((Nat.nthRoot c n : ℕ):ℝ) ^ 2)^c) := by
      apply Real.log_le_log hn0
      exact (show (n:ℝ) ≤ (((Nat.nthRoot c n : ℕ):ℝ)+1)^c by exact_mod_cast ht'.le).trans
        (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
    _ = _ := by rw [Real.log_pow, Real.log_pow]; ring

lemma core : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ a b c : ℕ, 0 < a → a < b → b < c →
    (↑(a*b*c) : ℝ) ≤ Real.log X ^ 18 → ∀ (g0 : ℕ) (S : Finset ℕ),
    (∀ g ∈ S, a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧ g ≡ g0 [MOD a*b*c] ∧
      (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime) →
    (S.card : ℝ) * (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ)) ≤ C / (↑(a*b*c) : ℝ)^(7/6:ℝ) := by
  obtain ⟨_, M, _, hM, hMe⟩ := OMALib.Mertens.mertens3
  obtain ⟨K, hK, hW⟩ := wt_le
  have hC : 1 ≤ 3 + 4 * K * (1152 * M)^3 := by
    have : 0 ≤ 4 * K * (1152 * M)^3 := by positivity
    linarith
  refine ⟨3 + 4 * K * (1152 * M)^3, hC, ?_⟩
  have ht := root_tendsto 3 (by norm_num)
  have hty := (root_tendsto 96 (by norm_num)).comp ht
  filter_upwards [hty.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    hty.eventually (small_pow_log ((1152:ℝ)^18) 18)]
    with X hy4 hlog hsm a b c ha hab hbc hdL g0 S hS
  change 1 ≤ Real.log (X:ℝ) at hlog
  change 4 ≤ Nat.nthRoot 96 (Nat.nthRoot 3 X) at hy4
  change (1152:ℝ)^18 * Real.log ((Nat.nthRoot 96 (Nat.nthRoot 3 X) : ℕ):ℝ) ^ 18 ≤
    ((Nat.nthRoot 96 (Nat.nthRoot 3 X) : ℕ):ℝ) at hsm
  have hyx : ((Nat.nthRoot 96 (Nat.nthRoot 3 X) : ℕ):ℝ) ^ 96 ≤ Nat.nthRoot 3 X := by
    exact_mod_cast (Nat.pow_nthRoot_le (.inl (by norm_num)) :
      Nat.nthRoot 96 (Nat.nthRoot 3 X) ^ 96 ≤ Nat.nthRoot 3 X)
  have hx2 : 2 ≤ Nat.nthRoot 3 X := by
    have := Nat.le_self_pow (n := 96) (by norm_num) (Nat.nthRoot 96 (Nat.nthRoot 3 X))
    have := (Nat.pow_nthRoot_le (.inl (by norm_num)) :
      Nat.nthRoot 96 (Nat.nthRoot 3 X) ^ 96 ≤ Nat.nthRoot 3 X)
    omega
  have hLy' : Real.log X ≤ 1152 * Real.log (Nat.nthRoot 96 (Nat.nthRoot 3 X)) := by
    have h1 := log_root_le 3 X (by norm_num) hx2
    have h2 := log_root_le 96 (Nat.nthRoot 3 X) (by norm_num) (by omega)
    push_cast at h1 h2
    linarith
  have hxX : ((Nat.nthRoot 3 X : ℕ):ℝ)^3 ≤ X := by
    exact_mod_cast (Nat.pow_nthRoot_le (.inl (by norm_num)) : Nat.nthRoot 3 X ^ 3 ≤ X)
  generalize Nat.nthRoot 96 (Nat.nthRoot 3 X) = y at *
  generalize Nat.nthRoot 3 X = x at *
  have hL0 : 0 ≤ Real.log X := by linarith
  have hd : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  have hd1 : (1:ℝ) ≤ ↑(a*b*c) := by exact_mod_cast hd
  have hx2' : (2:ℝ) ≤ x := by exact_mod_cast hx2
  have hy' : (4:ℝ) ≤ y := by exact_mod_cast hy4
  have hX0 : (0:ℝ) < X := lt_of_lt_of_le (by positivity) hxX
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (X:ℝ)^(1/3:ℝ) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (↑(a*b*c) : ℝ)^(1/6:ℝ) := ⟨_, rfl⟩
  have hR3 : R^3 = X := by
    rw [hRdef]; simpa using root_pow (X:ℝ) hX0.le 3 (by norm_num)
  have hs6 : s^6 = ↑(a*b*c) := by
    rw [hsdef]; simpa using root_pow (↑(a*b*c) : ℝ) (by positivity) 6 (by norm_num)
  have hR0 : 0 < R := by rw [hRdef]; positivity
  have hs1 : 1 ≤ s := by rw [hsdef]; exact Real.one_le_rpow hd1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hs7 : (↑(a*b*c) : ℝ)^(7/6:ℝ) = s^7 := by
    rw [hsdef, ← Real.rpow_mul_natCast (by positivity)]; norm_num
  rw [← hRdef, hs7]
  apply final_form hR0 hs0
  rcases S.eq_empty_or_nonempty with rfl | ⟨g1, hg1⟩
  · rw [card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact mul_nonneg (by linarith) hR0.le
  have hxR : (x:ℝ) ≤ R := le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hR0.le (by rwa [hR3])
  have hylog0 := Real.log_pos (show (1:ℝ) < y by linarith)
  have hL18 : Real.log X ^ 18 ≤ y := by
    refine le_trans ?_ hsm
    rw [← mul_pow]
    exact pow_le_pow_left₀ hL0 hLy' 18
  have hLy : Real.log X ≤ y := (le_self_pow₀ hlog (by norm_num)).trans hL18
  have hdy : (↑(a*b*c) : ℝ) ≤ y := hdL.trans hL18
  have hsy : s^7 ≤ (y:ℝ)^2 := by
    calc s^7 ≤ s^12 := pow_le_pow_right₀ hs1 (by norm_num)
      _ = (s^6)^2 := by ring
      _ ≤ _ := by rw [hs6]; exact pow_le_pow_left₀ (by positivity) hdy 2
  have hE := err3 hy' hL0 hLy (by positivity) hsy (hyx.trans hxR)
  let m := ∏ p ∈ y.primesLE, (1 - 1 / (p:ℝ))
  have hm : 0 ≤ m := (prod_pos fun p hp => inv_pos' (Nat.prime_of_mem_primesLE hp)).le
  have hm' : Real.log X * m ≤ 1152 * M := by
    have mb := (hMe y (by linarith)).2
    rw [Nat.floor_natCast] at mb
    change m ≤ _ at mb
    apply (mul_le_mul_of_nonneg_right hLy' hm).trans
    rw [mul_assoc, mul_comm (Real.log y)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hylog0).mp mb) (by positivity)
  have hWK : wt (dsc a b c) ≤ K * s := by
    apply hW _ _ (dsc_pos ha hab hbc).ne' hs0.le
    have : ((dsc a b c : ℕ) : ℝ) ≤ 6 * (↑(a*b*c) : ℝ)^4 := by exact_mod_cast dsc_le ha hab hbc
    rw [← hs6] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hcnt := count3 (g0 := g0) (X := X) ha hab hbc hy4 S (fun g hg => (hS g hg).2)
  have hN1 : 1 ≤ Nat.nthRoot 3 (X / (a*b*c)) / (a*b*c) :=
    le_trans ((Nat.one_le_div_iff hd).mpr (hS g1 hg1).1.le) (idx_le hd (hS g1 hg1).2.1)
  have hNR : (((Nat.nthRoot 3 (X / (a*b*c)) / (a*b*c) : ℕ) : ℝ) * s^8)^3 ≤ R^3 := by
    have : ((Nat.nthRoot 3 (X / (a*b*c)) / (a*b*c) : ℕ) : ℝ)^3 * (↑(a*b*c) : ℝ)^4 ≤ X := by
      exact_mod_cast idx_bound (a*b*c) X hd
    rw [← hs6] at this
    rw [hR3]
    calc _ = ((Nat.nthRoot 3 (X / (a*b*c)) / (a*b*c) : ℕ) : ℝ)^3 * (s^6)^4 := by ring
      _ ≤ _ := this
  exact combine hL0 (by exact_mod_cast hN1) (zero_le_one.trans (one_le_wt _)) hm hs0.le hK hR0.le
    hcnt hE hWK hNR hm'

end
end A087788Sieve

lemma A087788Sieve.wrap {X a b c : ℕ} {C : ℝ}
    (c1 : a.Coprime b) (c2 : a.Coprime c) (c3 : b.Coprime c)
    (hX : ∀ (g0 : ℕ) (S : Finset ℕ),
    (∀ g ∈ S, a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧ g ≡ g0 [MOD a*b*c] ∧
      (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime) →
    (S.card : ℝ) * (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ)) ≤ C / (↑(a*b*c) : ℝ)^(7/6:ℝ))
    (inst : DecidablePred fun g => a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧
        a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b) ∧
        (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime) :
    (↑(@Finset.filter ℕ (fun g => a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧
        a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b) ∧
        (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime) inst (Finset.Icc 1 X)).card : ℝ) *
      (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ)) ≤ C / (↑(a*b*c) : ℝ)^(7/6:ℝ) := by
  refine hX (sInf {g : ℕ | a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧
    c ∣ g*(a*b)+(a+b)}) _ ?_
  intro g hg
  obtain ⟨_, h1, h2, k1, k2, k3, p1, p2, p3⟩ := Finset.mem_filter.mp hg
  exact ⟨h1, h2, OMA.R_oeis_a087788_R1.same_residue c1 c2 c3 ⟨k1, k2, k3⟩
    (Nat.sInf_mem (s := {g : ℕ | a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧
      c ∣ g*(a*b)+(a+b)}) ⟨g, k1, k2, k3⟩), p1, p2, p3⟩

theorem OMA.solution : OMA.R_oeis_a087788_R1.H2 := by
  obtain ⟨C, hC, h⟩ := A087788Sieve.core
  exact ⟨C, hC, h.mono fun X hX a b c ha hab hbc c1 c2 c3 hd =>
    A087788Sieve.wrap c1 c2 c3 (hX a b c ha hab hbc hd) _⟩
