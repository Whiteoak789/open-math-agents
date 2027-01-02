import OMAReductions.R_oeis_a074386_R1
import Mathlib

-- Step oeis-a074386.R1.H1: hypothesis H1 of reduction oeis-a074386.R1
-- Credit: @sebastianbachmaier
-- H1 := ∀ q a r : ℕ, q.Prime → 1 ≤ a → r.Prime → ArithmeticFunction.sigma 1 (q ^ a) = r ^ 2 →     q ^ a = 3 ∨ q ^ a = 81

/-- The solution (2x-1, 2) of the Pell equation u^2 - x(x-1) v^2 = 1. -/
def ljA (x : ℤ) : Pell.Solution₁ (x * (x - 1)) :=
  Pell.Solution₁.mk (2 * x - 1) 2 (by ring)

/-- The first component of the `n`-th positive solution of x X^2 - (x-1) Y^2 = 1. -/
def ljT (x : ℤ) (n : ℕ) : ℤ := (ljA x ^ n).x + (x - 1) * (ljA x ^ n).y

/-- The cofactor of the odd powers of a solution, as a function of E = x X^2. -/
def ljS (E : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 4 * E - 3
  | i + 2 => (4 * E - 2) * ljS E (i + 1) - ljS E i

theorem ljA_isFund (x : ℤ) (hx : 2 ≤ x) : Pell.IsFundamental (ljA x) := by
  refine ⟨show 1 < 2 * x - 1 by omega, show (0 : ℤ) < 2 by omega, ?_⟩
  intro b hb
  show 2 * x - 1 ≤ b.x
  have h := b.prop
  by_cases hy : b.y ^ 2 = 1
  · rw [hy] at h
    have : x - 1 < b.x := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
    have : b.x < x := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
    omega
  · have := Pell.Solution₁.y_ne_zero_of_one_lt_x hb
    have := sq_ne_one_iff.1 hy
    have : 4 ≤ b.y ^ 2 := by
      rcases show 2 ≤ b.y ∨ b.y ≤ -2 by omega with h | h <;> nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by omega) (by
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ x * (x - 1) by nlinarith)])

theorem lj_param (x X Y : ℤ) (hx : 2 ≤ x) (hX : 0 < X) (hY : 0 < Y)
    (h : x * X ^ 2 - (x - 1) * Y ^ 2 = 1) : ∃ n, ljT x n = X := by
  have h1 : (x - 1) * Y < x * X := lt_of_pow_lt_pow_left₀ 2 (by nlinarith) (by
    rw [show (x * X) ^ 2 = x + x * (x - 1) * Y ^ 2 by linear_combination x * h]
    nlinarith [mul_nonneg (show 0 ≤ x - 1 by omega) (sq_nonneg Y)])
  have h2 : X ≤ Y := by
    by_contra! hc
    have := pow_lt_pow_left₀ hc hY.le two_ne_zero
    nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt this) (show 0 ≤ x - 1 by omega)]
  obtain ⟨n, hn⟩ := (ljA_isFund x hx).eq_pow_of_nonneg
    (a := .mk (x * X - (x - 1) * Y) (Y - X) (by linear_combination h))
    (show 0 < x * X - (x - 1) * Y by omega) (show 0 ≤ Y - X by omega)
  exact ⟨n, by simp [ljT, ← hn]; ring⟩

theorem lj_rec (x : ℤ) (k n : ℕ) :
    ljT x (k + n + n) = 2 * (ljA x ^ n).x * ljT x (k + n) - ljT x k := by
  simp only [ljT, pow_add, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  linear_combination -((ljA x ^ k).x + (x - 1) * (ljA x ^ k).y) * (ljA x ^ n).prop

theorem lj_odd (x : ℤ) (j : ℕ) : (ljA x ^ (2 * j + 1)).x = 2 * x * ljT x j ^ 2 - 1 := by
  rw [pow_succ, two_mul, pow_add, ljT]
  generalize ljA x ^ j = v
  simp only [ljA, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk]
  linear_combination -v.prop

theorem lj_step (x : ℤ) (j : ℕ) : ∀ i, ljT x (j + (2 * j + 1) * i) = ljT x j * ljS (x * ljT x j ^ 2) i
  | 0 => by simp [ljS]
  | 1 => by
    rw [show j + (2 * j + 1) * 1 = j + j + j + 1 by ring]
    simp only [ljS, ljT, pow_add, pow_one]
    generalize ljA x ^ j = v
    simp only [ljA, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, Pell.Solution₁.x_mk, Pell.Solution₁.y_mk]
    linear_combination -3 * (v.x + (x - 1) * v.y) * v.prop
  | i + 2 => by
    rw [show j + (2 * j + 1) * (i + 2) = j + (2 * j + 1) * i + (2 * j + 1) + (2 * j + 1) by ring,
      lj_rec, show j + (2 * j + 1) * i + (2 * j + 1) = j + (2 * j + 1) * (i + 1) by ring, lj_odd,
      lj_step x j i, lj_step x j (i + 1), ljS]
    ring

theorem lj_mod (q : ℕ) : ∀ n, (ljT q n : ZMod q) = (-1) ^ n * (2 * n + 1)
  | 0 => by simp [ljT]
  | 1 => by
    simp [ljT, ljA]
  | n + 2 => by
    rw [show n + 2 = n + 1 + 1 from rfl, lj_rec]
    simp [ljA, lj_mod q n, lj_mod q (n + 1)]
    ring

theorem lj_dvd (E : ℤ) : ∀ i : ℕ,
    E ^ 2 ∣ 3 * ljS E i - (-1) ^ i * ((2 * i + 1) * (3 - 2 * E * (i * (i + 1))))
  | 0 => by simp [ljS]
  | 1 => ⟨0, by
    simp [ljS]
    ring⟩
  | i + 2 => by
    obtain ⟨a, ha⟩ := lj_dvd E i
    obtain ⟨b, hb⟩ := lj_dvd E (i + 1)
    refine ⟨(4 * E - 2) * b - a + (-1) ^ i * 8 * ((2 * i + 3) * (i + 1) * (i + 2)), ?_⟩
    rw [ljS]
    push_cast [pow_succ] at hb ⊢
    linear_combination (4 * E - 2) * hb - ha

theorem lj_grow (E : ℤ) (hE : 2 ≤ E) (i : ℕ) :
    3 * i + 1 ≤ ljS E i ∧ ljS E i + 3 ≤ ljS E (i + 1) := by
  induction i with
  | zero =>
    simp [ljS]
    omega
  | succ i ih =>
    refine ⟨by omega, ?_⟩
    rw [ljS]
    nlinarith [mul_le_mul_of_nonneg_right hE (show 0 ≤ ljS E (i + 1) by omega)]

theorem lj_end3 (m : ℕ) (X : ℤ) (hX : 0 < X) (h : (3 : ℤ) ^ m = 3 * X * (4 * X ^ 2 - 1)) : m = 2 := by
  have key (n : ℤ) (hn : 1 < n) (hd : n ∣ 3 ^ m) : 3 ∣ n := by
    by_contra h3
    have hu := (Int.prime_three.coprime_iff_not_dvd.2 h3).symm.pow_right.isUnit_of_dvd hd
    rcases Int.isUnit_iff.1 hu with e | e <;> omega
  obtain rfl : X = 1 := by
    by_contra
    have := key (2 * X - 1) (by omega) ⟨3 * X * (2 * X + 1), by rw [h]; ring⟩
    have := key (2 * X + 1) (by omega) ⟨3 * X * (2 * X - 1), by rw [h]; ring⟩
    omega
  exact Int.pow_right_injective (by decide) (h.trans (by norm_num : _ = (3 : ℤ) ^ 2))

theorem lj_odd_case {q t r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h : ∑ i ∈ Finset.range (2 * t + 1 + 1), q ^ i = r ^ 2) : q ^ (2 * t + 1) = 3 := by
  rw [show 2 * t + 1 + 1 = t + 1 + (t + 1) by ring, Finset.sum_range_add] at h
  simp only [pow_add q (t + 1), ← Finset.mul_sum, ← one_add_mul] at h
  have h1 : ∑ i ∈ Finset.range (t + 1), q ^ i = 1 := by
    by_contra h1
    have := (hr.mul_eq_prime_sq_iff (by simp [hq.ne_zero]) h1).1 h
    have := Nat.geomSum_lt hq.two_le (s := Finset.range (t + 1)) fun _ => Finset.mem_range.1
    omega
  rw [h1, mul_one] at h
  obtain rfl : t = 0 :=
    Nat.le_zero.1 ((by simpa [Finset.sum_range_succ', hq.ne_zero] using h1 : ∀ i, t ≤ i) 0)
  rw [zero_add, pow_one] at h
  have e : q = (r + 1) * (r - 1) := by
    rw [← Nat.sq_sub_sq, one_pow]
    omega
  rw [e, Nat.prime_mul_iff] at hq
  have := hr.two_le
  obtain rfl : r = 2 := by rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  simp [e]

theorem lj_even_case {q m r : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (h : ∑ i ∈ Finset.range (2 * m + 1), q ^ i = r ^ 2) : q = 3 ∧ m = 2 := by
  have hq2 := hq.two_le
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by simp [h0, Finset.sum_range_succ'] at h
  have g := geom_sum_mul (q : ℤ) (2 * m + 1)
  rw [show ∑ i ∈ Finset.range (2 * m + 1), (q : ℤ) ^ i = (r : ℤ) ^ 2 by exact_mod_cast h] at g
  obtain ⟨n, hn⟩ := lj_param q (q ^ m) r (by omega) (by positivity) (by omega)
    (by linear_combination (-1 : ℤ) * g)
  have h2 : q ∣ 2 * n + 1 := by
    have h0 := congrArg ((-1) ^ n * ·) (lj_mod q n)
    simp [hn, ← mul_assoc, ← mul_pow, show m ≠ 0 by omega] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast h0.symm)
  obtain ⟨c, hc⟩ := h2
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := Nat.odd_mul.1 (hc ▸ odd_two_mul_add_one n)
  have e : 2 * n + 1 = 2 * (j + (2 * j + 1) * i) + 1 := by
    rw [hc, hi, hj]
    ring
  have key := lj_step q j i
  rw [← show n = j + (2 * j + 1) * i by omega, hn] at key
  set X := ljT q j
  have hqm : (0 : ℤ) < q ^ m := by positivity
  have hE : 2 ≤ (q : ℤ) * X ^ 2 := by
    have : X ≠ 0 := fun h0 => hqm.ne' (by rw [key, h0, zero_mul])
    have := sq_pos_of_ne_zero this
    nlinarith
  have hg := (lj_grow _ hE i).1
  have hX : 0 < X := pos_of_mul_pos_left (key ▸ hqm) (by omega)
  rcases Nat.lt_or_ge q 5 with h5 | h5
  · obtain rfl : i = 1 := by omega
    obtain rfl : q = 3 := by omega
    refine ⟨rfl, lj_end3 m X hX ?_⟩
    simp [ljS] at key
    linear_combination key
  · exfalso
    have h1 : (q : ℤ) ^ 2 ∣ 3 * (ljS (q * X ^ 2) i - (-1) ^ i * q) := by
      have := (pow_dvd_pow_of_dvd (dvd_mul_right (q : ℤ) (X ^ 2)) 2).trans (lj_dvd _ i)
      rw [show (2 : ℤ) * i + 1 = q by exact_mod_cast hi.symm] at this
      refine (this.sub (dvd_mul_right _ ((-1) ^ i * 2 * X ^ 2 * (i * (i + 1))))).trans (dvd_of_eq ?_)
      ring
    have h3 : IsCoprime ((q : ℤ) ^ 2) 3 := by
      have := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq Nat.prime_three).2 (by omega))
      exact (by exact_mod_cast this : IsCoprime (q : ℤ) 3).pow_left
    obtain ⟨d, hd⟩ := h3.dvd_of_dvd_mul_left h1
    have hu : IsUnit ((-1 : ℤ) ^ i + q * d) :=
      ((isCoprime_one_left.neg_left.pow_left.add_mul_left_left d).pow_right).isUnit_of_dvd
        (show _ ∣ (q : ℤ) ^ m from ⟨X * q, by linear_combination key + X * hd⟩)
    have hs : ljS (q * X ^ 2) i = q * ((-1) ^ i + q * d) := by linear_combination hd
    rcases Int.isUnit_iff.1 hu with e1 | e1 <;> rw [e1] at hs <;> omega

theorem OMA.solution : OMA.R_oeis_a074386_R1.H1 := by
  intro q a r hq ha hr h
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq] at h
  rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
  · obtain ⟨rfl, rfl⟩ := lj_even_case hq (by omega : 1 ≤ m) h
    right
    norm_num
  · exact .inl (lj_odd_case hq hr h)
