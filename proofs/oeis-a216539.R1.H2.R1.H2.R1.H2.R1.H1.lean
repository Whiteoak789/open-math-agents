import OMAReductions.R_oeis_a216539_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a216539.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- For every prime p with 65836 < p ≤ 131672 a kernel search finds a prime q with 2 < q ≤ sqrt p
-- such that (p+q)/2 is prime, or else primes p-6t and p-12t. Conjecture from https://oeis.org/A216539.

namespace OMA.P_oeis_a216539_R1_H2_R1_H2_R1_H2_R1_H1

/-- Sound primality test for `n < (400 + 1) ^ 2`, using coprimality with factorials. -/
def gtest (k n : ℕ) : Bool := Nat.blt n ((k + 1) ^ 2) && Nat.beq (Nat.gcd n k.factorial) 1

theorem gtest_sound {k n : ℕ} (h1 : 1 < n) (h : gtest k n = true) : n.Prime := by
  simp only [gtest, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (by omega) hn
  have hc : k < n.minFac := (Nat.coprime_factorial_iff (by omega)).mp h.2
  have : (k + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hc 2
  omega

def isp (n : ℕ) : Bool := Nat.blt 1 n && (gtest 1 n || gtest 3 n || gtest 15 n || gtest 400 n || gtest 400 n)

theorem isp_sound {n : ℕ} (h : isp n = true) : n.Prime := by
  simp only [isp, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with (((h | h) | h) | h) | h <;> exact gtest_sound h1 h

/-- Over-approximation of primality. -/
def mayp (n : ℕ) : Bool := Nat.ble n 400 || Nat.beq (Nat.gcd n (Nat.factorial 400)) 1

theorem mayp_of_prime {n : ℕ} (h : n.Prime) : mayp n = true := by
  simp only [mayp, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq]
  by_cases hk : n ≤ 400
  · exact Or.inl hk
  · exact Or.inr (h.coprime_factorial_of_lt (by omega))

def cntR (f : ℕ → Bool) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cntR f a m + if f (a + m) = true then 1 else 0

def allR (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => f (a + m) && allR f a m

theorem allR_sound {f : ℕ → Bool} {a : ℕ} : ∀ {m : ℕ}, allR f a m = true →
    ∀ x, a ≤ x → x < a + m → f x = true
  | 0, _, x, h1, h2 => by omega
  | m + 1, h, x, h1, h2 => by
    simp only [allR, Bool.and_eq_true] at h
    by_cases hx : x = a + m
    · exact hx ▸ h.1
    · exact allR_sound h.2 x h1 (by omega)

theorem cnt_lo {f : ℕ → Bool} (hf : ∀ x, f x = true → x.Prime) (a : ℕ) : ∀ m,
    Nat.count Nat.Prime a + cntR f a m ≤ Nat.count Nat.Prime (a + m)
  | 0 => by simp [cntR]
  | m + 1 => by
    have ih := cnt_lo hf a m
    rw [← Nat.add_assoc, Nat.count_succ, cntR]
    by_cases h : f (a + m) = true
    · simp only [h, hf _ h, if_true]; omega
    · simp only [h]; simp; omega

theorem cnt_hi {f : ℕ → Bool} (hf : ∀ x, x.Prime → f x = true) (a : ℕ) : ∀ m,
    Nat.count Nat.Prime (a + m) ≤ Nat.count Nat.Prime a + cntR f a m
  | 0 => by simp [cntR]
  | m + 1 => by
    have ih := cnt_hi hf a m
    rw [← Nat.add_assoc, Nat.count_succ, cntR]
    by_cases h : (a + m).Prime
    · simp only [h, hf _ h, if_true]; omega
    · simp only [h, if_false]; omega

theorem lo_step {a m c d e : ℕ} (h : c ≤ Nat.count Nat.Prime a)
    (h2 : cntR isp a m = d) (h3 : a + m = e) : c + d ≤ Nat.count Nat.Prime e := by
  subst h3
  have := cnt_lo (f := isp) (fun _ h => isp_sound h) a m
  omega

theorem hi_step {a m c d e : ℕ} (h : Nat.count Nat.Prime a ≤ c)
    (h2 : cntR mayp a m = d) (h3 : a + m = e) : Nat.count Nat.Prime e ≤ c + d := by
  subst h3
  have := cnt_hi (f := mayp) (fun _ h => mayp_of_prime h) a m
  omega

def cands : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

def wit (p q : ℕ) : Bool := Nat.blt 2 q && Nat.ble (q * q) p && isp q && isp ((p + q) / 2)

def ts : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 24, 25, 26, 28, 30, 35, 38, 40, 43, 50, 61, 66, 67]

def wit2 (p t : ℕ) : Bool :=
  Nat.blt 0 t && Nat.ble p (400 * 400) && Nat.blt 400 (p - 12 * t) && isp (p - 6 * t) &&
    isp (p - 12 * t)

def rowOK (p : ℕ) : Bool := !mayp p || cands.any (wit p) || ts.any (wit2 p)

theorem nodiv {m l : ℕ} (hm : m.Prime) (hl : l.Prime) (hs : l < m) : ¬ l ∣ m := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hl hm).mp hd
  omega

theorem row_sound {p : ℕ} (hp : p.Prime) (h : rowOK p = true)
    (hn : ¬ ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ p.sqrt ∧ ((p+q)/2).Prime) :
    ∃ t : ℕ, 0 < t ∧ p.sqrt < p-12*t ∧ ∀ ell : ℕ, ell.Prime → ell ≤ p.sqrt →
      ¬ ell ∣ (p-6*t)*(p-12*t) := by
  simp only [rowOK, mayp_of_prime hp, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [List.any_eq_true, wit, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨q, -, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact absurd ⟨q, isp_sound h3, h1, Nat.le_sqrt.mpr h2, isp_sound h4⟩ hn
  · simp only [List.any_eq_true, wit2, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨t, -, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    have hsq : p.sqrt ≤ 400 := Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega))
    refine ⟨t, h0, by omega, fun l hl hle hd => ?_⟩
    rcases (Nat.Prime.dvd_mul hl).mp hd with hd | hd
    · exact nodiv (isp_sound h3) hl (by omega) hd
    · exact nodiv (isp_sound h4) hl (by omega) hd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk0 : ∀ x, 65837 ≤ x → x < 67837 → rowOK x = true :=
  allR_sound (a := 65837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk1 : ∀ x, 67837 ≤ x → x < 69837 → rowOK x = true :=
  allR_sound (a := 67837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk2 : ∀ x, 69837 ≤ x → x < 71837 → rowOK x = true :=
  allR_sound (a := 69837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk3 : ∀ x, 71837 ≤ x → x < 73837 → rowOK x = true :=
  allR_sound (a := 71837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk4 : ∀ x, 73837 ≤ x → x < 75837 → rowOK x = true :=
  allR_sound (a := 73837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk5 : ∀ x, 75837 ≤ x → x < 77837 → rowOK x = true :=
  allR_sound (a := 75837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk6 : ∀ x, 77837 ≤ x → x < 79837 → rowOK x = true :=
  allR_sound (a := 77837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk7 : ∀ x, 79837 ≤ x → x < 81837 → rowOK x = true :=
  allR_sound (a := 79837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk8 : ∀ x, 81837 ≤ x → x < 83837 → rowOK x = true :=
  allR_sound (a := 81837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk9 : ∀ x, 83837 ≤ x → x < 85837 → rowOK x = true :=
  allR_sound (a := 83837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk10 : ∀ x, 85837 ≤ x → x < 87837 → rowOK x = true :=
  allR_sound (a := 85837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk11 : ∀ x, 87837 ≤ x → x < 89837 → rowOK x = true :=
  allR_sound (a := 87837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk12 : ∀ x, 89837 ≤ x → x < 91837 → rowOK x = true :=
  allR_sound (a := 89837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk13 : ∀ x, 91837 ≤ x → x < 93837 → rowOK x = true :=
  allR_sound (a := 91837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk14 : ∀ x, 93837 ≤ x → x < 95837 → rowOK x = true :=
  allR_sound (a := 93837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk15 : ∀ x, 95837 ≤ x → x < 97837 → rowOK x = true :=
  allR_sound (a := 95837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk16 : ∀ x, 97837 ≤ x → x < 99837 → rowOK x = true :=
  allR_sound (a := 97837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk17 : ∀ x, 99837 ≤ x → x < 101837 → rowOK x = true :=
  allR_sound (a := 99837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk18 : ∀ x, 101837 ≤ x → x < 103837 → rowOK x = true :=
  allR_sound (a := 101837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk19 : ∀ x, 103837 ≤ x → x < 105837 → rowOK x = true :=
  allR_sound (a := 103837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk20 : ∀ x, 105837 ≤ x → x < 107837 → rowOK x = true :=
  allR_sound (a := 105837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk21 : ∀ x, 107837 ≤ x → x < 109837 → rowOK x = true :=
  allR_sound (a := 107837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk22 : ∀ x, 109837 ≤ x → x < 111837 → rowOK x = true :=
  allR_sound (a := 109837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk23 : ∀ x, 111837 ≤ x → x < 113837 → rowOK x = true :=
  allR_sound (a := 111837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk24 : ∀ x, 113837 ≤ x → x < 115837 → rowOK x = true :=
  allR_sound (a := 113837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk25 : ∀ x, 115837 ≤ x → x < 117837 → rowOK x = true :=
  allR_sound (a := 115837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk26 : ∀ x, 117837 ≤ x → x < 119837 → rowOK x = true :=
  allR_sound (a := 117837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk27 : ∀ x, 119837 ≤ x → x < 121837 → rowOK x = true :=
  allR_sound (a := 119837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk28 : ∀ x, 121837 ≤ x → x < 123837 → rowOK x = true :=
  allR_sound (a := 121837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk29 : ∀ x, 123837 ≤ x → x < 125837 → rowOK x = true :=
  allR_sound (a := 123837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk30 : ∀ x, 125837 ≤ x → x < 127837 → rowOK x = true :=
  allR_sound (a := 125837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk31 : ∀ x, 127837 ≤ x → x < 129837 → rowOK x = true :=
  allR_sound (a := 127837) (m := 2000) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem blk32 : ∀ x, 129837 ≤ x → x < 131673 → rowOK x = true :=
  allR_sound (a := 129837) (m := 1836) (by decide +kernel)

theorem blk (x : ℕ) (h1 : 65837 ≤ x) (h2 : x < 131673) : rowOK x = true := by
  by_cases g0 : x < 67837
  · exact blk0 x (by omega) g0
  by_cases g1 : x < 69837
  · exact blk1 x (by omega) g1
  by_cases g2 : x < 71837
  · exact blk2 x (by omega) g2
  by_cases g3 : x < 73837
  · exact blk3 x (by omega) g3
  by_cases g4 : x < 75837
  · exact blk4 x (by omega) g4
  by_cases g5 : x < 77837
  · exact blk5 x (by omega) g5
  by_cases g6 : x < 79837
  · exact blk6 x (by omega) g6
  by_cases g7 : x < 81837
  · exact blk7 x (by omega) g7
  by_cases g8 : x < 83837
  · exact blk8 x (by omega) g8
  by_cases g9 : x < 85837
  · exact blk9 x (by omega) g9
  by_cases g10 : x < 87837
  · exact blk10 x (by omega) g10
  by_cases g11 : x < 89837
  · exact blk11 x (by omega) g11
  by_cases g12 : x < 91837
  · exact blk12 x (by omega) g12
  by_cases g13 : x < 93837
  · exact blk13 x (by omega) g13
  by_cases g14 : x < 95837
  · exact blk14 x (by omega) g14
  by_cases g15 : x < 97837
  · exact blk15 x (by omega) g15
  by_cases g16 : x < 99837
  · exact blk16 x (by omega) g16
  by_cases g17 : x < 101837
  · exact blk17 x (by omega) g17
  by_cases g18 : x < 103837
  · exact blk18 x (by omega) g18
  by_cases g19 : x < 105837
  · exact blk19 x (by omega) g19
  by_cases g20 : x < 107837
  · exact blk20 x (by omega) g20
  by_cases g21 : x < 109837
  · exact blk21 x (by omega) g21
  by_cases g22 : x < 111837
  · exact blk22 x (by omega) g22
  by_cases g23 : x < 113837
  · exact blk23 x (by omega) g23
  by_cases g24 : x < 115837
  · exact blk24 x (by omega) g24
  by_cases g25 : x < 117837
  · exact blk25 x (by omega) g25
  by_cases g26 : x < 119837
  · exact blk26 x (by omega) g26
  by_cases g27 : x < 121837
  · exact blk27 x (by omega) g27
  by_cases g28 : x < 123837
  · exact blk28 x (by omega) g28
  by_cases g29 : x < 125837
  · exact blk29 x (by omega) g29
  by_cases g30 : x < 127837
  · exact blk30 x (by omega) g30
  by_cases g31 : x < 129837
  · exact blk31 x (by omega) g31
  exact blk32 x (by omega) h2


end OMA.P_oeis_a216539_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a216539_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a216539_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 hp hn
  exact row_sound hp (blk p (by omega) (by omega)) hn
