import OMAReductions.R_oeis_a249669_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a249669_R2_H1_R1_H2_R1_H1

open OMA.S_oeis_a249669

lemma pow_mul_sub_le (p g r : ℕ) (h : r * g ≤ p) :
    (p + g) ^ r * (p - r * g) ≤ p ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : r * g ≤ p := le_trans (Nat.mul_le_mul_right g (Nat.le_succ r)) h
    have hstep : (p + g) * (p - (r + 1) * g) ≤ p * (p - r * g) := by
      zify [h, hr]
      have hdiff : ((p : ℤ) * (p - r * g)) - ((p + g) * (p - (r + 1) * g)) = (r + 1) * g * g := by ring
      have hpos : (0 : ℤ) ≤ (r + 1) * g * g := by positivity
      linarith
    calc (p + g) ^ (r + 1) * (p - (r + 1) * g)
        = (p + g) ^ r * ((p + g) * (p - (r + 1) * g)) := by ring
      _ ≤ (p + g) ^ r * (p * (p - r * g)) := Nat.mul_le_mul_left _ hstep
      _ = p * ((p + g) ^ r * (p - r * g)) := by ring
      _ ≤ p * p ^ (r + 1) := Nat.mul_le_mul_left _ (ih hr)
      _ = p ^ (r + 2) := by ring

lemma pow_bound_of_gap (p q g n r k : ℕ) (hp : 0 < p) (hq : q ≤ p + g)
    (hn : n ≤ r * (k + 1)) (hrg : r * g ≤ p) (hpk : p ^ k ≤ (p - r * g) ^ (k + 1)) :
    q ^ n ≤ p ^ (n + 1) := by
  have h1 : ((p + g) ^ r * (p - r * g)) ^ (k + 1) ≤ (p ^ (r + 1)) ^ (k + 1) :=
    Nat.pow_le_pow_left (pow_mul_sub_le p g r hrg) (k + 1)
  have h2 : (p + g) ^ (r * (k + 1)) * p ^ k ≤ p ^ (r * (k + 1) + 1) * p ^ k := by
    calc (p + g) ^ (r * (k + 1)) * p ^ k
        ≤ (p + g) ^ (r * (k + 1)) * (p - r * g) ^ (k + 1) := Nat.mul_le_mul_left _ hpk
      _ = ((p + g) ^ r * (p - r * g)) ^ (k + 1) := by ring
      _ ≤ (p ^ (r + 1)) ^ (k + 1) := h1
      _ = p ^ (r * (k + 1) + 1) * p ^ k := by ring
  have h3 : (p + g) ^ (r * (k + 1)) ≤ p ^ (r * (k + 1) + 1) :=
    Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos hp)
  set d := r * (k + 1) - n
  have hnd : n + d = r * (k + 1) := Nat.add_sub_of_le hn
  have h4 : (p + g) ^ n * p ^ d ≤ p ^ (n + 1) * p ^ d := by
    calc (p + g) ^ n * p ^ d
        ≤ (p + g) ^ n * (p + g) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right p g) d)
      _ = (p + g) ^ (n + d) := by rw [← pow_add]
      _ = (p + g) ^ (r * (k + 1)) := by rw [hnd]
      _ ≤ p ^ (r * (k + 1) + 1) := h3
      _ = p ^ (n + d + 1) := by rw [hnd]
      _ = p ^ (n + 1) * p ^ d := by ring
  exact le_trans (Nat.pow_le_pow_left hq n) (Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos hp))

lemma le_floor_rpow_of_pow_le (p q n : ℕ) (hn : 0 < n) (hpow : q ^ n ≤ p ^ (n + 1)) :
    q ≤ ⌊(p : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊ := by
  rw [Nat.le_floor_iff (by positivity)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h_eq : ((p : ℝ) ^ (1 + 1 / (n : ℝ))) ^ n = (p : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    have hexp : (1 + 1 / (n : ℝ)) * (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast]
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
  rw [h_eq]
  exact_mod_cast hpow

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

def isRough (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun d => decide (n ≤ d) || decide (n % d ≠ 0))

lemma isRough_iff_prime {n : ℕ} (hn : n < 5041) :
    isRough n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isRough, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, ne_eq, decide_not, Bool.not_eq_true'] at h
    rcases h with ⟨h2, hall⟩
    by_contra hnp
    have hmin : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have h71 : n.minFac ≤ 71 := by nlinarith
    have hmem : n.minFac ∈ smallPrimes :=
      (by decide : ∀ d ≤ 71, Nat.Prime d → d ∈ smallPrimes) _ h71 hmin
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hle_n : n.minFac ≤ n := Nat.minFac_le (by omega)
    have hne : n.minFac ≠ n := fun h => hnp (h ▸ hmin)
    rcases hall _ hmem with hle | hmod
    · omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (by simpa using hmod)
  · intro hp
    simp only [isRough, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, ne_eq, decide_not, Bool.not_eq_true']
    refine ⟨hp.two_le, fun d hd => ?_⟩
    have hd1 : 1 < d := (by decide : ∀ d ∈ smallPrimes, 1 < d) d hd
    rcases le_or_gt n d with hle | hgt
    · exact Or.inl hle
    · right
      rw [decide_eq_false_iff_not]
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, i, _ => decide (602 < i)
  | fuel + 1, a, i, p =>
    if isRough a then
      (if 301 < i ∧ i ≤ 602 ∧ i % 2 = 0 then decide (a ^ i ≤ p ^ (i + 1)) else true) &&
        scan fuel (a + 1) (i + 1) a
    else scan fuel (a + 1) i p

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma scan_ok : scan 4500 0 0 0 = true := by decide +kernel

lemma scan_sound (fuel a i p n : ℕ) (ha : a + fuel ≤ 5041)
    (hi : Nat.count Nat.Prime a = i) (hin : i ≤ n)
    (hp : i = n → p = Nat.nth Nat.Prime (n - 1))
    (hlo : 301 < n) (hhi : n ≤ 602) (he : n % 2 = 0)
    (hs : scan fuel a i p = true) :
    Nat.nth Nat.Prime n ^ n ≤ Nat.nth Nat.Prime (n - 1) ^ (n + 1) := by
  induction fuel generalizing a i p with
  | zero =>
    simp only [scan, decide_eq_true_eq] at hs
    omega
  | succ fuel ih =>
    have harr := isRough_iff_prime (n := a) (by omega)
    rw [scan] at hs
    by_cases h : a.Prime
    · rw [if_pos (harr.mpr h), Bool.and_eq_true] at hs
      have hidx : Nat.nth Nat.Prime i = a := by
        rw [← hi]
        exact Nat.nth_count h
      by_cases heq : i = n
      · have htest := hs.1
        rw [if_pos (by omega), decide_eq_true_eq] at htest
        rw [hp heq, heq] at htest
        rw [heq] at hidx
        rwa [hidx]
      · refine ih (a + 1) (i + 1) a (by omega) ?_ (by omega) ?_ hs.2
        · simp [Nat.count_succ, h, hi]
        · intro heq'
          rw [show n - 1 = i by omega, hidx]
    · rw [if_neg (mt harr.mp h)] at hs
      refine ih (a + 1) i p (by omega) ?_ hin hp hs
      simp [Nat.count_succ, h, hi]

end OMA.P_oeis_a249669_R2_H1_R1_H2_R1_H1

open OMA.P_oeis_a249669_R2_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a249669_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a249669_R2_H1_R1_H2_R1.H1 OMA.S_oeis_a249669.pr
  intro n hlo hhi he
  rw [Nat.add_sub_cancel]
  apply le_floor_rpow_of_pow_le _ _ _ (by omega)
  exact scan_sound 4500 0 0 0 n (by omega) (by simp) (by omega)
    (by intro h; omega) hlo hhi (Nat.even_iff.mp he) scan_ok
