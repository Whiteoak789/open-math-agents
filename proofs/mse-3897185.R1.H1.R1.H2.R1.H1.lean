import OMAReductions.R_mse_3897185_R1_H1_R1_H2_R1

-- Step mse-3897185.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction mse-3897185.R1.H1.R1.H2.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ n : ℕ, 304 < n → n ≤ 608 → n % 3 = 0 →     n % 20 ∉ ({4, 13} : Finset ℕ) →     n % 42 ∉ ({5, 6, 17, 25, 26, 38} : Finset ℕ) →     n % 110 ∉ ({3, 6, 10, 18, 61, 65, 74, 97} : Finset ℕ) →     n % 156 ∉ ({12, 17, 23, 56, 62, 85, 94, 95, 99, 101, 134, 140} : Finset ℕ) →     (∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ p - 1 ∣ n) →     ¬ Nat.Prime ((n - 1) ^ n + n)

-- Finite verification for every multiple of 3 in (304, 608]. Each value has either a proper
-- divisor or a base 2 Fermat witness, checked by the kernel. The range was tested earlier by
-- Eric Snyder and Peter: https://math.stackexchange.com/questions/3897185

namespace CompositeCert3897185

/-- Modular power of two, consuming two exponent bits per step. -/
def twoPow (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m else
      ((twoPow m f (e / 4) ^ 2 % m) ^ 2 * 2 ^ (e % 4)) % m

theorem twoPow_eq (m : ℕ) : ∀ f e, e < 4 ^ f → twoPow m f e = 2 ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ f ih =>
    intro e he
    by_cases h0 : e = 0
    · simp [twoPow, h0]
    · have hq : e / 4 < 4 ^ f := by
        rw [pow_succ'] at he
        omega
      have key : twoPow m f (e / 4) ^ 2 % m = (2 ^ (e / 4)) ^ 2 % m := by
        rw [ih _ hq, ← Nat.pow_mod]
      simp only [twoPow, if_neg h0, key]
      have h1 : ((2 ^ (e / 4)) ^ 2 % m) ^ 2 ≡ ((2 ^ (e / 4)) ^ 2) ^ 2 [MOD m] :=
        (Nat.mod_modEq _ _).pow 2
      have h2 := h1.mul_right (2 ^ (e % 4))
      unfold Nat.ModEq at h2
      rw [h2, ← pow_mul, ← pow_mul, ← pow_add]
      congr 2
      omega

def fermatFails (x : ℕ) : Bool :=
  decide (2 < x ∧ x - 1 < 4 ^ 3000 ∧ twoPow x 3000 (x - 1) ≠ 1 % x)

theorem fermatFails_sound {x : ℕ} (h : fermatFails x = true) : ¬ Nat.Prime x := by
  unfold fermatFails at h
  obtain ⟨h2, hsz, hne⟩ := of_decide_eq_true h
  intro hp
  have hc : Nat.Coprime 2 x := (Nat.coprime_of_lt_prime (by decide) h2 hp).symm
  rw [twoPow_eq _ _ _ hsz] at hne
  exact hne (Nat.ModEq.pow_card_sub_one_eq_one hp hc)

def certOk (n d : ℕ) : Bool :=
  if d = 0 then fermatFails ((n - 1) ^ n + n)
  else decide (2 ≤ d ∧ d < (n - 1) ^ n + n ∧ ((n - 1) ^ n + n) % d = 0)

theorem certOk_sound {n d : ℕ} (h : certOk n d = true) : ¬ Nat.Prime ((n - 1) ^ n + n) := by
  unfold certOk at h
  split_ifs at h
  · exact fermatFails_sound h
  · obtain ⟨h2, hlt, hm⟩ := of_decide_eq_true h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) h2 hlt

def scan (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => certOk n d && scan (n + 3) ds

theorem scan_sound : ∀ (ds : List ℕ) (n : ℕ), scan n ds = true →
    ∀ k < ds.length, ¬ Nat.Prime ((n + 3 * k - 1) ^ (n + 3 * k) + (n + 3 * k))
  | [], _, _, k, hk => by simp at hk
  | d :: ds, n, h, k, hk => by
    simp only [scan, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using certOk_sound h.1
    | succ k =>
      have := scan_sound ds (n + 3) h.2 k (by simpa using hk)
      rwa [show n + 3 + 3 * k = n + 3 * (k + 1) by omega] at this

theorem block {n len : ℕ} (ds : List ℕ) (hl : ds.length = len) (h : scan n ds = true) :
    ∀ m, n ≤ m → m < n + 3 * len → m % 3 = 0 → n % 3 = 0 → ¬ Nat.Prime ((m - 1) ^ m + m) := by
  intro m h1 h2 h3 h4
  have := scan_sound ds n h ((m - n) / 3) (by omega)
  rwa [show n + 3 * ((m - n) / 3) = m by omega] at this

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem blk0 : ∀ m, 306 ≤ m → m < 306 + 3 * 20 → m % 3 = 0 → 306 % 3 = 0 →
    ¬ Nat.Prime ((m - 1) ^ m + m) :=
  block [23, 47, 29, 307, 617, 137, 5, 101, 331, 5, 11, 31, 7, 134191, 11, 131, 0, 761, 19, 17] rfl (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem blk1 : ∀ m, 366 ≤ m → m < 366 + 3 * 20 → m % 3 = 0 → 366 % 3 = 0 →
    ¬ Nat.Prime ((m - 1) ^ m + m) :=
  block [367, 0, 157, 0, 379, 17, 5, 2699, 349, 5, 53, 67, 0, 809, 101, 13, 43, 17, 421, 587] rfl (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem blk2 : ∀ m, 426 ≤ m → m < 426 + 3 * 20 → m % 3 = 0 → 426 % 3 = 0 →
    ¬ Nat.Prime ((m - 1) ^ m + m) :=
  block [7, 19, 433, 307, 97, 881, 5, 0, 11, 5, 79, 0, 463, 23, 7, 29, 349, 109, 13, 71] rfl (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem blk3 : ∀ m, 486 ≤ m → m < 486 + 3 * 20 → m % 3 = 0 → 486 % 3 = 0 →
    ¬ Nat.Prime ((m - 1) ^ m + m) :=
  block [487, 977, 0, 14369, 499, 11, 5, 37, 7, 5, 18043, 0, 47, 1049, 23, 19, 947, 11, 17, 0] rfl (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem blk4 : ∀ m, 546 ≤ m → m < 546 + 3 * 20 → m % 3 = 0 → 546 % 3 = 0 →
    ¬ Nat.Prime ((m - 1) ^ m + m) :=
  block [547, 1097, 7, 0, 171763, 157, 5, 13, 97, 5, 577, 0, 41, 173, 193, 79, 7, 1193, 367, 0] rfl (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem blk5 : ∀ m, 606 ≤ m → m < 606 + 3 * 1 → m % 3 = 0 → 606 % 3 = 0 →
    ¬ Nat.Prime ((m - 1) ^ m + m) :=
  block [251] rfl (by decide +kernel)

end CompositeCert3897185

theorem OMA.solution : OMA.R_mse_3897185_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi h3 _ _ _ _ _
  by_cases c0 : n < 366
  · exact CompositeCert3897185.blk0 n (by omega) (by omega) h3 rfl
  by_cases c1 : n < 426
  · exact CompositeCert3897185.blk1 n (by omega) (by omega) h3 rfl
  by_cases c2 : n < 486
  · exact CompositeCert3897185.blk2 n (by omega) (by omega) h3 rfl
  by_cases c3 : n < 546
  · exact CompositeCert3897185.blk3 n (by omega) (by omega) h3 rfl
  by_cases c4 : n < 606
  · exact CompositeCert3897185.blk4 n (by omega) (by omega) h3 rfl
  exact CompositeCert3897185.blk5 n (by omega) (by omega) h3 rfl
