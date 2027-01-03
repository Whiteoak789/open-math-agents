import OMAReductions.R_oeis_a090660_R1_H1_R1_H2_R1

-- Step oeis-a090660.R1.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification of the conjecture in https://oeis.org/A090660 for even 304 < n <= 608.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a109132.R1.H2.R2.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @huurou
-- The checker design follows @mjkang-estrella (https://github.com/lefttosolve2/open-math-agents/blob/761b5cc4b64d24435267b73120817b4982cc53d4/proofs/oeis-a109132.R1.H2.R2.H1.lean#L15-L113).

/-!
For each even n in the interval with n + 1 composite, a checked proper divisor or a
base-two Fermat witness proves that at least one of n! + 1 and (n+1)! + 1 is composite.
-/
namespace A090660RangeB

def mp (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e = 0 then 1 % m else
      let r := mp m fuel (e/4)
      let r2 := (r*r) % m
      let r4 := (r2*r2) % m
      (r4 * 2^(e%4)) % m

theorem mp_eq (m fuel e : ℕ) (he : e < 4^fuel) : mp m fuel e = 2^e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    simp [he0, mp]
  | succ fuel ih =>
    by_cases he0 : e = 0
    · simp [he0, mp]
    · have hh : e/4 < 4^fuel := by rw [pow_succ] at he; omega
      simp only [mp, if_neg he0, ih (e/4) hh]
      have h1 : (2^(e/4) % m * (2^(e/4) % m)) % m = 2^(2*(e/4)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [h1]
      have h2 : (2^(2*(e/4)) % m * (2^(2*(e/4)) % m)) % m = 2^(4*(e/4)) % m := by
        rw [← Nat.mul_mod, ← pow_add]; congr 2; ring
      rw [h2, Nat.mod_mul_mod, ← pow_add]
      have : 4*(e/4) + e%4 = e := by omega
      rw [this]

theorem composite (v d : ℕ) (h : 1 < d ∧ d < v ∧ v % d = 0) : ¬ v.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2.2) with h' | h' <;> omega

theorem fermat (v : ℕ) (h : 2 < v ∧ v - 1 < 4^2400 ∧ mp v 2400 (v-1) ≠ 1) : ¬ v.Prime := by
  intro hp
  have hc : Nat.Coprime 2 v := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) h.1)).symm
  apply h.2.2
  rw [mp_eq _ _ _ h.2.1]
  have he : 2 ^ (v - 1) % v = 1 % v := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  exact he.trans
    (show 1 % v = 1 from Nat.mod_eq_of_lt hp.one_lt)

/-- Each entry covers an even `n`. `k = 2` marks that `n + 1` is prime; otherwise
`(n + k)! + 1` is composite, by the proper factor `d` or, when `d = 0`, a Fermat test. -/
def check (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k,d) :: rest =>
    let v := (n+k).factorial + 1
    (if k = 2 then decide (n+1).Prime else
      decide (k = 0 ∨ k = 1) &&
      (if d = 0 then decide (2 < v ∧ v - 1 < 4^2400 ∧ mp v 2400 (v-1) ≠ 1)
       else decide (1 < d ∧ d < v ∧ v % d = 0))) &&
      check (n+2) rest

def Good (n : ℕ) := ¬ (n+1).Prime → (n.factorial + 1).Prime → ¬ ((n+1).factorial + 1).Prime

theorem sound (n : ℕ) (xs : List (ℕ × ℕ)) (h : check n xs = true) :
    ∀ i, i < xs.length → Good (n + 2*i) := by
  induction xs generalizing n with
  | nil => simp only [List.length_nil]; intro i hi; omega
  | cons a xs ih =>
    obtain ⟨k,d⟩ := a
    simp only [check, Bool.and_eq_true] at h
    intro i hi
    simp only [List.length_cons] at hi
    cases i with
    | succ i =>
      have := ih (n+2) h.2 i (by omega)
      rwa [show n+2+2*i = n+2*(i+1) by omega] at this
    | zero =>
      intro hnp h1 h2
      simp only [Nat.mul_zero, Nat.add_zero] at hnp h1 h2
      have ht := h.1
      split at ht
      · exact hnp (of_decide_eq_true ht)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        have hn : ¬ ((n+k).factorial + 1).Prime := by
          have ht2 := ht.2
          split at ht2
          · exact fermat _ (of_decide_eq_true ht2)
          · exact composite _ d (of_decide_eq_true ht2)
        rcases ht.1 with rfl | rfl
        · exact hn h1
        · exact hn h2

def All (n len : ℕ) : Prop := ∀ m, n ≤ m → m < n + 2*len → m % 2 = 0 → Good m

theorem toAll (n len : ℕ) (xs : List (ℕ × ℕ)) (hl : xs.length = len) (he : n % 2 = 0)
    (h : check n xs = true) : All n len := by
  intro m h1 h2 h3
  have := sound n xs h ((m-n)/2) (by omega)
  rwa [show n+2*((m-n)/2) = m by omega] at this

def c306 : List (ℕ × ℕ) := [(2, 0), (1, 619), (2, 0), (2, 0), (1, 631), (2, 0), (0, 661), (1, 0), (1, 34549), (0, 619), (1, 599), (0, 1399), (2, 0), (1, 3343), (0, 607), (2, 0), (0, 7937), (1, 683), (1, 379)]
set_option maxRecDepth 100000 in
theorem k306 : check 306 c306 = true := by decide +kernel
theorem b306 : All 306 19 := toAll 306 19 c306 rfl (by decide) k306

def c344 : List (ℕ × ℕ) := [(1, 691), (2, 0), (2, 0), (0, 1229), (2, 0), (1, 131861), (1, 4297), (2, 0), (0, 571), (1, 727), (0, 10052681), (2, 0), (1, 739), (0, 503), (2, 0), (1, 401), (1, 569), (2, 0), (0, 12113)]
set_option maxRecDepth 100000 in
theorem k344 : check 344 c344 = true := by decide +kernel
theorem b344 : All 344 19 := toAll 344 19 c344 rfl (by decide) k344

def c382 : List (ℕ × ℕ) := [(2, 0), (0, 0), (1, 3541), (2, 0), (1, 8863), (1, 787), (1, 563), (2, 0), (0, 0), (2, 0), (0, 2969), (0, 2009713), (0, 46549), (2, 0), (0, 467), (0, 0), (0, 0), (1, 3637), (2, 0)]
set_option maxRecDepth 100000 in
theorem k382 : check 382 c382 = true := by decide +kernel
theorem b382 : All 382 19 := toAll 382 19 c382 rfl (by decide) k382

def c420 : List (ℕ × ℕ) := [(2, 0), (0, 13499), (0, 12203), (0, 577), (0, 33616147), (2, 0), (2, 0), (0, 33049), (1, 20117), (2, 0), (0, 0), (2, 0), (0, 673), (0, 38603), (2, 0), (0, 727), (1, 56249), (0, 1831), (2, 0)]
set_option maxRecDepth 100000 in
theorem k420 : check 420 c420 = true := by decide +kernel
theorem b420 : All 420 19 := toAll 420 19 c420 rfl (by decide) k420

def c458 : List (ℕ × ℕ) := [(0, 571), (2, 0), (2, 0), (0, 0), (2, 0), (0, 169627), (0, 1303), (1, 947), (0, 3119), (0, 0), (2, 0), (1, 983), (0, 0), (1, 11717), (2, 0), (0, 1613), (2, 0), (0, 3449), (1, 631)]
set_option maxRecDepth 100000 in
theorem k458 : check 458 c458 = true := by decide +kernel
theorem b458 : All 458 19 := toAll 458 19 c458 rfl (by decide) k458

def c496 : List (ℕ × ℕ) := [(1, 829), (2, 0), (1, 983), (2, 0), (1, 6173), (0, 691), (2, 0), (1, 3449), (0, 186019), (0, 787), (0, 0), (1, 49999), (2, 0), (2, 0), (1, 1051), (1, 3581), (0, 3769), (1, 8011), (1, 2053)]
set_option maxRecDepth 100000 in
theorem k496 : check 496 c496 = true := by decide +kernel
theorem b496 : All 496 19 := toAll 496 19 c496 rfl (by decide) k496

def c534 : List (ℕ × ℕ) := [(1, 2087), (0, 1699), (1, 1511), (2, 0), (1, 1087), (1, 1091), (2, 0), (0, 809), (0, 3541), (1, 683), (0, 6151), (2, 0), (1, 287887), (1, 1123), (2, 0), (1, 115045727), (0, 0), (2, 0), (2, 0)]
set_option maxRecDepth 100000 in
theorem k534 : check 534 c534 = true := by decide +kernel
theorem b534 : All 534 19 := toAll 534 19 c534 rfl (by decide) k534

def c572 : List (ℕ × ℕ) := [(1, 49363), (1, 1151), (2, 0), (1, 1187), (0, 0), (0, 7523), (1, 12661877), (2, 0), (1, 23975437), (1, 9625579), (2, 0), (1, 11485219), (1, 2053), (2, 0), (2, 0), (1, 11447), (0, 8419), (2, 0), (0, 2659)]
set_option maxRecDepth 100000 in
theorem k572 : check 572 c572 = true := by decide +kernel
theorem b572 : All 572 19 := toAll 572 19 c572 rfl (by decide) k572

theorem all : ∀ n, 304 < n → n ≤ 608 → Even n → Good n := by
  intro n lo hi he
  have he2 : n % 2 = 0 := Nat.even_iff.mp he
  by_cases h : n < 344
  · exact b306 n (by omega) (by omega) he2
  by_cases h : n < 382
  · exact b344 n (by omega) (by omega) he2
  by_cases h : n < 420
  · exact b382 n (by omega) (by omega) he2
  by_cases h : n < 458
  · exact b420 n (by omega) (by omega) he2
  by_cases h : n < 496
  · exact b458 n (by omega) (by omega) he2
  by_cases h : n < 534
  · exact b496 n (by omega) (by omega) he2
  by_cases h : n < 572
  · exact b534 n (by omega) (by omega) he2
  exact b572 n (by omega) (by omega) he2

end A090660RangeB

theorem OMA.solution : OMA.R_oeis_a090660_R1_H1_R1_H2_R1.H1 := A090660RangeB.all
