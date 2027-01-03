import OMAReductions.R_oeis_a237657_R1_H4_R1

-- Step oeis-a237657.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a237657.R1.H4.R1
-- H1 := ∀ n : ℕ, 20 < n → n ≤ 320 → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime
-- Witnesses: 353, 263, 137, 79, 41 with pi(p^2) = 11701, 6869, 2141, 811, 263 (all prime).
-- pi is computed in the kernel by a verified trial-division count in blocks of 1024.

namespace A237657L

def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => if n < d * d then true else if n % d = 0 then false else noDiv n f (d + 1)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

theorem noDiv_true {n : ℕ} : ∀ f d, noDiv n f d = true → n < (d + f) * (d + f) →
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d _ hlt m hdm hmm
    simp at hlt
    exfalso; have := Nat.mul_le_mul hdm hdm; omega
  | succ f ih =>
    intro d h hlt m hdm hmm
    simp only [noDiv] at h
    by_cases h1 : n < d * d
    · exfalso; have := Nat.mul_le_mul hdm hdm; omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
        · intro hd; exact h2 (Nat.mod_eq_zero_of_dvd hd)
        · exact ih (d + 1) h (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hlt) m hlt' hmm

theorem noDiv_false {n : ℕ} : ∀ f d, 1 ≤ d → noDiv n f d = false →
    ∃ m, d ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ h; simp [noDiv] at h
  | succ f ih =>
    intro d hd h
    simp only [noDiv] at h
    by_cases h1 : n < d * d
    · rw [if_pos h1] at h; exact absurd h (by simp)
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · rw [if_neg h2] at h
        obtain ⟨m, hm1, hm2, hm3⟩ := ih (d + 1) (by omega) h
        exact ⟨m, by omega, hm2, hm3⟩

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, fun m hm2 hms => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    exact noDiv_true n 2 h.2 (by nlinarith) m hm2 hmm
  · rintro ⟨h2, h⟩
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h2, ?_⟩
    cases hb : noDiv n n 2
    · obtain ⟨m, hm1, hm2, hm3⟩ := noDiv_false n 2 (by omega) hb
      exact absurd hm3 (h m hm1 (Nat.le_sqrt.mpr hm2))
    · rfl

def L : List ℕ := (List.range 354).filter (fun m => isP m)

def noDivL (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if n < p * p then true else if n % p = 0 then false else noDivL n ps

theorem noDivL_true {n : ℕ} : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → noDivL n l = true →
    ∀ p ∈ l, p * p ≤ n → ¬ p ∣ n := by
  intro l
  induction l with
  | nil => intro _ _ p hp; simp at hp
  | cons q qs ih =>
    intro hs h p hp hpn
    rw [List.pairwise_cons] at hs
    simp only [noDivL] at h
    by_cases h1 : n < q * q
    · exfalso
      rcases List.mem_cons.mp hp with rfl | hp'
      · omega
      · have := hs.1 p hp'; have := Nat.mul_le_mul this this; omega
    · rw [if_neg h1] at h
      by_cases h2 : n % q = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases List.mem_cons.mp hp with rfl | hp'
        · intro hd; exact h2 (Nat.mod_eq_zero_of_dvd hd)
        · exact ih hs.2 h p hp' hpn

theorem noDivL_of {n : ℕ} : ∀ l : List ℕ, (∀ p ∈ l, p * p ≤ n → ¬ p ∣ n) → noDivL n l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons q qs ih =>
    intro h
    simp only [noDivL]
    by_cases h1 : n < q * q
    · rw [if_pos h1]
    · rw [if_neg h1]
      have h2 : ¬ n % q = 0 := fun h0 =>
        h q (List.mem_cons_self) (by omega) (Nat.dvd_of_mod_eq_zero h0)
      rw [if_neg h2]
      exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem L_sorted : L.Pairwise (· ≤ ·) :=
  ((List.pairwise_lt_range (n := 354)).filter _).imp (fun h => le_of_lt h)

theorem mem_L {p : ℕ} : p ∈ L ↔ p < 354 ∧ p.Prime := by
  simp [L, isP_iff]

def isQ (n : ℕ) : Bool := decide (2 ≤ n) && noDivL n L

theorem isQ_iff {n : ℕ} (hn : n < 354 * 354) : isQ n = true ↔ n.Prime := by
  simp only [isQ, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hnp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hsq' : n.minFac * n.minFac ≤ n := by nlinarith
    have hlt : n.minFac < 354 := by
      by_contra hc; have hc' := Nat.le_of_not_lt hc; have := Nat.mul_le_mul hc' hc'; omega
    exact noDivL_true L L_sorted h _ (mem_L.mpr ⟨hlt, hm⟩) hsq' (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, noDivL_of L fun q hq hqq hqd => ?_⟩
    have hq' := (mem_L.mp hq).2
    rcases (Nat.prime_dvd_prime_iff_eq hq' hp).mp hqd with rfl
    have := hq'.two_le; nlinarith

def blk (B c : ℕ) : ℕ := Nat.count (fun k => isQ (c * B + k) = true) B

def G (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => G B c + blk B c

theorem G_eq (B : ℕ) : ∀ c, c * B ≤ 354 * 354 → G B c = Nat.count Nat.Prime (c * B) := by
  intro c
  induction c with
  | zero => intro _; simp [G]
  | succ c ih =>
    intro hc
    rw [show (c + 1) * B = c * B + B by ring] at hc ⊢
    rw [G, ih (by omega), blk, Nat.count_add]
    congr 1
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, h⟩; exact ⟨hk, (isQ_iff (by omega)).mp h⟩
    · rintro ⟨hk, h⟩; exact ⟨hk, (isQ_iff (by omega)).mpr h⟩

theorem pi_eq (B c r v : ℕ) (hr : 0 < r) (hb : c * B + r ≤ 354 * 354)
    (h : G B c + Nat.count (fun k => isQ (c * B + k) = true) r = v) :
    Nat.primeCounting (c * B + r - 1) = v := by
  rw [Nat.primeCounting, Nat.primeCounting', show c * B + r - 1 + 1 = c * B + r by omega,
    Nat.count_add, ← G_eq B c (by omega), ← h]
  congr 1
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, h⟩; exact ⟨hk, (isQ_iff (by omega)).mpr h⟩
  · rintro ⟨hk, h⟩; exact ⟨hk, (isQ_iff (by omega)).mp h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c353 : G 1024 121 + Nat.count (fun k => isQ (121 * 1024 + k) = true) 706 = 11701 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c263 : G 1024 67 + Nat.count (fun k => isQ (67 * 1024 + k) = true) 562 = 6869 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c137 : G 1024 18 + Nat.count (fun k => isQ (18 * 1024 + k) = true) 338 = 2141 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c79 : G 1024 6 + Nat.count (fun k => isQ (6 * 1024 + k) = true) 98 = 811 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c41 : G 1024 1 + Nat.count (fun k => isQ (1 * 1024 + k) = true) 658 = 263 := by
  decide +kernel

theorem w {p c r v : ℕ} (hp : p.Prime) (hr : 0 < r) (hpc : p ^ 2 = c * 1024 + r - 1)
    (hb : c * 1024 + r ≤ 354 * 354)
    (h : G 1024 c + Nat.count (fun k => isQ (c * 1024 + k) = true) r = v) (hv : v.Prime) :
    p.Prime ∧ (Nat.primeCounting (p ^ 2)).Prime := by
  refine ⟨hp, ?_⟩
  rw [hpc, pi_eq 1024 c r v hr hb h]
  exact hv

end A237657L

open A237657L in
theorem OMA.solution : OMA.R_oeis_a237657_R1_H4_R1.H1 := by
  intro n h1 h2
  have q353 := w (p := 353) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c353 (by norm_num)
  have q263 := w (p := 263) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c263 (by norm_num)
  have q137 := w (p := 137) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c137 (by norm_num)
  have q79 := w (p := 79) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c79 (by norm_num)
  have q41 := w (p := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c41 (by norm_num)
  by_cases a : 177 ≤ n
  · exact ⟨353, q353.1, by omega, by omega, q353.2⟩
  by_cases b : 132 ≤ n
  · exact ⟨263, q263.1, by omega, by omega, q263.2⟩
  by_cases c : 69 ≤ n
  · exact ⟨137, q137.1, by omega, by omega, q137.2⟩
  by_cases d : 40 ≤ n
  · exact ⟨79, q79.1, by omega, by omega, q79.2⟩
  exact ⟨41, q41.1, by omega, by omega, q41.2⟩
