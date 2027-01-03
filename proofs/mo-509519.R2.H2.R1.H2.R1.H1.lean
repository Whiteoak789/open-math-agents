import OMAReductions.R_mo_509519_R2_H2_R1_H2_R1

-- Step mo-509519.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-509519.R2.H2.R1.H2.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ i : ℕ, 300 < i → i ≤ 600 → 1000 < Nat.nth Nat.Prime i → IsRecord i → gap (i + 1) ≤ gap i
-- Finite verification: the gap after 1327 (index 216) has length 34, and every gap with
-- index 301 to 600 has length at most 34, so none of them is a record.

namespace GapScan509519

/-- No divisor of `n` in `[d, d + f)`. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else noDiv n f (d + 1)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n 70 2

theorem noDiv_sound (n : ℕ) : ∀ f d, noDiv n f d = true → n < (d + f) * (d + f) →
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, _, hf, m, hm, hmm => by
    have := Nat.mul_le_mul hm hm
    simp only [Nat.add_zero] at hf
    omega
  | f + 1, d, h, hf, m, hm, hmm => by
    unfold noDiv at h
    by_cases h1 : n < d * d
    · have := Nat.mul_le_mul hm hm
      omega
    rw [if_neg h1] at h
    by_cases h2 : n % d = 0
    · rw [if_pos h2] at h; exact absurd h (by simp)
    rw [if_neg h2] at h
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
    · exact noDiv_sound n f (d + 1) h (by rwa [show d + 1 + f = d + (f + 1) by omega]) m hlt hmm

theorem noDiv_complete (n : ℕ) : ∀ f d, noDiv n f d = false → ∃ m, d ≤ m ∧ m * m ≤ n ∧ m ∣ n
  | 0, _, h => by simp [noDiv] at h
  | f + 1, d, h => by
    unfold noDiv at h
    by_cases h1 : n < d * d
    · rw [if_pos h1] at h; exact absurd h (by simp)
    rw [if_neg h1] at h
    by_cases h2 : n % d = 0
    · exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
    rw [if_neg h2] at h
    obtain ⟨m, hm, hmm, hd⟩ := noDiv_complete n f (d + 1) h
    exact ⟨m, by omega, hmm, hd⟩

theorem isP_iff (n : ℕ) (hn : n < 5000) : isP n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  unfold isP
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hs => noDiv_sound n 70 2 h (by norm_num; omega) m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h2, h⟩
    refine ⟨h2, ?_⟩
    cases hb : noDiv n 70 2
    · obtain ⟨m, hm, hmm, hd⟩ := noDiv_complete n 70 2 hb
      exact absurd hd (h m hm (Nat.le_sqrt.mpr hmm))
    · rfl

/-- Number of primes below `n`. -/
def cnt : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt n + if isP n then 1 else 0

theorem cnt_eq : ∀ n, n ≤ 5000 → cnt n = Nat.count Nat.Prime n
  | 0, _ => by simp [cnt]
  | n + 1, hn => by
    rw [cnt, cnt_eq n (by omega), Nat.count_succ]
    by_cases h : n.Prime
    · rw [if_pos ((isP_iff n (by omega)).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((isP_iff n (by omega)).mp h')), if_neg h]

/-- Some prime in `(n, n + k]`. -/
def someP (n : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => isP (n + k + 1) || someP n k

theorem someP_sound (n : ℕ) : ∀ k, n + k < 5000 → someP n k = true →
    ∃ q, q.Prime ∧ n < q ∧ q ≤ n + k
  | 0, _, h => by simp [someP] at h
  | k + 1, hk, h => by
    unfold someP at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n + k + 1, (isP_iff _ (by omega)).mp h, by omega, by omega⟩
    · obtain ⟨q, hq, h1, h2⟩ := someP_sound n k (by omega) h
      exact ⟨q, hq, h1, by omega⟩

/-- Every `n` in `[a, a + k)` has a prime in `(n, n + 34]`. -/
def dense (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => someP (a + k) 34 && dense a k

theorem dense_sound (a : ℕ) : ∀ k, dense a k = true → ∀ n, a ≤ n → n < a + k → someP n 34 = true
  | 0, _, n, h1, h2 => by omega
  | k + 1, h, n, h1, h2 => by
    unfold dense at h
    rw [Bool.and_eq_true] at h
    by_cases hn : n = a + k
    · subst hn; exact h.1
    · exact dense_sound a k h.2 n h1 (by omega)

set_option maxRecDepth 100000 in
theorem facts : cnt 1327 = 216 ∧ isP 1327 = true ∧ cnt 1361 = 217 ∧ isP 1361 = true ∧
    cnt 1990 = 300 ∧ cnt 4500 = 610 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dense1 : dense 1990 1300 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem dense2 : dense 3290 1210 = true := by decide +kernel

theorem nth_le_of {i q : ℕ} (hq : q.Prime) (h : Nat.nth Nat.Prime i < q) :
    Nat.nth Nat.Prime (i + 1) ≤ q := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  rw [← hc] at h ⊢
  rw [(Nat.nth_strictMono hinf).lt_iff_lt] at h
  exact (Nat.nth_strictMono hinf).monotone h

theorem main_aux (i : ℕ) (h1 : 300 < i) (h2 : i ≤ 600) (hr : OMA.S_mo_509519.IsRecord i) :
    False := by
  obtain ⟨c1, p1, c2, p2, c3, c4⟩ := facts
  rw [cnt_eq _ (by norm_num)] at c1 c2 c3 c4
  have e1 : Nat.nth Nat.Prime 216 = 1327 := by
    rw [← c1]; exact Nat.nth_count ((isP_iff _ (by norm_num)).mp p1)
  have e2 : Nat.nth Nat.Prime 217 = 1361 := by
    rw [← c2]; exact Nat.nth_count ((isP_iff _ (by norm_num)).mp p2)
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hlo : 1990 ≤ Nat.nth Nat.Prime i :=
    (Nat.count_le_iff_le_nth hinf).mp (by omega)
  have hhi : Nat.nth Nat.Prime i < 4500 := Nat.nth_lt_of_lt_count (by omega)
  have hs : someP (Nat.nth Nat.Prime i) 34 = true := by
    by_cases hm : Nat.nth Nat.Prime i < 3290
    · exact dense_sound 1990 1300 dense1 _ hlo (by omega)
    · exact dense_sound 3290 1210 dense2 _ (by omega) (by omega)
  obtain ⟨q, hq, hq1, hq2⟩ := someP_sound _ 34 (by omega) hs
  have hnext := nth_le_of hq hq1
  have hrec := hr 216 (by omega)
  unfold OMA.S_mo_509519.gap at hrec
  rw [show 216 + 1 = 217 from rfl, e1, e2] at hrec
  omega

end GapScan509519

theorem OMA.solution : OMA.R_mo_509519_R2_H2_R1_H2_R1.H1 := by
  intro i h1 h2 _ hr
  exact (GapScan509519.main_aux i h1 h2 hr).elim
