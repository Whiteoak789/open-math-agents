import OMAStatements.S_mo_338963_c2
import Mathlib

namespace W4e338963
open OMA.S_mo_338963_c2

lemma choose_mod {p m : ℕ} (hp : p.Prime) : ∀ k : ℕ, k < p ^ m →
    (((p ^ m - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 : (p ^ m).choose (k + 1) = (p ^ m - 1).choose k + (p ^ m - 1).choose (k + 1) := by
      obtain ⟨q, hq⟩ : ∃ q, p ^ m = q + 1 := ⟨p ^ m - 1, by omega⟩
      rw [hq]; simp [Nat.choose_succ_succ]
    have h2 : p ∣ (p ^ m).choose (k + 1) := hp.dvd_choose_pow (by omega) (by omega)
    have h3 := (ZMod.natCast_eq_zero_iff _ _).2 h2
    rw [h1, Nat.cast_add, ih (by omega)] at h3
    rw [pow_succ]; linear_combination h3

/-- Elements of X_i for p | C(n,k): integral multiples. -/
lemma dvd_of_mem {p n i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (h2 : 2 * i ≤ n)
    (hc : ∀ k, i ≤ k → k ≤ n - i → p ∣ n.choose k) (hn : ¬ p ∣ n - i + 1)
    (a : ℤ) (ha : (a : ℚ) ∈ degreeSet n i) : (a : ZMod p) = 0 := by
  obtain ⟨k, h1k, hk2, hx⟩ := ha
  have hne : ((n : ℚ) - i + 1) ≠ 0 := by
    have : (i : ℚ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
    linarith
  have e : a * ((n - i + 1 : ℕ) : ℤ) =
      ((n : ℤ) - i + 1 - k) * n.choose k * (k - 1).choose (i - 1) := by
    have : ((n - i + 1 : ℕ) : ℤ) = (n : ℤ) - i + 1 := by push_cast [Nat.cast_sub (by omega : i ≤ n)]; ring
    rw [this]
    have q : (a : ℚ) * ((n : ℚ) - i + 1) =
        ((n : ℚ) - i + 1 - k) * n.choose k * (k - 1).choose (i - 1) := by
      rw [hx]; field_simp
    exact_mod_cast q
  have := Fact.mk hp
  have e2 := congrArg (Int.cast : ℤ → ZMod p) e
  have h0 : ((n.choose k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hc k h1k hk2)
  have h3 : ((n - i + 1 : ℕ) : ZMod p) ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff _ _).1 h)
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_mul, Int.cast_natCast, h0] at e2
  simp only [mul_zero, zero_mul] at e2
  exact (mul_eq_zero.1 e2).resolve_right h3

lemma mem_one {n : ℕ} (hn : 2 ≤ n) {x : ℚ} (hx : x ∈ degreeSet n 1) :
    ∃ k, 1 ≤ k ∧ k ≤ n - 1 ∧ x = (((n - 1).choose k : ℕ) : ℤ) := by
  obtain ⟨k, h1, h2, hx⟩ := hx
  refine ⟨k, h1, h2, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  have h := Nat.choose_mul_succ_eq q k
  have h' : ((q.choose k : ℕ) : ℚ) * (q + 1) = (q + 1).choose k * (q + 1 - k) := by
    have := congrArg (Nat.cast : ℕ → ℚ) h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
    push_cast at this; exact this
  have hne : (q : ℚ) + 1 ≠ 0 := by positivity
  rw [hx]
  simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right]
  push_cast
  have : (q : ℚ) + 1 - 1 + 1 ≠ 0 := by simpa using hne
  field_simp
  linear_combination -h'

lemma mem_two {q : ℕ} (hq : 7 ≤ q) {x : ℚ} (hx : x ∈ degreeSet (q + 1) 2) :
    ∃ k, 2 ≤ k ∧ k ≤ q - 1 ∧
      x = (((k - 1) * (q - 1).choose k + (q - k) * (q - 1).choose (k - 2) : ℕ) : ℤ) := by
  obtain ⟨k, h1, h2, hx⟩ := hx
  refine ⟨k, h1, by omega, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have a1 := Nat.choose_mul_succ_eq r (j + 2)
  have a2 := Nat.add_one_mul_choose_eq r j
  have a3 : (r + 1 + 1).choose (j + 2) = (r + 1).choose (j + 1) + (r + 1).choose (j + 2) :=
    Nat.choose_succ_succ _ _
  have b1 : ((r.choose (j + 2) : ℕ) : ℚ) * (r + 1) = (r + 1).choose (j + 2) * (r + 1 - (j + 2)) := by
    have := congrArg (Nat.cast : ℕ → ℚ) a1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
    push_cast at this; exact this
  have b2 : ((r : ℚ) + 1) * r.choose j = (r + 1).choose (j + 1) * (j + 1) := by exact_mod_cast a2
  have hne : (r : ℚ) + 1 ≠ 0 := by positivity
  rw [hx, a3]
  have s1 : j + 2 - 1 = j + 1 := by omega
  have s2 : j + 2 - 2 = j := by omega
  have s3 : r + 1 - 1 = r := by omega
  rw [s1, s2, s3, Nat.choose_one_right]
  have s4 : ((r + 1 - (j + 2) : ℕ) : ℚ) = (r : ℚ) + 1 - (j + 2) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [Int.cast_natCast, Nat.cast_add ((j + 1) * _), Nat.cast_mul (j + 1), Nat.cast_mul (r + 1 - (j + 2)), s4]
  push_cast
  have h5 : (r : ℚ) + 1 + 1 - 2 + 1 = r + 1 := by ring
  rw [h5, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hne]
  linear_combination (-(j : ℚ) - 1) * b1 - ((r : ℚ) + 1 - (j + 2)) * b2

lemma two_mod {p m k : ℕ} (hp : p.Prime) (hm : 0 < m) (h1 : 2 ≤ k) (h2 : k ≤ p ^ m - 1) :
    (((((k - 1) * (p ^ m - 1).choose k + (p ^ m - k) * (p ^ m - 1).choose (k - 2) : ℕ) : ℤ)) : ZMod p)
      = -(-1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hq : ((p ^ m : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_pow_self p (by omega))
  rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, choose_mod hp _ (by omega),
    choose_mod hp _ (by omega), Nat.cast_sub (by omega : j + 2 ≤ p ^ m), hq]
  have s1 : j + 2 - 1 = j + 1 := by omega
  have s2 : j + 2 - 2 = j := by omega
  rw [s1, s2]; push_cast; ring

lemma unit_ne {p k : ℕ} (hp : p.Prime) : ((-1 : ZMod p)) ^ k ≠ 0 := by
  have := Fact.mk hp
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

lemma two_gt {q k : ℕ} (hq : 7 ≤ q) (h1 : 2 ≤ k) (h2 : k ≤ q - 1) :
    1 < (k - 1) * (q - 1).choose k + (q - k) * (q - 1).choose (k - 2) := by
  have c1 : 0 < (q - 1).choose k := Nat.choose_pos h2
  have c2 : 0 < (q - 1).choose (k - 2) := Nat.choose_pos (by omega)
  have d1 := Nat.le_mul_of_pos_right (k - 1) c1
  have d2 := Nat.le_mul_of_pos_right (q - k) c2
  omega

lemma partA (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (i : ℕ) (hi : 2 ≤ i) (h2 : 2 * i ≤ p ^ m)
    (hpi : ¬ p ∣ i - 1) : Disjoint (degreeSet (p ^ m) 1) (degreeSet (p ^ m) i) := by
  rw [Set.disjoint_left]
  intro x h1 h3
  obtain ⟨k, k1, k2, rfl⟩ := mem_one (by omega) h1
  have hpq : p ∣ p ^ m := dvd_pow_self p (by omega)
  have := dvd_of_mem hp (by omega) h2
    (fun k a b => hp.dvd_choose_pow (by omega) (by omega)) (fun h => hpi (by
      have e : i - 1 = p ^ m - (p ^ m - i + 1) := by omega
      rw [e]; exact Nat.dvd_sub hpq h)) _ h3
  rw [Int.cast_natCast, choose_mod hp _ (by omega)] at this
  exact unit_ne hp this

lemma partB (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (h8 : 8 ≤ p ^ m + 1) :
    Disjoint (degreeSet (p ^ m + 1) 1) (degreeSet (p ^ m + 1) 2) := by
  rw [Set.disjoint_left]
  intro x h1 h3
  obtain ⟨k, k1, k2, rfl⟩ := mem_one (by omega) h1
  obtain ⟨j, j1, j2, hj⟩ := mem_two (by omega) h3
  have hj' := Int.cast_injective hj
  rw [Nat.add_sub_cancel] at hj' k2
  rcases Nat.lt_or_ge k (p ^ m) with hk | hk
  · have h := congrArg (Int.cast : ℤ → ZMod p) hj'
    rw [two_mod hp hm j1 j2, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_pow (by omega) (by omega))] at h
    exact unit_ne hp (neg_eq_zero.1 h.symm)
  · obtain rfl : k = p ^ m := by omega
    have := two_gt (by omega) j1 j2
    rw [Nat.choose_self] at hj'
    have h' := Int.ofNat.inj hj'
    omega

lemma partC (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (h8 : 8 ≤ p ^ m + 1) (i : ℕ) (hi : 3 ≤ i)
    (h2 : 2 * i ≤ p ^ m + 1) (hpi : ¬ p ∣ i - 2) :
    Disjoint (degreeSet (p ^ m + 1) 2) (degreeSet (p ^ m + 1) i) := by
  rw [Set.disjoint_left]
  intro x h1 h3
  obtain ⟨j, j1, j2, rfl⟩ := mem_two (by omega) h1
  have hpq : p ∣ p ^ m := dvd_pow_self p (by omega)
  have := dvd_of_mem hp (by omega) h2
    (fun k a b => by
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [Nat.choose_succ_succ]
      exact dvd_add (hp.dvd_choose_pow (by omega) (by omega))
        (hp.dvd_choose_pow (by omega) (by omega))) (fun h => hpi (by
      have e : i - 2 = p ^ m - (p ^ m + 1 - i + 1) := by omega
      rw [e]; exact Nat.dvd_sub hpq h)) _ h3
  rw [two_mod hp hm j1 j2] at this
  exact unit_ne hp (neg_eq_zero.1 this)

end W4e338963

theorem OMA.solution : type_of% @OMA.S_mo_338963_c2.main :=
  ⟨W4e338963.partA, fun p m hp hm h8 =>
    ⟨W4e338963.partB p m hp hm h8, W4e338963.partC p m hp hm h8⟩⟩
