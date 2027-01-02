import OMAStatements.S_oeis_a268543_c2
import Mathlib

/-!
Source: https://oeis.org/A268543
Original authors: R. J. Mathar (2016), Peter Bala (2018)
Credit: @Genbox (PR #33347, v1 proof of `oeis-a268543`), @ivillar, @yhay81, @asieke

Part 1 proves directly from `(1 - P) * (1 - P)⁻¹ = 1` that the diagonal coefficient
`[x^n y^n z^n w^n]` of `1 / (1 - (y + z + x*z + x*w + x*y*w))` equals Peter Bala's (2018)
binomial sum `C(2n, n) * ∑_{k=0}^n C(n, k) * C(2n + k, k)`.
Part 2 reuses @Genbox's Zeilberger creative telescoping proof from PR #33347 (the v1 proof
of `oeis-a268543`) to prove R. J. Mathar's (2016) recurrence.
-/

namespace A268543C2Proof

open Nat Finset MvPowerSeries OMA.S_oeis_a268543_c2

/-! ### Part 1: Diagonal coefficient of `1 / (1 - P)` equals Peter Bala's binomial sum -/

noncomputable def F : MvPowerSeries (Fin 4) ℚ := (1 - P)⁻¹

lemma constantCoeff_one_sub_P : constantCoeff (1 - P) = 1 := by
  simp [P, constantCoeff_X]

lemma F_eq : F = 1 + P * F := by
  have h : (1 - P) * F = 1 :=
    MvPowerSeries.mul_inv_cancel (1 - P) (by rw [constantCoeff_one_sub_P]; norm_num)
  have h' : F - P * F = 1 := by simpa [sub_mul] using h
  exact eq_add_of_sub_eq h'

noncomputable def sub1 (d : Fin 4 →₀ ℕ) (s : Fin 4) : Fin 4 →₀ ℕ := d - Finsupp.single s 1

lemma sub1_apply (d : Fin 4 →₀ ℕ) (s t : Fin 4) :
    sub1 d s t = d t - if s = t then 1 else 0 := by
  simp [sub1, Finsupp.tsub_apply, Finsupp.single_apply]

lemma coeff_X_mul (s : Fin 4) (d : Fin 4 →₀ ℕ) (f : MvPowerSeries (Fin 4) ℚ) :
    coeff d (X s * f) = if 0 < d s then coeff (sub1 d s) f else 0 := by
  rw [X, coeff_monomial_mul, one_mul, sub1]
  simp [Finsupp.single_le_iff, Nat.succ_le_iff]

lemma coeff_X_mul_X_mul (s t : Fin 4) (hst : s ≠ t) (d : Fin 4 →₀ ℕ)
    (f : MvPowerSeries (Fin 4) ℚ) :
    coeff d (X s * (X t * f)) =
      if 0 < d s ∧ 0 < d t then coeff (sub1 (sub1 d s) t) f else 0 := by
  rw [coeff_X_mul, coeff_X_mul, sub1_apply, if_neg hst, Nat.sub_zero]
  split_ifs <;> first | rfl | omega

lemma coeff_X_mul_X_mul_X_mul (s t u : Fin 4) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (d : Fin 4 →₀ ℕ) (f : MvPowerSeries (Fin 4) ℚ) :
    coeff d (X s * (X t * (X u * f))) =
      if 0 < d s ∧ 0 < d t ∧ 0 < d u then coeff (sub1 (sub1 (sub1 d s) t) u) f else 0 := by
  rw [coeff_X_mul, coeff_X_mul_X_mul t u htu, sub1_apply, sub1_apply, if_neg hst, if_neg hsu,
    Nat.sub_zero, Nat.sub_zero]
  split_ifs <;> first | rfl | omega

lemma coeff_F_rec (d : Fin 4 →₀ ℕ) :
    coeff d F =
      (if d = 0 then 1 else 0) +
      (if 0 < d 1 then coeff (sub1 d 1) F else 0) +
      (if 0 < d 2 then coeff (sub1 d 2) F else 0) +
      (if 0 < d 0 ∧ 0 < d 2 then coeff (sub1 (sub1 d 0) 2) F else 0) +
      (if 0 < d 0 ∧ 0 < d 3 then coeff (sub1 (sub1 d 0) 3) F else 0) +
      (if 0 < d 0 ∧ 0 < d 1 ∧ 0 < d 3 then
        coeff (sub1 (sub1 (sub1 d 0) 1) 3) F else 0) := by
  conv_lhs => rw [F_eq]
  rw [P]
  simp only [add_mul, mul_assoc, map_add, coeff_one,
    coeff_X_mul_X_mul_X_mul (0 : Fin 4) 1 3 (by decide) (by decide) (by decide),
    coeff_X_mul_X_mul (0 : Fin 4) 2 (by decide),
    coeff_X_mul_X_mul (0 : Fin 4) 3 (by decide),
    coeff_X_mul]
  ring

def M (a b c d : ℕ) : ℚ :=
  ((a + b + c + d).factorial : ℚ) /
    ((a.factorial : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ) * (d.factorial : ℚ))

lemma M_pascal (a b c d : ℕ) (h : 0 < a + b + c + d) :
    M a b c d =
      (if 0 < a then M (a - 1) b c d else 0) +
      (if 0 < b then M a (b - 1) c d else 0) +
      (if 0 < c then M a b (c - 1) d else 0) +
      (if 0 < d then M a b c (d - 1) else 0) := by
  set n := a + b + c + d - 1 with hn_def
  have hn : a + b + c + d = n + 1 := by omega
  have ha : (if 0 < a then M (a - 1) b c d else 0) =
      (a : ℚ) * (n.factorial : ℚ) /
        ((a.factorial : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ) * (d.factorial : ℚ)) := by
    cases a with
    | zero => simp
    | succ a' =>
      have hsum : a' + b + c + d = n := by omega
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, M, hsum, Nat.factorial_succ]
      push_cast
      have : (a'.factorial : ℚ) ≠ 0 := by positivity
      have : (b.factorial : ℚ) ≠ 0 := by positivity
      have : (c.factorial : ℚ) ≠ 0 := by positivity
      have : (d.factorial : ℚ) ≠ 0 := by positivity
      have : ((a' : ℚ) + 1) ≠ 0 := by positivity
      field_simp
  have hb : (if 0 < b then M a (b - 1) c d else 0) =
      (b : ℚ) * (n.factorial : ℚ) /
        ((a.factorial : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ) * (d.factorial : ℚ)) := by
    cases b with
    | zero => simp
    | succ b' =>
      have hsum : a + b' + c + d = n := by omega
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, M, hsum, Nat.factorial_succ]
      push_cast
      have : (a.factorial : ℚ) ≠ 0 := by positivity
      have : (b'.factorial : ℚ) ≠ 0 := by positivity
      have : (c.factorial : ℚ) ≠ 0 := by positivity
      have : (d.factorial : ℚ) ≠ 0 := by positivity
      have : ((b' : ℚ) + 1) ≠ 0 := by positivity
      field_simp
  have hc : (if 0 < c then M a b (c - 1) d else 0) =
      (c : ℚ) * (n.factorial : ℚ) /
        ((a.factorial : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ) * (d.factorial : ℚ)) := by
    cases c with
    | zero => simp
    | succ c' =>
      have hsum : a + b + c' + d = n := by omega
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, M, hsum, Nat.factorial_succ]
      push_cast
      have : (a.factorial : ℚ) ≠ 0 := by positivity
      have : (b.factorial : ℚ) ≠ 0 := by positivity
      have : (c'.factorial : ℚ) ≠ 0 := by positivity
      have : (d.factorial : ℚ) ≠ 0 := by positivity
      have : ((c' : ℚ) + 1) ≠ 0 := by positivity
      field_simp
  have hd : (if 0 < d then M a b c (d - 1) else 0) =
      (d : ℚ) * (n.factorial : ℚ) /
        ((a.factorial : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ) * (d.factorial : ℚ)) := by
    cases d with
    | zero => simp
    | succ d' =>
      have hsum : a + b + c + d' = n := by omega
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, M, hsum, Nat.factorial_succ]
      push_cast
      have : (a.factorial : ℚ) ≠ 0 := by positivity
      have : (b.factorial : ℚ) ≠ 0 := by positivity
      have : (c.factorial : ℚ) ≠ 0 := by positivity
      have : (d'.factorial : ℚ) ≠ 0 := by positivity
      have : ((d' : ℚ) + 1) ≠ 0 := by positivity
      field_simp
  rw [ha, hb, hc, hd, M, hn, Nat.factorial_succ]
  have hcast : ((n : ℚ) + 1) = (a : ℚ) + (b : ℚ) + (c : ℚ) + (d : ℚ) := by
    exact_mod_cast hn.symm
  push_cast
  rw [hcast]
  ring

def T (i j k r : ℕ) : ℚ :=
  if r ≤ i ∧ r ≤ j then M r (i - r) (j - r) k else 0

lemma T_rec (i j k r : ℕ) (h : 0 < i + j + k) :
    T i j k r =
      (if 0 < j then T i (j - 1) k r else 0) +
      (if 0 < k then T i j (k - 1) r else 0) +
      (if 0 < i then T (i - 1) j k r else 0) +
      (if 0 < i ∧ 0 < j ∧ 0 < r then T (i - 1) (j - 1) k (r - 1) else 0) := by
  by_cases hr : r ≤ i ∧ r ≤ j
  · have hpos : 0 < r + (i - r) + (j - r) + k := by omega
    rw [T, if_pos hr, M_pascal r (i - r) (j - r) k hpos]
    have t1 : (if 0 < r then M (r - 1) (i - r) (j - r) k else 0) =
        if 0 < i ∧ 0 < j ∧ 0 < r then T (i - 1) (j - 1) k (r - 1) else 0 := by
      simp only [T]
      split_ifs with h1 h2 h3
      · rw [show i - 1 - (r - 1) = i - r by omega, show j - 1 - (r - 1) = j - r by omega]
      · omega
      · omega
      · omega
      · rfl
      · rfl
    have t2 : (if 0 < i - r then M r (i - r - 1) (j - r) k else 0) =
        if 0 < i then T (i - 1) j k r else 0 := by
      simp only [T]
      split_ifs with h1 h2 h3
      · rw [show i - r - 1 = i - 1 - r by omega]
      · omega
      · omega
      · omega
      · rfl
      · rfl
    have t3 : (if 0 < j - r then M r (i - r) (j - r - 1) k else 0) =
        if 0 < j then T i (j - 1) k r else 0 := by
      simp only [T]
      split_ifs with h1 h2 h3
      · rw [show j - r - 1 = j - 1 - r by omega]
      · omega
      · omega
      · omega
      · rfl
      · rfl
    have t4 : (if 0 < k then M r (i - r) (j - r) (k - 1) else 0) =
        if 0 < k then T i j (k - 1) r else 0 := by
      simp only [T, hr, and_self, ↓reduceIte]
    rw [t1, t2, t3, t4]
    ring
  · have h0 : T i j k r = 0 := by rw [T, if_neg hr]
    have h1 : (if 0 < j then T i (j - 1) k r else 0) = 0 := by
      split_ifs with hj
      · rw [T, if_neg (by omega)]
      · rfl
    have h2 : (if 0 < k then T i j (k - 1) r else 0) = 0 := by
      split_ifs with hk
      · rw [T, if_neg hr]
      · rfl
    have h3 : (if 0 < i then T (i - 1) j k r else 0) = 0 := by
      split_ifs with hi
      · rw [T, if_neg (by omega)]
      · rfl
    have h4 : (if 0 < i ∧ 0 < j ∧ 0 < r then T (i - 1) (j - 1) k (r - 1) else 0) = 0 := by
      split_ifs with hijr
      · rw [T, if_neg (by omega)]
      · rfl
    rw [h0, h1, h2, h3, h4]
    ring

def G (i j k : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (i + 1), T i j k r

lemma G_zero : G 0 0 0 = 1 := by
  simp [G, T, M]

lemma G_rec (i j k : ℕ) (h : 0 < i + j + k) :
    G i j k =
      (if 0 < j then G i (j - 1) k else 0) +
      (if 0 < k then G i j (k - 1) else 0) +
      (if 0 < i then G (i - 1) j k else 0) +
      (if 0 < i ∧ 0 < j then G (i - 1) (j - 1) k else 0) := by
  unfold G
  rw [Finset.sum_congr rfl fun r _ => T_rec i j k r h]
  simp only [Finset.sum_add_distrib]
  have s1 : ∑ r ∈ Finset.range (i + 1), (if 0 < j then T i (j - 1) k r else 0) =
      if 0 < j then ∑ r ∈ Finset.range (i + 1), T i (j - 1) k r else 0 := by
    split_ifs <;> simp
  have s2 : ∑ r ∈ Finset.range (i + 1), (if 0 < k then T i j (k - 1) r else 0) =
      if 0 < k then ∑ r ∈ Finset.range (i + 1), T i j (k - 1) r else 0 := by
    split_ifs <;> simp
  have s3 : ∑ r ∈ Finset.range (i + 1), (if 0 < i then T (i - 1) j k r else 0) =
      if 0 < i then ∑ r ∈ Finset.range (i - 1 + 1), T (i - 1) j k r else 0 := by
    cases i with
    | zero => simp
    | succ i' =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ]
      have h0 : T i' j k (i' + 1) = 0 := by simp [T]
      rw [h0, add_zero]
  have s4 : ∑ r ∈ Finset.range (i + 1),
        (if 0 < i ∧ 0 < j ∧ 0 < r then T (i - 1) (j - 1) k (r - 1) else 0) =
      if 0 < i ∧ 0 < j then ∑ r ∈ Finset.range (i - 1 + 1), T (i - 1) (j - 1) k r else 0 := by
    cases i with
    | zero => simp
    | succ i' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_pos, true_and, and_true, lt_self_iff_false, and_false, ↓reduceIte,
        Nat.add_sub_cancel, add_zero]
      split_ifs <;> simp
  rw [s1, s2, s3, s4]

def deg (d : Fin 4 →₀ ℕ) : ℕ := d 0 + d 1 + d 2 + d 3

lemma coeff_F_eq_zero_of_lt :
    ∀ N (d : Fin 4 →₀ ℕ), deg d = N → d 0 < d 3 → coeff d F = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro d hN hlt
    rw [coeff_F_rec d]
    have hd0 : d ≠ 0 := by
      intro h; subst h; simp at hlt
    rw [if_neg hd0]
    have t1 : (if 0 < d 1 then coeff (sub1 d 1) F else 0) = 0 := by
      split_ifs with h1
      · refine ih (deg (sub1 d 1)) ?_ _ rfl ?_
        all_goals simp [deg, sub1_apply] at hN ⊢; omega
      · rfl
    have t2 : (if 0 < d 2 then coeff (sub1 d 2) F else 0) = 0 := by
      split_ifs with h2
      · refine ih (deg (sub1 d 2)) ?_ _ rfl ?_
        all_goals simp [deg, sub1_apply] at hN ⊢; omega
      · rfl
    have t3 : (if 0 < d 0 ∧ 0 < d 2 then coeff (sub1 (sub1 d 0) 2) F else 0) = 0 := by
      split_ifs with h3
      · refine ih (deg (sub1 (sub1 d 0) 2)) ?_ _ rfl ?_
        all_goals simp [deg, sub1_apply] at hN ⊢; omega
      · rfl
    have t4 : (if 0 < d 0 ∧ 0 < d 3 then coeff (sub1 (sub1 d 0) 3) F else 0) = 0 := by
      split_ifs with h4
      · refine ih (deg (sub1 (sub1 d 0) 3)) ?_ _ rfl ?_
        all_goals simp [deg, sub1_apply] at hN ⊢; omega
      · rfl
    have t5 : (if 0 < d 0 ∧ 0 < d 1 ∧ 0 < d 3 then
        coeff (sub1 (sub1 (sub1 d 0) 1) 3) F else 0) = 0 := by
      split_ifs with h5
      · refine ih (deg (sub1 (sub1 (sub1 d 0) 1) 3)) ?_ _ rfl ?_
        all_goals simp [deg, sub1_apply] at hN ⊢; omega
      · rfl
    rw [t1, t2, t3, t4, t5]
    ring

lemma coeff_F_eq_G :
    ∀ N (d : Fin 4 →₀ ℕ), deg d = N → d 0 = d 3 → coeff d F = G (d 0) (d 1) (d 2) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro d hN heq
    by_cases hpos : 0 < d 0 + d 1 + d 2
    · have hd0 : d ≠ 0 := by
        intro h; subst h; simp at hpos
      rw [coeff_F_rec d, G_rec (d 0) (d 1) (d 2) hpos, if_neg hd0]
      have t1 : (if 0 < d 1 then coeff (sub1 d 1) F else 0) =
          if 0 < d 1 then G (d 0) (d 1 - 1) (d 2) else 0 := by
        split_ifs with h1
        · rw [ih (deg (sub1 d 1)) (by simp [deg, sub1_apply] at hN ⊢; omega) _ rfl
              (by simp [sub1_apply]; omega)]
          simp [sub1_apply]
        · rfl
      have t2 : (if 0 < d 2 then coeff (sub1 d 2) F else 0) =
          if 0 < d 2 then G (d 0) (d 1) (d 2 - 1) else 0 := by
        split_ifs with h2
        · rw [ih (deg (sub1 d 2)) (by simp [deg, sub1_apply] at hN ⊢; omega) _ rfl
              (by simp [sub1_apply]; omega)]
          simp [sub1_apply]
        · rfl
      have t3 : (if 0 < d 0 ∧ 0 < d 2 then coeff (sub1 (sub1 d 0) 2) F else 0) = 0 := by
        split_ifs with h3
        · exact coeff_F_eq_zero_of_lt _ _ rfl (by simp [sub1_apply]; omega)
        · rfl
      have t4 : (if 0 < d 0 ∧ 0 < d 3 then coeff (sub1 (sub1 d 0) 3) F else 0) =
          if 0 < d 0 then G (d 0 - 1) (d 1) (d 2) else 0 := by
        split_ifs with h4 h4'
        · rw [ih (deg (sub1 (sub1 d 0) 3)) (by simp [deg, sub1_apply] at hN ⊢; omega) _ rfl
              (by simp [sub1_apply]; omega)]
          simp [sub1_apply]
        · omega
        · omega
        · rfl
      have t5 : (if 0 < d 0 ∧ 0 < d 1 ∧ 0 < d 3 then
          coeff (sub1 (sub1 (sub1 d 0) 1) 3) F else 0) =
          if 0 < d 0 ∧ 0 < d 1 then G (d 0 - 1) (d 1 - 1) (d 2) else 0 := by
        split_ifs with h5 h5'
        · rw [ih (deg (sub1 (sub1 (sub1 d 0) 1) 3)) (by simp [deg, sub1_apply] at hN ⊢; omega) _ rfl
              (by simp [sub1_apply]; omega)]
          simp [sub1_apply]
        · omega
        · omega
        · rfl
      rw [t1, t2, t3, t4, t5]
      ring
    · have hd0 : d = 0 := by
        ext x
        fin_cases x <;> simp <;> omega
      subst hd0
      rw [coeff_F_rec 0]
      simp [G_zero]

/-! ### Part 2: Zeilberger telescoping proof of Mathar's recurrence (reused from @Genbox's v1 proof of `oeis-a268543`, PR #33347) -/

def B (n k : ℕ) : ℚ := (n.choose k : ℚ)

lemma D (N k M : ℕ) (h : M = N + 1) : B N k = B M k * ((M : ℚ) - k) / M := by
  subst h
  simp only [B]
  rcases lt_or_ge (N + 1) k with hk | hk
  · simp [choose_eq_zero_of_lt hk, choose_eq_zero_of_lt (show N < k by omega)]
  · have h1 := congrArg (Nat.cast : ℕ → ℚ) (choose_mul_succ_eq N k)
    push_cast [Nat.cast_sub hk] at h1 ⊢
    rw [eq_div_iff (by positivity)]
    linarith

lemma R (N k : ℕ) : B N (k + 1) = B N k * ((N : ℚ) - k) / ((k : ℚ) + 1) := by
  simp only [B]
  rcases lt_or_ge N k with hk | hk
  · simp [choose_eq_zero_of_lt hk, choose_eq_zero_of_lt (show N < k + 1 by omega)]
  · have h1 := congrArg (Nat.cast : ℕ → ℚ) (choose_succ_right_eq N k)
    push_cast [Nat.cast_sub hk] at h1 ⊢
    rw [eq_div_iff (by positivity)]
    linarith

lemma U (N k M : ℕ) (h : M = N + 1) : B M (k + 1) = B N k * (M : ℚ) / ((k : ℚ) + 1) := by
  subst h
  rw [R (N + 1) k, D N k (N + 1) rfl]
  push_cast
  field_simp

def c0 (m : ℚ) : ℚ := -4 * (m + 1) * (2 * m + 1) ^ 2 * (17 * m + 28)
def c1 (m : ℚ) : ℚ := 2 * (2 * m + 1) * (1207 * m ^ 3 + 4402 * m ^ 2 + 5021 * m + 1730)
def c2 (m : ℚ) : ℚ := -8 * (2 * m + 1) * (2 * m + 3) * (m + 2) * (17 * m + 11)
def PP (m k : ℚ) : ℚ :=
  17 * k ^ 2 * m ^ 2 + 45 * k ^ 2 * m + 22 * k ^ 2 + 731 * k * m ^ 3 + 2700 * k * m ^ 2
    + 3103 * k * m + 1074 * k + 2006 * m ^ 4 + 8523 * m ^ 3 + 12737 * m ^ 2 + 7878 * m + 1724

noncomputable def GZ (m k : ℕ) : ℚ :=
  (k : ℚ) ^ 2 * PP m k * B (m + 2) k * B (2 * m + k) k / (((m : ℚ) + 1) * ((m : ℚ) + 2))

lemma term (m k : ℕ) :
    c0 m * (B m k * B (2 * m + k) k) + c1 m * (B (m + 1) k * B (2 * (m + 1) + k) k)
    + c2 m * (B (m + 2) k * B (2 * (m + 2) + k) k) = GZ m (k + 1) - GZ m k := by
  simp only [GZ]
  rw [D m k (m + 1) rfl, D (m + 1) k (m + 2) rfl, R (m + 2) k, U (2 * m + k) k (2 * m + (k + 1)) (by ring),
    D (2 * m + k) k (2 * m + k + 1) rfl, D (2 * m + k + 1) k (2 * (m + 1) + k) (by ring),
    D (2 * (m + 1) + k) k (2 * m + k + 3) (by ring), D (2 * m + k + 3) k (2 * (m + 2) + k) (by ring)]
  unfold c0 c1 c2 PP
  push_cast
  field_simp
  ring

def SS (n N : ℕ) : ℚ := ∑ k ∈ range N, B n k * B (2 * n + k) k

lemma choose_cast_eq_factorial (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℚ) = (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial hk)
  push_cast at h
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  linarith

lemma G_diag_eq (n : ℕ) : G n n n = (centralBinom n : ℚ) * SS n (n + 1) := by
  rw [G, SS, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [T, M, B, centralBinom_eq_two_mul_choose]
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, if_pos ⟨Nat.sub_le n k, Nat.sub_le n k⟩]
  have h1 : n - (n - k) = k := Nat.sub_sub_self hkn
  have h2 : n - k + k + k + n = 2 * n + k := by omega
  rw [h1, h2]
  rw [choose_cast_eq_factorial (2 * n) n (by omega),
      choose_cast_eq_factorial n k hkn,
      choose_cast_eq_factorial (2 * n + k) k (by omega)]
  have h3 : 2 * n - n = n := by omega
  have h4 : 2 * n + k - k = 2 * n := by omega
  rw [h3, h4]
  have f1 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  have f2 : (n.factorial : ℚ) ≠ 0 := by positivity
  have f3 : (k.factorial : ℚ) ≠ 0 := by positivity
  have f4 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma a_eq (n N : ℕ) (h : n + 1 ≤ N) : a n = (centralBinom n : ℚ) * SS n N := by
  have hdiag : a n = G n n n := by
    unfold a
    change coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n)) F = G n n n
    have hcoeff := coeff_F_eq_G _ (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n)) rfl
      (by simp)
    simpa using hcoeff
  have hs : ∑ k ∈ range N, B n k * B (2 * n + k) k = ∑ k ∈ range (n + 1), B n k * B (2 * n + k) k :=
    (sum_subset (range_subset_range.mpr h) fun k _ hk => by
      have : n < k := by simpa using hk
      simp [B, choose_eq_zero_of_lt this]).symm
  rw [hdiag, G_diag_eq, SS, SS, hs]

lemma rec_sum (m : ℕ) : c0 m * SS m (m + 3) + c1 m * SS (m + 1) (m + 3) + c2 m * SS (m + 2) (m + 3) = 0 := by
  simp only [SS, mul_sum, ← sum_add_distrib]
  rw [sum_congr rfl fun k _ => term m k, sum_range_sub (GZ m)]
  simp [GZ, B]

end A268543C2Proof

open Nat A268543C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a268543_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]
  push_cast
  have hrec := rec_sum m
  unfold c0 c1 c2 at hrec
  have h1 : ((m : ℚ) + 1) * centralBinom (m + 1) = 2 * (2 * m + 1) * centralBinom m := by
    exact_mod_cast succ_mul_centralBinom_succ m
  have h2 : ((m : ℚ) + 2) * centralBinom (m + 2) = 2 * (2 * m + 3) * centralBinom (m + 1) := by
    exact_mod_cast succ_mul_centralBinom_succ (m + 1)
  rw [a_eq (m + 2) (m + 3) (by omega), a_eq (m + 1) (m + 3) (by omega), a_eq m (m + 3) (by omega)]
  refine mul_right_cancel₀ (show 2 * (2 * (m : ℚ) + 1) ≠ 0 by positivity) ?_
  linear_combination (-4 * (2 * (m : ℚ) + 1) ^ 2 * (17 * ((m : ℚ) + 2) - 6) * SS m (m + 3)) * h1
    + (4 * (2 * (m : ℚ) + 1) * ((m : ℚ) + 2) * (17 * ((m : ℚ) + 2) - 23) * SS (m + 2) (m + 3)) * h2
    + (-(centralBinom (m + 1) : ℚ)) * hrec
