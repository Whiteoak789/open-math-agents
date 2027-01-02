import OMAStatements.S_oeis_a088288
import Mathlib

/-!
# A088288: reduction to oriented canonical odd-length prime-digit pairs

A term of OEIS A088288 is a decimal palindromic prime `n` whose digits form a
two-element set `{a, b}` such that swapping `a` and `b` yields another prime
`swapDigits a b n`.

What is proved unconditionally here:
* Every term has odd decimal length at least `3` (even-length palindromes are
  divisible by `11`, leaving only `11` which has one distinct digit).
* Both digits `a, b` belong to `{1, 3, 7, 9}`, and the pair `{3, 9}` is
  impossible (all such numbers are multiples of `3` exceeding `3`).
* For every term, `n + swapDigits a b n = (a + b) * R_L`, where `R_L` is the
  base-10 repunit of length `L = (Nat.digits 10 n).length`, and hence
  `9 * (n + swapDigits a b n) = (a + b) * (10 ^ L - 1)`.
* Modulo `3`: for `{1, 7}`, `3` does not divide `L`; for each of the four mixed
  pairs `{1, 3}`, `{1, 9}`, `{3, 7}`, `{7, 9}`, `3` divides neither digit's
  multiplicity in `n`.
* Swapping `a` and `b` defines an involution on terms with digit set `{a, b}`
  that exchanges the two leading/trailing digits, so finiteness of each pair
  reduces to the single canonical orientation where the leading/trailing digit
  is fixed.

Remaining independent hypotheses:
* `H1`: finiteness of oriented `{1, 3}` terms (`head = 1`, odd `L >= 3`, `¬ 3 ∣ count 1`, `¬ 3 ∣ count 3`).
* `H2`: finiteness of oriented `{1, 7}` terms (`head = 1`, odd `L >= 3`, `¬ 3 ∣ L`).
* `H3`: finiteness of oriented `{1, 9}` terms (`head = 1`, odd `L >= 3`, `¬ 3 ∣ count 1`, `¬ 3 ∣ count 9`).
* `H4`: finiteness of oriented `{3, 7}` (`head = 3`) and `{7, 9}` (`head = 7`) terms (odd `L >= 3`, `¬ 3 ∣` both digit counts).
-/

namespace OMA.R_oeis_a088288_R1

open OMA.S_oeis_a088288

def H1 : Prop :=
  {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
    Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
    (Nat.digits 10 n).toFinset = {1, 3} ∧ (Nat.digits 10 n).headD 0 = 1 ∧
    ¬ 3 ∣ (Nat.digits 10 n).count 1 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 3 ∧
    (swapDigits 1 3 n).Prime}.Finite

def H2 : Prop :=
  {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
    Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
    (Nat.digits 10 n).toFinset = {1, 7} ∧ (Nat.digits 10 n).headD 0 = 1 ∧
    ¬ 3 ∣ (Nat.digits 10 n).length ∧
    (swapDigits 1 7 n).Prime}.Finite

def H3 : Prop :=
  {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
    Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
    (Nat.digits 10 n).toFinset = {1, 9} ∧ (Nat.digits 10 n).headD 0 = 1 ∧
    ¬ 3 ∣ (Nat.digits 10 n).count 1 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 9 ∧
    (swapDigits 1 9 n).Prime}.Finite

def H4 : Prop :=
  {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
    Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
    (((Nat.digits 10 n).toFinset = {3, 7} ∧ (Nat.digits 10 n).headD 0 = 3 ∧
      ¬ 3 ∣ (Nat.digits 10 n).count 7 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 3 ∧
      (swapDigits 3 7 n).Prime) ∨
     ((Nat.digits 10 n).toFinset = {7, 9} ∧ (Nat.digits 10 n).headD 0 = 7 ∧
      ¬ 3 ∣ (Nat.digits 10 n).count 7 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 9 ∧
      (swapDigits 7 9 n).Prime))}.Finite

lemma swapDigits_comm (a b n : ℕ) : swapDigits a b n = swapDigits b a n := by
  unfold swapDigits
  congr 1
  apply List.map_congr_left
  intro d _
  by_cases h1 : d = a <;> by_cases h2 : d = b <;> simp_all

lemma ofDigits_map_add (l : List ℕ) (f g : ℕ → ℕ) (c : ℕ)
    (hfg : ∀ d ∈ l, f d + g d = c) :
    Nat.ofDigits 10 (l.map f) + Nat.ofDigits 10 (l.map g) =
      c * Nat.ofDigits 10 (List.replicate l.length 1) := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hd : f d + g d = c := hfg d (by simp)
    have hds : ∀ x ∈ ds, f x + g x = c := fun x hx => hfg x (by simp [hx])
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, List.replicate_succ]
    have hih := ih hds
    linarith

lemma nine_mul_repunit (k : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate k 1) = 10 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
    omega

/-- Repunit sum identity: for any `n` whose decimal digits are `{a, b}` (`a ≠ b`),
`n + swapDigits a b n = (a + b) * R_L` where `R_L` is the length-`L` repunit. -/
theorem repunit_sum {a b n : ℕ} (hab : a ≠ b) (hs : (Nat.digits 10 n).toFinset = {a, b}) :
    n + swapDigits a b n = (a + b) * Nat.ofDigits 10 (List.replicate (Nat.digits 10 n).length 1) := by
  have h1 : Nat.ofDigits 10 ((Nat.digits 10 n).map id) = n := by
    simp [Nat.ofDigits_digits]
  conv_lhs =>
    arg 1
    rw [← h1]
  unfold swapDigits
  apply ofDigits_map_add
  intro d hd
  have hmem : d ∈ ({a, b} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · simp [id]
  · simp [id, Ne.symm hab, add_comm]

theorem nine_mul_repunit_sum {a b n : ℕ} (hab : a ≠ b) (hs : (Nat.digits 10 n).toFinset = {a, b}) :
    9 * (n + swapDigits a b n) = (a + b) * (10 ^ (Nat.digits 10 n).length - 1) := by
  rw [repunit_sum hab hs]
  calc 9 * ((a + b) * Nat.ofDigits 10 (List.replicate (Nat.digits 10 n).length 1))
      = (a + b) * (9 * Nat.ofDigits 10 (List.replicate (Nat.digits 10 n).length 1)) := by ring
    _ = (a + b) * (10 ^ (Nat.digits 10 n).length - 1) := by rw [nine_mul_repunit]

lemma altSum_append (l : List ℕ) (d : ℕ) :
    (l ++ [d]).foldr (fun (x : ℕ) (acc : ℤ) => (x : ℤ) - acc) 0 =
      l.foldr (fun (x : ℕ) (acc : ℤ) => (x : ℤ) - acc) 0 + if Even l.length then (d : ℤ) else -(d : ℤ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change (x : ℤ) - (xs ++ [d]).foldr (fun (y : ℕ) (acc : ℤ) => (y : ℤ) - acc) 0 =
      (x : ℤ) - xs.foldr (fun (y : ℕ) (acc : ℤ) => (y : ℤ) - acc) 0 +
        if Even (xs.length + 1) then (d : ℤ) else -(d : ℤ)
    rw [ih]
    by_cases h : Even xs.length
    · have ho : ¬ Even (xs.length + 1) := by
        intro he
        rcases h with ⟨k, hk⟩
        rcases he with ⟨m, hm⟩
        omega
      rw [if_pos h, if_neg ho]
      ring
    · have he : Even (xs.length + 1) := by
        rw [Nat.not_even_iff_odd] at h
        rcases h with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      rw [if_neg h, if_pos he]
      ring

lemma altSum_reverse (l : List ℕ) :
    l.reverse.foldr (fun (x : ℕ) (acc : ℤ) => (x : ℤ) - acc) 0 =
      if Even l.length then -(l.foldr (fun (x : ℕ) (acc : ℤ) => (x : ℤ) - acc) 0)
      else l.foldr (fun (x : ℕ) (acc : ℤ) => (x : ℤ) - acc) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.reverse_cons, altSum_append, List.length_reverse, List.length_cons, ih]
    change (if Even xs.length then -(xs.foldr (fun (y : ℕ) (acc : ℤ) => (y : ℤ) - acc) 0)
        else xs.foldr (fun (y : ℕ) (acc : ℤ) => (y : ℤ) - acc) 0) +
        (if Even xs.length then (x : ℤ) else -(x : ℤ)) =
      if Even (xs.length + 1) then -((x : ℤ) - xs.foldr (fun (y : ℕ) (acc : ℤ) => (y : ℤ) - acc) 0)
      else (x : ℤ) - xs.foldr (fun (y : ℕ) (acc : ℤ) => (y : ℤ) - acc) 0
    by_cases h : Even xs.length
    · have ho : ¬ Even (xs.length + 1) := by
        intro he
        rcases h with ⟨k, hk⟩
        rcases he with ⟨m, hm⟩
        omega
      rw [if_pos h, if_pos h, if_neg ho]
      ring
    · have he : Even (xs.length + 1) := by
        rw [Nat.not_even_iff_odd] at h
        rcases h with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      rw [if_neg h, if_neg h, if_pos he]
      ring

lemma eleven_dvd_of_even_palindrome (l : List ℕ)
    (hpal : l.reverse = l) (he : Even l.length) :
    11 ∣ Nat.ofDigits 10 l := by
  have hmod : ∀ xs : List ℕ,
      ((Nat.ofDigits (10 : ℕ) xs : ℕ) : ℤ) ≡
        xs.foldr (fun (x : ℕ) (acc : ℤ) => (x : ℤ) - acc) 0 [ZMOD 11] := by
    intro xs
    induction xs with
    | nil =>
      change (0 : ℤ) ≡ 0 [ZMOD 11]
      exact Int.ModEq.refl 0
    | cons x xs ih =>
      have hcast : ((Nat.ofDigits (10 : ℕ) (x :: xs) : ℕ) : ℤ) =
          (x : ℤ) + 10 * ((Nat.ofDigits (10 : ℕ) xs : ℕ) : ℤ) := by
        rw [Nat.ofDigits_cons]; push_cast; ring
      rw [hcast, List.foldr_cons]
      have h10 : (10 : ℤ) ≡ -1 [ZMOD 11] := by decide
      have hm := h10.mul ih
      have ha := (Int.ModEq.refl (x : ℤ)).add hm
      simpa [sub_eq_add_neg] using ha
  have hzero : l.foldr (fun (x : ℕ) (acc : ℤ) => (x : ℤ) - acc) 0 = 0 := by
    have hr := altSum_reverse l
    rw [hpal] at hr
    rw [if_pos he] at hr
    omega
  have hm := hmod l
  rw [hzero] at hm
  have hdvd : (11 : ℤ) ∣ ((Nat.ofDigits (10 : ℕ) l : ℕ) : ℤ) := by
    rw [Int.modEq_zero_iff_dvd] at hm
    exact hm
  exact Int.ofNat_dvd.mp hdvd

lemma odd_length_of_isTerm {n : ℕ} (h : IsTerm n) : Odd (Nat.digits 10 n).length := by
  rcases h with ⟨hp, hpal, a, b, hab, hs, _⟩
  by_contra ho
  have he := Nat.not_odd_iff_even.mp ho
  have hd : 11 ∣ n := by
    rw [← Nat.ofDigits_digits 10 n]
    exact eleven_dvd_of_even_palindrome (Nat.digits 10 n) hpal he
  have hn := (hp.eq_one_or_self_of_dvd 11 hd).resolve_left (by decide)
  subst n
  have hc := congrArg Finset.card hs
  rw [Finset.card_pair hab] at hc
  exact (by decide : (Nat.digits 10 11).toFinset.card ≠ 2) hc

lemma length_ge_three_of_isTerm {n : ℕ} (h : IsTerm n) : 3 ≤ (Nat.digits 10 n).length := by
  have ho := odd_length_of_isTerm h
  rcases h with ⟨_, _, a, b, hab, hs, _⟩
  have hcard : 2 ≤ (Nat.digits 10 n).length := by
    calc 2 = ({a, b} : Finset ℕ).card := (Finset.card_pair hab).symm
      _ = (Nat.digits 10 n).toFinset.card := by rw [← hs]
      _ ≤ (Nat.digits 10 n).length := List.toFinset_card_le _
  rcases ho with ⟨k, hk⟩
  omega

lemma ofDigits_ge_100 {l : List ℕ} (hlen : 3 ≤ l.length) (hlast : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    100 ≤ Nat.ofDigits 10 l := by
  have hpos : ∀ xs : List ℕ, (hxs : xs ≠ []) → xs.getLast hxs ≠ 0 → 0 < Nat.ofDigits 10 xs := by
    intro xs
    induction xs with
    | nil => intro hxs; exact absurd rfl hxs
    | cons u us ihu =>
      cases us with
      | nil => intro _ hu; simp at hu ⊢; omega
      | cons v vs =>
        intro _ huv
        have hv : 0 < Nat.ofDigits 10 (v :: vs) :=
          ihu (by simp) (by simpa [List.getLast_cons] using huv)
        have heq : Nat.ofDigits 10 (u :: v :: vs) = u + 10 * Nat.ofDigits 10 (v :: vs) := rfl
        omega
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | d :: f :: g :: rest =>
    have hne : g :: rest ≠ [] := by simp
    have hl : (g :: rest).getLast hne ≠ 0 := by
      have h0 : (d :: f :: g :: rest).getLast (by simp) ≠ 0 := hlast (by simp)
      simpa [List.getLast_cons] using h0
    have hg : 0 < Nat.ofDigits 10 (g :: rest) := hpos (g :: rest) hne hl
    have heq : Nat.ofDigits 10 (d :: f :: g :: rest) =
        d + 10 * (f + 10 * Nat.ofDigits 10 (g :: rest)) := rfl
    omega

lemma head_mem_1379_of_prime_len3 {n : ℕ} (hp : n.Prime) (hlen : 3 ≤ (Nat.digits 10 n).length) :
    (Nat.digits 10 n).headD 0 ∈ ({1, 3, 7, 9} : Finset ℕ) := by
  have hne : Nat.digits 10 n ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hlast : (Nat.digits 10 n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 (by
    intro h0; subst n; exact (by decide : ¬ Nat.Prime 0) hp)
  have hge : 100 ≤ n := by
    rw [← Nat.ofDigits_digits 10 n]
    exact ofDigits_ge_100 hlen (fun _ => hlast)
  cases hdg : Nat.digits 10 n with
  | nil => simp [hdg] at hlen
  | cons d ds =>
    have hd_lt : d < 10 := Nat.digits_lt_base (by omega) (by rw [hdg]; simp)
    have hn_eq : n = d + 10 * Nat.ofDigits 10 ds := by
      rw [← Nat.ofDigits_digits 10 n, hdg, Nat.ofDigits_cons]
    have h2 : ¬ 2 ∣ n := fun hdvd => by
      have := (hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)
      omega
    have h5 : ¬ 5 ∣ n := fun hdvd => by
      have := (hp.eq_one_or_self_of_dvd 5 hdvd).resolve_left (by decide)
      omega
    have hd2 : ¬ 2 ∣ d := fun h => h2 (by rw [hn_eq]; omega)
    have hd5 : ¬ 5 ∣ d := fun h => h5 (by rw [hn_eq]; omega)
    simp only [List.headD_cons, Finset.mem_insert, Finset.mem_singleton]
    omega

lemma ofDigits_mod_three (l : List ℕ) : Nat.ofDigits 10 l % 3 = l.sum % 3 := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simp only [Nat.ofDigits_cons, List.sum_cons]
    omega

lemma list_sum_two_digits (l : List ℕ) {a b : ℕ} (hab : a ≠ b)
    (hmem : ∀ d ∈ l, d = a ∨ d = b) :
    l.sum = a * l.count a + b * l.count b := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hds : ∀ x ∈ ds, x = a ∨ x = b := fun x hx => hmem x (by simp [hx])
    have ih' := ih hds
    rcases hmem d (by simp) with rfl | rfl
    · simp only [List.sum_cons, List.count_cons_self, List.count_cons_of_ne hab, ih']; ring
    · simp only [List.sum_cons, List.count_cons_self, List.count_cons_of_ne (Ne.symm hab), ih']; ring

lemma list_len_two_digits (l : List ℕ) {a b : ℕ} (hab : a ≠ b)
    (hmem : ∀ d ∈ l, d = a ∨ d = b) :
    l.length = l.count a + l.count b := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hds : ∀ x ∈ ds, x = a ∨ x = b := fun x hx => hmem x (by simp [hx])
    have ih' := ih hds
    rcases hmem d (by simp) with rfl | rfl
    · simp only [List.length_cons, List.count_cons_self, List.count_cons_of_ne hab, ih']; omega
    · simp only [List.length_cons, List.count_cons_self, List.count_cons_of_ne (Ne.symm hab), ih']; omega

lemma digits_swap_eq {a b n : ℕ} (hab : a ≠ b)
    (hs : (Nat.digits 10 n).toFinset = {a, b})
    (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) (hb : b ∈ ({1, 3, 7, 9} : Finset ℕ)) :
    Nat.digits 10 (swapDigits a b n) =
      (Nat.digits 10 n).map (fun d => if d = a then b else if d = b then a else d) := by
  unfold swapDigits
  apply Nat.digits_ofDigits 10 (by omega)
  · intro y hy
    rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
    have hm : d ∈ ({a, b} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ha hb
    rcases hm with rfl | rfl
    · simp only [↓reduceIte]; rcases hb with rfl | rfl | rfl | rfl <;> omega
    · simp only [if_neg (Ne.symm hab), ↓reduceIte]; rcases ha with rfl | rfl | rfl | rfl <;> omega
  · intro hne
    have hmem := List.getLast_mem hne
    rcases List.mem_map.mp hmem with ⟨d, hd, heq⟩
    have hm : d ∈ ({a, b} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ha hb
    rcases hm with rfl | rfl
    · simp only [↓reduceIte] at heq; rcases hb with rfl | rfl | rfl | rfl <;> omega
    · simp only [if_neg (Ne.symm hab), ↓reduceIte] at heq; rcases ha with rfl | rfl | rfl | rfl <;> omega

lemma swap_preserves_pair {a b n : ℕ} (hab : a ≠ b)
    (hpal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (hs : (Nat.digits 10 n).toFinset = {a, b})
    (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) (hb : b ∈ ({1, 3, 7, 9} : Finset ℕ)) :
    (Nat.digits 10 (swapDigits a b n)).reverse = Nat.digits 10 (swapDigits a b n) ∧
    (Nat.digits 10 (swapDigits a b n)).length = (Nat.digits 10 n).length ∧
    (Nat.digits 10 (swapDigits a b n)).toFinset = {a, b} ∧
    swapDigits a b (swapDigits a b n) = n := by
  let f : ℕ → ℕ := fun d => if d = a then b else if d = b then a else d
  have hdig : Nat.digits 10 (swapDigits a b n) = (Nat.digits 10 n).map f :=
    digits_swap_eq hab hs ha hb
  have hrev : (Nat.digits 10 (swapDigits a b n)).reverse = Nat.digits 10 (swapDigits a b n) := by
    rw [hdig, ← List.map_reverse, hpal]
  have hlen : (Nat.digits 10 (swapDigits a b n)).length = (Nat.digits 10 n).length := by
    rw [hdig, List.length_map]
  have hfin : (Nat.digits 10 (swapDigits a b n)).toFinset = {a, b} := by
    ext x
    rw [hdig, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hm : d ∈ ({a, b} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl <;> simp [f, Ne.symm hab]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have hbm : b ∈ Nat.digits 10 n := List.mem_toFinset.mp (by rw [hs]; simp)
        exact ⟨b, hbm, by simp [f, Ne.symm hab]⟩
      · have ham : a ∈ Nat.digits 10 n := List.mem_toFinset.mp (by rw [hs]; simp)
        exact ⟨a, ham, by simp [f]⟩
  have hinv : swapDigits a b (swapDigits a b n) = n := by
    change Nat.ofDigits 10 ((Nat.digits 10 (swapDigits a b n)).map f) = n
    rw [hdig, List.map_map]
    have hmap : (Nat.digits 10 n).map (f ∘ f) = Nat.digits 10 n := by
      have : (Nat.digits 10 n).map (f ∘ f) = (Nat.digits 10 n).map id := by
        apply List.map_congr_left
        intro d hd
        have hm : d ∈ ({a, b} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> simp [Function.comp, f, Ne.symm hab]
      simpa using this
    rw [hmap, Nat.ofDigits_digits]
  exact ⟨hrev, hlen, hfin, hinv⟩

lemma count_map_swap (l : List ℕ) {a b : ℕ} (hab : a ≠ b)
    (hmem : ∀ d ∈ l, d = a ∨ d = b) :
    (l.map (fun d => if d = a then b else if d = b then a else d)).count a = l.count b ∧
    (l.map (fun d => if d = a then b else if d = b then a else d)).count b = l.count a := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hds : ∀ x ∈ ds, x = a ∨ x = b := fun x hx => hmem x (by simp [hx])
    obtain ⟨ih1, ih2⟩ := ih hds
    rcases hmem d (by simp) with rfl | rfl
    · simp only [List.map_cons, ↓reduceIte]
      constructor
      · rw [List.count_cons_of_ne (Ne.symm hab), List.count_cons_of_ne hab, ih1]
      · rw [List.count_cons_self, List.count_cons_self, ih2]
    · simp only [List.map_cons, if_neg (Ne.symm hab), ↓reduceIte]
      constructor
      · rw [List.count_cons_self, List.count_cons_self, ih1]
      · rw [List.count_cons_of_ne hab, List.count_cons_of_ne (Ne.symm hab), ih2]

lemma digits_in_1379 {a b n : ℕ} (hab : a ≠ b)
    (hp : n.Prime) (hpal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (hlen : 3 ≤ (Nat.digits 10 n).length) (hs : (Nat.digits 10 n).toFinset = {a, b})
    (hsp : (swapDigits a b n).Prime) :
    a ∈ ({1, 3, 7, 9} : Finset ℕ) ∧ b ∈ ({1, 3, 7, 9} : Finset ℕ) := by
  have hmem_of_ne_zero : ∀ {x y : ℕ}, x ≠ y → (Nat.digits 10 n).toFinset = {x, y} →
      (Nat.digits 10 n).headD 0 = x ∨ (Nat.digits 10 n).headD 0 = y := by
    intro x y _ hxy
    cases hdg : Nat.digits 10 n with
    | nil => rw [hdg] at hlen; simp at hlen
    | cons d ds =>
      have hd : d ∈ ({x, y} : Finset ℕ) := by
        rw [← hxy]; exact List.mem_toFinset.mpr (by rw [hdg]; simp)
      simpa using hd
  have hhead_nz : ∀ x : ℕ, x ∈ Nat.digits 10 n → x ≠ 0 := by
    intro x hx hx0
    subst x
    have h0_mem : 0 ∈ ({a, b} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem
    have h10_contra : ∀ u : ℕ, (Nat.digits 10 n).headD 0 = u → (swapDigits u 0 n).Prime → False := by
      intro u hu hup
      cases hdg : Nat.digits 10 n with
      | nil => rw [hdg] at hlen; simp at hlen
      | cons d ds =>
        have hdu : d = u := by simpa [hdg] using hu
        have h10 : 10 ∣ swapDigits u 0 n := by
          unfold swapDigits
          rw [hdg, List.map_cons, hdu, Nat.ofDigits_cons]
          simp
        have heq : swapDigits u 0 n = 10 := ((hup.eq_one_or_self_of_dvd 10 h10).resolve_left (by decide)).symm
        exact (by decide : ¬ Nat.Prime 10) (heq ▸ hup)
    rcases hmem_of_ne_zero hab hs with hh | hh
    · rcases h0_mem with h0 | h0
      · have h1 := head_mem_1379_of_prime_len3 hp hlen
        rw [hh, ← h0] at h1; simp at h1
      · exact h10_contra a hh (by simpa [h0] using hsp)
    · rcases h0_mem with h0 | h0
      · exact h10_contra b hh (by rw [swapDigits_comm]; simpa [h0] using hsp)
      · have h1 := head_mem_1379_of_prime_len3 hp hlen
        rw [hh, ← h0] at h1; simp at h1
  have ha_nz : a ≠ 0 := hhead_nz a (List.mem_toFinset.mp (by rw [hs]; simp))
  have hb_nz : b ≠ 0 := hhead_nz b (List.mem_toFinset.mp (by rw [hs]; simp))
  have h1 := head_mem_1379_of_prime_len3 hp hlen
  let f : ℕ → ℕ := fun d => if d = a then b else if d = b then a else d
  have hdig : Nat.digits 10 (swapDigits a b n) = (Nat.digits 10 n).map f := by
    unfold swapDigits
    apply Nat.digits_ofDigits 10 (by omega)
    · intro y hy
      rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
      have hm : d ∈ ({a, b} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
      have hda : a < 10 := Nat.digits_lt_base (by omega) (List.mem_toFinset.mp (by rw [hs]; simp))
      have hdb : b < 10 := Nat.digits_lt_base (by omega) (List.mem_toFinset.mp (by rw [hs]; simp))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp [f, Ne.symm hab] <;> omega
    · intro hne hz
      rcases List.mem_map.mp (List.getLast_mem hne) with ⟨d, hd, heq⟩
      rw [hz] at heq
      have hm : d ∈ ({a, b} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp only [f, ↓reduceIte] at heq; exact hb_nz heq
      · simp only [f, if_neg (Ne.symm hab), ↓reduceIte] at heq; exact ha_nz heq
  have hlen' : 3 ≤ (Nat.digits 10 (swapDigits a b n)).length := by
    rw [hdig, List.length_map]; exact hlen
  have h2 := head_mem_1379_of_prime_len3 hsp hlen'
  rw [hdig] at h2
  rcases hmem_of_ne_zero hab hs with hh | hh
  · rw [hh] at h1
    cases hdg : Nat.digits 10 n with
    | nil => rw [hdg] at hlen; simp at hlen
    | cons d ds =>
      have hd : d = a := by simpa [hdg] using hh
      rw [hdg, List.map_cons, hd] at h2
      simp only [List.headD_cons, f, ↓reduceIte] at h2
      exact ⟨h1, h2⟩
  · rw [hh] at h1
    cases hdg : Nat.digits 10 n with
    | nil => rw [hdg] at hlen; simp at hlen
    | cons d ds =>
      have hd : d = b := by simpa [hdg] using hh
      rw [hdg, List.map_cons, hd] at h2
      simp only [List.headD_cons, f, if_neg (Ne.symm hab), ↓reduceIte] at h2
      exact ⟨h2, h1⟩

lemma mod3_conditions {a b n : ℕ} (hab : a ≠ b)
    (hp : n.Prime) (hlen : 3 ≤ (Nat.digits 10 n).length)
    (hs : (Nat.digits 10 n).toFinset = {a, b})
    (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) (hb : b ∈ ({1, 3, 7, 9} : Finset ℕ))
    (hsp : (swapDigits a b n).Prime) :
    ¬ (a = 3 ∧ b = 9) ∧ ¬ (a = 9 ∧ b = 3) ∧
    (a ∈ ({1, 7} : Finset ℕ) → b ∈ ({1, 7} : Finset ℕ) → ¬ 3 ∣ (Nat.digits 10 n).length) ∧
    (a ∈ ({1, 7} : Finset ℕ) → b ∈ ({3, 9} : Finset ℕ) →
      ¬ 3 ∣ (Nat.digits 10 n).count a ∧ ¬ 3 ∣ (Nat.digits 10 n).count b) := by
  have hmem : ∀ d ∈ Nat.digits 10 n, d = a ∨ d = b := fun d hd => by
    have hm : d ∈ ({a, b} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
    simpa using hm
  have hsum := list_sum_two_digits (Nat.digits 10 n) hab hmem
  have hlen_eq := list_len_two_digits (Nat.digits 10 n) hab hmem
  have hnot3 : ¬ 3 ∣ n := by
    intro h3
    have hne : Nat.digits 10 n ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hlast : (Nat.digits 10 n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 (by
      intro h0; subst n; exact (by decide : ¬ Nat.Prime 0) hp)
    have hge : 100 ≤ n := by
      rw [← Nat.ofDigits_digits 10 n]
      exact ofDigits_ge_100 hlen (fun _ => hlast)
    have := (hp.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)
    omega
  have hnot3_sum : ¬ 3 ∣ (Nat.digits 10 n).sum := by
    intro hd
    apply hnot3
    have hm := ofDigits_mod_three (Nat.digits 10 n)
    rw [Nat.ofDigits_digits] at hm
    omega
  have hdig := digits_swap_eq hab hs ha hb
  have hnot3_sw : ¬ 3 ∣ swapDigits a b n := by
    intro h3
    have hlen' : 3 ≤ (Nat.digits 10 (swapDigits a b n)).length := by
      rw [hdig, List.length_map]; exact hlen
    have hne' : Nat.digits 10 (swapDigits a b n) ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
    have hlast' : (Nat.digits 10 (swapDigits a b n)).getLast hne' ≠ 0 :=
      Nat.getLast_digit_ne_zero 10 (by intro h0; rw [h0] at hsp; exact (by decide : ¬ Nat.Prime 0) hsp)
    have hge' : 100 ≤ swapDigits a b n := by
      rw [← Nat.ofDigits_digits 10 (swapDigits a b n)]
      exact ofDigits_ge_100 hlen' (fun _ => hlast')
    have := (hsp.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)
    omega
  have hnot3_sum_sw : ¬ 3 ∣ (Nat.digits 10 (swapDigits a b n)).sum := by
    intro hd
    apply hnot3_sw
    have hm := ofDigits_mod_three (Nat.digits 10 (swapDigits a b n))
    rw [Nat.ofDigits_digits] at hm
    omega
  have hmem_sw : ∀ d ∈ Nat.digits 10 (swapDigits a b n), d = a ∨ d = b := by
    intro d hd
    rw [hdig, List.mem_map] at hd
    rcases hd with ⟨x, hx, rfl⟩
    rcases hmem x hx with rfl | rfl <;> simp [Ne.symm hab]
  have hsum_sw := list_sum_two_digits (Nat.digits 10 (swapDigits a b n)) hab hmem_sw
  obtain ⟨hc1, hc2⟩ := count_map_swap (Nat.digits 10 n) hab hmem
  rw [← hdig] at hc1 hc2
  rw [hc1, hc2] at hsum_sw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩; apply hnot3_sum; rw [hsum]; omega
  · rintro ⟨rfl, rfl⟩; apply hnot3_sum; rw [hsum]; omega
  · intro ha17 hb17 hd
    apply hnot3_sum
    rw [hsum]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha17 hb17
    rcases ha17 with rfl | rfl <;> rcases hb17 with rfl | rfl <;> omega
  · intro ha17 hb39
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha17 hb39
    constructor
    · intro hd; apply hnot3_sum; rw [hsum]
      rcases ha17 with rfl | rfl <;> rcases hb39 with rfl | rfl <;> omega
    · intro hd; apply hnot3_sum_sw; rw [hsum_sw]
      rcases ha17 with rfl | rfl <;> rcases hb39 with rfl | rfl <;> omega

lemma finite_pair_of_oriented {a b : ℕ} (hab : a ≠ b)
    (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) (hb : b ∈ ({1, 3, 7, 9} : Finset ℕ))
    (P : ℕ → Prop)
    (hP_swap : ∀ n, n.Prime → (Nat.digits 10 n).reverse = Nat.digits 10 n →
      Odd (Nat.digits 10 n).length → 3 ≤ (Nat.digits 10 n).length →
      (Nat.digits 10 n).toFinset = {a, b} → (swapDigits a b n).Prime →
      P n → P (swapDigits a b n))
    (hfin : {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
      Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
      (Nat.digits 10 n).toFinset = {a, b} ∧ (Nat.digits 10 n).headD 0 = a ∧
      (swapDigits a b n).Prime ∧ P n}.Finite) :
    {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
      Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
      (Nat.digits 10 n).toFinset = {a, b} ∧ (swapDigits a b n).Prime ∧ P n}.Finite := by
  refine (hfin.union (hfin.image (swapDigits a b))).subset ?_
  intro n hn
  rcases hn with ⟨hp, hpal, ho, hlen, hs, hsp, hPn⟩
  have hmem_head : (Nat.digits 10 n).headD 0 = a ∨ (Nat.digits 10 n).headD 0 = b := by
    cases hdg : Nat.digits 10 n with
    | nil => rw [hdg] at hlen; simp at hlen
    | cons d ds =>
      have hd : d ∈ ({a, b} : Finset ℕ) := by
        rw [← hs]; exact List.mem_toFinset.mpr (by rw [hdg]; simp)
      simpa using hd
  rcases hmem_head with hh | hh
  · exact Or.inl ⟨hp, hpal, ho, hlen, hs, hh, hsp, hPn⟩
  · right
    refine ⟨swapDigits a b n, ?_, ?_⟩
    · obtain ⟨hrev, hlen_eq, hfin_eq, hinv⟩ := swap_preserves_pair hab hpal hs ha hb
      have hdig := digits_swap_eq hab hs ha hb
      have hh' : (Nat.digits 10 (swapDigits a b n)).headD 0 = a := by
        cases hdg : Nat.digits 10 n with
        | nil => rw [hdg] at hlen; simp at hlen
        | cons d ds =>
          have hd : d = b := by simpa [hdg] using hh
          rw [hdig, hdg, List.map_cons, hd]
          simp [Ne.symm hab]
      refine ⟨hsp, hrev, ?_, ?_, hfin_eq, hh', ?_, hP_swap n hp hpal ho hlen hs hsp hPn⟩
      · rwa [hlen_eq]
      · rwa [hlen_eq]
      · rwa [hinv]
    · exact (swap_preserves_pair hab hpal hs ha hb).2.2.2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a088288.main := by
  intro h1 h2 h3 h4
  have h1' : {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
      Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
      (Nat.digits 10 n).toFinset = {1, 3} ∧ (swapDigits 1 3 n).Prime ∧
      (¬ 3 ∣ (Nat.digits 10 n).count 1 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 3)}.Finite := by
    apply finite_pair_of_oriented (by decide) (by decide) (by decide)
    · intro n _ _ _ _ hs _ ⟨hc1, hc3⟩
      have hdig := digits_swap_eq (a := 1) (b := 3) (n := n) (by decide) hs (by decide) (by decide)
      have hmem : ∀ d ∈ Nat.digits 10 n, d = 1 ∨ d = 3 := fun d hd => by
        have hm : d ∈ ({1, 3} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
        simpa using hm
      obtain ⟨e1, e2⟩ := count_map_swap (Nat.digits 10 n) (a := 1) (b := 3) (by decide) hmem
      rw [hdig, e1, e2]; exact ⟨hc3, hc1⟩
    · refine h1.subset ?_
      rintro n ⟨hp, hpal, ho, hlen, hs, hh, hsp, hc1, hc3⟩
      exact ⟨hp, hpal, ho, hlen, hs, hh, hc1, hc3, hsp⟩
  have h2' : {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
      Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
      (Nat.digits 10 n).toFinset = {1, 7} ∧ (swapDigits 1 7 n).Prime ∧
      ¬ 3 ∣ (Nat.digits 10 n).length}.Finite := by
    apply finite_pair_of_oriented (by decide) (by decide) (by decide)
    · intro n _ _ _ _ hs _ hl
      have hdig := digits_swap_eq (a := 1) (b := 7) (n := n) (by decide) hs (by decide) (by decide)
      rwa [hdig, List.length_map]
    · refine h2.subset ?_
      rintro n ⟨hp, hpal, ho, hlen, hs, hh, hsp, hl⟩
      exact ⟨hp, hpal, ho, hlen, hs, hh, hl, hsp⟩
  have h3' : {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
      Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
      (Nat.digits 10 n).toFinset = {1, 9} ∧ (swapDigits 1 9 n).Prime ∧
      (¬ 3 ∣ (Nat.digits 10 n).count 1 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 9)}.Finite := by
    apply finite_pair_of_oriented (by decide) (by decide) (by decide)
    · intro n _ _ _ _ hs _ ⟨hc1, hc9⟩
      have hdig := digits_swap_eq (a := 1) (b := 9) (n := n) (by decide) hs (by decide) (by decide)
      have hmem : ∀ d ∈ Nat.digits 10 n, d = 1 ∨ d = 9 := fun d hd => by
        have hm : d ∈ ({1, 9} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
        simpa using hm
      obtain ⟨e1, e2⟩ := count_map_swap (Nat.digits 10 n) (a := 1) (b := 9) (by decide) hmem
      rw [hdig, e1, e2]; exact ⟨hc9, hc1⟩
    · refine h3.subset ?_
      rintro n ⟨hp, hpal, ho, hlen, hs, hh, hsp, hc1, hc9⟩
      exact ⟨hp, hpal, ho, hlen, hs, hh, hc1, hc9, hsp⟩
  have h4_37 : {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
      Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
      (Nat.digits 10 n).toFinset = {3, 7} ∧ (swapDigits 3 7 n).Prime ∧
      (¬ 3 ∣ (Nat.digits 10 n).count 7 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 3)}.Finite := by
    apply finite_pair_of_oriented (by decide) (by decide) (by decide)
    · intro n _ _ _ _ hs _ ⟨hc7, hc3⟩
      have hdig := digits_swap_eq (a := 3) (b := 7) (n := n) (by decide) hs (by decide) (by decide)
      have hmem : ∀ d ∈ Nat.digits 10 n, d = 3 ∨ d = 7 := fun d hd => by
        have hm : d ∈ ({3, 7} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
        simpa using hm
      obtain ⟨e1, e2⟩ := count_map_swap (Nat.digits 10 n) (a := 3) (b := 7) (by decide) hmem
      rw [hdig, e1, e2]; exact ⟨hc3, hc7⟩
    · refine h4.subset ?_
      rintro n ⟨hp, hpal, ho, hlen, hs, hh, hsp, hc7, hc3⟩
      exact ⟨hp, hpal, ho, hlen, Or.inl ⟨hs, hh, hc7, hc3, hsp⟩⟩
  have h4_79 : {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
      Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
      (Nat.digits 10 n).toFinset = {7, 9} ∧ (swapDigits 7 9 n).Prime ∧
      (¬ 3 ∣ (Nat.digits 10 n).count 7 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 9)}.Finite := by
    apply finite_pair_of_oriented (by decide) (by decide) (by decide)
    · intro n _ _ _ _ hs _ ⟨hc7, hc9⟩
      have hdig := digits_swap_eq (a := 7) (b := 9) (n := n) (by decide) hs (by decide) (by decide)
      have hmem : ∀ d ∈ Nat.digits 10 n, d = 7 ∨ d = 9 := fun d hd => by
        have hm : d ∈ ({7, 9} : Finset ℕ) := by rw [← hs]; exact List.mem_toFinset.mpr hd
        simpa using hm
      obtain ⟨e1, e2⟩ := count_map_swap (Nat.digits 10 n) (a := 7) (b := 9) (by decide) hmem
      rw [hdig, e1, e2]; exact ⟨hc9, hc7⟩
    · refine h4.subset ?_
      rintro n ⟨hp, hpal, ho, hlen, hs, hh, hsp, hc7, hc9⟩
      exact ⟨hp, hpal, ho, hlen, Or.inr ⟨hs, hh, hc7, hc9, hsp⟩⟩
  refine ((((h1'.union h2').union h3').union h4_37).union h4_79).subset ?_
  intro n hn
  have ho := odd_length_of_isTerm hn
  have hlen := length_ge_three_of_isTerm hn
  rcases hn with ⟨hp, hpal, a, b, hab, hs, hsp⟩
  obtain ⟨ha, hb⟩ := digits_in_1379 hab hp hpal hlen hs hsp
  have hlt_cases : ∀ {x y : ℕ}, x < y → x ∈ ({1, 3, 7, 9} : Finset ℕ) →
      y ∈ ({1, 3, 7, 9} : Finset ℕ) → (Nat.digits 10 n).toFinset = {x, y} →
      (swapDigits x y n).Prime →
      n ∈ (({n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
              Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
              (Nat.digits 10 n).toFinset = {1, 3} ∧ (swapDigits 1 3 n).Prime ∧
              (¬ 3 ∣ (Nat.digits 10 n).count 1 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 3)} ∪
            {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
              Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
              (Nat.digits 10 n).toFinset = {1, 7} ∧ (swapDigits 1 7 n).Prime ∧
              ¬ 3 ∣ (Nat.digits 10 n).length}) ∪
           {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
              Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
              (Nat.digits 10 n).toFinset = {1, 9} ∧ (swapDigits 1 9 n).Prime ∧
              (¬ 3 ∣ (Nat.digits 10 n).count 1 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 9)}) ∪
          {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
              Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
              (Nat.digits 10 n).toFinset = {3, 7} ∧ (swapDigits 3 7 n).Prime ∧
              (¬ 3 ∣ (Nat.digits 10 n).count 7 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 3)} ∪
          {n : ℕ | n.Prime ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n ∧
              Odd (Nat.digits 10 n).length ∧ 3 ≤ (Nat.digits 10 n).length ∧
              (Nat.digits 10 n).toFinset = {7, 9} ∧ (swapDigits 7 9 n).Prime ∧
              (¬ 3 ∣ (Nat.digits 10 n).count 7 ∧ ¬ 3 ∣ (Nat.digits 10 n).count 9)} := by
    intro x y hxy hx hy hxy_s hxy_p
    have hm := mod3_conditions (Nat.ne_of_lt hxy) hp hlen hxy_s hx hy hxy_p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals try omega
    · left; left; left; left
      exact ⟨hp, hpal, ho, hlen, hxy_s, hxy_p, hm.2.2.2 (by decide) (by decide)⟩
    · left; left; left; right
      exact ⟨hp, hpal, ho, hlen, hxy_s, hxy_p, hm.2.2.1 (by decide) (by decide)⟩
    · left; left; right
      exact ⟨hp, hpal, ho, hlen, hxy_s, hxy_p, hm.2.2.2 (by decide) (by decide)⟩
    · left; right
      have hm' := mod3_conditions (a := 7) (b := 3) (n := n) (by decide) hp hlen
        (by rw [hxy_s, Finset.pair_comm]) (by decide) (by decide)
        (by rwa [swapDigits_comm])
      exact ⟨hp, hpal, ho, hlen, hxy_s, hxy_p, hm'.2.2.2 (by decide) (by decide)⟩
    · right
      have hm' := mod3_conditions (a := 7) (b := 9) (n := n) (by decide) hp hlen
        hxy_s (by decide) (by decide) hxy_p
      exact ⟨hp, hpal, ho, hlen, hxy_s, hxy_p, hm'.2.2.2 (by decide) (by decide)⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hlt_cases hlt ha hb hs hsp
  · exact hlt_cases hgt hb ha (by rw [hs, Finset.pair_comm]) (by rwa [swapDigits_comm])

end OMA.R_oeis_a088288_R1
