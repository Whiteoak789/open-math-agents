import OMAStatements.S_arxiv_2512_24346_c2

/-!
# Integral numerators for the stationary probabilities of the finite k-chain

A proof of Conjecture 1 of Linusson and Özdemir, arXiv:2512.24346v2.
The integer in the numerator is in fact a multiple of k+1, as suggested by
Nyovelt's computations on Left to Solve.

Work on inverse permutations. Signed sums of directed transpositions give
commuting operators. Filtering them by inversions across blocks, and then
by a second grading, gives a bound on the support of every product. Applying
this bound to each prime power controls the denominators of joint eigenvalues.

Mixed continuants give the eigenvalues and their total paired mass. The
normalization uses one cyclic shift and a unique path to the longest element.
Finally a diagonal change of weights recovers the given transition rates.
All arguments, including the operator identities, are proved here.
-/

namespace FlagWeights

lemma depYes {c : Prop} [Decidable c] (hc : c) {α : Sort _} {a : c → α} {b : ¬c → α} :
    dite c a b = a hc := by simp [hc]

lemma depNo {c : Prop} [Decidable c] (hc : ¬c) {α : Sort _} {a : c → α} {b : ¬c → α} :
    dite c a b = b hc := by simp [hc]

lemma useTrue {c : Prop} [Decidable c] (hc : c) {α : Sort _} {a b : α} :
    (if c then a else b) = a := by simp [hc]

lemma useFalse {c : Prop} [Decidable c] (hc : ¬c) {α : Sort _} {a b : α} :
    (if c then a else b) = b := by simp [hc]

/-! ### Valuations and filtered products -/

section
open Finset Function
open scoped Classical
variable {ι : Type} {p : ℕ} {x y a b : ℚ}

def ord (p : ℕ) (x : ℚ) : ℚ := padicValRat p x

def AtLeast (p : ℕ) (a x : ℚ) : Prop := x ≠ 0 → a ≤ ord p x

lemma ord_mul [Fact p.Prime] (hx : x ≠ 0) (hy : y ≠ 0) :
    ord p (x * y) = ord p x + ord p y := by
  simp only [ord, padicValRat.mul hx hy, Int.cast_add]

lemma AtLeast.add [Fact p.Prime] (hx : AtLeast p a x) (hy : AtLeast p a y) :
    AtLeast p a (x + y) := by
  intro h
  by_cases ux : x = 0
  · simp only [ux, zero_add] at *
    exact hy h
  by_cases uy : y = 0
  · simp only [uy, add_zero] at *
    exact hx h
  apply le_trans (le_min (hx ux) (hy uy))
  unfold ord
  exact_mod_cast padicValRat.min_le_padicValRat_add (p := p) h

lemma AtLeast.mul [Fact p.Prime] (hx : AtLeast p a x) (hy : AtLeast p b y) :
    AtLeast p (a + b) (x * y) := by
  intro h
  have u := left_ne_zero_of_mul h
  have v := right_ne_zero_of_mul h
  rw [ord_mul u v]
  exact add_le_add (hx u) (hy v)

lemma AtLeast.sum [Fact p.Prime] {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, AtLeast p a (f i)) : AtLeast p a (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
    | empty => simp [AtLeast]
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem filtered_bound [Fintype ι] [Nonempty ι] [Fact p.Prime]
    (Q F : ι → ℚ) (c : ι → ι → ι → ℚ)
    (hq : ∀ v, Q v ≠ 0)
    (hm : ∀ u v, Q u * Q v = ∑ z, c u v z * Q z)
    (hf : ∀ u v z, AtLeast p (F u + F v - F z) (c u v z))
    (u : ι) : F u ≤ ord p (Q u) := by
  obtain ⟨v, _, hv⟩ := univ.exists_min_image (fun z => ord p (Q z) - F z) univ_nonempty
  have hs : AtLeast p (F u + ord p (Q v)) (Q u * Q v) := by
    rw [hm]
    apply AtLeast.sum
    intro z _ hn
    have hc := left_ne_zero_of_mul hn
    rw [ord_mul hc (hq z)]
    have hmz : ord p (Q v) - F v ≤ ord p (Q z) - F z := hv z (mem_univ z)
    linarith only [hmz, hf u v z hc]
  have t := hs (mul_ne_zero (hq u) (hq v))
  rw [ord_mul (hq u) (hq v)] at t
  exact le_of_add_le_add_right t

lemma integral_of_nonneg (h : ∀ p : ℕ, p.Prime → 0 ≤ ord p x) : ∃ a : ℤ, x = a := by
  refine ⟨x.num, ((Rat.den_eq_one_iff x).mp ?_).symm⟩
  by_contra he
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬(p : ℤ) ∣ x.num := fun hv => hp.ne_one ((x.reduced.coprime_dvd_left (Int.natCast_dvd.mp hv)).eq_one_of_dvd hd)
  have h0 : 0 ≤ padicValRat p x := by exact_mod_cast (show 0 ≤ ((padicValRat p x : ℤ) : ℚ) from h p hp)
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hn] at h0
  have hm := one_le_padicValNat_of_dvd (p := p) x.den_nz hd
  omega

lemma ord_prod [Fact p.Prime] (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ord p (∏ i ∈ s, f i) = ∑ i ∈ s, ord p (f i) := by
  induction s using Finset.induction_on with
    | empty => simp [ord]
    | @insert i s hi ih =>
      have h : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (mem_insert_of_mem hj)
      rw [prod_insert hi, sum_insert hi, ord_mul (hf i (mem_insert_self ..)) (prod_ne_zero_iff.mpr h), ih h]

lemma ord_fac [Fact p.Prime] {i n : ℕ} (hi : i < n) :
    ord p (i.factorial : ℚ) = ∑ j ∈ Ico 1 n, ((i / p ^ j : ℕ) : ℚ) := by
  rw [ord, padicValRat.of_nat, padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self p i) hi)]
  simp only [Nat.cast_sum, Int.cast_sum, Int.cast_natCast]

end

section
open Finset Function
open scoped Classical
variable {ι : Type} {p n m r : ℕ} {x y a b : ℚ}

lemma ord_nat [Fact p.Prime] (hm : 0 < m) (hmn : m < n) :
    ord p (m : ℚ) = ∑ j ∈ Ico 1 n, if p ^ j ∣ m then (1 : ℚ) else 0 := by
  have hlt := (padicValNat_le_nat_log (p := p) m).trans (Nat.log_le_self p m)
  have ht : (Ico 1 n).filter (fun j => p ^ j ∣ m) = Ico 1 (padicValNat p m + 1) := by
    ext j
    simp only [mem_filter, mem_Ico, padicValNat_dvd_iff_le hm.ne']
    omega
  rw [sum_boole, ht, Nat.card_Ico, Nat.add_sub_cancel, ord, padicValRat.of_nat]
  norm_cast

def superFac (n : ℕ) : ℕ := ∏ i : Fin n, i.val.factorial

def mass (p n : ℕ) (f : ℕ → ℕ) : ℚ :=
  ∑ j ∈ Ico 1 n, (f (p ^ j) : ℚ) / (p ^ j : ℕ)

def legPart (n r : ℕ) : ℕ := ∑ i : Fin n, i.val / r

lemma superFac_pos (n : ℕ) : 0 < superFac n := by
  exact prod_pos fun i _ => i.val.factorial_pos

lemma ord_superFac [hp : Fact p.Prime] (n : ℕ) :
    ord p (superFac n : ℚ) = ∑ j ∈ Ico 1 n, (legPart n (p ^ j) : ℚ) := by
  rw [superFac, Nat.cast_prod, ord_prod _ _ (by exact fun i _ => by exact_mod_cast i.val.factorial_ne_zero)]
  simp_rw [ord_fac (p := p) (n := n) (Fin.isLt _)]
  rw [sum_comm]
  simp only [legPart, Nat.cast_sum]

lemma pair_threshold [hp : Fact p.Prime] {f g : ℕ → ℕ}
    (h : ∀ r : ℕ, 0 < r → legPart n r * r ≤ f r + g r) :
    ord p (superFac n : ℚ) ≤ mass p n f + mass p n g := by
  rw [ord_superFac, mass, mass, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hr := pow_pos hp.out.pos j
  rw [← add_div, le_div_iff₀ (by exact_mod_cast hr)]
  exact_mod_cast h _ hr

theorem integral_pair [Fintype ι] (n : ℕ)
    (Q : ι → ℚ) (F : ι → ℕ → ℕ) (c : ι → ι → ι → ℚ)
    (hq : ∀ v, Q v ≠ 0)
    (hm : ∀ u v, Q u * Q v = ∑ z, c u v z * Q z)
    (hf : ∀ p : ℕ, p.Prime → ∀ u v z,
      AtLeast p (mass p n (F u) + mass p n (F v) - mass p n (F z)) (c u v z))
    (u v : ι) (h : ∀ r : ℕ, 0 < r → legPart n r * r ≤ F u r + F v r) :
    ∃ z : ℤ, Q u * Q v / (superFac n : ℚ) = z := by
  have : Nonempty ι := ⟨u⟩
  apply integral_of_nonneg
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hu := filtered_bound Q (fun t => mass p n (F t)) c hq hm (hf p hp) u
  have hv := filtered_bound Q (fun t => mass p n (F t)) c hq hm (hf p hp) v
  have hd : (superFac n : ℚ) ≠ 0 := by exact_mod_cast (superFac_pos n).ne'
  have ha := (pair_threshold (p := p) h).trans (add_le_add hu hv)
  rw [← ord_mul (hq u) (hq v)] at ha
  unfold ord at *
  rw [padicValRat.div (mul_ne_zero (hq u) (hq v)) hd, Int.cast_sub]
  exact sub_nonneg.mpr ha

end

/-! ### Polynomial parameters and prime power costs -/

section
open Finset Function
open scoped Classical
variable {ι : Type} {p n m r : ℕ} {x y a b : ℚ}

abbrev Expn (n : ℕ) := Fin n →₀ ℕ
abbrev Params (n : ℕ) := MvPolynomial (Fin n) ℤ

def parameter (i : Fin n) : ℚ := ((i.val * (n - i.val) : ℕ) : ℚ)

def specialize (n : ℕ) : Params n →+* ℚ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℚ) parameter

def toll (r : ℕ) (i : Fin n) : ℕ :=
  if i.val = 0 then 1 else
  (if r ∣ i.val then r else 0) + (if r ∣ n - i.val then r else 0)

def bill (d : Expn n) (r : ℕ) : ℕ := ∑ i, d i * toll r i

lemma ord_parameter [hp : Fact p.Prime] (i : Fin n) (hi : i.val ≠ 0) :
    ord p (parameter i) = mass p n (fun r => toll r i) := by
  have h : n - i.val ≠ 0 := by omega
  rw [parameter, Nat.cast_mul, ord_mul (by exact_mod_cast hi) (by exact_mod_cast h)]
  rw [ord_nat (by omega : 0 < i.val) i.isLt, ord_nat (by omega : 0 < n - i.val) (by omega : n - i.val < n)]
  rw [← sum_add_distrib, mass]
  apply sum_congr rfl
  intro j _
  have hn : ((p ^ j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (pow_pos hp.out.pos j).ne'
  dsimp only [toll, useFalse hi]
  split_ifs <;> simp only [Nat.cast_add, Nat.cast_zero, add_zero, zero_add, add_div, div_self hn, zero_div]

lemma ord_power [Fact p.Prime] (x : ℚ) (a : ℕ) :
    ord p (x ^ a) = (a : ℚ) * ord p x := by
  simp only [ord, padicValRat.pow, Int.cast_mul, Int.cast_natCast]

lemma ord_monomial [Fact p.Prime] (d : Expn n)
    (hd : ∏ i, parameter i ^ d i ≠ 0) :
    ord p (∏ i, parameter i ^ d i) = mass p n (bill d) := by
  rw [ord_prod _ _ (prod_ne_zero_iff.mp hd), mass]
  simp only [bill, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  rw [sum_comm (s := Ico 1 n)]
  apply sum_congr rfl
  intro i _
  rw [ord_power]
  by_cases hi : i.val = 0
  · have hz : d i = 0 := by
      by_contra hm
      have hu := prod_ne_zero_iff.mp hd i (mem_univ i)
      simp [parameter, hi, zero_pow hm] at hu
    simp [hz]
  rw [ord_parameter i hi, mass, mul_sum]
  simp only [mul_div_assoc]

lemma filtered_specialization [hp : Fact p.Prime] (P : Params n) (f g l : ℕ → ℕ)
    (h : ∀ d ∈ P.support, ∀ r : ℕ, 0 < r → f r + g r ≤ l r + bill d r) :
    AtLeast p (mass p n f + mass p n g - mass p n l) (specialize n P) := by
  change AtLeast p _ (MvPolynomial.eval₂ (Int.castRingHom ℚ) parameter P)
  rw [MvPolynomial.eval₂_eq']
  apply AtLeast.sum
  intro d hd hx
  rw [ord_mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx), ord_monomial d (right_ne_zero_of_mul hx)]
  have ha : 0 ≤ ord p (Int.castRingHom ℚ (AddMonoidAlgebra.coeff P d)) := by
    rw [Int.coe_castRingHom, ord, padicValRat.of_int]
    positivity
  refine le_trans ?_ (le_add_of_nonneg_left ha)
  rw [sub_le_iff_le_add', mass, mass, mass, mass, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h d hd _ (pow_pos hp.out.pos _)

end

/-! ### The two grids and the duality inequality -/

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n}

abbrev W (n : ℕ) := Equiv.Perm (Fin n)

def leftGrid (r : ℕ) (i : Fin n) : ℕ := r * (i.val / r)
def rightGrid (r : ℕ) (i : Fin n) : ℕ := n - r * (i.rev.val / r)
def level (r : ℕ) (i : Fin n) : ℕ := leftGrid r i + rightGrid r i
def lo (r : ℕ) (i : Fin n) : ℕ := max (leftGrid r i) (rightGrid r i - r)
def hi (r : ℕ) (i : Fin n) : ℕ := min (leftGrid r i + r) (rightGrid r i)

def invTerm (L : Fin n → ℕ) (u : W n) (a b : Fin n) : ℕ :=
  if L a < L b ∧ u b < u a then 1 else 0

def countInv (L : Fin n → ℕ) (u : W n) : ℕ :=
  ∑ b, ∑ a, invTerm L u a b

def len (u : W n) : ℕ := countInv Fin.val u

def dualW (u : W n) : W n := Fin.revPerm * u

lemma leftGrid_le (r : ℕ) (i : Fin n) : leftGrid r i ≤ i.val := by
  exact Nat.mul_div_le ..

lemma lt_leftGrid (hr : 0 < r) (i : Fin n) : i.val < leftGrid r i + r := by
  rw [leftGrid]
  have hm := Nat.mod_add_div i.val r
  have hl := Nat.mod_lt i.val hr
  omega

lemma rightGrid_data (hr : 0 < r) (i : Fin n) :
    i.val < rightGrid r i ∧ rightGrid r i ≤ i.val + r := by
  have hu := lt_leftGrid hr i.rev
  have hl := leftGrid_le r i.rev
  simp only [leftGrid, Fin.val_rev] at hu hl
  rw [rightGrid, Fin.val_rev]
  omega

lemma grid_data (hr : 0 < r) (i : Fin n) :
    lo r i ≤ i.val ∧ i.val < hi r i ∧ lo r i + hi r i = level r i := by
  have h1 := leftGrid_le r i
  have h2 := lt_leftGrid hr i
  have h3 := rightGrid_data hr i
  unfold lo hi level
  omega

lemma leftGrid_mono (n r : ℕ) : Monotone (leftGrid (n := n) r) := by
  intro i j h
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right h)

lemma rightGrid_mono (n r : ℕ) : Monotone (rightGrid (n := n) r) := by
  intro i j h
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.div_le_div_right (Fin.rev_le_rev.mpr h))) _

lemma level_mono (n r : ℕ) : Monotone (level (n := n) r) := by
  intro i j h
  exact Nat.add_le_add (leftGrid_mono n r h) (rightGrid_mono n r h)

lemma level_hi (hr : 0 < r) (h : level r i < level r j) : hi r i ≤ j.val := by
  have hij : i < j := lt_of_not_ge fun he => h.not_ge (level_mono n r he)
  have l := leftGrid_mono n r hij.le
  have t := rightGrid_mono n r hij.le
  unfold level at h
  rw [hi, min_le_iff]
  rcases lt_or_eq_of_le l with hx | hx
  · left
    have hb : i.val / r < j.val / r := lt_of_not_ge fun hh => hx.not_ge (Nat.mul_le_mul_left r hh)
    have hc := Nat.mul_le_mul_left r hb
    rw [Nat.mul_succ] at hc
    exact hc.trans (leftGrid_le r j)
  · right
    have hb : j.rev.val / r < i.rev.val / r := by
      by_contra! hh
      have ha : rightGrid r j ≤ rightGrid r i := Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hh) _
      omega
    have hc := Nat.mul_le_mul_left r hb
    rw [Nat.mul_succ] at hc
    have hl := rightGrid_data hr j
    simp only [rightGrid] at hl ⊢
    omega

lemma level_lo (hr : 0 < r) (h : level r i < level r j) : i.val < lo r j := by
  have hij : i < j := lt_of_not_ge fun he => h.not_ge (level_mono n r he)
  have l := leftGrid_mono n r hij.le
  have t := rightGrid_mono n r hij.le
  unfold level at h
  rw [lo, lt_max_iff]
  rcases lt_or_eq_of_le l with hx | hx
  · left
    have hb : i.val / r < j.val / r := lt_of_not_ge fun hh => hx.not_ge (Nat.mul_le_mul_left r hh)
    have hc := Nat.mul_le_mul_left r hb
    rw [Nat.mul_succ] at hc
    exact (lt_leftGrid hr i).trans_le hc
  · right
    have hb : j.rev.val / r < i.rev.val / r := by
      by_contra! hh
      have ha : rightGrid r j ≤ rightGrid r i := Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hh) _
      omega
    have hc := Nat.mul_le_mul_left r hb
    rw [Nat.mul_succ] at hc
    have hl := rightGrid_data hr i
    simp only [rightGrid] at hl ⊢
    omega

lemma cross_left (h : i.val < leftGrid r j) : level r i < level r j := by
  have hj := leftGrid_le r j
  have ht : i ≤ j := Fin.le_def.mpr (h.le.trans hj)
  exact Nat.add_lt_add_of_lt_of_le ((leftGrid_le r i).trans_lt h) (rightGrid_mono n r ht)

lemma inv_dual (L : Fin n → ℕ) (u : W n) (i j : Fin n) :
    invTerm L u i j + invTerm L (dualW u) i j = if L i < L j then 1 else 0 := by
  simp only [invTerm, dualW, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  by_cases h : L i < L j
  · have hn : u i ≠ u j := u.injective.ne (ne_of_apply_ne _ h.ne)
    rcases hn.lt_or_gt with h1 | h1 <;> simp [h, h1, h1.not_gt]
  simp [h]

lemma cross_lower (r : ℕ) (j : Fin n) :
    j.val / r * r ≤ ∑ i : Fin n, if level r i < level r j then 1 else 0 := by
  let x : Fin n := ⟨leftGrid r j, lt_of_le_of_lt (leftGrid_le r j) j.isLt⟩
  have h : Iio x ⊆ univ.filter (fun i : Fin n => level r i < level r j) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i, cross_left (Fin.lt_def.mp (mem_Iio.mp hi : i < x))⟩
  rw [sum_boole, Nat.cast_id, Nat.mul_comm]
  have hcard := card_le_card h
  rw [Fin.card_Iio] at hcard
  exact hcard

lemma dual_lower (u : W n) (r : ℕ) :
    legPart n r * r ≤ countInv (level r) u + countInv (level r) (dualW u) := by
  rw [legPart, sum_mul, countInv, countInv, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib]
  simp_rw [inv_dual]
  exact cross_lower r j

lemma filtered_pair (c : W n → W n → W n → Params n) (Q : W n → ℚ)
    (hq : ∀ v, Q v ≠ 0)
    (hm : ∀ u v, Q u * Q v = ∑ z, specialize n (c u v z) * Q z)
    (hf : ∀ u v z, ∀ d ∈ (c u v z).support, ∀ r : ℕ, 0 < r →
        countInv (level r) u + countInv (level r) v ≤ countInv (level r) z + bill d r)
    (u : W n) : ∃ z : ℤ, Q u * Q (dualW u) / (superFac n : ℚ) = z := by
  refine integral_pair n Q (fun t a => countInv (level a) t) (fun x y z => specialize n (c x y z)) hq hm ?_ u (dualW u) (fun r _ => dual_lower u r)
  intro p hp a b z
  have : Fact p.Prime := ⟨hp⟩
  exact filtered_specialization _ _ _ _ (hf a b z)

end

/-! ### The cost of a transposition -/

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n}

lemma grid_succ (a r : ℕ) :
    r * ((a + 1) / r) = r * (a / r) + if r ∣ a + 1 then r else 0 := by
  rw [Nat.succ_div, Nat.mul_add]
  split <;> simp

lemma level_step (r : ℕ) (h : j.val = i.val + 1) :
    level r j = level r i + toll r j := by
  have hrev : i.rev.val = j.rev.val + 1 := by simp only [Fin.val_rev]; omega
  have hlen : j.rev.val + 1 = n - j.val := by simp only [Fin.val_rev]; omega
  have h1 := grid_succ i.val r
  rw [← h] at h1
  have h2 := grid_succ j.rev.val r
  rw [← hrev] at h2
  have h3 := Nat.mul_div_le i.rev.val r
  have h4 := i.rev.isLt
  have hv : i.rev.val = n - j.val := hrev.trans hlen
  have hz : j.val ≠ 0 := by omega
  rw [level, level, toll, useFalse hz, ← hv]
  unfold leftGrid rightGrid
  omega

lemma adjacent_insert (h : i < j) (hk : j.val = k.val + 1) :
    Ioc i j = insert j (Ioc i k) := by
  ext t
  simp only [mem_insert, mem_Ioc]
  omega

lemma toll_sum (r : ℕ) (h : i ≤ j) :
    level r i + ∑ t ∈ Ioc i j, toll r t = level r j := by
  induction j using WellFoundedLT.induction with
    | ind j ih =>
    rcases h.eq_or_lt with he | hl
    · simp [he]
    let k : Fin n := ⟨j.val - 1, by omega⟩
    have hk : j.val = k.val + 1 := by dsimp [k]; omega
    have hne : j ∉ Ioc i k := fun hj => (show ¬ j ≤ k by omega) (mem_Ioc.mp hj).2
    have ht := ih k (by omega) (by omega)
    rw [adjacent_insert hl hk, sum_insert hne, level_step r hk]
    omega

end

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n} {u v : W n} {L : Fin n → ℕ}

def flipAt (u : W n) (a b : Fin n) : W n := u * Equiv.swap a b

@[simp] lemma flip_left (u : W n) (a b : Fin n) : flipAt u a b a = u b := by
  simp [flipAt]

@[simp] lemma flip_right (u : W n) (a b : Fin n) : flipAt u a b b = u a := by
  simp [flipAt]

lemma flip_else (u : W n) (ha : i ≠ a) (hb : i ≠ b) : flipAt u a b i = u i := by
  simp [flipAt, Equiv.swap_apply_of_ne_of_ne ha hb]

@[simp] lemma flip_twice (u : W n) (a b : Fin n) : flipAt (flipAt u a b) a b = u := by
  rw [flipAt, flipAt, mul_assoc, Equiv.swap_mul_self, mul_one]

def rest (a b : Fin n) : Finset (Fin n) := (univ.erase a).erase b

lemma mem_rest (h : i ∈ rest a b) : i ≠ a ∧ i ≠ b := by
  exact ⟨(mem_erase.mp (mem_erase.mp h).2).1, (mem_erase.mp h).1⟩

lemma sum_pair (h : a ≠ b) (f : Fin n → ℕ) :
    ∑ t, f t = f a + f b + ∑ t ∈ rest a b, f t := by
  rw [rest, add_assoc, add_sum_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ _⟩), add_sum_erase _ _ (mem_univ _)]

def fringe (L : Fin n → ℕ) (u : W n) (a b t : Fin n) : ℕ :=
  invTerm L u a t + invTerm L u b t + (invTerm L u t a + invTerm L u t b)

def spanCount (L : Fin n → ℕ) (a b t : Fin n) : ℕ :=
  (if L a ≤ L t ∧ L t < L b then 1 else 0) + (if L a < L t ∧ L t ≤ L b then 1 else 0)

lemma count_split (hab : a < b) (hL : L a ≤ L b) (u : W n) :
    countInv L u = invTerm L u a b + (∑ t ∈ rest a b, fringe L u a b t) +
      ∑ j ∈ rest a b, ∑ i ∈ rest a b, invTerm L u i j := by
  rw [countInv, sum_pair hab.ne]
  simp_rw [sum_pair hab.ne (fun i => invTerm L u i _)]
  have baa : invTerm L u b a = 0 := by simp [invTerm, hL.not_gt]
  have same (i : Fin n) : invTerm L u i i = 0 := by simp [invTerm]
  simp only [baa, same, fringe, sum_add_distrib]
  omega

def bonus (L : Fin n → ℕ) (u : W n) (a b t : Fin n) : ℕ :=
  if u a < u t ∧ u t < u b then spanCount L a b t else 0

lemma fringe_inc (hL : L a ≤ L b) (hu : u a < u b) (ht : i ∈ rest a b) :
    fringe L (flipAt u a b) a b i = fringe L u a b i + bonus L u a b i := by
  obtain ⟨ha, hb⟩ := mem_rest ht
  have hna := u.injective.ne ha
  have hnb := u.injective.ne hb
  simp only [fringe, invTerm, bonus, spanCount, flip_left, flip_right, flip_else u ha hb]
  rcases hna.lt_or_gt with h1 | h1
  · simp [h1, h1.not_gt, h1.trans hu, (h1.trans hu).not_gt]
  rcases hnb.lt_or_gt with h2 | h2
  · simp only [h1, h2, h1.not_gt, h2.not_gt, and_true, and_false, ite_true, ite_false, add_zero, zero_add]
    split_ifs <;> omega
  simp [h2, h2.not_gt, h1, h1.not_gt]

lemma count_inc (hab : a < b) (hL : L a ≤ L b) (hu : u a < u b) :
    countInv L (flipAt u a b) = countInv L u + (if L a < L b then 1 else 0) +
      ∑ t ∈ rest a b, bonus L u a b t := by
  rw [count_split hab hL, count_split hab hL u]
  have hcore : ∀ j ∈ rest a b, ∀ i ∈ rest a b, invTerm L (flipAt u a b) i j = invTerm L u i j := by
    intro j hj i hi
    rw [invTerm, invTerm, flip_else u (mem_rest hi).1 (mem_rest hi).2, flip_else u (mem_rest hj).1 (mem_rest hj).2]
  rw [sum_congr rfl (fun j hj => sum_congr rfl (hcore j hj))]
  rw [sum_congr rfl (fun i hi => fringe_inc hL hu hi), sum_add_distrib]
  have h0 : invTerm L u a b = 0 := by simp [invTerm, hu.not_gt]
  have h1 : invTerm L (flipAt u a b) a b = if L a < L b then 1 else 0 := by simp [invTerm, hu]
  omega

lemma grid_mono (h : level r i ≤ level r j) :
    lo r i ≤ lo r j ∧ hi r i ≤ hi r j := by
  have hx : leftGrid r i ≤ leftGrid r j ∧ rightGrid r i ≤ rightGrid r j := by
    rcases le_total i j with hij | hji
    · exact ⟨leftGrid_mono n r hij, rightGrid_mono n r hij⟩
    have ha := leftGrid_mono n r hji
    have hb := rightGrid_mono n r hji
    unfold level at h
    omega
  unfold lo hi
  omega

lemma strip_size {s : Finset (Fin n)} {x y : ℕ}
    (h : ∀ i ∈ s, x ≤ i.val ∧ i.val < y) : s.card ≤ y - x := by
  rw [← Nat.card_Ico]
  exact card_le_card_of_injOn Fin.val (fun i hi => mem_Ico.mpr (h i hi)) Fin.val_injective.injOn

lemma span_bound (hr : 0 < r) (hab : a < b) :
    (∑ t, spanCount (level r) a b t) + level r a ≤ level r b := by
  simp only [spanCount, sum_add_distrib, sum_boole, Nat.cast_id]
  have h1 : (univ.filter (fun t : Fin n => level r a ≤ level r t ∧ level r t < level r b)).card ≤ lo r b - lo r a := by
    apply strip_size
    intro t ht
    obtain ⟨h, h'⟩ := (mem_filter.mp ht).2
    exact ⟨(grid_mono h).1.trans (grid_data hr t).1, level_lo hr h'⟩
  have h2 : (univ.filter (fun t : Fin n => level r a < level r t ∧ level r t ≤ level r b)).card ≤ hi r b - hi r a := by
    apply strip_size
    intro t ht
    obtain ⟨h, h'⟩ := (mem_filter.mp ht).2
    exact ⟨level_hi hr h, (grid_data hr t).2.1.trans_le (grid_mono h').2⟩
  have hm := grid_mono (level_mono n r hab.le)
  have ha := grid_data hr a
  have hb := grid_data hr b
  omega

lemma cross_gain (hr : 0 < r) (hab : a < b) (hu : u a < u b) :
    countInv (level r) (flipAt u a b) + (if level r a < level r b then 1 else 0) ≤
    countInv (level r) u + ∑ i ∈ Ioc a b, toll r i := by
  have ht := toll_sum r hab.le
  have hs := span_bound hr hab
  rw [sum_pair hab.ne] at hs
  have e1 : spanCount (level r) a b a = (if level r a < level r b then 1 else 0) := by simp [spanCount]
  have e2 : spanCount (level r) a b b = (if level r a < level r b then 1 else 0) := by simp [spanCount]
  rw [e1, e2] at hs
  have hm : (∑ t ∈ rest a b, bonus (level r) u a b t) ≤ ∑ t ∈ rest a b, spanCount (level r) a b t := by
    apply sum_le_sum
    intro t _
    unfold bonus
    split <;> omega
  rw [count_inc hab (level_mono n r hab.le) hu]
  omega

lemma cross_step (hab : a < b) (h : Monotone L) (hu : u a < u b) :
    countInv L u + (if L a < L b then 1 else 0) ≤ countInv L (flipAt u a b) := by
  rw [count_inc hab (h hab.le) hu]
  exact Nat.le_add_right ..

lemma cross_equal (hab : a < b) (h : L a = L b) (u : W n) :
    countInv L (flipAt u a b) = countInv L u := by
  have he (w : W n) (hw : w a < w b) : countInv L (flipAt w a b) = countInv L w := by
    rw [count_inc hab h.le hw]
    have hz (t : Fin n) : bonus L w a b t = 0 := by
      simp only [bonus, spanCount, h]
      split_ifs <;> omega
    simp [h, hz]
  rcases (u.injective.ne hab.ne).lt_or_gt with h1 | h1
  · exact he u h1
  simpa only [flip_twice] using (he (flipAt u a b) (by simpa using h1)).symm

end

/-! ### Covers, cyclic arcs and generation by blocks -/

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n} {u v : W n} {L : Fin n → ℕ}

def between (x y z : Fin n) : Prop :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

def clearArc (u : W n) (a b : Fin n) : Prop :=
  ∀ t, a < t → t < b → ¬ between (u a) (u t) (u b)

def rises (u : W n) (a b : Fin n) : Prop :=
  a < b ∧ u a < u b ∧ clearArc u a b

lemma rises_iff (hab : a < b) (hu : u a < u b) :
    rises u a b ↔ ∀ t, a < t → t < b → ¬(u a < u t ∧ u t < u b) := by
  simp [rises, clearArc, between, hab, hu, hu.not_gt]

lemma len_rise (h : rises u a b) : len (flipAt u a b) = len u + 1 := by
  have hab := h.1
  have hu := h.2.1
  have hz (t : Fin n) : bonus Fin.val u a b t = 0 := by
    rw [bonus, spanCount]
    have hh := (rises_iff hab hu).mp h t
    let ht := u.injective
    have h1 : u a < u t → a ≠ t := fun h => ne_of_apply_ne _ h.ne
    have h2 : u t < u b → t ≠ b := fun h => ne_of_apply_ne _ h.ne
    split_ifs <;> omega
  rw [len, len, count_inc hab (Fin.le_def.mp hab.le) hu]
  simp [hz, Fin.lt_def.mp hab]

lemma len_lower (hab : a < b) (hu : u b < u a) : len (flipAt u a b) < len u := by
  have hx := cross_step hab (L := Fin.val) (fun _ _ h => h) (u := flipAt u a b) (by simpa using hu)
  simpa [Fin.lt_def.mp hab, len] using hx

lemma count_level_le (L : Fin n → ℕ) (h : Monotone L) (u : W n) :
    countInv L u ≤ len u := by
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro i _
  by_cases hi : L i < L j ∧ u j < u i
  · have hij : i < j := lt_of_not_ge fun hh => hi.1.not_ge (h hh)
    simp [invTerm, hi.1, hi.2, Fin.lt_def.mp hij]
  rw [invTerm, useFalse hi]
  omega

def ordered (L : Fin n → ℕ) (u : W n) : Prop :=
  ∀ a b, a < b → L a = L b → u a < u b

lemma ordered_const (u : W n) (h : ordered (fun _ => 0) u) : u = 1 := by
  have hs : StrictMono u := fun _ _ h' => h _ _ h' rfl
  ext i
  exact le_antisymm (hs.le_id i) (hs.id_le i)

def lexKey (u : W n) : Lex (Fin n → Fin n) := toLex u

lemma higher_left {t : Fin n} (ha : a < b) (ht : rises v t a) :
    lexKey (flipAt v a b) < lexKey (flipAt v t a) := by
  obtain ⟨hta, hvt, -⟩ := ht
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    change i < t at hi
    exact (flip_else v (hi.trans hta).ne ((hi.trans hta).trans ha).ne).trans
      (flip_else v hi.ne (hi.trans hta).ne).symm
  · change flipAt v a b t < flipAt v t a t
    rwa [flip_else v hta.ne (hta.trans ha).ne, flip_left]

lemma final_descent (hL : Monotone L) (hu : ¬ ordered L u) :
    ∃ a b, L a = L b ∧ rises (flipAt u a b) a b ∧
      ∀ t, L a = L t → rises (flipAt u a b) a t → t = b := by
  have hex : ∃ a b, a < b ∧ L a = L b ∧ u b < u a := by
    by_contra! hn
    apply hu
    intro a b h hl
    exact lt_of_le_of_ne (hn a b h hl) (u.injective.ne h.ne)
  obtain ⟨i, j, hij⟩ := hex
  obtain ⟨a, ha, hmax⟩ := exists_max_image (univ.filter fun a =>
    ∃ b, a < b ∧ L a = L b ∧ u b < u a) id ⟨i, mem_filter.mpr ⟨mem_univ _, j, hij⟩⟩
  obtain ⟨j, hj⟩ := (mem_filter.mp ha).2
  obtain ⟨b, hb, hlast⟩ := exists_max_image (univ.filter fun b =>
    a < b ∧ L a = L b ∧ u b < u a) id ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨hab, hl, hv⟩ := (mem_filter.mp hb).2
  have hs : ∀ t, a < t → t < b → u t < u b := by
    intro t hat htb
    by_contra! h
    have he : L t = L b := le_antisymm (hL htb.le) (hl ▸ hL hat.le)
    exact hat.not_ge (hmax t (mem_filter.mpr ⟨mem_univ _, b, htb, he,
      lt_of_le_of_ne h (u.injective.ne htb.ne')⟩))
  refine ⟨a, b, hl, (rises_iff hab (by simpa using hv)).2 ?_, ?_⟩
  · intro t hat htb
    rw [flip_left, flip_else u hat.ne' htb.ne]
    exact fun h => (hs t hat htb).not_gt h.1
  intro t ht h
  rcases lt_trichotomy t b with htb | e | hbt
  · have h' := h.2.1
    rw [flip_left, flip_else u h.1.ne' htb.ne] at h'
    exact ((hs t h.1 htb).not_gt h').elim
  · exact e
  · have hx : u a < u t := by
      by_contra! hn
      exact hbt.not_ge (hlast t (mem_filter.mpr ⟨mem_univ _, h.1, ht,
        lt_of_le_of_ne hn (u.injective.ne h.1.ne')⟩))
    exfalso
    apply h.2.2 b hab hbt
    rw [flip_left, flip_right, flip_else u h.1.ne' hbt.ne']
    exact Or.inl ⟨hv, hx⟩

theorem block_induct (hL : Monotone L) {P : W n → Prop}
    (start : ∀ u, ordered L u → P u)
    (step : ∀ v a b, L a = L b → rises v a b →
      (∀ t, L a = L t → rises v a t → t = b) →
      (∀ z, len z ≤ len v → P z) →
      (∀ t, L t = L a → rises v t a → P (flipAt v t a)) → P (flipAt v a b))
    (u : W n) : P u := by
  by_contra hn
  obtain ⟨w, hw, hmin⟩ := exists_min_image (univ.filter fun z => ¬ P z) len
    ⟨u, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  obtain ⟨z, hz, hmax⟩ := exists_max_image (univ.filter fun z => ¬ P z ∧ len z = len w)
    lexKey ⟨w, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2, rfl⟩⟩
  obtain ⟨hz', he⟩ := (mem_filter.mp hz).2
  obtain ⟨a, b, ha, hb, hlast⟩ := final_descent hL (fun h => hz' (start z h))
  have hlen := len_rise hb
  rw [flip_twice] at hlen
  apply hz'
  rw [← flip_twice z a b]
  apply step (flipAt z a b) a b ha hb hlast
  · intro x hx
    by_contra hp
    have h := hmin x (mem_filter.mpr ⟨mem_univ _, hp⟩)
    omega
  · intro t _ ht
    by_contra hp
    have h := higher_left hb.1 ht
    rw [flip_twice] at h
    exact h.not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _, hp, by rw [len_rise ht, ← hlen, he]⟩))

lemma len_one : len (1 : W n) = 0 := by
  unfold len countInv
  refine sum_eq_zero fun b _ => sum_eq_zero fun a _ => ?_
  exact useFalse fun h => (show a < b from h.1).not_gt h.2

lemma count_one (hL : Monotone L) : countInv L 1 = 0 := by
  have h := count_level_le L hL 1
  simpa [len_one] using h

lemma sorted_block (hL : Monotone L) (h : ordered L u) : countInv L u = len u := by
  unfold len countInv
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  unfold invTerm
  congr 1
  apply propext
  constructor
  · exact fun h => ⟨hL.reflect_lt h.1, h.2⟩
  · rintro ⟨hab, hv⟩
    exact ⟨lt_of_le_of_ne (hL (show a < b from hab).le) (fun he => (h a b hab he).not_gt hv), hv⟩

lemma ordered_iff (hL : Monotone L) : ordered L u ↔ countInv L u = len u := by
  refine ⟨sorted_block hL, fun h => ?_⟩
  by_contra hn
  obtain ⟨a, b, he, hr, -⟩ := final_descent hL hn
  have h1 := count_level_le L hL (flipAt u a b)
  rw [cross_equal hr.1 he, h] at h1
  have h2 := len_rise hr
  rw [flip_twice] at h2
  omega

lemma rises_ordered (hL : Monotone L) (hu : ordered L u) (h : rises u a b)
    (hl : L a < L b) : ordered L (flipAt u a b) := by
  apply (ordered_iff hL).2
  apply le_antisymm (count_level_le _ hL _)
  have hx := cross_step h.1 hL h.2.1
  rwa [sorted_block hL hu, useTrue hl, ← len_rise h] at hx

@[simp] lemma inv_image (u : W n) (a : Fin n) : u⁻¹ (u a) = a := by
  exact u.symm_apply_apply a

@[simp] lemma image_inv (u : W n) (a : Fin n) : u (u⁻¹ a) = a := by
  exact u.apply_symm_apply a

lemma left_descent (hu : u ≠ 1) :
    ∃ a b, a < b ∧ (u a).val = (u b).val + 1 := by
  cases n with
    | zero => exact (hu (Subsingleton.elim _ _)).elim
    | succ n => ?_
  by_contra! hn
  apply hu
  rw [← inv_eq_one]
  apply ordered_const
  have hs : StrictMono (u⁻¹ : W _) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t
    by_contra! h
    have h' := lt_of_le_of_ne h ((u⁻¹).injective.ne Fin.castSucc_lt_succ.ne')
    apply hn _ _ h'
    simp
  exact fun _ _ h _ => hs h

lemma reverse_rise (hab : a < b) (h : (u a).val = (u b).val + 1) :
    rises (flipAt u a b) a b := by
  apply (rises_iff hab (by rw [flip_left, flip_right]; omega)).2
  intro i _ _
  rw [flip_left, flip_right]
  omega

lemma ordered_prev (hL : Monotone L) (h : ordered L u) (hab : a < b)
    (hv : (u a).val = (u b).val + 1) :
    L a < L b ∧ ordered L (flipAt u a b) := by
  have hx := reverse_rise hab hv
  have he : L a < L b := lt_of_le_of_ne (hL hab.le) fun hl => by
    have := h a b hab hl
    omega
  refine ⟨he, (ordered_iff hL).2 ?_⟩
  have he' := count_inc hab he.le hx.2.1
  rw [flip_twice, useTrue he, sorted_block hL h] at he'
  have hg : ∑ t ∈ rest a b, bonus L (flipAt u a b) a b t = 0 := by
    refine sum_eq_zero fun t _ => ?_
    unfold bonus
    rw [flip_left, flip_right, useFalse]
    omega
  rw [hg] at he'
  have ht := len_rise hx
  rw [flip_twice] at ht
  omega

end

/-! ### Local relations -/

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n} {u v : W n} {L : Fin n → ℕ} {s t x y z : Fin n}

lemma flip_inv (u : W n) (a b x : Fin n) : (flipAt u a b)⁻¹ x = Equiv.swap a b (u⁻¹ x) := by
  simp [flipAt]

lemma flip_values (u : W n) (a b : Fin n) :
    Equiv.swap (u a) (u b) * u = flipAt u a b := by
  ext t
  simp [flipAt, Equiv.swap_apply_def, apply_ite u]

lemma perm_flip (s u : W n) (a b : Fin n) : s * flipAt u a b = flipAt (s * u) a b := by
  exact (mul_assoc s u (Equiv.swap a b)).symm

lemma flip_comm (u : W n) (a b : Fin n) : flipAt u a b = flipAt u b a := by
  unfold flipAt
  rw [Equiv.swap_comm]

lemma swap_near_lt (h : x.val = y.val + 1) (h1 : ¬(i = x ∧ j = y))
    (h2 : ¬(j = x ∧ i = y)) :
    Equiv.swap x y i < Equiv.swap x y j ↔ i < j := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

lemma inv_swap_left (u : W n) (x y : Fin n) : (Equiv.swap x y * u)⁻¹ x = u⁻¹ y := by
  simp

lemma inv_swap_right (u : W n) (x y : Fin n) : (Equiv.swap x y * u)⁻¹ y = u⁻¹ x := by
  simp

lemma near_compare (h : x.val = y.val + 1) (hu : u⁻¹ x < u⁻¹ y)
    (hf : (flipAt u a b)⁻¹ x < (flipAt u a b)⁻¹ y)
    (hi : a ≤ i) (hj : j ≤ b) (hij : i < j) (he : i = a ∨ j = b) :
    (Equiv.swap x y * u) i < (Equiv.swap x y * u) j ↔ u i < u j := by
  simp only [Equiv.Perm.mul_apply]
  apply swap_near_lt h
  · rintro ⟨rfl, rfl⟩
    simp only [flip_inv, inv_image, Equiv.swap_apply_def] at hf
    split_ifs at hf <;> omega
  · rintro ⟨rfl, rfl⟩
    simp only [inv_image] at hu
    exact hij.not_gt hu

lemma near_clear (h : x.val = y.val + 1) (hu : u⁻¹ x < u⁻¹ y)
    (hf : (flipAt u a b)⁻¹ x < (flipAt u a b)⁻¹ y) (hab : a < b) :
    clearArc (Equiv.swap x y * u) a b ↔ clearArc u a b := by
  unfold clearArc
  have he := near_compare h hu hf le_rfl le_rfl hab (.inl rfl)
  have hs := (Equiv.swap x y * u).injective.ne hab.ne
  have ht := u.injective.ne hab.ne
  have he' : (Equiv.swap x y * u) b < (Equiv.swap x y * u) a ↔ u b < u a := by omega
  apply forall_congr' fun t => ?_
  apply forall_congr' fun hat => ?_
  apply forall_congr' fun htb => ?_
  unfold between
  rw [near_compare h hu hf le_rfl htb.le hat (.inl rfl),
    near_compare h hu hf hat.le le_rfl htb (.inr rfl), he']

lemma near_blocked (h : x.val = y.val + 1) (hu : u⁻¹ x < u⁻¹ y)
    (hf : ¬ (flipAt u a b)⁻¹ x < (flipAt u a b)⁻¹ y) (hab : a < b)
    (he : ¬(u⁻¹ x = a ∧ u⁻¹ y = b)) :
    ¬ clearArc (Equiv.swap x y * u) a b := by
  have hs : (u⁻¹ x = a ∧ u⁻¹ y < b) ∨ (u⁻¹ y = b ∧ a < u⁻¹ x) := by
    simp only [flip_inv, Equiv.swap_apply_def] at hf
    split_ifs at hf <;> omega
  intro hc
  rcases hs with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · subst a
    have hx := hc _ hu hb
    have hy := (Equiv.swap x y * u).injective.ne hb.ne
    have hz := (Equiv.swap x y * u).injective.ne (hu.trans hb).ne
    simp only [between, Equiv.Perm.mul_apply, image_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at hx hy hz
    omega
  · subst b
    have hx := hc _ ha hu
    have hy := (Equiv.swap x y * u).injective.ne ha.ne
    have hz := (Equiv.swap x y * u).injective.ne (ha.trans hu).ne
    simp only [between, Equiv.Perm.mul_apply, image_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at hx hy hz
    omega

end

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n} {u v : W n} {L : Fin n → ℕ} {s t x y z : Fin n}
variable {R : Type} [CommRing R]

lemma near_blocked' (h : x.val = y.val + 1) (hu : ¬u⁻¹ x < u⁻¹ y)
    (hf : (flipAt u a b)⁻¹ x < (flipAt u a b)⁻¹ y) (hab : a < b)
    (he : ¬(u⁻¹ y = a ∧ u⁻¹ x = b)) : ¬ clearArc u a b := by
  have hne : x ≠ y := by omega
  have hu' := lt_of_le_of_ne (le_of_not_gt hu) ((u⁻¹).injective.ne hne.symm)
  have h1 := near_blocked (a := a) (b := b) (u := Equiv.swap x y * u) h
  rw [inv_swap_left, inv_swap_right] at h1
  have hp : ¬(flipAt (Equiv.swap x y * u) a b)⁻¹ x < (flipAt (Equiv.swap x y * u) a b)⁻¹ y := by
    rw [← perm_flip, inv_swap_left, inv_swap_right]
    exact hf.not_gt
  simpa [← mul_assoc] using h1 hu' hp hab he

abbrev Mat (n : ℕ) (R : Type) := Matrix (W n) (W n) R

def move (f : W n → W n) (w : W n → R) : Mat n R :=
  Matrix.of fun u v => if f u = v then w u else 0

@[simp] lemma move_apply (f : W n → W n) (w : W n → R) (u v : W n) :
    move f w u v = if f u = v then w u else 0 := by
  rfl

lemma move_mul (f : W n → W n) (w : W n → R) (A : Mat n R) (u v : W n) :
    (move f w * A) u v = w u * A (f u) v := by
  simp [Matrix.mul_apply, ite_mul]

def intervalQ (q : Fin n → R) (a b : Fin n) : R := ∏ i ∈ Ioc a b, q i

noncomputable def edgeWt (q : Fin n → R) (a b : Fin n) (u : W n) : R :=
  if a < b ∧ clearArc u a b then if u a < u b then 1 else intervalQ q a b else 0

noncomputable def edge (q : Fin n → R) (a b : Fin n) : Mat n R :=
  move (fun u => flipAt u a b) (edgeWt q a b)

def activePair (R : Type) [CommRing R] (x y : Fin n) (u : W n) : R :=
  if u⁻¹ x < u⁻¹ y then 1 else 0

def lowerOp (R : Type) [CommRing R] (x y : Fin n) : Mat n R :=
  move (fun u => Equiv.swap x y * u) (activePair R x y)

noncomputable def monoX (q : Fin n → R) (i : Fin n) : Mat n R :=
  ∑ j, (edge q i j - edge q j i)

def keyDiag (y : Fin n → R) (i : Fin n) : Mat n R :=
  Matrix.diagonal fun u => y (u i)

noncomputable def fullX (q y : Fin n → R) (i : Fin n) : Mat n R :=
  monoX q i + keyDiag y i

lemma edge_up (q : Fin n → R) (h : rises u a b) : edgeWt q a b u = 1 := by
  rw [edgeWt, useTrue ⟨h.1, h.2.2⟩, useTrue h.2.1]

lemma edge_empty (q : Fin n → R) (h : ¬a < b) : edge q a b = 0 := by
  ext u v
  simp [edge, edgeWt, h]

lemma lower_equal (h : x.val = y.val + 1) (q : Fin n → R) (u : W n) (hab : a < b)
    (he : ¬(u⁻¹ x = a ∧ u⁻¹ y = b)) (he' : ¬(u⁻¹ y = a ∧ u⁻¹ x = b)) :
    activePair R x y u * edgeWt q a b (Equiv.swap x y * u) =
      edgeWt q a b u * activePair R x y (flipAt u a b) := by
  unfold activePair edgeWt
  by_cases hu : u⁻¹ x < u⁻¹ y
  · by_cases hf : (flipAt u a b)⁻¹ x < (flipAt u a b)⁻¹ y
    · simp only [useTrue hu, useTrue hf, one_mul, mul_one, near_clear h hu hf hab,
        near_compare h hu hf le_rfl le_rfl hab (.inl rfl)]
    · simp only [useFalse hf, near_blocked h hu hf hab he, and_false, ite_false, mul_zero]
  · by_cases hf : (flipAt u a b)⁻¹ x < (flipAt u a b)⁻¹ y
    · simp only [useFalse hu, near_blocked' h hu hf hab he', and_false, ite_false, zero_mul]
    · simp only [useFalse hu, useFalse hf, zero_mul, mul_zero]

def pairDelta (R : Type) [CommRing R] (x y a b : Fin n) (u : W n) : R :=
  (if u⁻¹ x = a ∧ u⁻¹ y = b then 1 else 0) -
    (if u⁻¹ y = a ∧ u⁻¹ x = b then 1 else 0)

lemma lower_edge (h : x.val = y.val + 1) (q : Fin n → R) (hab : a < b) :
    lowerOp R x y * edge q a b - edge q a b * lowerOp R x y =
      Matrix.diagonal (pairDelta R x y a b) := by
  ext u v
  simp only [Matrix.sub_apply, lowerOp, edge, move_mul, move_apply, perm_flip, Matrix.diagonal_apply]
  by_cases he : u⁻¹ x = a ∧ u⁻¹ y = b
  · obtain ⟨e, e'⟩ := he
    rw [Equiv.Perm.inv_eq_iff_eq] at e e'
    subst x
    subst y
    rw [flip_values, edge_up q (reverse_rise hab h), flip_twice]
    simp [activePair, pairDelta, flip_inv, hab, hab.ne, hab.not_gt]
  by_cases he' : u⁻¹ y = a ∧ u⁻¹ x = b
  · obtain ⟨e, e'⟩ := he'
    rw [Equiv.Perm.inv_eq_iff_eq] at e e'
    subst x
    subst y
    have h' := reverse_rise (u := flipAt u a b) hab (by simpa using h)
    rw [flip_twice] at h'
    rw [Equiv.swap_comm, flip_values, edge_up q h', flip_twice]
    simp [activePair, pairDelta, flip_inv, hab, hab.ne, hab.not_gt]
    split <;> simp
  simp only [pairDelta, useFalse he, useFalse he', sub_zero, ite_self]
  simp only [mul_ite, mul_zero, lower_equal h q u hab he he', sub_self]

lemma lower_signed (h : x.val = y.val + 1) (q : Fin n → R) (a b : Fin n) :
    lowerOp R x y * (edge q a b - edge q b a) -
      (edge q a b - edge q b a) * lowerOp R x y =
        Matrix.diagonal (pairDelta R x y a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [edge_empty q hab.not_gt, sub_zero, lower_edge h q hab]
  · rw [sub_self, mul_zero, zero_mul, sub_zero]
    ext u v
    simp [Matrix.diagonal_apply, pairDelta, and_comm]
  · rw [edge_empty q hba.not_gt, zero_sub, mul_neg, neg_mul, ← neg_sub', lower_edge h q hba,
      Matrix.diagonal_neg]
    congr 1
    funext u
    simp only [pairDelta, neg_sub, and_comm]

def deltaVal (R : Type) [CommRing R] (x y z : Fin n) : R :=
  (if x = z then 1 else 0) - (if y = z then 1 else 0)

lemma lower_mono (h : x.val = y.val + 1) (q : Fin n → R) (i : Fin n) :
    lowerOp R x y * monoX q i - monoX q i * lowerOp R x y =
      keyDiag (deltaVal R x y) i := by
  unfold monoX keyDiag
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  simp_rw [lower_signed h q]
  ext u v
  by_cases hv : u = v
  · subst v
    simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, pairDelta, deltaVal, ite_and,
      sum_sub_distrib, sum_ite_irrel, sum_ite_eq, mem_univ, ite_true, sum_const_zero]
    simp only [Equiv.Perm.inv_eq_iff_eq]
  · simp [Matrix.sum_apply, hv]

lemma left_right_key (q y : Fin n → R) (i a b : Fin n) :
    (keyDiag y i * edge q a b - edge q a b * keyDiag y i) =
      (if i = a then keyDiag y a * edge q a b - edge q a b * keyDiag y a else 0) -
      (if i = b then keyDiag y a * edge q a b - edge q a b * keyDiag y a else 0) := by
  by_cases hab : a < b
  swap
  · simp [edge_empty q hab]
  by_cases hia : i = a
  · subst i
    simp [hab.ne]
  ext u v
  simp only [keyDiag, edge, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    move_apply, useFalse hia]
  by_cases hib : i = b
  · subst i
    simp only [ite_true, Matrix.zero_apply, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, move_apply]
    split
    · rename_i hv
      subst v
      rw [flip_left, flip_right]
      ring
    · ring
  rw [useFalse hib, Matrix.zero_apply]
  split
  · rename_i hv
    subst v
    rw [flip_else u hia hib]
    ring
  · ring

lemma key_mono_aux (q y : Fin n → R) (h : i ≠ j) :
    keyDiag y i * monoX q j - monoX q j * keyDiag y i =
      -(keyDiag y j * edge q j i - edge q j i * keyDiag y j) -
      (keyDiag y i * edge q i j - edge q i j * keyDiag y i) := by
  unfold monoX
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  have hs : ∀ k, keyDiag y i * (edge q j k - edge q k j) -
      (edge q j k - edge q k j) * keyDiag y i =
      (keyDiag y i * edge q j k - edge q j k * keyDiag y i) -
      (keyDiag y i * edge q k j - edge q k j * keyDiag y i) := by
    intro k
    rw [mul_sub, sub_mul]
    abel
  rw [sum_eq_single i]
  · rw [hs, left_right_key q y i j i, left_right_key q y i i j]
    simp [h]
  · intro k _ hk
    rw [hs, left_right_key q y i j k, left_right_key q y i k j]
    simp [h, hk.symm]
  · simp

lemma key_mono (q y : Fin n → R) (i j : Fin n) :
    keyDiag y i * monoX q j - monoX q j * keyDiag y i =
      keyDiag y j * monoX q i - monoX q i * keyDiag y j := by
  by_cases h : i = j
  · subst j
    rfl
  rw [key_mono_aux q y h, key_mono_aux q y (Ne.symm h)]
  abel

lemma lower_bracket (h : x.val = y.val + 1) (q : Fin n → R) (i j : Fin n) :
    Commute (lowerOp R x y) (monoX q i * monoX q j - monoX q j * monoX q i) := by
  have h1 := lower_mono h q i
  have h2 := lower_mono h q j
  have hk := key_mono q (deltaVal R x y) i j
  rw [← h1, ← h2] at hk
  unfold Commute SemiconjBy
  simp only [sub_mul, mul_sub, mul_assoc] at hk ⊢
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr hk)
  abel

end

/-! ### Strong connectivity from a telescoping circulation -/

section
open Finset Function
open scoped Classical
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}

def bias (u : W (k+1)) (j : Fin (k+1)) : ℤ :=
  ((u⁻¹ j).val : ℤ) - (u⁻¹ (j+1)).val

def hop (u : W (k+1)) (j : Fin (k+1)) : W (k+1) := Equiv.swap (j+1) j * u

lemma hop_twice (u : W (k+1)) (j : Fin (k+1)) : hop (hop u j) j = u := by
  simp [hop, ← mul_assoc]

def hopPerm (j : Fin (k+1)) : Equiv.Perm (W (k+1)) :=
  ⟨fun u => hop u j, fun u => hop u j, fun u => hop_twice u j, fun u => hop_twice u j⟩

lemma bias_hop (u : W (k+1)) (j : Fin (k+1)) : bias (hop u j) j = -bias u j := by
  rw [bias, hop, inv_swap_left, inv_swap_right, bias, neg_sub]

lemma bias_sum (u : W (k+1)) : ∑ j, bias u j = 0 := by
  unfold bias
  rw [sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (k+1))) (fun i => ((u⁻¹ i).val : ℤ))).symm

lemma bias_zero (f : W (k+1) → ℤ) :
    ∑ j, ∑ u, (f (hop u j) - f u) * bias u j = 0 := by
  have aux : ∑ j, ∑ u, f u * bias u j = 0 := by
    rw [sum_comm]
    simp [← mul_sum, bias_sum]
  simp only [sub_mul, sum_sub_distrib, aux, sub_zero]
  refine Eq.trans ?_ (neg_eq_zero.mpr aux)
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (hopPerm j) (fun u => f (hop u j) * bias u j)]
  change ∑ u, f (hop (hop u j) j) * bias (hop u j) j = _
  simp [hop_twice, bias_hop]

lemma hop_closed {P : W (k+1) → Prop}
    (hf : ∀ u j, P u → u⁻¹ (j+1) < u⁻¹ j → P (hop u j))
    (u : W (k+1)) (j : Fin (k+1)) (hp : P (hop u j)) (h : u⁻¹ (j+1) < u⁻¹ j) : P u := by
  let f : W (k+1) → ℤ := fun u => if P u then 1 else 0
  have ha : ∀ v i, 0 ≤ (f (hop v i) - f v) * bias v i := by
    intro v i
    by_cases hi : v⁻¹ (i+1) < v⁻¹ i
    · refine mul_nonneg ?_ (by unfold bias; omega)
      by_cases hv : P v
      · simp [f, hv, hf v i hv hi]
      · simp [f, hv]; split <;> decide
    · rcases eq_or_lt_of_le (le_of_not_gt hi) with he | he
      · simp [bias, he]
      refine mul_nonneg_of_nonpos_of_nonpos ?_ (by unfold bias; omega)
      by_cases hv : P (hop v i)
      · have h' := hf (hop v i) i hv (by rw [hop, inv_swap_left, inv_swap_right]; exact he)
        rw [hop_twice] at h'
        simp [f, h', hv]
      · simp [f, hv]; split <;> decide
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun v _ => ha v i)).mp
    (bias_zero f) j (mem_univ _)
  have hx := (sum_eq_zero_iff_of_nonneg (fun v _ => ha v j)).mp hz u (mem_univ _)
  by_contra hn
  simp only [f, useTrue hp, useFalse hn, sub_zero, one_mul, bias] at hx
  omega

lemma hop_lower (h : u ≠ 1) :
    ∃ j, u⁻¹ (j+1) < u⁻¹ j ∧ len (hop u j) < len u := by
  obtain ⟨a, b, hab, hv⟩ := left_descent h
  have hj : u b + 1 = u a := by
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (by have := Fin.val_last k; omega), hv]
  refine ⟨u b, ?_, ?_⟩
  · rwa [hj, inv_image, inv_image]
  · rw [hop, hj, flip_values]
    exact len_lower hab (by omega)

lemma hop_induct {P : W (k+1) → Prop}
    (hf : ∀ u j, P u → u⁻¹ (j+1) < u⁻¹ j → P (hop u j))
    (u : W (k+1)) : P u ↔ P 1 := by
  induction h : len u using Nat.strong_induction_on generalizing u with
    | h m ih => ?_
  by_cases he : u = 1
  · rw [he]
  obtain ⟨j, hj, hl⟩ := hop_lower he
  subst m
  rw [← ih _ hl _ rfl]
  exact ⟨fun hp => hf u j hp hj, fun hp => hop_closed hf u j hp hj⟩

lemma hop_all {P : W (k+1) → Prop}
    (hf : ∀ u j, P u → u⁻¹ (j+1) < u⁻¹ j → P (hop u j))
    (hp : P u) (v : W (k+1)) : P v := by
  exact (hop_induct hf v).2 ((hop_induct hf u).1 hp)

lemma cyclic_ne (hk : 0 < k) (j : Fin (k+1)) : j + 1 ≠ j := by
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_add_one] at h'
  have := Fin.val_last k
  split at h' <;> omega

end

/-! ### Weighted rotation and a scalar commutant -/

section
open Finset Function
open scoped Classical
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}
variable {R : Type} [CommRing R]

def cyc (k : ℕ) : W (k+1) := Equiv.addRight 1

@[simp] lemma cyc_apply (x : Fin (k+1)) : cyc k x = x+1 := by
  rfl

lemma cyc_inv (u : W (k+1)) (x : Fin (k+1)) : (cyc k * u)⁻¹ (x+1) = u⁻¹ x := by
  apply Equiv.Perm.inv_eq_iff_eq.mpr
  rw [Equiv.Perm.mul_apply, image_inv, cyc_apply]

@[simp] lemma cyc_inv_zero (u : W (k+1)) : (cyc k * u)⁻¹ 0 = u⁻¹ (Fin.last k) := by
  simpa using cyc_inv u (Fin.last k)

lemma cyc_between (x y z : Fin (k+1)) :
    between (x+1) (y+1) (z+1) ↔ between x y z := by
  have hl := Fin.val_last k
  simp only [between, Fin.lt_def, Fin.val_add_one]
  split_ifs <;> omega

lemma cyc_clear (u : W (k+1)) (a b : Fin (k+1)) :
    clearArc (cyc k * u) a b ↔ clearArc u a b := by
  simp only [clearArc, Equiv.Perm.mul_apply, cyc_apply, cyc_between]

def turnWt (q : Fin (k+1) → R) (u : W (k+1)) : R :=
  intervalQ q (u⁻¹ (Fin.last k)) (Fin.last k)

def turn (q : Fin (k+1) → R) : Mat (k+1) R :=
  move (fun u => cyc k * u) (turnWt q)

lemma interval_split {n : ℕ} {a b c : Fin n} (q : Fin n → R) (h : a ≤ b) (h' : b ≤ c) :
    intervalQ q a c = intervalQ q a b * intervalQ q b c := by
  unfold intervalQ
  rw [← Ioc_union_Ioc_eq_Ioc h h', prod_union]
  rw [Ioc_disjoint_Ioc]
  exact (min_le_left b c).trans (le_max_right a b)

lemma interval_nz {n : ℕ} [IsDomain R] (q : Fin n → R) (hq : ∀ i, i.val ≠ 0 → q i ≠ 0)
    (a b : Fin n) : intervalQ q a b ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact hq i (by have := (mem_Ioc.mp hi).1; omega)

lemma turn_nz [IsDomain R] (q : Fin (k+1) → R) (hq : ∀ i, i.val ≠ 0 → q i ≠ 0)
    (u : W (k+1)) : turnWt q u ≠ 0 := by
  exact interval_nz q hq _ _

lemma turn_edgeWt (q : Fin (k+1) → R) (a b : Fin (k+1)) (u : W (k+1)) :
    turnWt q u * edgeWt q a b (cyc k * u) = edgeWt q a b u * turnWt q (flipAt u a b) := by
  unfold edgeWt turnWt
  rw [cyc_clear, flip_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, cyc_apply, cyc_apply]
  by_cases h : a < b ∧ clearArc u a b
  swap
  · simp only [useFalse h, mul_zero, zero_mul]
  rw [useTrue h, useTrue h]
  have hne := u.injective.ne h.1.ne
  have hl := Fin.val_last k
  by_cases ha : u⁻¹ (Fin.last k) = a
  · rw [ha, Equiv.swap_apply_left, interval_split q h.1.le (Fin.le_last b)]
    rw [Equiv.Perm.inv_eq_iff_eq] at ha
    rw [← ha, Fin.last_add_one, useFalse (show ¬Fin.last k < u b by omega),
      useTrue (show 0 < u b + 1 by rw [Fin.lt_def, Fin.val_zero, Fin.val_add_one]; split <;> omega), mul_one]
  by_cases hb : u⁻¹ (Fin.last k) = b
  · rw [hb, Equiv.swap_apply_right, interval_split q h.1.le (Fin.le_last b)]
    rw [Equiv.Perm.inv_eq_iff_eq] at hb
    rw [← hb, Fin.last_add_one, useTrue (show u a < Fin.last k by omega),
      useFalse (show ¬u a + 1 < 0 by exact not_lt_of_ge (Fin.zero_le _)), one_mul, mul_comm]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, mul_comm]
  rw [Equiv.Perm.inv_eq_iff_eq] at ha hb
  have he : u a + 1 < u b + 1 ↔ u a < u b := by
    rw [Fin.lt_def, Fin.val_add_one, Fin.val_add_one, useFalse (Ne.symm ha), useFalse (Ne.symm hb)]
    omega
  simp only [he]

lemma turn_edge (q : Fin (k+1) → R) (a b : Fin (k+1)) :
    Commute (turn q) (edge q a b) := by
  unfold Commute SemiconjBy
  ext u v
  simp only [turn, edge, move_mul, move_apply, perm_flip, mul_ite, turn_edgeWt, mul_zero]

lemma turn_mono (q : Fin (k+1) → R) (i : Fin (k+1)) : Commute (turn q) (monoX q i) := by
  unfold Commute SemiconjBy monoX
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun j _ => ((turn_edge q i j).sub_right (turn_edge q j i)).eq

end

section
open Finset Function
open scoped Classical
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}
variable {R : Type} [CommRing R]
variable {A : Mat (k+1) R} {q : Fin (k+1) → R}

lemma commute_move_entry {n : ℕ} {B : Mat n R} {f : W n → W n} {w : W n → R}
    (hf : Injective f) (hc : Commute (move f w) B) (s t : W n) :
    B s t * w t = w s * B (f s) (f t) := by
  rw [← move_mul, hc.eq, Matrix.mul_apply]
  simp only [move_apply, hf.eq_iff, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

lemma commute_turn_entry (hc : Commute (turn q) A) (u v : W (k+1)) :
    A u v * turnWt q v = turnWt q u * A (cyc k * u) (cyc k * v) := by
  exact commute_move_entry (fun _ _ h => mul_left_cancel h) hc u v

lemma commute_lower_entry (hc : Commute (lowerOp R x y) A)
    (ha : A u v ≠ 0) (hv : v⁻¹ x < v⁻¹ y) :
    u⁻¹ x < u⁻¹ y ∧ A (Equiv.swap x y * u) (Equiv.swap x y * v) ≠ 0 := by
  have h := commute_move_entry (fun _ _ h => mul_left_cancel h) hc u v
  simp only [activePair, useTrue hv, mul_one] at h
  by_cases hu : u⁻¹ x < u⁻¹ y
  · rw [useTrue hu, one_mul] at h
    exact ⟨hu, h ▸ ha⟩
  · rw [useFalse hu, zero_mul] at h
    exact (ha h).elim

lemma cyc_hop (u : W (k+1)) :
    cyc k * hop u (Fin.last k) = Equiv.swap 1 0 * (cyc k * u) := by
  have he : cyc k 0 = 1 := by simp
  have ht : cyc k (Fin.last k) = 0 := by simp
  have hh := flip_values (cyc k) 0 (Fin.last k)
  rw [he, ht, flipAt] at hh
  rw [hop, Fin.last_add_one, ← mul_assoc, ← hh, mul_assoc]

lemma commute_turn_nz [IsDomain R] (hq : ∀ i, i.val ≠ 0 → q i ≠ 0)
    (hc : Commute (turn q) A) (u v : W (k+1)) :
    A (cyc k * u) (cyc k * v) ≠ 0 ↔ A u v ≠ 0 := by
  have h := commute_turn_entry hc u v
  have h1 := turn_nz q hq v
  have h2 := turn_nz q hq u
  constructor
  · intro ha hz
    exact mul_ne_zero h2 ha (by rw [← h, hz, zero_mul])
  · intro ha hz
    exact mul_ne_zero ha h1 (by rw [h, hz, mul_zero])

end

section
open Finset Function
open scoped Classical
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}
variable {R : Type} [CommRing R]
variable {A : Mat (k+1) R} {q : Fin (k+1) → R}
variable [IsDomain R]

lemma val_one (hk : 0 < k) : (1 : Fin (k+1)).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

lemma cyc_inv_one (u : W (k+1)) : (cyc k * u)⁻¹ 1 = u⁻¹ 0 := by
  simpa using cyc_inv u 0

lemma commute_active (hk : 0 < k) (hq : ∀ i, i.val ≠ 0 → q i ≠ 0)
    (hc : Commute (turn q) A)
    (hl : ∀ x y : Fin (k+1), x.val = y.val + 1 → Commute (lowerOp R x y) A)
    (ha : A u v ≠ 0) (h : v⁻¹ (j+1) < v⁻¹ j) :
    u⁻¹ (j+1) < u⁻¹ j ∧ A (hop u j) (hop v j) ≠ 0 := by
  rcases lt_or_eq_of_le (Fin.le_last j) with hj | rfl
  · exact commute_lower_entry (hl _ _ (Fin.val_add_one_of_lt hj)) ha h
  rw [Fin.last_add_one] at h ⊢
  have hv : (cyc k * v)⁻¹ 1 < (cyc k * v)⁻¹ 0 := by rwa [cyc_inv_one, cyc_inv_zero]
  have hs := commute_lower_entry (hl 1 0 (by rw [val_one hk, Fin.val_zero]))
    ((commute_turn_nz hq hc u v).2 ha) hv
  rwa [cyc_inv_one, cyc_inv_zero, ← cyc_hop, ← cyc_hop, commute_turn_nz hq hc] at hs

lemma commutant_nz (hk : 0 < k) (hq : ∀ i, i.val ≠ 0 → q i ≠ 0)
    (hc : Commute (turn q) A)
    (hl : ∀ x y : Fin (k+1), x.val = y.val + 1 → Commute (lowerOp R x y) A)
    (ha : A u v ≠ 0) : u = v ∧ A 1 1 ≠ 0 := by
  let z := v⁻¹ * u
  have hu : v * z = u := mul_inv_cancel_left _ _
  have ht : ∀ w, A (w * z) w ≠ 0 := by
    apply hop_all (P := fun w => A (w * z) w ≠ 0) (u := v)
    · intro w j hw hj
      have hm := (commute_active hk hq hc hl hw hj).2
      rwa [hop, ← mul_assoc] at hm
    · rwa [hu]
  have he : z = 1 := by
    by_contra hz
    obtain ⟨a, b, hab, hv⟩ := left_descent hz
    have hj : z b + 1 = z a := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (by have := Fin.val_last k; omega), hv]
    let w : W (k+1) := Equiv.swap (z a) (z b)
    have hw : w⁻¹ (z b + 1) < w⁻¹ (z b) := by
      rw [hj, show w⁻¹ = w from Equiv.swap_inv _ _]
      change Equiv.swap (z a) (z b) (z a) < Equiv.swap (z a) (z b) (z b)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    have ht' := (commute_active hk hq hc hl (ht w) hw).1
    rw [hj, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply z⁻¹,
       show w⁻¹ = Equiv.swap (z a) (z b) from Equiv.swap_inv _ _,
       Equiv.swap_apply_left, Equiv.swap_apply_right, inv_image, inv_image] at ht'
    exact hab.not_gt ht'
  rw [he, mul_one] at hu
  exact ⟨hu.symm, by simpa [he] using ht 1⟩

lemma commutant_scalar (hk : 0 < k) (hq : ∀ i, i.val ≠ 0 → q i ≠ 0)
    (hc : Commute (turn q) A)
    (hl : ∀ x y : Fin (k+1), x.val = y.val + 1 → Commute (lowerOp R x y) A) :
    A = Matrix.scalar _ (A 1 1) := by
  let B : Mat (k+1) R := Matrix.scalar _ (A 1 1)
  have hb : ∀ M, Commute M B := fun M =>
    (Matrix.scalar_commute (A 1 1) (fun _ => mul_comm _ _) M).symm
  change A = B
  apply sub_eq_zero.mp
  ext u v
  change (A - B) u v = 0
  by_contra h
  have hm := (commutant_nz hk hq (hc.sub_right (hb _))
    (fun x y h => (hl x y h).sub_right (hb _)) h).2
  exact hm (by simp [B, Matrix.scalar_apply])

lemma commutant_zero [CharZero R] (hk : 0 < k) (hq : ∀ i, i.val ≠ 0 → q i ≠ 0)
    (B C : Mat (k+1) R) (hc : Commute (turn q) (B*C-C*B))
    (hl : ∀ x y : Fin (k+1), x.val = y.val + 1 → Commute (lowerOp R x y) (B*C-C*B)) :
    Commute B C := by
  have hz : ∑ u, (B*C-C*B) u u = 0 := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, sum_sub_distrib]
    rw [sub_eq_zero, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have he := commutant_scalar hk hq hc hl
  rw [he] at hz
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, sum_const, card_univ,
    nsmul_eq_mul] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  unfold Commute SemiconjBy
  rw [sub_eq_zero.symm, he, h0, map_zero]

lemma mono_comm [CharZero R] (hk : 0 < k) (hq : ∀ i, i.val ≠ 0 → q i ≠ 0)
    (i j : Fin (k+1)) : Commute (monoX q i) (monoX q j) := by
  apply commutant_zero hk hq
  · exact ((turn_mono q i).mul_right (turn_mono q j)).sub_right
      ((turn_mono q j).mul_right (turn_mono q i))
  · exact fun _ _ h => lower_bracket h q i j

lemma full_comm [CharZero R] (hk : 0 < k) (hq : ∀ i, i.val ≠ 0 → q i ≠ 0)
    (z : Fin (k+1) → R) (i j : Fin (k+1)) : Commute (fullX q z i) (fullX q z j) := by
  have he : keyDiag z i * keyDiag z j = keyDiag z j * keyDiag z i := by
    unfold keyDiag
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)
  unfold Commute SemiconjBy fullX
  rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, he, (mono_comm hk hq i j).eq]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr (key_mono q z i j))
  abel

end

/-! ### Cyclic generation and simple joint eigenspaces -/

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n} {u v : W n} {L : Fin n → ℕ} {s t x y z : Fin n}
variable {R : Type} [CommRing R]

def point (R : Type) [CommRing R] (u : W n) : W n → R :=
  fun v => if u = v then 1 else 0

@[simp] lemma point_self (u : W n) : point R u u = 1 := by
  exact useTrue rfl

lemma point_vec (B : Mat n R) (u : W n) : Matrix.vecMul (point R u) B = B u := by
  funext v
  simp [Matrix.vecMul, dotProduct, point, ite_mul]

lemma point_col (u : W n) (Q : W n → R) : dotProduct (point R u) Q = Q u := by
  simp [dotProduct, point, ite_mul]

def atom (w : Fin n → Fin n → W n → R) (u : W n) (a b : Fin n) : W n → R :=
  w a b u • point R (flipAt u a b)

def actX (w : Fin n → Fin n → W n → R) (z : Fin n → R) (i : Fin n) : Mat n R :=
  Matrix.of fun u => (∑ j, atom w u i j) - (∑ j, atom w u j i) + z (u i) • point R u

lemma actX_row (w : Fin n → Fin n → W n → R) (z : Fin n → R) (i : Fin n) (u : W n) :
    actX w z i u = (∑ j, atom w u i j) - (∑ j, atom w u j i) + z (u i) • point R u := by
  rfl

lemma atom_edge (q : Fin n → R) (u v : W n) (a b : Fin n) :
    atom (edgeWt q) u a b v = edge q a b u v := by
  simp [atom, point, edge, mul_ite]

lemma full_eq (q z : Fin n → R) : fullX q z = actX (edgeWt q) z := by
  funext i
  ext u v
  simp [fullX, actX_row, Finset.sum_apply, atom_edge, monoX, Matrix.sum_apply, sum_sub_distrib,
    keyDiag, Matrix.diagonal_apply, point, mul_ite]

noncomputable def inside (R : Type) [CommRing R] (L : Fin n → ℕ) (a b : Fin n) (u : W n) : R :=
  if L a = L b ∧ rises u a b then 1 else 0

noncomputable def innerX (R : Type) [CommRing R] (L : Fin n → ℕ) : Fin n → Mat n R :=
  actX (inside R L) 0

def compatible (L : Fin n → ℕ) (w : Fin n → Fin n → W n → R) : Prop :=
  (∀ u a b, L a = L b → rises u a b → w a b u = 1) ∧
  (∀ u a b, w a b u ≠ 0 → (L a = L b ∧ rises u a b) ∨ len (flipAt u a b) ≤ len u)

lemma compatible_inner (R : Type) [CommRing R] (L : Fin n → ℕ) : compatible L (inside R L) := by
  constructor
  · exact fun _ _ _ h e => useTrue ⟨h, e⟩
  · intro u a b hw
    exact Or.inl (by by_contra hn; exact hw (useFalse hn))

lemma compatible_edge (q : Fin n → R) : compatible (fun _ => 0) (edgeWt q) := by
  refine ⟨fun _ _ _ _ h => edge_up q h, ?_⟩
  intro u a b h
  have he : a < b ∧ clearArc u a b := by
    by_contra hn
    exact h (useFalse hn)
  rcases lt_or_gt_of_ne (u.injective.ne he.1.ne) with hx | hx
  · exact .inl ⟨rfl, he.1, hx, he.2⟩
  · exact .inr (len_lower he.1 hx).le

theorem grow (S : Submodule R (W n → R)) {w : Fin n → Fin n → W n → R} {z : Fin n → R}
    (hL : Monotone L) (hw : compatible L w)
    (hs : ∀ u, ordered L u → point R u ∈ S)
    (hx : ∀ u i, point R u ∈ S → actX w z i u ∈ S) (u : W n) : point R u ∈ S := by
  refine block_induct hL hs ?_ u
  intro v a b hl hr hlast hshort hleft
  have hv := hshort v le_rfl
  have hh := hx v a hv
  rw [actX_row] at hh
  have h1 : ∑ j, atom w v j a ∈ S := by
    refine S.sum_mem fun j _ => ?_
    unfold atom
    by_cases he : w j a v = 0
    · rw [he, zero_smul]
      exact S.zero_mem
    apply S.smul_mem
    rcases hw.2 v j a he with h | h
    · exact hleft j h.1 h.2
    · exact hshort _ h
  have h2 : ∑ j, atom w v a j ∈ S := by
    have h := S.add_mem (S.sub_mem hh (S.smul_mem (z (v a)) hv)) h1
    rwa [add_sub_cancel_right, sub_add_cancel] at h
  have h3 : ∑ j ∈ univ.erase b, atom w v a j ∈ S := by
    refine S.sum_mem fun j hj => ?_
    unfold atom
    by_cases he : w a j v = 0
    · rw [he, zero_smul]
      exact S.zero_mem
    apply S.smul_mem
    rcases hw.2 v a j he with h | h
    · exact ((mem_erase.mp hj).1 (hlast j h.1 h.2)).elim
    · exact hshort _ h
  rw [← add_sum_erase _ _ (mem_univ b)] at h2
  have h := S.sub_mem h2 h3
  rwa [add_sub_cancel_right, atom, hw.1 v a b hl hr, one_smul] at h

def generated (X : Fin n → Mat n R) : Subalgebra R (Mat n R) :=
  Algebra.adjoin R (Set.range X)

def rows (X : Fin n → Mat n R) : Submodule R (W n → R) := by
  refine { carrier := {f | ∃ A ∈ generated X, A 1 = f}
           zero_mem' := ⟨0, (generated X).zero_mem, rfl⟩
           add_mem' := ?_
           smul_mem' := ?_ }
  ·
    rintro f g ⟨A, ha, rfl⟩ ⟨B, hb, rfl⟩
    exact ⟨A+B, (generated X).add_mem ha hb, rfl⟩
  ·
    rintro r f ⟨A, ha, rfl⟩
    exact ⟨r • A, (generated X).smul_mem ha r, rfl⟩

lemma gen_mem (X : Fin n → Mat n R) (i : Fin n) : X i ∈ generated X := by
  exact Algebra.subset_adjoin (Set.mem_range_self i)

lemma row_action (A B : Mat n R) (u : W n) : (A * B) u = Matrix.vecMul (A u) B := by
  rfl

lemma generates_full (q z : Fin n → R) (u : W n) :
    ∃ A ∈ generated (fullX q z), A 1 = point R u := by
  rw [full_eq]
  let X := actX (edgeWt q) z
  change point R u ∈ rows X
  refine grow (rows X) (z := z) monotone_const (compatible_edge q) ?_ ?_ u
  · intro v hv
    rw [ordered_const _ hv]
    exact ⟨1, (generated X).one_mem, funext fun _ => Matrix.one_apply⟩
  · rintro v i ⟨A, ha, he⟩
    refine ⟨A * X i, (generated X).mul_mem ha (gen_mem X i), ?_⟩
    rw [row_action, he, point_vec]

end

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n} {u v : W n} {L : Fin n → ℕ} {s t x y z : Fin n}
variable {R : Type} [CommRing R]
variable {X : Fin n → Mat n R} {A B : Mat n R} {q z : Fin n → R}

lemma gen_comm (ha : ∀ i, Commute A (X i)) (hb : B ∈ generated X) : Commute A B := by
  refine Algebra.adjoin_induction (p := fun M _ => Commute A M) ?_ ?_ ?_ ?_ hb
  · rintro x ⟨i, rfl⟩
    exact ha i
  · intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Commute.one_right A).smul_right r
  · exact fun _ _ _ _ h k => h.add_right k
  · exact fun _ _ _ _ h k => h.mul_right k

lemma gen_pair (h : ∀ i j, Commute (X i) (X j)) (ha : A ∈ generated X) (hb : B ∈ generated X) :
    Commute A B := by
  exact gen_comm (fun i => (gen_comm (h i) ha).symm) hb

lemma unit_controls (ha : ∀ i, Commute A (fullX q z i)) (h : A 1 = 0) : A = 0 := by
  ext u v
  obtain ⟨B, hb, he⟩ := generates_full q z u
  have hs := congrArg (fun M : Mat n R => M 1) (gen_comm ha hb).eq
  change (A * B) 1 = (B * A) 1 at hs
  rw [row_action, row_action, h, he, Matrix.zero_vecMul, point_vec] at hs
  exact congrFun hs.symm v

lemma gen_eigen {Q : W n → R} {x : Fin n → R}
    (h : ∀ i, (X i).mulVec Q = x i • Q)
    (ha : A ∈ generated X) : ∃ a : R, A.mulVec Q = a • Q := by
  refine Algebra.adjoin_induction (p := fun M _ => ∃ a : R, M.mulVec Q = a • Q) ?_ ?_ ?_ ?_ ha
  · rintro y ⟨i, rfl⟩
    exact ⟨_, h i⟩
  · intro r
    exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  · rintro M N _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, by rw [Matrix.add_mulVec, ha, hb, add_smul]⟩
  · rintro M N _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b*a, by rw [← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, mul_smul]⟩

lemma gen_value {Q : W n → R} {x : Fin n → R}
    (h : ∀ i, (X i).mulVec Q = x i • Q) (hq : Q 1 = 1)
    (ha : A ∈ generated X) (hu : A 1 = point R u) : A.mulVec Q = Q u • Q := by
  obtain ⟨a, he⟩ := gen_eigen h ha
  have hx := congrFun he 1
  change dotProduct (A 1) Q = a * Q 1 at hx
  rw [hu, point_col, hq, mul_one] at hx
  rwa [hx]

lemma eigen_unique {Q F : W n → R} {x : Fin n → R}
    (h : ∀ i, (fullX q z i).mulVec Q = x i • Q) (hq : Q 1 = 1)
    (hf : ∀ i, (fullX q z i).mulVec F = x i • F) : F = F 1 • Q := by
  let G := F - F 1 • Q
  have hg : ∀ i, (fullX q z i).mulVec G = x i • G := by
    intro i
    unfold G
    rw [Matrix.mulVec_sub, hf, Matrix.mulVec_smul, h, smul_comm (F 1), smul_sub]
  have h1 : G 1 = 0 := by simp [G, hq]
  apply sub_eq_zero.mp
  funext u
  obtain ⟨A, ha, he⟩ := generates_full q z u
  obtain ⟨a, hs⟩ := gen_eigen hg ha
  have hx := congrFun hs 1
  change dotProduct (A 1) G = a * G 1 at hx
  rwa [he, point_col, h1, mul_zero] at hx

end

/-! ### Separating the ordered representatives -/

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n} {u v : W n} {L : Fin n → ℕ}

lemma digits_split {d : ℕ} (f : Fin (n+1) → ℕ) :
    ∑ i, f i * d ^ i.val = f 0 + (∑ i : Fin n, f i.succ * d ^ i.val) * d := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc, sum_mul]

lemma digits_unique {d : ℕ} (f g : Fin n → ℕ)
    (hf : ∀ i, f i < d) (hg : ∀ i, g i < d)
    (he : ∑ i, f i * d ^ i.val = ∑ i, g i * d ^ i.val) : f = g := by
  induction n with
    | zero => exact Subsingleton.elim _ _
    | succ n ih => ?_
  rw [digits_split, digits_split] at he
  have h := congrArg (fun x => x % d) he
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at h
  rw [h] at he
  have ht := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf _) (fun i => hg _)
    (Nat.mul_right_cancel (Nat.zero_le _ |>.trans_lt (hf 0)) (Nat.add_left_cancel he))
  funext i
  exact Fin.cases h (fun j => congrFun ht j) i

def tag (i : Fin n) : ℕ := (2*n+1) ^ i.val

def mark (r : ℕ) (i : Fin n) : ℕ := 2*n - level r i

def score (r : ℕ) (u : W n) : ℕ := ∑ i, mark r i * tag (u i)

lemma level_le (r : ℕ) (i : Fin n) : level r i ≤ 2*n := by
  have h := leftGrid_le r i
  unfold level rightGrid
  omega

lemma mark_lt : mark r a < mark r b ↔ level r b < level r a := by
  have ha := level_le r a
  have hb := level_le r b
  unfold mark
  omega

lemma tag_lt (h : i < j) : tag i < tag j := by
  exact Nat.pow_lt_pow_right (by omega) h

lemma score_digits (r : ℕ) (u : W n) :
    score r u = ∑ i, mark r (u⁻¹ i) * (2*n+1)^i.val := by
  exact Fintype.sum_equiv u _ _ (fun i => by rw [inv_image]; rfl)

lemma ordered_ext (hL : Monotone L) (hu : ordered L u) (hv : ordered L v)
    (h : ∀ i, L (u⁻¹ i) = L (v⁻¹ i)) : u = v := by
  let w := v⁻¹ * u
  have hw : ∀ i, L (w i) = L i := by
    intro i
    change L (v⁻¹ (u i)) = L i
    rw [← h, inv_image]
  have he : w = 1 := by
    apply ordered_const
    intro i j hij _
    rcases lt_or_eq_of_le (hL hij.le) with ht | ht
    · apply hL.reflect_lt
      rwa [hw, hw]
    · by_contra! hn
      have hn' := lt_of_le_of_ne hn (w.injective.ne hij.ne')
      have hl := hv _ _ hn' (by rw [hw, hw, ht])
      change v (v⁻¹ (u j)) < v (v⁻¹ (u i)) at hl
      rw [image_inv, image_inv] at hl
      exact hl.not_ge (hu i j hij ht).le
  exact (inv_mul_eq_one.mp he).symm

lemma score_inj (hu : ordered (level r) u) (hv : ordered (level r) v)
    (he : score r u = score r v) : u = v := by
  rw [score_digits, score_digits] at he
  have hm : ∀ i : Fin n, mark r i < 2*n + 1 := fun i => by unfold mark; omega
  have h := digits_unique (fun i => mark r (u⁻¹ i)) (fun i => mark r (v⁻¹ i))
    (fun i => hm _) (fun i => hm _) he
  apply ordered_ext (level_mono _ _) hu hv
  intro i
  have hi : mark r (u⁻¹ i) = mark r (v⁻¹ i) := congrFun h i
  have h1 := level_le r (u⁻¹ i)
  have h2 := level_le r (v⁻¹ i)
  unfold mark at hi
  omega

end

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n} {u v : W n} {L : Fin n → ℕ}
variable {M A : Mat n ℤ} {f : W n → ℤ} {s : ℕ}

lemma score_rise (h : rises u a b) (hl : level r a < level r b) :
    score r u < score r (flipAt u a b) := by
  unfold score
  rw [sum_pair h.1.ne _, sum_pair h.1.ne (fun i => mark r i * tag (flipAt u a b i))]
  rw [flip_left, flip_right]
  have he : ∑ i ∈ rest a b, mark r i * tag (flipAt u a b i) =
      ∑ i ∈ rest a b, mark r i * tag (u i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [flip_else u (mem_rest hi).1 (mem_rest hi).2]
  rw [he]
  apply Nat.add_lt_add_right
  have hm : mark r b < mark r a := mark_lt.2 hl
  have ht := tag_lt h.2.1
  nlinarith

def triangular (r : ℕ) (M : Mat n ℤ) : Prop :=
  (∀ u, ordered (level r) u → M u u = score r u) ∧
  (∀ u v, ordered (level r) u → u ≠ v → M u v ≠ 0 →
    0 < M u v ∧ ordered (level r) v ∧ score r u < score r v) ∧
  (∀ u a b, ordered (level r) u → rises u a b → level r a < level r b →
    0 < M u (flipAt u a b))

def above (r s : ℕ) (f : W n → ℤ) : Prop :=
  ∀ u, f u ≠ 0 → 0 < f u ∧ ordered (level r) u ∧ s ≤ score r u

def peel (M : Mat n ℤ) (s : ℕ) : Mat n ℤ := M - Matrix.diagonal (fun _ => (s : ℤ))

lemma peel_diag (hm : triangular r M) (hu : ordered (level r) u) (s : ℕ) :
    peel M s u u = (score r u : ℤ) - s := by
  rw [peel, Matrix.sub_apply, Matrix.diagonal_apply_eq, hm.1 _ hu]

lemma peel_off (M : Mat n ℤ) (s : ℕ) (h : u ≠ v) : peel M s u v = M u v := by
  simp [peel, h]

lemma peel_move (hm : triangular r M) (hf : above r s f) (h : f u * peel M s u v ≠ 0) :
    0 < f u * peel M s u v ∧ ordered (level r) v ∧ s+1 ≤ score r v := by
  have hx := left_ne_zero_of_mul h
  have hy := right_ne_zero_of_mul h
  obtain ⟨hp, ho, hs⟩ := hf u hx
  by_cases he : u = v
  · subst v
    rw [peel_diag hm ho] at hy ⊢
    exact ⟨mul_pos hp (by omega), ho, by omega⟩
  rw [peel_off M s he] at hy ⊢
  obtain ⟨h1, h2, h3⟩ := hm.2.1 u v ho he hy
  exact ⟨mul_pos hp h1, h2, by omega⟩

lemma peel_pos (hm : triangular r M) (hf : above r s f)
    (h : 0 < f u * peel M s u v) : 0 < Matrix.vecMul f (peel M s) v := by
  change 0 < ∑ i, f i * peel M s i v
  refine sum_pos' ?_ ⟨u, mem_univ _, h⟩
  intro i _
  exact le_of_not_gt fun hn => (peel_move hm hf hn.ne).1.not_gt hn

lemma peel_above (hm : triangular r M) (hf : above r s f) :
    above r (s+1) (Matrix.vecMul f (peel M s)) := by
  intro v hv
  change ∑ i, f i * peel M s i v ≠ 0 at hv
  obtain ⟨i, _, he⟩ := exists_ne_zero_of_sum_ne_zero hv
  have h := peel_move hm hf he
  exact ⟨peel_pos hm hf h.1, h.2⟩

lemma peel_kernel (h : Commute M A) (h0 : Matrix.vecMul f A = 0) (s : ℕ) :
    Matrix.vecMul (Matrix.vecMul f (peel M s)) A = 0 := by
  have hc : Commute (peel M s) A :=
    h.sub_left (Matrix.scalar_commute (s : ℤ) (fun _ => mul_comm _ _) A)
  rw [Matrix.vecMul_vecMul, hc.eq, ← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]

lemma reaches_ordered (hm : triangular r M) (h : Commute M A) (h1 : A 1 = 0)
    (hu : ordered (level r) u) :
    ∃ f, above r 0 f ∧ Matrix.vecMul f A = 0 ∧ 0 < f u := by
  induction he : len u using Nat.strong_induction_on generalizing u with
    | h m ih => ?_
  by_cases hx : u = 1
  · subst u
    refine ⟨point ℤ 1, ?_, by rw [point_vec, h1], by simp⟩
    intro z hz
    have hz' : 1 = z := by by_contra hn; exact hz (useFalse hn)
    subst z
    exact ⟨by simp, fun _ _ h _ => h, Nat.zero_le _⟩
  obtain ⟨a, b, hab, hv⟩ := left_descent hx
  obtain ⟨hl, ho⟩ := ordered_prev (level_mono n r) hu hab hv
  have hr := reverse_rise hab hv
  have ht := len_rise hr
  rw [flip_twice] at ht
  have hs : len (flipAt u a b) < m := by omega
  obtain ⟨f, hf, hz, hp⟩ := ih _ hs ho rfl
  have hne : flipAt u a b ≠ u := fun heq => by rw [heq] at ht; omega
  refine ⟨Matrix.vecMul f (peel M 0), ?_, peel_kernel h hz _, ?_⟩
  · intro v hn
    have h' := peel_above hm hf v hn
    exact ⟨h'.1, h'.2.1, Nat.zero_le _⟩
  apply peel_pos hm hf (u := flipAt u a b)
  apply mul_pos hp
  have hg := hm.2.2 _ _ _ ho hr hl
  rw [flip_twice] at hg
  rwa [peel_off M 0 hne]

lemma isolate_ordered (hm : triangular r M) (h : Commute M A) (h1 : A 1 = 0)
    (hu : ordered (level r) u) (hs : s ≤ score r u) :
    ∃ f, above r s f ∧ Matrix.vecMul f A = 0 ∧ 0 < f u := by
  induction s with
    | zero => exact reaches_ordered hm h h1 hu
    | succ s ih => ?_
  obtain ⟨f, hf, hz, hp⟩ := ih (by omega)
  refine ⟨Matrix.vecMul f (peel M s), peel_above hm hf, peel_kernel h hz s, ?_⟩
  apply peel_pos hm hf (u := u)
  rw [peel_diag hm hu]
  exact mul_pos hp (by omega)

lemma zero_ordered (hm : triangular r M) (h : Commute M A) (h1 : A 1 = 0)
    (hu : ordered (level r) u) : A u = 0 := by
  by_contra hn
  obtain ⟨v, hv, hmax⟩ := exists_max_image (univ.filter fun w =>
    ordered (level r) w ∧ A w ≠ 0) (score r)
    ⟨u, mem_filter.mpr ⟨mem_univ _, hu, hn⟩⟩
  obtain ⟨ho, ha⟩ := (mem_filter.mp hv).2
  obtain ⟨f, hf, hz, hp⟩ := isolate_ordered hm h h1 ho le_rfl
  apply ha
  funext z
  have he := congrFun hz z
  change ∑ i, f i * A i z = 0 at he
  rw [sum_eq_single_of_mem v (mem_univ v)] at he
  · exact (mul_eq_zero.mp he).resolve_left hp.ne'
  · intro i _ hi
    by_cases hx : f i = 0
    · rw [hx, zero_mul]
    obtain ⟨-, hio, hsc⟩ := hf i hx
    by_cases hy : A i = 0
    · rw [hy]
      exact mul_zero _
    have hs := hmax i (mem_filter.mpr ⟨mem_univ _, hio, hy⟩)
    exact (hi (score_inj hio ho (le_antisymm hs hsc))).elim

def leftKernel {R : Type} [CommRing R] (B : Mat n R) : Submodule R (W n → R) := by
  refine { carrier := {f | Matrix.vecMul f B = 0}
           zero_mem' := Matrix.zero_vecMul _
           add_mem' := ?_
           smul_mem' := ?_ }
  · intro x y hx hy
    exact (Matrix.add_vecMul B x y).trans (by rw [show Matrix.vecMul x B = 0 from hx,
      show Matrix.vecMul y B = 0 from hy, add_zero])
  · intro a x hx
    exact (Matrix.smul_vecMul a x B).trans (by rw [show Matrix.vecMul x B = 0 from hx, smul_zero])

theorem zero_leading (hm : triangular r M) (h : Commute M A) (h1 : A 1 = 0)
    (hi : ∀ i, Commute (innerX ℤ (level r) i) A) : A = 0 := by
  have he : ∀ u, point ℤ u ∈ leftKernel A := by
    refine grow (leftKernel A) (z := 0) (level_mono n r) (compatible_inner _ _) ?_ ?_
    · intro u hu
      exact (point_vec A _).trans (zero_ordered hm h h1 hu)
    · intro u i hu
      have ha : Matrix.vecMul (point ℤ u) A = 0 := hu
      rw [point_vec] at ha
      change Matrix.vecMul (innerX ℤ (level r) i u) A = 0
      rw [← row_action, (hi i).eq, row_action, ha, Matrix.zero_vecMul]
  ext u v
  have hx : Matrix.vecMul (point ℤ u) A = 0 := he u
  rw [point_vec] at hx
  exact congrFun hx v

end

/-! ### The operator on ordered representatives -/

section
open Finset Function
open scoped Classical
variable {n r : ℕ} {i j k a b : Fin n} {u v : W n} {L : Fin n → ℕ}

def height (r : ℕ) (u : W n) : ℕ := countInv (level r) u

def frontStep (r : ℕ) (a b : Fin n) (u : W n) : Prop :=
  rises u a b ∧ level r a < level r b ∧ height r (flipAt u a b) = height r u + 1

noncomputable def frontWt (r : ℕ) (a b : Fin n) (u : W n) : ℤ :=
  if frontStep r a b u then (mark r a : ℤ) - mark r b else 0

noncomputable def frontEdge (r : ℕ) (a b : Fin n) : Mat n ℤ :=
  move (fun u => flipAt u a b) (frontWt r a b)

noncomputable def front (n r : ℕ) : Mat n ℤ :=
  (∑ a, ∑ b, frontEdge r a b) + Matrix.diagonal fun u => (score r u : ℤ)

lemma front_info (h : frontEdge r a b u v ≠ 0) :
    flipAt u a b = v ∧ frontStep r a b u := by
  rw [frontEdge, move_apply] at h
  by_cases he : flipAt u a b = v
  · rw [useTrue he] at h
    exact ⟨he, by by_contra hn; exact h (useFalse hn)⟩
  exact (h (useFalse he)).elim

lemma front_pos (h : frontStep r a b u) : 0 < frontEdge r a b u (flipAt u a b) := by
  rw [frontEdge, move_apply, useTrue rfl, frontWt, useTrue h]
  exact sub_pos.mpr (Int.ofNat_lt.mpr (mark_lt.mpr h.2.1))

lemma front_nonneg (r : ℕ) (a b : Fin n) (u v : W n) : 0 ≤ frontEdge r a b u v := by
  by_cases h : frontEdge r a b u v = 0
  · exact le_of_eq h.symm
  obtain ⟨rfl, hs⟩ := front_info h
  exact (front_pos hs).le

lemma front_off (h : u ≠ v) (r : ℕ) :
    front n r u v = ∑ a, ∑ b, frontEdge r a b u v := by
  simp [front, h, Matrix.sum_apply]

lemma front_lower (h : frontStep r a b u) : 0 < front n r u (flipAt u a b) := by
  have he : u ≠ flipAt u a b := by
    have := h.2.2
    intro hh
    rw [← hh] at this
    omega
  rw [front_off he]
  refine sum_pos' (fun i _ => sum_nonneg fun j _ => front_nonneg _ _ _ _ _) ⟨a, mem_univ _, ?_⟩
  exact sum_pos' (fun _ _ => front_nonneg _ _ _ _ _) ⟨b, mem_univ _, front_pos h⟩

lemma front_tri (n r : ℕ) : triangular r (front n r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u _
    rw [front, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.sum_apply]
    suffices ∑ a, (∑ b, frontEdge r a b) u u = 0 by rw [this, zero_add]
    refine sum_eq_zero fun a _ => ?_
    rw [Matrix.sum_apply]
    refine sum_eq_zero fun b _ => ?_
    by_contra h
    obtain ⟨he, -, -, hs⟩ := front_info h
    rw [he] at hs
    omega
  · intro u v hu huv he
    rw [front_off huv] at he
    obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨rfl, hs⟩ := front_info hb
    exact ⟨front_lower hs, rises_ordered (level_mono _ _) hu hs.1 hs.2.1,
      score_rise hs.1 hs.2.1⟩
  · intro u a b hu hab hl
    refine front_lower ⟨hab, hl, ?_⟩
    unfold height
    rw [sorted_block (level_mono _ _) hu, sorted_block (level_mono _ _)
      (rises_ordered (level_mono _ _) hu hab hl), len_rise hab]

end

/-! ### Lowest terms with a secondary grading -/

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}

lemma bill_add (d e : Expn n) (r : ℕ) : bill (d+e) r = bill d r + bill e r := by
  simp [bill, add_mul, sum_add_distrib]

@[simp] lemma bill_zero (r : ℕ) : bill (0 : Expn n) r = 0 := by
  simp [bill]

lemma bill_single (i : Fin n) (m r : ℕ) : bill (Finsupp.single i m) r = m * toll r i := by
  simp [bill, Finsupp.single_apply, ite_mul]

end

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} [NeZero n] {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}

noncomputable def tailExp (e : Expn n) := Finsupp.erase 0 e

noncomputable def qCount (e : Expn n) := ∑ i, tailExp e i

@[simp] lemma tail_add (e f : Expn n) : tailExp (e + f) = tailExp e + tailExp f := by
  exact Finsupp.erase_add _ _ _

@[simp] lemma tail_zero : tailExp (0 : Expn n) = 0 := by
  simp [tailExp]

lemma qCount_zero : qCount (0 : Expn n) = 0 := by
  simp [qCount]

lemma qCount_add (e f : Expn n) : qCount (e+f) = qCount e + qCount f := by
  simp [qCount, sum_add_distrib]

lemma qCount_eq (h : tailExp e = tailExp d) : qCount e = qCount d := by
  simp only [qCount, h]

lemma tail_eq_zero (h : qCount e = 0) : tailExp e = 0 := by
  ext i
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (tailExp e i))).mp h i (mem_univ _)

lemma expn_eq (h : tailExp e = tailExp d) (hs : bill e r = bill d r) : e = d := by
  have ha : ∀ f : Expn n, bill f r = bill (tailExp f) r + f 0 := by
    intro f
    have ht := bill_add (tailExp f) (Finsupp.single 0 (f 0)) r
    rw [bill_single, show toll r (0 : Fin n) = 1 by simp [toll], mul_one] at ht
    unfold tailExp at ht
    rwa [Finsupp.erase_add_single] at ht
  rw [ha e, ha d, h] at hs
  have h0 := Nat.add_left_cancel hs
  unfold tailExp at h
  calc
    e = Finsupp.erase 0 e + Finsupp.single 0 (e 0) := (Finsupp.erase_add_single 0 e).symm
    _ = d := by rw [h, h0, Finsupp.erase_add_single]

noncomputable def hit (r : ℕ) (s : ℤ) (d e : Expn n) : Prop :=
  (bill e r : ℤ) = s ∧ tailExp e = tailExp d

noncomputable def polyTerms (n : ℕ) : Params n →+ (Expn n →₀ ℤ) :=
  ⟨⟨AddMonoidAlgebra.coeff, rfl⟩, fun _ _ => rfl⟩

noncomputable def layer (r : ℕ) (s : ℤ) (d : Expn n) : Params n →+ ℤ :=
  (Finsupp.liftAddHom (fun e => if hit r s d e then AddMonoidHom.id ℤ else 0)).comp (polyTerms n)

lemma layer_term (d e : Expn n) (r : ℕ) (s m : ℤ) :
    layer r s d (monomial e m) = if hit r s d e then m else 0 := by
  unfold layer
  rw [AddMonoidHom.comp_apply]
  change (Finsupp.liftAddHom _) (Finsupp.single e m) = _
  rw [Finsupp.liftAddHom_apply_single]
  split <;> rfl

lemma layer_coeff (P : Params n) (h : hit r s d e) :
    layer r s d P = AddMonoidAlgebra.coeff P e := by
  conv =>
    lhs
    rw [as_sum P, map_sum]
  change (∑ v ∈ P.support, layer r s d (monomial v (AddMonoidAlgebra.coeff P v))) = _
  rw [sum_eq_single e]
  · rw [layer_term, useTrue h]
  · intro j _ hj
    rw [layer_term, useFalse]
    exact fun hj' => hj (expn_eq (hj'.2.trans h.2.symm) (Nat.cast_injective (hj'.1.trans h.1.symm)))
  · intro he
    have hz : AddMonoidAlgebra.coeff P e = 0 := by
      by_contra hh
      exact he (mem_support_iff.mpr hh)
    rw [hz, monomial_zero, map_zero]

def boundedAt (r : ℕ) (s : ℤ) (d : Expn n) (P : Params n) : Prop :=
  ∀ e ∈ P.support, s ≤ (bill e r : ℤ) ∧
    ((bill e r : ℤ) = s → qCount d ≤ qCount e)

lemma hit_prod (h1 : s ≤ (bill e r : ℤ)) (h1' : (bill e r : ℤ) = s → qCount d ≤ qCount e)
    (h2 : t ≤ (bill f r : ℤ)) :
    hit r (s+t) d (e+f) ↔ hit r s d e ∧ hit r t 0 f := by
  have he : (bill (e+f) r : ℤ) = (bill e r : ℤ) + (bill f r : ℤ) := by simp [bill_add]
  constructor
  · rintro ⟨hs, ht⟩
    have h3 : (bill e r : ℤ) = s := by omega
    have h4 := h1' h3
    have h5 := qCount_eq ht
    rw [qCount_add] at h5
    have h6 := tail_eq_zero (show qCount f = 0 by omega)
    rw [tail_add, h6, add_zero] at ht
    exact ⟨⟨h3, ht⟩, by exact ⟨by omega, h6.trans tail_zero.symm⟩⟩
  · rintro ⟨⟨hs, hd⟩, ⟨ht, hz⟩⟩
    exact ⟨by omega, by rw [tail_add, hd, hz, tail_zero, add_zero]⟩

lemma timesTerms {n : ℕ} {s t : Expn n} {a b : ℤ} :
    MvPolynomial.monomial s a * MvPolynomial.monomial t b = MvPolynomial.monomial (s+t) (a*b) :=
  AddMonoidAlgebra.single_mul_single _ _ _ _

lemma layer_mul (hp : boundedAt r s d P) (hq : boundedAt r t 0 Q) :
    layer r (s+t) d (P*Q) = layer r s d P * layer r t 0 Q := by
  rw [as_sum P, as_sum Q]
  simp only [map_sum, sum_mul]
  simp only [map_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  refine sum_congr rfl fun f hf => ?_
  rw [timesTerms, layer_term, layer_term, layer_term]
  simp only [hit_prod (hp _ he).1 (hp _ he).2 (hq _ hf).1]
  by_cases h : hit r s d e <;> simp [h, mul_ite]

lemma bounded_zero : boundedAt r s d (0 : Params n) := by
  simp [boundedAt]

lemma bounded_monomial {m : ℤ} (h : s ≤ (bill e r : ℤ)) :
    boundedAt r s 0 (monomial e m) := by
  intro f hf
  rw [support_monomial] at hf
  split at hf
  · exact (notMem_empty _ hf).elim
  rw [mem_singleton] at hf
  subst f
  exact ⟨h, fun _ => by simp [qCount_zero]⟩

end

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} [NeZero n] {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}
variable {A B : Mat n (Params n)} {F G : Mat n ℤ} {x y : ℤ}

def initial (r : ℕ) (s : ℤ) (P : Params n) (x : ℤ) : Prop :=
  boundedAt r s 0 P ∧ layer r s 0 P = x

lemma initial.zero : initial r s (0 : Params n) 0 := by
  exact ⟨bounded_zero, map_zero _⟩

lemma initial.add (hp : initial r s P x) (hq : initial r s Q y) :
    initial r s (P+Q) (x+y) := by
  refine ⟨?_, by rw [map_add, hp.2, hq.2]⟩
  intro e he
  exact (mem_union.mp (support_add he)).elim (hp.1 e) (hq.1 e)

lemma initial.sub (hp : initial r s P x) (hq : initial r s Q y) :
    initial r s (P-Q) (x-y) := by
  refine ⟨?_, by rw [map_sub, hp.2, hq.2]⟩
  intro e he
  by_cases hx : e ∈ P.support
  · exact hp.1 e hx
  apply hq.1
  by_contra hy
  have hx' : AddMonoidAlgebra.coeff P e = 0 := by
    by_contra h
    exact hx (mem_support_iff.mpr h)
  have hy' : AddMonoidAlgebra.coeff Q e = 0 := by
    by_contra h
    exact hy (mem_support_iff.mpr h)
  apply (mem_support_iff.mp he)
  change AddMonoidAlgebra.coeff (P-Q) e = 0
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hx', hy', sub_zero]

lemma initial.scale (hp : initial r s P x) (m : ℤ) :
    initial r s (m • P) (m*x) := by
  refine ⟨fun e he => hp.1 e (support_smul he), ?_⟩
  rw [map_zsmul, hp.2, zsmul_eq_mul, Int.cast_id]

lemma initial.sum {ι : Type} {I : Finset ι} {p : ι → Params n} {x : ι → ℤ}
    (h : ∀ i, initial r s (p i) (x i)) : initial r s (∑ i ∈ I, p i) (∑ i ∈ I, x i) := by
  induction I using Finset.induction_on with
    | empty => simp only [sum_empty]; exact initial.zero
    | insert i I hi ih => rw [sum_insert hi, sum_insert hi]; exact (h i).add ih

def shift (r : ℕ) (s : ℤ) (u v : W n) := s + (height r u : ℤ) - (height r v : ℤ)

def lowest (r : ℕ) (s : ℤ) (A : Mat n (Params n)) (F : Mat n ℤ) : Prop :=
  ∀ u v, initial r (shift r s u v) (A u v) (F u v)

lemma lowest.add (ha : lowest r s A F) (hb : lowest r s B G) :
    lowest r s (A+B) (F+G) := by
  exact fun u v => (ha u v).add (hb u v)

lemma lowest.sub (ha : lowest r s A F) (hb : lowest r s B G) :
    lowest r s (A-B) (F-G) := by
  exact fun u v => (ha u v).sub (hb u v)

lemma lowest.sum {ι : Type} {I : Finset ι} {p : ι → Mat n (Params n)} {x : ι → Mat n ℤ}
    (h : ∀ i, lowest r s (p i) (x i)) : lowest r s (∑ i ∈ I, p i) (∑ i ∈ I, x i) := by
  intro u v
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact initial.sum fun i => h i u v

def floorBound (r : ℕ) (s : ℤ) (d : Expn n) (A : Mat n (Params n)) : Prop :=
  ∀ u v, boundedAt r (shift r s u v) d (A u v)

noncomputable def slice (r : ℕ) (s : ℤ) (d : Expn n) (A : Mat n (Params n)) : Mat n ℤ :=
  Matrix.of fun u v => layer r (shift r s u v) d (A u v)

end

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}
variable {A B : Mat n (Params n)} {F G : Mat n ℤ} {x y : ℤ}

lemma shift_add (r : ℕ) (s t : ℤ) (u v w : W n) :
    shift r (s+t) u v = shift r s u w + shift r t w v := by
  unfold shift
  abel

end

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} [NeZero n] {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}
variable {A B : Mat n (Params n)} {F G : Mat n ℤ} {x y : ℤ}

lemma slice_right (ha : floorBound r s d A) (hb : lowest r t B G) :
    slice r (s+t) d (A*B) = slice r s d A * G := by
  ext u v
  simp only [slice, Matrix.of_apply, Matrix.mul_apply, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [shift_add r s t u v w, layer_mul (ha u w) (hb w v).1, (hb w v).2]

lemma slice_left (ha : floorBound r s d A) (hb : lowest r t B G) :
    slice r (s+t) d (B*A) = G * slice r s d A := by
  ext u v
  simp only [slice, Matrix.of_apply, Matrix.mul_apply, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [add_comm s t, shift_add r t s u v w, add_comm (shift r t u w), mul_comm (B u w),
    layer_mul (ha w v) (hb u w).1, (hb u w).2, mul_comm]

lemma slice_comm (ha : floorBound r s d A) (hb : lowest r t B G) (h : Commute B A) :
    Commute G (slice r s d A) := by
  unfold Commute SemiconjBy
  rw [← slice_left ha hb, h.eq, slice_right ha hb]

end

/-! ### Initial forms of the commuting operators -/

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}
variable {A B : Mat n (Params n)} {F G : Mat n ℤ} {x y : ℤ}

noncomputable def genericQ (i : Fin n) : Params n := X i

noncomputable def expInterval (a b : Fin n) : Expn n :=
  ∑ i ∈ Ioc a b, Finsupp.single i 1

lemma prod_generic (I : Finset (Fin n)) :
    ∏ i ∈ I, genericQ i = monomial (∑ i ∈ I, Finsupp.single i 1) (1 : ℤ) := by
  induction I using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert i I hi ih => ?_
  rw [prod_insert hi, sum_insert hi, ih]
  have hx : genericQ i = monomial (Finsupp.single i 1) (1 : ℤ) := rfl
  rw [hx, timesTerms, one_mul]

lemma bill_Ioc (r : ℕ) (a b : Fin n) :
    bill (expInterval a b) r = ∑ i ∈ Ioc a b, toll r i := by
  suffices ∀ I : Finset (Fin n), bill (∑ i ∈ I, Finsupp.single i 1) r = ∑ i ∈ I, toll r i
    from this _
  intro I
  induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih => rw [sum_insert hi, sum_insert hi, bill_add, ih, bill_single, one_mul]

lemma exp_right (h : a < b) : expInterval a b b = 1 := by
  simp [expInterval, Finsupp.finsetSum_apply, Finsupp.single_apply, h]

end

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} [NeZero n] {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}
variable {A B : Mat n (Params n)} {F G : Mat n ℤ} {x y : ℤ}

noncomputable def genericY (i : Fin n) : Params n :=
  monomial (Finsupp.single 0 1) (tag i)

lemma tail_Ioc (h : a < b) : tailExp (expInterval a b) ≠ 0 := by
  have he : b ≠ 0 := fun hh => h.not_ge (hh ▸ Fin.zero_le _)
  intro hz
  have ht := DFunLike.congr_fun hz b
  simp only [tailExp, Finsupp.erase_apply, useFalse he, exp_right h, Finsupp.zero_apply] at ht
  omega

lemma init_interval (h : a < b) (hs : s ≤ (∑ i ∈ Ioc a b, toll r i : ℕ)) :
    initial r s (intervalQ genericQ a b) 0 := by
  have hx : intervalQ genericQ a b = monomial (expInterval a b) (1 : ℤ) := prod_generic _
  rw [hx]
  refine ⟨bounded_monomial (by rwa [bill_Ioc]), ?_⟩
  rw [layer_term, useFalse]
  exact fun hh => tail_Ioc h (hh.2.trans tail_zero)

lemma init_one (r : ℕ) (hs : s ≤ 0) :
    initial r s (1 : Params n) (if s = 0 then 1 else 0) := by
  have he : (1 : Params n) = monomial 0 1 := by rw [monomial_zero', map_one]
  rw [he]
  refine ⟨bounded_monomial (by simpa using hs), ?_⟩
  rw [layer_term]
  simp [hit, eq_comm]

lemma init_t (m : ℤ) (r : ℕ) (hs : s ≤ 1) :
    initial r s (monomial (Finsupp.single (0 : Fin n) 1) m) (if s = 1 then m else 0) := by
  have hb : bill (Finsupp.single (0 : Fin n) 1) r = 1 := by simp [bill_single, toll]
  refine ⟨bounded_monomial (by rwa [hb, Nat.cast_one]), ?_⟩
  simp [layer_term, hit, hb, tailExp, eq_comm]

lemma init_edge (hr : 0 < r) (u : W n) (a b : Fin n)
    (hs : s = 0 ∨ s = 1 ∧ level r a < level r b) :
    initial r (shift r s u (flipAt u a b)) (edgeWt genericQ a b u)
      (if rises u a b ∧ shift r s u (flipAt u a b) = 0 then 1 else 0) := by
  by_cases h : a < b ∧ clearArc u a b
  swap
  · have hn : ¬rises u a b := fun hh => h ⟨hh.1,hh.2.2⟩
    simp only [edgeWt, useFalse h, hn, false_and, ite_false]
    exact initial.zero
  have hb : s ≤ (if level r a < level r b then (1 : ℕ) else 0) := by
    split <;> omega
  rw [edgeWt, useTrue h]
  rcases lt_or_gt_of_ne (u.injective.ne h.1.ne) with hu | hu
  · have hx := cross_step h.1 (level_mono n r) hu
    have ht : rises u a b := ⟨h.1, hu, h.2⟩
    simp only [useTrue hu, ht, true_and]
    apply init_one
    unfold shift height
    omega
  · have hn : ¬rises u a b := fun hh => hu.not_gt hh.2.1
    simp only [useFalse hu.not_gt, hn, false_and, ite_false]
    apply init_interval h.1
    have hx := cross_gain (u := flipAt u a b) hr h.1 (by simpa using hu)
    rw [flip_twice] at hx
    unfold shift height
    omega

lemma init_inside (hr : 0 < r) (u : W n) (a b : Fin n) :
    initial r (shift r 0 u (flipAt u a b)) (edgeWt genericQ a b u)
      (inside ℤ (level r) a b u) := by
  have h := init_edge hr u a b (.inl (rfl : (0 : ℤ) = 0))
  have he : (rises u a b ∧ shift r 0 u (flipAt u a b) = 0) ↔
      level r a = level r b ∧ rises u a b := by
    constructor
    · rintro ⟨hu, ht⟩
      have hg := cross_step hu.1 (level_mono n r) hu.2.1
      have hl := level_mono n r hu.1.le
      unfold shift height at ht
      exact ⟨by split at hg <;> omega, hu⟩
    · rintro ⟨hl, hu⟩
      exact ⟨hu, by simp [shift, height, cross_equal hu.1 hl]⟩
  simpa only [inside, he] using h

lemma low_inner_edge (n : ℕ) [NeZero n] (hr : 0 < r) (a b : Fin n) :
    lowest r 0 (edge genericQ a b) (move (fun u => flipAt u a b) (inside ℤ (level r) a b)) := by
  intro u v
  simp only [edge, move_apply]
  split
  · rename_i h
    subst v
    exact init_inside hr _ _ _
  · exact initial.zero

lemma low_inner_diag (r : ℕ) (i : Fin n) :
    lowest r 0 (keyDiag genericY i) 0 := by
  intro u v
  simp only [keyDiag, Matrix.diagonal_apply, Matrix.zero_apply]
  split
  · subst v
    simpa [genericY, shift] using (init_t (n := n) (tag (u i)) r (s := 0) (by decide))
  · exact initial.zero

end

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}
variable {A B : Mat n (Params n)} {F G : Mat n ℤ} {x y : ℤ}

lemma inner_move (L : Fin n → ℕ) (u v : W n) (a b : Fin n) :
    atom (inside ℤ L) u a b v = move (fun w => flipAt w a b) (inside ℤ L a b) u v := by
  simp [atom, point, mul_ite]

end

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} [NeZero n] {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}
variable {A B : Mat n (Params n)} {F G : Mat n ℤ} {x y : ℤ}

lemma low_inner (hr : 0 < r) (i : Fin n) :
    lowest r 0 (fullX genericQ genericY i) (innerX ℤ (level r) i) := by
  let E (a b : Fin n) := move (fun w => flipAt w a b) (inside ℤ (level r) a b)
  have he : innerX ℤ (level r) i = (∑ j, (E i j - E j i)) + 0 := by
    ext u v
    simp [innerX, actX_row, Finset.sum_apply, inner_move, Matrix.sum_apply,
      sum_sub_distrib, E]
  rw [he]
  exact (lowest.sum fun j => (low_inner_edge n hr i j).sub
    (low_inner_edge n hr j i)).add (low_inner_diag r i)

lemma low_front_edge (hr : 0 < r) (a b : Fin n) :
    lowest r 1 (((mark r a : ℤ) - mark r b) • edge genericQ a b) (frontEdge r a b) := by
  intro u v
  simp only [Matrix.smul_apply, edge, frontEdge, move_apply]
  split
  swap
  · rw [smul_zero]
    exact initial.zero
  rename_i he
  subst v
  by_cases hl : level r a < level r b
  · have hx := (init_edge hr u a b (.inr ⟨rfl, hl⟩)).scale ((mark r a : ℤ) - mark r b)
    have he' : shift r 1 u (flipAt u a b) = 0 ↔ height r (flipAt u a b) = height r u + 1 := by
      unfold shift
      omega
    simpa only [he', frontWt, frontStep, hl, true_and, mul_ite, mul_one, mul_zero] using hx
  rw [frontWt, useFalse (show ¬frontStep r a b u from fun h => hl h.2.1)]
  by_cases ha : a < b
  · have he := le_antisymm (level_mono n r ha.le) (le_of_not_gt hl)
    have hh : mark r a = mark r b := by unfold mark; rw [he]
    rw [hh, sub_self, zero_smul]
    exact initial.zero
  rw [edgeWt, useFalse (fun h => ha h.1), smul_zero]
  exact initial.zero

noncomputable def weighted (n r : ℕ) [NeZero n] : Mat n (Params n) :=
  ∑ i, (mark r i : ℤ) • fullX genericQ genericY i

lemma diag_weighted (r : ℕ) :
    (∑ i : Fin n, (mark r i : ℤ) • keyDiag genericY i) =
      Matrix.diagonal (fun u : W n => monomial (Finsupp.single (0 : Fin n) 1) (score r u : ℤ)) := by
  apply Matrix.ext
  intro u v
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases he : u = v
  · subst v
    simp only [Matrix.smul_apply, keyDiag, Matrix.diagonal_apply_eq, genericY, ite_true,
      score, Nat.cast_sum, Nat.cast_mul, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_zsmul, zsmul_eq_mul, Int.cast_id]
  · simp [keyDiag, he]

lemma expand_weighted (r : ℕ) :
    weighted n r =
      (∑ a, ∑ b, ((mark r a : ℤ) - mark r b) • edge genericQ a b) +
        Matrix.diagonal (fun u : W n => monomial (Finsupp.single (0 : Fin n) 1) (score r u : ℤ)) := by
  unfold weighted fullX monoX
  simp only [smul_add, sum_add_distrib, ← diag_weighted, Finset.smul_sum, smul_sub, sub_smul,
    sum_sub_distrib]
  rw [sum_comm (f := fun a b : Fin n => (mark r a : ℤ) • edge genericQ b a)]

lemma low_front_diag (r : ℕ) :
    lowest r 1
      (Matrix.diagonal fun u : W n => monomial (Finsupp.single (0 : Fin n) 1) (score r u : ℤ))
      (Matrix.diagonal fun u => (score r u : ℤ)) := by
  intro u v
  simp only [Matrix.diagonal_apply]
  split
  · subst v
    simpa [shift] using (init_t (n := n) (score r u) r (s := 1) le_rfl)
  · exact initial.zero

lemma low_front (n : ℕ) [NeZero n] (hr : 0 < r) : lowest r 1 (weighted n r) (front n r) := by
  rw [expand_weighted]
  exact (lowest.sum fun a => lowest.sum fun b => low_front_edge hr a b).add (low_front_diag r)

end

/-! ### The projection inequality and divisibility -/

section
open Finset Function MvPolynomial
open scoped Classical
variable {n r : ℕ} [NeZero n] {i j a b : Fin n} {u v w : W n}
variable {d e f : Expn n} {s t : ℤ} {P Q : Params n}
variable {A B : Mat n (Params n)} {F G : Mat n ℤ} {x y : ℤ}

lemma floor_exists (hd : d ∈ (A u v).support) (r : ℕ) :
    ∃ (s : ℤ) (e : Expn n), floorBound r s e A ∧ slice r s e A ≠ 0 := by
  let J : Finset (Σ _ : W n × W n, Expn n) :=
    univ.sigma fun p => (A p.1 p.2).support
  let val : (Σ _ : W n × W n, Expn n) → Lex (ℤ × ℕ) := fun z =>
    toLex ((bill z.2 r : ℤ) + height r z.1.2 - height r z.1.1, qCount z.2)
  have hJ : J.Nonempty := ⟨⟨(u,v),d⟩, mem_sigma.mpr ⟨mem_univ _, hd⟩⟩
  obtain ⟨⟨⟨x,y⟩,e⟩, he, hmin⟩ := exists_min_image J val hJ
  have hxy : e ∈ (A x y).support := (mem_sigma.mp he).2
  refine ⟨(bill e r : ℤ) + height r y - height r x, e, ?_, ?_⟩
  · intro a b f hf
    have h := hmin ⟨(a,b),f⟩ (mem_sigma.mpr ⟨mem_univ _, hf⟩)
    simp only [val, Prod.Lex.toLex_le_toLex] at h
    unfold shift
    omega
  · intro hz
    have hs := congrArg (fun M : Mat n ℤ => M x y) hz
    simp only [slice, Matrix.of_apply, Matrix.zero_apply] at hs
    have hh : hit r (shift r ((bill e r : ℤ) + height r y - height r x) x y) e e :=
      ⟨by unfold shift; omega, rfl⟩
    rw [layer_coeff _ hh] at hs
    exact (mem_support_iff.mp hxy) hs

lemma slice_unit (h : A 1 = point (Params n) w) (hs : s < height r w) :
    slice r s d A 1 = 0 := by
  funext u
  change layer r (shift r s 1 u) d (A 1 u) = 0
  rw [h, point]
  split
  · subst u
    have h1 : height r (1 : W n) = 0 := count_one (level_mono n r)
    have h2 : ¬hit r (shift r s 1 w) d 0 := by
      rintro ⟨he,-⟩
      rw [bill_zero, Nat.cast_zero, shift, h1] at he
      omega
    rw [show (1 : Params n) = monomial 0 1 by rw [monomial_zero', map_one], layer_term, useFalse h2]
  · exact map_zero _

theorem projection (h : A 1 = point (Params n) w)
    (hc : ∀ i, Commute (fullX genericQ genericY i) A)
    (hd : d ∈ (A u v).support) (hr : 0 < r) :
    height r w + height r u ≤ height r v + bill d r := by
  obtain ⟨s, e, he, hz⟩ := floor_exists hd r
  have hn : (height r w : ℤ) ≤ s := by
    by_contra! hs
    have hw : Commute (weighted n r) A :=
      Commute.sum_left _ _ _ (fun i _ => (hc i).smul_left (mark r i : ℤ))
    exact hz (zero_leading (front_tri n r) (slice_comm he (low_front n hr) hw)
      (slice_unit h hs) (fun i => slice_comm he (low_inner hr i) (hc i)))
  have ho := (he u v d hd).1
  unfold shift at ho
  omega

lemma specialize_y (i : Fin n) : specialize n (genericY i) = 0 := by
  simp [specialize, genericY, eval₂Hom_monomial, Finsupp.prod_single_index, parameter]

lemma specialize_full (i : Fin n) :
    (specialize n).mapMatrix (fullX genericQ genericY i) = monoX parameter i := by
  ext u v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, fullX, monoX, Matrix.add_apply,
    Matrix.sum_apply, Matrix.sub_apply, keyDiag, Matrix.diagonal_apply, map_add,
    map_sum, map_sub, apply_ite (specialize n), specialize_y, map_zero, ite_self, add_zero]
  simp only [edge, move_apply, edgeWt, intervalQ, apply_ite (specialize n), map_one, map_prod,
    map_zero]
  have h : ∀ a, specialize n (genericQ a) = parameter a :=
    fun a => eval₂Hom_X' _ _ _
  simp only [h]

lemma generic_comm (hn : 1 < n) (i j : Fin n) :
    Commute (fullX genericQ genericY i) (fullX genericQ genericY j) := by
  let : CharZero (Params n) := (specialize n).charZero
  cases n with
    | zero => omega
    | succ k => ?_
  exact full_comm (by omega) (fun a _ => X_ne_zero a) _ i j

lemma specialize_action (h : A 1 = point (Params n) w)
    (hc : ∀ i, Commute (fullX genericQ genericY i) A) {Q : W n → ℚ} {x : Fin n → ℚ}
    (hQ : ∀ i, (monoX parameter i).mulVec Q = x i • Q) (h1 : Q 1 = 1) (u : W n) :
    Q w * Q u = ∑ v, specialize n (A u v) * Q v := by
  let B : Mat n ℚ := (specialize n).mapMatrix A
  have he : ∀ i, fullX parameter (0 : Fin n → ℚ) i = monoX parameter i := by
    intro i
    simp [fullX, keyDiag]
  have hs : ∀ i, Commute (monoX parameter i) B := by
    intro i
    rw [← specialize_full]
    exact (hc i).map (specialize n).mapMatrix
  have hf : ∀ i, (fullX parameter (0 : Fin n → ℚ) i).mulVec (B.mulVec Q) =
      x i • B.mulVec Q := by
    intro i
    rw [he, Matrix.mulVec_mulVec, (hs i).eq, ← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_smul]
  have hr : B 1 = point ℚ w := by
    funext v
    change specialize n (A 1 v) = _
    rw [h]
    simp [point, apply_ite (specialize n)]
  have hq : B.mulVec Q 1 = Q w := by
    change dotProduct (B 1) Q = _
    rw [hr, point_col]
  have ht := eigen_unique (fun i => by rw [he]; exact hQ i) h1 hf
  rw [hq] at ht
  exact (congrFun ht u).symm

theorem quantum_integral (hn : 1 < n) {Q : W n → ℚ} {x : Fin n → ℚ}
    (hQ : ∀ i, (monoX parameter i).mulVec Q = x i • Q) (h1 : Q 1 = 1)
    (hq : ∀ u, Q u ≠ 0) (u : W n) :
    ∃ z : ℤ, Q u * Q (dualW u) / (superFac n : ℚ) = z := by
  choose A ha he using (generates_full (genericQ (n := n)) genericY)
  have hc : ∀ w i, Commute (fullX genericQ genericY i) (A w) :=
    fun w i => gen_comm (generic_comm hn i) (ha w)
  apply filtered_pair (fun w v z => A w v z) Q hq
  · exact fun w v => specialize_action (he w) (hc w) hQ h1 v
  · exact fun w _ _ _ hd _ hr => projection (he w) (hc w) hd hr

end

/-! ### The cyclic generator and its transpose -/

section
open Finset Function
open scoped Classical
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}

lemma parameter_pos (hi : i.val ≠ 0) : 0 < parameter i := by
  unfold parameter
  exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hi) (Nat.sub_pos_of_lt i.isLt)

lemma parameter_ne (i : Fin (k+1)) (h : i.val ≠ 0) : parameter i ≠ 0 := by
  exact (parameter_pos h).ne'

lemma interval_pos (a b : Fin (k+1)) : 0 < intervalQ parameter a b := by
  apply prod_pos
  intro i hi
  exact parameter_pos (by have := (mem_Ioc.mp hi).1; omega)

def hopWt (j : Fin (k+1)) (u : W (k+1)) : ℚ :=
  if u⁻¹ (j+1) < u⁻¹ j then
    if j = Fin.last k then (intervalQ parameter (u⁻¹ 0) (u⁻¹ j))⁻¹ else 1
  else 0

def stepOp (j : Fin (k+1)) : Mat (k+1) ℚ :=
  move (fun u => hop u j) (hopWt j)

def wheel (k : ℕ) : Mat (k+1) ℚ := ∑ j, stepOp j

lemma hopWt_pos (hh : u⁻¹ (j+1) < u⁻¹ j) : 0 < hopWt j u := by
  unfold hopWt
  rw [useTrue hh]
  split
  · exact inv_pos.mpr (interval_pos _ _)
  · exact zero_lt_one

lemma hopWt_nonneg (j : Fin (k+1)) (u : W (k+1)) : 0 ≤ hopWt j u := by
  by_cases h : u⁻¹ (j+1) < u⁻¹ j
  · exact (hopWt_pos h).le
  · rw [hopWt, useFalse h]

lemma mul_turn (A : Mat (k+1) ℚ) (u v : W (k+1)) :
    (A * turn (parameter (n := k+1))) u (cyc k * v) = A u v * turnWt parameter v := by
  simp [turn, Matrix.mul_apply, mul_ite]

lemma cancel_turn {A B : Mat (k+1) ℚ} (h : A * turn (parameter (n := k+1)) = B * turn (parameter (n := k+1))) : A = B := by
  ext u v
  apply mul_right_cancel₀ (turn_nz parameter parameter_ne v)
  rw [← mul_turn, ← mul_turn, h]

lemma wrap_turnWt (u : W (k+1)) :
    hopWt (Fin.last k) u * turnWt parameter (hop u (Fin.last k)) =
      turnWt parameter u * activePair ℚ 1 0 (cyc k * u) := by
  rw [hopWt, Fin.last_add_one, activePair, cyc_inv_one, cyc_inv_zero]
  by_cases h : u⁻¹ 0 < u⁻¹ (Fin.last k)
  swap
  · rw [useFalse h, useFalse h, zero_mul, mul_zero]
  rw [useTrue h, useTrue h, useTrue rfl, mul_one, turnWt, hop, Fin.last_add_one, inv_swap_right,
    interval_split parameter h.le (Fin.le_last _)]
  exact inv_mul_cancel_left₀ (interval_pos _ _).ne' _

lemma wrap_turn (k : ℕ) :
    stepOp (Fin.last k) * turn (parameter (n := k+1)) = turn (parameter (n := k+1)) * lowerOp ℚ 1 0 := by
  ext u v
  simp only [stepOp, turn, lowerOp, move_mul, move_apply, cyc_hop, mul_ite, mul_zero, wrap_turnWt]

lemma wrap_delta (i : Fin (k+1)) :
    turn (parameter (n := k+1)) * keyDiag (deltaVal ℚ 1 0) i =
      keyDiag (deltaVal ℚ 0 (Fin.last k)) i * turn (parameter (n := k+1)) := by
  ext u v
  rw [keyDiag, keyDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, turn, move_apply]
  split
  · rename_i he
    subst v
    have h1 : (1 : Fin (k+1)) = (cyc k * u) i ↔ 0 = u i := by
      rw [← Equiv.Perm.inv_eq_iff_eq, cyc_inv_one, Equiv.Perm.inv_eq_iff_eq]
    have h2 : (0 : Fin (k+1)) = (cyc k * u) i ↔ Fin.last k = u i := by
      rw [← Equiv.Perm.inv_eq_iff_eq, cyc_inv_zero, Equiv.Perm.inv_eq_iff_eq]
    simp only [deltaVal, h1, h2, mul_comm]
  · rw [zero_mul, mul_zero]

lemma step_relation (hk : 0 < k) (i j : Fin (k+1)) :
    stepOp j * monoX (parameter (n := k+1)) i - monoX (parameter (n := k+1)) i * stepOp j =
      keyDiag (deltaVal ℚ (j+1) j) i := by
  rcases lt_or_eq_of_le (Fin.le_last j) with hj | rfl
  · have he : stepOp j = lowerOp ℚ (j+1) j := by
      ext u v
      simp [stepOp, lowerOp, hopWt, activePair, hop, hj.ne]
    rw [he, lower_mono (Fin.val_add_one_of_lt hj)]
  apply cancel_turn
  have hc := (turn_mono parameter i).eq
  rw [sub_mul, mul_assoc, ← hc, ← mul_assoc, wrap_turn, mul_assoc,
    mul_assoc (monoX (parameter (n := k+1)) i), wrap_turn, ← mul_assoc (monoX (parameter (n := k+1)) i),
    ← hc, mul_assoc, ← mul_sub, lower_mono (by rw [val_one hk, Fin.val_zero]),
    wrap_delta, Fin.last_add_one]

lemma wheel_comm (hk : 0 < k) (i : Fin (k+1)) : Commute (wheel k) (monoX (parameter (n := k+1)) i) := by
  unfold Commute SemiconjBy wheel
  rw [← sub_eq_zero, sum_mul, mul_sum, ← sum_sub_distrib]
  simp_rw [step_relation hk]
  ext u v
  by_cases he : u = v
  swap
  · simp [keyDiag, Matrix.sum_apply, he]
  subst v
  simp only [Matrix.sum_apply, keyDiag, Matrix.diagonal_apply_eq, deltaVal,
    sum_sub_distrib, Matrix.zero_apply]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin (k+1)))
    (fun j => if j = u i then (1 : ℚ) else 0))

lemma wheel_action (Q : W (k+1) → ℚ) (u : W (k+1)) :
    (wheel k).mulVec Q u = ∑ j, hopWt j u * Q (hop u j) := by
  rw [wheel, Matrix.sum_mulVec, Finset.sum_apply]
  simp [stepOp, Matrix.mulVec, dotProduct, ite_mul]

lemma zero_lt_last (hk : 0 < k) : (0 : Fin (k+1)) < Fin.last k := by
  simpa [Fin.lt_def] using hk

lemma cyc_hops (hk : 0 < k) : (cyc k)⁻¹ (0+1) < (cyc k)⁻¹ 0 := by
  have h := cyc_inv (1 : W (k+1)) 0
  have h' := cyc_inv_zero (1 : W (k+1))
  rw [mul_one, inv_one, Equiv.Perm.one_apply] at h h'
  rw [h, h']
  exact zero_lt_last hk

lemma cyc_stops (hj : j ≠ 0) : ¬(cyc k)⁻¹ (j+1) < (cyc k)⁻¹ j := by
  have he := cyc_inv (1 : W (k+1)) j
  rw [mul_one, inv_one, Equiv.Perm.one_apply] at he
  rw [he]
  have hg := image_inv (cyc k) j
  rw [cyc_apply] at hg
  have hh := congrArg Fin.val hg
  rw [Fin.val_add_one] at hh
  split at hh
  · exact (hj (Fin.ext (by simpa only [Fin.val_zero] using hh.symm))).elim
  · omega

lemma wheel_cyc (hk : 0 < k) (Q : W (k+1) → ℚ) :
    (wheel k).mulVec Q (cyc k) = Q (hop (cyc k) 0) := by
  rw [wheel_action, sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [hopWt, useTrue (cyc_hops hk), useFalse (zero_lt_last hk).ne, one_mul]
  · intro j _ hj
    rw [hopWt, useFalse (cyc_stops hj), zero_mul]

lemma wheel_of_eigen (hk : 0 < k) {Q : W (k+1) → ℚ} {x : Fin (k+1) → ℚ}
    (hQ : ∀ i, (monoX (parameter (n := k+1)) i).mulVec Q = x i • Q) (h1 : Q 1 = 1)
    (hc : Q (cyc k) ≠ 0) (hh : Q (hop (cyc k) 0) = Q (cyc k)) :
    (wheel k).mulVec Q = Q := by
  have he : ∀ i, fullX parameter (0 : Fin (k+1) → ℚ) i = monoX (parameter (n := k+1)) i := by
    intro i
    simp [fullX, keyDiag]
  have hf : ∀ i, (fullX parameter (0 : Fin (k+1) → ℚ) i).mulVec ((wheel k).mulVec Q) =
      x i • (wheel k).mulVec Q := by
    intro i
    rw [he, Matrix.mulVec_mulVec, ← (wheel_comm hk i).eq, ← Matrix.mulVec_mulVec,
      hQ, Matrix.mulVec_smul]
  have ht := eigen_unique (fun i => by rw [he]; exact hQ i) h1 hf
  have hs := congrFun ht (cyc k)
  rw [wheel_cyc hk, hh, Pi.smul_apply, smul_eq_mul] at hs
  have ha : (wheel k).mulVec Q 1 = 1 :=
    mul_right_cancel₀ hc (hs.symm.trans (one_mul _).symm)
  rwa [ha, one_smul] at ht

lemma wheel_prop {f : W (k+1) → ℚ} (h : (wheel k).mulVec f = f)
    (hf : ∀ u, 0 ≤ f u) (hu : f u = 0) (hj : u⁻¹ (j+1) < u⁻¹ j) :
    f (hop u j) = 0 := by
  have he := congrFun h u
  rw [wheel_action, hu] at he
  have hx := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hopWt_nonneg i u) (hf (hop u i)))).mp he j (mem_univ _)
  exact (mul_eq_zero.mp hx).resolve_left (hopWt_pos hj).ne'

lemma wheel_unique {f h : W (k+1) → ℚ} (hf : (wheel k).mulVec f = f)
    (hh : (wheel k).mulVec h = h) (hp : ∀ u, 0 < h u) :
    ∃ a : ℚ, ∀ u, f u = a * h u := by
  obtain ⟨u, _, hu⟩ := exists_min_image univ (fun z => f z / h z) univ_nonempty
  let a := f u / h u
  have ha : ∀ v, 0 ≤ (f - a • h) v := fun v =>
    sub_nonneg.mpr ((le_div_iff₀ (hp v)).mp (hu v (mem_univ _)))
  have he : (f - a • h) u = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hp u).ne').symm
  have ht : (wheel k).mulVec (f - a • h) = f - a • h := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hf, hh]
  refine ⟨a, fun v => sub_eq_zero.mp ?_⟩
  exact hop_all (P := fun z => (f - a • h) z = 0) (fun _ _ => wheel_prop ht ha) he v

lemma dual_apply (u : W (k+1)) (i : Fin (k+1)) : dualW u i = (u i).rev := by
  rfl

lemma dual_invol (u : W (k+1)) : dualW (dualW u) = u := by
  exact Equiv.Perm.ext fun i => by rw [dual_apply, dual_apply, Fin.rev_rev]

lemma dual_pre (u : W (k+1)) (i : Fin (k+1)) : (dualW u)⁻¹ (i.rev) = u⁻¹ i := by
  apply Equiv.Perm.inv_eq_iff_eq.mpr
  rw [dual_apply, image_inv]

def revIndex (k : ℕ) : W (k+1) := (Equiv.addRight 1).trans Fin.revPerm

@[simp] lemma revIndex_apply (j : Fin (k+1)) : revIndex k j = (j+1).rev := by
  rfl

lemma revIndex_add (j : Fin (k+1)) : revIndex k j + 1 = j.rev := by
  rw [revIndex_apply, Fin.rev_add, sub_add_cancel]

lemma revIndex_last (j : Fin (k+1)) : revIndex k j = Fin.last k ↔ j = Fin.last k := by
  have he : revIndex k (Fin.last k) = Fin.last k := by simp
  exact (show revIndex k j = Fin.last k ↔ revIndex k j = revIndex k (Fin.last k) by rw [he]).trans
    (revIndex k).injective.eq_iff

lemma dual_hop (u : W (k+1)) (j : Fin (k+1)) :
    dualW (hop u j) = hop (dualW u) (revIndex k j) := by
  have h := flip_values Fin.revPerm (j+1) j
  rw [flipAt] at h
  change Equiv.swap (j+1).rev j.rev * Fin.revPerm = _ at h
  rw [dualW, hop, hop, dualW, revIndex_add, revIndex_apply, ← mul_assoc, ← h,
    Equiv.swap_comm, mul_assoc]

lemma hopWt_dual (u : W (k+1)) (j : Fin (k+1)) :
    hopWt (revIndex k j) (hop (dualW u) (revIndex k j)) = hopWt j u := by
  rw [hopWt, hopWt, hop, inv_swap_left, inv_swap_right, revIndex_add,
    dual_pre]
  simp only [revIndex_last]
  rw [revIndex_apply, dual_pre]
  by_cases hj : j = Fin.last k
  swap
  · simp only [useFalse hj]
  subst j
  simp only [Fin.last_add_one, Fin.rev_zero, Fin.rev_last]
  have h : (Equiv.swap 0 (Fin.last k) * dualW u)⁻¹ 0 = u⁻¹ 0 := by
    rw [inv_swap_left, ← Fin.rev_zero, dual_pre]
  rw [h]

lemma wheel_reverse {f : W (k+1) → ℚ}
    (h : ∀ u, f u = ∑ j, hopWt j (hop u j) * f (hop u j)) :
    (wheel k).mulVec (fun u => f (dualW u)) = fun u => f (dualW u) := by
  funext u
  rw [wheel_action]
  refine Eq.trans ?_ (h (dualW u)).symm
  refine Fintype.sum_equiv (revIndex k) _ _ fun j => ?_
  rw [dual_hop, hopWt_dual]

end

/-! ### Normalization implies the integer numerator -/

section
open Finset Function
open scoped Classical
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}

def targetMass (k : ℕ) := ∏ j ∈ Icc 1 k, j.centralBinom

lemma target_pos (k : ℕ) : 0 < (targetMass k : ℚ) := by
  exact Nat.cast_pos.mpr (prod_pos fun j _ => j.centralBinom_pos)

def normalized (k : ℕ) (Q : W (k+1) → ℚ) : Prop :=
  Q 1 = 1 ∧ (∃ x : Fin (k+1) → ℚ, ∀ i, (monoX parameter i).mulVec Q = x i • Q) ∧
  (wheel k).mulVec Q = Q ∧
  (∑ u, Q u * Q (dualW u)) = (superFac (k+1) : ℚ) * targetMass k

lemma wheel_stationary {P h Q : W (k+1) → ℚ} (hQ : normalized k Q)
    (hp : ∀ u, 0 < h u) (hh : (wheel k).mulVec h = h)
    (hf : ∀ u, P u / h u = ∑ j, hopWt j (hop u j) * (P (hop u j) / h (hop u j))) :
    (∀ u, Q u ≠ 0) ∧ ∃ b : ℚ, ∀ u, P u = b * (Q u * Q (dualW u)) := by
  obtain ⟨a, ha⟩ := wheel_unique hQ.2.2.1 hh hp
  have ha0 : a ≠ 0 := by
    intro he
    have h1 := ha 1
    rw [hQ.1, he, zero_mul] at h1
    exact one_ne_zero h1
  refine ⟨fun u => (ha u).symm ▸ mul_ne_zero ha0 (hp u).ne', ?_⟩
  have hr := wheel_reverse (f := fun u => P u / h u) hf
  obtain ⟨c, hc⟩ := wheel_unique hr hh hp
  refine ⟨c / (a*a), fun u => ?_⟩
  have hs := hc (dualW u)
  rw [dual_invol] at hs
  rw [ha, ha, (div_eq_iff (hp u).ne').mp hs]
  field_simp

theorem denominator (hk : 0 < k) {P h Q : W (k+1) → ℚ} (hQ : normalized k Q)
    (hp : ∀ u, 0 < h u) (hh : (wheel k).mulVec h = h)
    (hf : ∀ u, P u / h u = ∑ j, hopWt j (hop u j) * (P (hop u j) / h (hop u j)))
    (ht : (∑ u, P u) = (k : ℚ) + 1) (u : W (k+1)) :
    ∃ A : ℤ, P u = (A : ℚ) / targetMass k := by
  obtain ⟨hn, b, hb⟩ := wheel_stationary hQ hp hh hf
  obtain ⟨x, hx⟩ := hQ.2.1
  obtain ⟨c, hc⟩ := quantum_integral (by omega) hx hQ.1 hn u
  have hb' : b * ((superFac (k+1) : ℚ) * targetMass k) = (k : ℚ)+1 := by
    rw [← hQ.2.2.2, mul_sum, ← ht]
    exact sum_congr rfl fun i _ => (hb i).symm
  refine ⟨((k : ℤ)+1)*c, ?_⟩
  rw [hb]
  push_cast
  rw [← hc, ← hb']
  have hm := target_pos k
  have hs : 0 < (superFac (k+1) : ℚ) := Nat.cast_pos.mpr (superFac_pos _)
  field_simp

end

/-! ### The rectangular hook factors -/

section
open Finset Function
open scoped Classical
open OMA.S_arxiv_2512_24346_c2
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}

def boxH (a b : ℕ) : ℕ := ∏ i ∈ range a, ∏ j ∈ range b, (i+j+1)

lemma box_pos (a b : ℕ) : 0 < boxH a b := by
  exact prod_pos fun i _ => prod_pos fun j _ => Nat.succ_pos _

lemma box_flip (a b : ℕ) : boxH a b = boxH b a := by
  unfold boxH
  rw [prod_comm]
  exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => by rw [add_comm i j]

lemma prod_factorial (n : ℕ) : ∏ i ∈ range n, (i + 1) = n.factorial := by
  induction n with
    | zero => simp
    | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ, mul_comm]

lemma box_succ (a b : ℕ) :
    boxH (a+1) b = (∏ i ∈ range a, ∏ j ∈ range b, (i+j+2)) * b.factorial := by
  rw [boxH, prod_range_succ', ← prod_factorial]
  simp only [zero_add, Nat.succ_add]

lemma box_ratio (a b : ℕ) :
    boxH (a+1) b * a.factorial = boxH a (b+1) * b.factorial := by
  rw [box_flip a, box_succ, box_succ, prod_comm (s := range b)]
  simp only [add_comm]
  ring

def rect (k i : ℕ) : ℚ := boxH i (k+1-i)

lemma rect_pos (k i : ℕ) : 0 < rect k i := by
  exact Nat.cast_pos.mpr (box_pos _ _)

lemma rect_succ (k i : ℕ) : rect k (i+1) = (hooks k i : ℚ) := by
  simp [rect, boxH, hooks]

lemma rect_ratio (a : Fin (k+1)) :
    rect k (a.val+1) * (a.val.factorial : ℚ) =
      rect k a.val * ((k-a.val).factorial : ℚ) := by
  unfold rect
  rw [show k + 1 - (a.val + 1) = k - a.val by omega,
    show k + 1 - a.val = k - a.val + 1 by omega]
  exact_mod_cast box_ratio a.val (k-a.val)

lemma parameter_succ (t : Fin k) :
    parameter t.succ = ((t.val + 1 : ℕ) : ℚ) * (↑(k-t.val) : ℚ) := by
  simp [parameter]

lemma interval_next {R : Type} [CommRing R] (q : Fin (k+1) → R) (t : Fin k) :
    intervalQ q t.castSucc t.succ = q t.succ := by
  have he : Ioc t.castSucc t.succ = {t.succ} := by
    ext i
    rw [mem_Ioc, mem_singleton]
    have := Fin.val_castSucc t
    have := Fin.val_succ t
    omega
  rw [intervalQ, he, prod_singleton]

lemma interval_tail (a : Fin (k+1)) :
    intervalQ parameter a (Fin.last k) * (a.val.factorial : ℚ) =
      (k.factorial : ℚ) * ((k-a.val).factorial : ℚ) := by
  induction a using Fin.reverseInduction with
    | last => simp [intervalQ]
    | cast i ih => ?_
  rw [interval_split parameter Fin.castSucc_lt_succ.le (Fin.le_last i.succ),
    interval_next, parameter_succ, Fin.val_castSucc]
  rw [Fin.val_succ, Nat.factorial_succ, Nat.cast_mul] at ih
  have hg := Nat.factorial_succ (k-(i.val+1))
  rw [show k-(i.val+1)+1 = k-i.val by omega] at hg
  rw [hg, Nat.cast_mul]
  linear_combination ((k-i.val : ℕ) : ℚ) * ih

lemma interval_rect (a : Fin (k+1)) :
    intervalQ parameter a (Fin.last k) * rect k a.val =
      (k.factorial : ℚ) * rect k (a.val+1) := by
  apply mul_right_cancel₀ (show (a.val.factorial : ℚ) ≠ 0 from by positivity)
  rw [mul_right_comm _ (rect _ _), interval_tail, mul_assoc, mul_assoc, rect_ratio,
    mul_comm _ (rect _ _)]

def descend (u : W (k+1)) (t : Fin k) : ℚ :=
  if u t.succ < u t.castSucc then rect k (t.val+1) else 1

def gauge (u : W (k+1)) : ℚ := ∏ t, descend u t

lemma gauge_pos (u : W (k+1)) : 0 < gauge u := by
  refine prod_pos fun i _ => ?_
  unfold descend
  split
  · exact rect_pos _ _
  · exact zero_lt_one

lemma rect_left (a : Fin (k+1)) :
    ∏ t : Fin k, (if a = t.castSucc then rect k (t.val+1) else 1) = rect k (a.val+1) := by
  have h := prod_ite_eq (univ : Finset (Fin (k+1))) a (fun i => rect k (i.val+1))
  rw [Fin.prod_univ_castSucc, useTrue (mem_univ _)] at h
  have hr : rect k ((Fin.last k).val+1) = 1 := by simp [rect, boxH]
  simp only [hr, ite_self, mul_one, Fin.val_castSucc] at h
  exact h

lemma rect_right (a : Fin (k+1)) :
    ∏ t : Fin k, (if a = t.succ then rect k (t.val+1) else 1) = rect k a.val := by
  have h := prod_ite_eq (univ : Finset (Fin (k+1))) a (fun i => rect k i.val)
  rw [Fin.prod_univ_succ, useTrue (mem_univ _)] at h
  have hr : rect k (0 : Fin (k+1)).val = 1 := by simp [rect, boxH]
  simp only [hr, ite_self, one_mul, Fin.val_succ] at h
  exact h

lemma descend_rotate (u : W (k+1)) (t : Fin k) :
    descend (cyc k * u) t * (if u⁻¹ (Fin.last k) = t.castSucc then rect k (t.val+1) else 1) =
      descend u t * (if u⁻¹ (Fin.last k) = t.succ then rect k (t.val+1) else 1) := by
  have h := u.injective.ne (Fin.castSucc_lt_succ (i := t)).ne
  have hl := Fin.val_last k
  simp only [descend, Equiv.Perm.mul_apply, cyc_apply, Equiv.Perm.inv_eq_iff_eq,
    Fin.lt_def, Fin.val_add_one]
  split_ifs <;> first | omega | simp

lemma gauge_rotate (u : W (k+1)) :
    gauge (cyc k * u) * rect k ((u⁻¹ (Fin.last k)).val + 1) =
      gauge u * rect k (u⁻¹ (Fin.last k)).val := by
  rw [← rect_left, ← rect_right, gauge, gauge, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun t _ => descend_rotate u t

lemma gauge_turn (u : W (k+1)) :
    turnWt parameter u * gauge (cyc k * u) = (k.factorial : ℚ) * gauge u := by
  apply mul_right_cancel₀ (rect_pos k (u⁻¹ (Fin.last k)).val).ne'
  rw [mul_right_comm, turnWt, interval_rect, mul_assoc, mul_comm (rect _ _), gauge_rotate,
    mul_assoc]

def fee (a b : Fin (k+1)) : ℚ :=
  if b.val = a.val + 1 then 1 / rect k (a.val+1) else 1

lemma fee_prod (a b : Fin (k+1)) (h : a < b) :
    ∏ t : Fin k, (if a = t.castSucc then fee a b else 1) = fee a b := by
  have ht := prod_ite_eq (univ : Finset (Fin (k+1))) a (fun _ => fee a b)
  have hn := (h.trans_le (Fin.le_last b)).ne
  rwa [Fin.prod_univ_castSucc, useFalse hn, mul_one, useTrue (mem_univ _)] at ht

lemma descend_hop (u : W (k+1)) (t : Fin k)
    (hj : j < Fin.last k) (hu : u⁻¹ (j+1) < u⁻¹ j) :
    descend (hop u j) t =
      (if u⁻¹ (j+1) = t.castSucc then fee (u⁻¹ (j+1)) (u⁻¹ j) else 1) * descend u t := by
  have hxy := Fin.val_add_one_of_lt hj
  have ht := Fin.castSucc_lt_succ (i := t)
  by_cases he : u⁻¹ (j+1) = t.castSucc ∧ u⁻¹ j = t.succ
  · obtain ⟨ha, hb⟩ := he
    rw [useTrue ha, ha, hb, fee, Fin.val_succ, Fin.val_castSucc, useTrue rfl]
    rw [Equiv.Perm.inv_eq_iff_eq] at ha hb
    rw [descend, descend, hop, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ← ha, ← hb, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hj' : j < j+1 := by rw [Fin.lt_def, hxy]; exact Nat.lt_succ_self _
    rw [useFalse hj'.not_gt, useTrue hj']
    exact (one_div_mul_cancel (rect_pos _ _).ne').symm
  have h1 : ¬(u t.succ = j+1 ∧ u t.castSucc = j) := by
    rintro ⟨ha,hb⟩
    rw [← ha, ← hb, inv_image, inv_image] at hu
    exact ht.not_gt hu
  have h2 : ¬(u t.castSucc = j+1 ∧ u t.succ = j) := by
    rintro ⟨ha,hb⟩
    exact he ⟨Equiv.Perm.inv_eq_iff_eq.mpr ha.symm, Equiv.Perm.inv_eq_iff_eq.mpr hb.symm⟩
  have h3 : (if u⁻¹ (j+1) = t.castSucc then fee (u⁻¹ (j+1)) (u⁻¹ j) else 1) = 1 := by
    split
    · rename_i ha
      apply useFalse
      intro h
      apply he
      refine ⟨ha, Fin.ext ?_⟩
      rw [h, ha, Fin.val_castSucc, Fin.val_succ]
    · rfl
  rw [h3, one_mul]
  simp only [descend, hop, Equiv.Perm.mul_apply, swap_near_lt hxy h1 h2]

lemma gauge_hop (hj : j < Fin.last k) (hu : u⁻¹ (j+1) < u⁻¹ j) :
    gauge (hop u j) = fee (u⁻¹ (j+1)) (u⁻¹ j) * gauge u := by
  rw [gauge, gauge, ← fee_prod _ _ hu, ← prod_mul_distrib]
  exact prod_congr rfl fun t _ => descend_hop u t hj hu

lemma gauge_wrap (hk : 0 < k) (hu : u⁻¹ 0 < u⁻¹ (Fin.last k)) :
    hopWt (Fin.last k) u * gauge (hop u (Fin.last k)) =
      fee (u⁻¹ 0) (u⁻¹ (Fin.last k)) * gauge u := by
  have hh : (cyc k * u)⁻¹ (0+1) < (cyc k * u)⁻¹ 0 := by
    rw [zero_add, cyc_inv_one, cyc_inv_zero]
    exact hu
  have hg := gauge_hop (zero_lt_last hk) hh
  rw [zero_add, cyc_inv_one, cyc_inv_zero] at hg
  have hw := wrap_turnWt u
  rw [activePair, useTrue (by simpa using hh), mul_one] at hw
  apply mul_left_cancel₀ (show (k.factorial : ℚ) ≠ 0 from by positivity)
  rw [mul_left_comm, ← gauge_turn, ← mul_assoc, hw, cyc_hop]
  have he : Equiv.swap 1 0 * (cyc k * u) = hop (cyc k * u) 0 := by rw [hop, zero_add]
  rw [he, hg, mul_left_comm, gauge_turn, mul_left_comm]

end

section
open Finset Function
open scoped Classical
open OMA.S_arxiv_2512_24346_c2
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}
variable {φ π : Arr k → ℚ}

lemma gauge_factor (hk : 0 < k) (hu : u⁻¹ (j+1) < u⁻¹ j) :
    hopWt j u * gauge (hop u j) = factor u⁻¹ (j+1) * gauge u := by
  have he : factor u⁻¹ (j+1) = fee (u⁻¹ (j+1)) (u⁻¹ j) := by
    rw [factor, fee, add_sub_cancel_right, rect_succ]
  rw [he]
  rcases lt_or_eq_of_le (Fin.le_last j) with hj | rfl
  · rw [hopWt, useTrue hu, useFalse hj.ne, one_mul, gauge_hop hj hu]
  · rw [Fin.last_add_one] at hu ⊢
    exact gauge_wrap hk hu

lemma hop_inverse (u : W (k+1)) (j : Fin (k+1)) :
    (hop u j)⁻¹ = jump u⁻¹ (j+1) := by
  rw [hop, mul_inv_rev, Equiv.swap_inv, Equiv.swap_comm, jump, add_sub_cancel_right]
  rfl

lemma jump_pre (w : Arr k) (j : Fin (k+1)) (v : W (k+1)) :
    jump w (j+1) = v⁻¹ ↔ w = (hop v j)⁻¹ := by
  have h : jump w (j+1) = (hop w⁻¹ j)⁻¹ := by rw [hop_inverse, inv_inv]
  rw [h, inv_inj, ← inv_eq_iff_eq_inv]
  exact ⟨fun he => by rw [← he, hop_twice], fun he => by rw [he, hop_twice]⟩

def liftDim (φ : Arr k → ℚ) (u : W (k+1)) := gauge u * φ u⁻¹

lemma lift_pos (h : IsDimension φ) (u : W (k+1)) : 0 < liftDim φ u := by
  exact mul_pos (gauge_pos _) (h.1 _)

lemma lift_jump (hk : 0 < k) (φ : Arr k → ℚ) (u : W (k+1)) (j : Fin (k+1)) :
    hopWt j u * liftDim φ (hop u j) =
      gauge u * (if u⁻¹ (j+1) < u⁻¹ ((j+1)-1) then
        factor u⁻¹ (j+1) * φ (jump u⁻¹ (j+1)) else 0) := by
  rw [liftDim, add_sub_cancel_right, ← mul_assoc, hop_inverse]
  by_cases hj : u⁻¹ (j+1) < u⁻¹ j
  · rw [useTrue hj, gauge_factor hk hj]
    ring
  · rw [useFalse hj, hopWt, useFalse hj, zero_mul, zero_mul, mul_zero]

lemma lift_eigen (hk : 0 < k) (h : IsDimension φ) :
    (wheel k).mulVec (liftDim φ) = liftDim φ := by
  funext u
  rw [wheel_action]
  conv =>
    rhs
    rw [liftDim, h.2.2, mul_sum]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun j => lift_jump hk φ u j)

lemma lift_rate (hk : 0 < k) (φ : Arr k → ℚ) (u : W (k+1)) (j : Fin (k+1)) :
    rate φ u⁻¹ (j+1) = hopWt j u * liftDim φ (hop u j) / liftDim φ u := by
  rw [lift_jump hk, liftDim, rate]
  split
  · have := gauge_pos u
    field_simp
  · rw [mul_zero, zero_div]

lemma lift_stationary (hk : 0 < k) (h : IsDimension φ) (hs : IsStationary φ π)
    (u : W (k+1)) :
    π u⁻¹ / liftDim φ u =
      ∑ j, hopWt j (hop u j) * (π (hop u j)⁻¹ / liftDim φ (hop u j)) := by
  conv =>
    lhs
    rw [hs.2.2.2, sum_comm, sum_div]
  symm
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => ?_
  rw [show (Equiv.addRight 1) j = j + 1 from rfl]
  simp only [jump_pre, sum_ite_eq', mem_univ, ite_true]
  rw [lift_rate hk, hop_twice]
  have := lift_pos h u
  field_simp

theorem from_normalized (hk : 0 < k) {Q : W (k+1) → ℚ} (hQ : normalized k Q)
    (h : IsDimension φ) (hs : IsStationary φ π) (w : Arr k) :
    ∃ z : ℤ, π w = (z : ℚ) / (targetMass k : ℚ) := by
  have ht : ∑ u : W (k+1), π u⁻¹ = (k : ℚ)+1 := by
    exact (Equiv.sum_comp (Equiv.inv (W (k+1))) π).trans hs.2.2.1
  have he := denominator hk (P := fun u => π u⁻¹) hQ (lift_pos h) (lift_eigen hk h)
    (lift_stationary hk h hs) ht w⁻¹
  simpa only [inv_inv] using he

end

/-! ### Scalar continuants -/

section
open Finset Function
open scoped Classical
variable {k n i j a b d s : ℕ}

def coord (k i : ℕ) : ℚ := (k : ℚ) - 2 * i

def linkQ (k i : ℕ) : ℚ := (i : ℚ) * ((k : ℚ) + 1 - i)

def sol (k j a : ℕ) : ℚ := (j.choose a : ℚ) * ((k-a).descFactorial (j-a) : ℚ)

def tailSol (k j a : ℕ) : ℚ := (-1 : ℚ) ^ (j+a) * sol k j a

def lag {R : Type} [Zero R] (f : ℕ → R) (a : ℕ) : R := if a = 0 then 0 else f (a-1)

@[simp] lemma lag_zero {R : Type} [Zero R] (f : ℕ → R) : lag f 0 = 0 := by
  rfl

@[simp] lemma lag_succ {R : Type} [Zero R] (f : ℕ → R) (a : ℕ) : lag f (a+1) = f a := by
  simp [lag]

lemma link_fin (i : Fin (k+1)) : parameter i = linkQ k i.val := by
  unfold parameter linkQ
  push_cast [Nat.cast_sub i.isLt.le]
  ring

lemma sol_gt (k : ℕ) (h : j < a) : sol k j a = 0 := by
  simp [sol, Nat.choose_eq_zero_of_lt h]

@[simp] lemma sol_eq (k j : ℕ) : sol k j j = 1 := by
  simp [sol]

@[simp] lemma sol_const (k j : ℕ) : sol k j 0 = (k.descFactorial j : ℚ) := by
  simp [sol]

lemma sol_last (k a : ℕ) : sol k (k+1) a = if a = k+1 then 1 else 0 := by
  rcases lt_trichotomy a (k+1) with h | rfl | h
  · rw [sol, useFalse h.ne, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]
  · simp
  · rw [sol_gt k h, useFalse h.ne']

lemma sol_lower (hj : j ≤ k) (a : ℕ) :
    linkQ k j * sol k (j-1) a = ((j : ℚ) - a) * sol k j a := by
  rcases le_or_gt j a with h | h
  · rcases h.eq_or_lt with rfl | h
    · rw [sub_self, zero_mul]
      cases j with
        | zero => simp [linkQ]
        | succ j => rw [sol_gt k (by omega), mul_zero]
    · rw [sol_gt k (show j-1 < a by omega), sol_gt k h, mul_zero, mul_zero]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hc := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq m a)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hc
  rw [sol, sol, Nat.succ_eq_add_one m, Nat.add_sub_cancel, show m+1-a = (m-a)+1 by omega, Nat.descFactorial_succ,
    show k-a-(m-a) = k-m by omega, Nat.cast_mul, Nat.cast_sub (by omega)]
  unfold linkQ
  rw [Nat.cast_add, Nat.cast_one] at hc ⊢
  linear_combination ((k : ℚ) - m) * (↑((k-a).descFactorial (m-a)) : ℚ) * hc

lemma sol_step (hj : j ≤ k) (a : ℕ) :
    sol k (j+1) a = lag (sol k j) a + ((k : ℚ)-j-a) * sol k j a := by
  cases a with
    | zero => simp [Nat.descFactorial_succ, Nat.cast_sub hj]
    | succ a => ?_
  rw [lag_succ]
  rcases le_or_gt j a with h | h
  · rcases h.eq_or_lt with rfl | h
    · rw [sol_eq, sol_eq, sol_gt k (by omega), mul_zero, add_zero]
    · rw [sol_gt k (show j+1 < a+1 by omega), sol_gt k h, sol_gt k (by omega), mul_zero, add_zero]
  have hc := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq j a)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h.le, Nat.cast_add, Nat.cast_one] at hc
  have he : ((k-a).descFactorial (j-a) : ℚ) =
      ((k : ℚ)-a) * ↑((k-(a+1)).descFactorial (j-(a+1))) := by
    rw [show k-a = k-(a+1)+1 by omega, show j-a = j-(a+1)+1 by omega,
      Nat.succ_descFactorial_succ, show k-(a+1)+1 = k-a by omega, Nat.cast_mul, Nat.cast_sub (by omega)]
  rw [sol, sol, sol, he, Nat.add_sub_add_right,
    show j-a = j-(a+1)+1 by omega, Nat.descFactorial_succ, show k-(a+1)-(j-(a+1)) = k-j by omega,
    Nat.cast_mul, Nat.cast_sub hj, Nat.choose_succ_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linear_combination (↑((k-(a+1)).descFactorial (j-(a+1))) : ℚ) * hc

lemma sol_rec (hj : j ≤ k) (a : ℕ) :
    sol k (j+1) a =
      lag (sol k j) a + coord k j * sol k j a + linkQ k j * sol k (j-1) a := by
  rw [sol_lower hj, sol_step hj, coord]
  ring

lemma tail_last (k a : ℕ) : tailSol k (k+1) a = if a = k+1 then 1 else 0 := by
  rw [tailSol, sol_last]
  split
  · subst a
    rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [mul_zero]

lemma lag_tail (k j a : ℕ) :
    lag (tailSol k j) a = (-1 : ℚ)^(j+1+a) * lag (sol k j) a := by
  cases a with
    | zero => simp
    | succ a => ?_
  rw [lag_succ, lag_succ, tailSol, show j+1+a.succ = j+a+2 by omega, pow_add _ _ 2, neg_one_sq, mul_one]

lemma tail_rec (hj : j ≤ k) (a : ℕ) :
    tailSol k (j+1) a =
      lag (tailSol k j) a - coord k j * tailSol k j a + linkQ k j * tailSol k (j-1) a := by
  rw [lag_tail, tailSol, sol_rec hj, tailSol, tailSol]
  have he : (-1 : ℚ)^(j+1+a) = -((-1 : ℚ)^(j+a)) := by
    rw [show j+1+a = j+a+1 by omega, pow_succ, mul_neg_one]
  by_cases hz : j = 0
  · rw [he, show linkQ k j = 0 by simp [linkQ, hz]]
    ring
  have he' : (-1 : ℚ)^(j-1+a) = (-1 : ℚ)^(j+1+a) := by
    rw [show j+1+a = (j-1+a)+2 by omega, pow_add _ _ 2, neg_one_sq, mul_one]
  rw [he', he]
  ring

end

/-! ### The telescoping identity for mixed columns -/

section
open Finset Function
open scoped Classical
variable {k n i j a b d s : ℕ}
variable {R : Type} [CommRing R] {c : ℚ →+* R} {P : ℕ → ℕ → R} {Y : Fin (k+1) → R}

def mix (f g : ℕ → R) (a : ℕ) : R :=
  ∑ p ∈ antidiagonal a, f p.1 * g p.2

lemma mix_lag (f g : ℕ → R) (a : ℕ) :
    mix (lag f) g a = mix f (lag g) a := by
  unfold mix
  cases a with
    | zero => simp
    | succ a => ?_
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'
    (f := fun p => f p.1 * lag g p.2)]
  simp

def reflected (c : ℚ →+* R) (k j a : ℕ) := c (tailSol k j a)

lemma reflected_rec (c : ℚ →+* R) (hj : j ≤ k) (a : ℕ) :
    reflected c k (j+1) a = lag (reflected c k j) a - c (coord k j) * reflected c k j a +
      c (linkQ k j) * reflected c k (j-1) a := by
  unfold reflected
  rw [tail_rec hj, map_add, map_sub, map_mul, map_mul]
  simp only [lag, apply_ite c, map_zero]

lemma reflected_cut (c : ℚ →+* R) (hj : j ≤ k) (a : ℕ) :
    reflected c k (k-j+1) a = lag (reflected c k (k-j)) a +
      c (coord k j) * reflected c k (k-j) a +
      c (linkQ k (j+1)) * reflected c k (k-j-1) a := by
  have h1 : coord k (k-j) = -coord k j := by
    rw [coord, coord, Nat.cast_sub hj]
    ring
  have h2 : linkQ k (k-j) = linkQ k (j+1) := by
    rw [linkQ, linkQ, Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
    ring
  rw [reflected_rec c (Nat.sub_le k j), h1, h2, map_neg, neg_mul, sub_neg_eq_add]

def recurrence (k : ℕ) (c : ℚ →+* R) (P : ℕ → ℕ → R) (Y : Fin (k+1) → R) : Prop :=
  ∀ j a, P (j.val+1) a = lag (P j.val) a + Y j * P j.val a +
    c (linkQ k j.val) * P (j.val-1) a

def joined (c : ℚ →+* R) (P : ℕ → ℕ → R) (k j a : ℕ) :=
  mix (P j) (reflected c k (k+1-j)) a +
    c (linkQ k j) * mix (P (j-1)) (reflected c k (k-j)) a

lemma join_step (h : recurrence k c P Y) (j : Fin (k+1)) (a : ℕ) :
    joined c P k (j.val+1) a - joined c P k j.val a =
      mix (P j.val) (reflected c k (k-j.val)) a * (Y j - c (coord k j.val)) := by
  have hj : j.val ≤ k := by omega
  have hq := mix_lag (P j.val) (reflected c k (k-j.val)) a
  unfold joined
  rw [show k+1-(j.val+1) = k-j.val by omega, show k+1-j.val = k-j.val+1 by omega,
    show k-(j.val+1) = k-j.val-1 by omega, Nat.add_sub_cancel]
  unfold mix at hq ⊢
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr hq)
  simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ij _ => ?_
  rw [h j, reflected_cut c hj]
  ring

def coupling (c : ℚ →+* R) (P : ℕ → ℕ → R) (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) R :=
  Matrix.of fun i j => mix (P j.val) (reflected c k (k-j.val)) (k-i.val)

lemma join_first (c : ℚ →+* R) (P : ℕ → ℕ → R) (ha : a ≤ k) :
    joined c P k 0 a = 0 := by
  rw [joined, Nat.sub_zero, show linkQ k 0 = 0 by simp [linkQ], map_zero, zero_mul, add_zero]
  refine sum_eq_zero fun p hp => ?_
  have he := mem_antidiagonal.mp hp
  rw [reflected, tail_last, useFalse (by omega), map_zero, mul_zero]

lemma join_last (c : ℚ →+* R) (ha : a ≤ k) (h : ∀ j ≤ k, P (k+1) j = 0) :
    joined c P k (k+1) a = 0 := by
  rw [joined, show linkQ k (k+1) = 0 by simp [linkQ], map_zero, zero_mul, add_zero]
  refine sum_eq_zero fun p hp => ?_
  have he := mem_antidiagonal.mp hp
  rw [h _ (by omega), zero_mul]

lemma coupling_null (h : recurrence k c P Y) (hz : ∀ j ≤ k, P (k+1) j = 0) :
    (coupling c P k).mulVec (fun i => Y i - c (coord k i.val)) = 0 := by
  funext i
  have hi : k-i.val ≤ k := Nat.sub_le _ _
  have he := sum_range_sub (fun j => joined c P k j (k-i.val)) (k+1)
  rw [← Fin.sum_univ_eq_sum_range, join_last c hi hz, join_first c P hi, sub_zero] at he
  exact (sum_congr rfl fun j _ => (join_step h j (k-i.val)).symm).trans he

lemma coupling_kills (h : recurrence k c P Y) (hz : ∀ j ≤ k, P (k+1) j = 0)
    (i : Fin (k+1)) :
    (coupling c P k).det * Y i = c (coord k i.val) * (coupling c P k).det := by
  have he := congrArg (coupling c P k).adjugate.mulVec (coupling_null h hz)
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at he
  have ht := congrFun he i
  change (coupling c P k).det * (Y i - c (coord k i.val)) = 0 at ht
  rw [mul_sub] at ht
  exact (sub_eq_zero.mp ht).trans (mul_comm _ _)

end

/-! ### Finite differences and triangular evaluation -/

section
open Finset Function
open scoped Classical
variable {k n i j a b d s : ℕ}

def diff (f : ℕ → ℚ) (j : ℕ) := f (j+1) - f j

def delta : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | d+1, f => delta d (diff f)

lemma delta_add (d : ℕ) (f g : ℕ → ℚ) :
    delta d (fun j => f j + g j) = delta d f + delta d g := by
  induction d generalizing f g with
    | zero => rfl
    | succ d ih => ?_
  have h : diff (fun j => f j + g j) = fun j => diff f j + diff g j := by
    funext j
    simp only [diff]
    ring
  rw [delta, h, ih, delta, delta]

lemma delta_scale (d : ℕ) (f : ℕ → ℚ) (c : ℚ) :
    delta d (fun j => f j * c) = delta d f * c := by
  induction d generalizing f with
    | zero => rfl
    | succ d ih => ?_
  rw [delta, delta]
  unfold diff
  simp only [← sub_mul]
  exact ih (diff f)

lemma delta_sum {ι : Type} (S : Finset ι) (f : ι → ℕ → ℚ) (d : ℕ) :
    delta d (fun j => ∑ i ∈ S, f i j) = ∑ i ∈ S, delta d (f i) := by
  induction d generalizing f with
    | zero => rfl
    | succ d ih => ?_
  rw [delta]
  unfold diff
  simp only [← sum_sub_distrib]
  exact ih (fun i => diff (f i))

lemma delta_congr {f g : ℕ → ℚ} (h : ∀ i ≤ d, f i = g i) : delta d f = delta d g := by
  induction d generalizing f g with
    | zero => exact h 0 le_rfl
    | succ d ih => ?_
  rw [delta, delta]
  exact ih fun i hi => by rw [diff, diff, h _ (by omega), h i (by omega)]

lemma delta_const (d : ℕ) (c : ℚ) : delta (d+1) (fun _ => c) = 0 := by
  induction d generalizing c with
    | zero => exact sub_self c
    | succ d ih => ?_
  exact ih (c-c)

def basisDiff (k a b j : ℕ) : ℚ :=
  (j.choose a : ℚ) * ((-1 : ℚ)^b * ((k-j).choose b : ℚ))

lemma basis_both (a b : ℕ) (hj : j < k) :
    diff (basisDiff k (a+1) (b+1)) j =
      basisDiff (k-1) a (b+1) j + basisDiff (k-1) (a+1) b j := by
  unfold diff basisDiff
  rw [show k-(j+1) = k-1-j by omega, show k-j = k-1-j+1 by omega,
    Nat.choose_succ_succ, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

lemma basis_first (k a j : ℕ) :
    diff (basisDiff k (a+1) 0) j = basisDiff (k-1) a 0 j := by
  simp [diff, basisDiff, Nat.choose_succ_succ]

lemma basis_second (b : ℕ) (hj : j < k) :
    diff (basisDiff k 0 (b+1)) j = basisDiff (k-1) 0 b j := by
  unfold diff basisDiff
  rw [show k-(j+1) = k-1-j by omega, show k-j = k-1-j+1 by omega, Nat.choose_succ_succ, pow_succ]
  simp only [Nat.choose_zero_right, Nat.cast_add, Nat.cast_one]
  ring

lemma delta_basis (hab : a+b ≤ d) (hd : d ≤ k) :
    delta d (basisDiff k a b) = if a+b = d then (d.choose a : ℚ) else 0 := by
  induction d generalizing k a b with
    | zero => ?_
    | succ d ih => ?_
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a b
    simp [delta, basisDiff]
  cases a with
    | zero => ?_
    | succ a => ?_
  · cases b with
      | zero => ?_
      | succ b => ?_
    · have he : basisDiff k 0 0 = fun _ => 1 := by funext j; simp [basisDiff]
      rw [he, delta_const, useFalse (by omega)]
    · rw [delta, delta_congr (g := basisDiff (k-1) 0 b) (fun j hj => basis_second b (by omega))]
      rw [ih (by omega) (by omega)]
      simp
  cases b with
    | zero => ?_
    | succ b => ?_
  · rw [delta, delta_congr (g := basisDiff (k-1) a 0) (fun j _ => basis_first k a j)]
    rw [ih (by omega) (by omega)]
    by_cases he : a = d
    · subst a
      simp
    · simp [he]
  rw [delta, delta_congr (g := fun j => basisDiff (k-1) a (b+1) j + basisDiff (k-1) (a+1) b j)
    (fun j hj => basis_both a b (by omega))]
  rw [delta_add, ih (by omega) (by omega), ih (by omega) (by omega), Nat.choose_succ_succ]
  split_ifs <;> first | omega | simp

lemma delta_linear (f : ℕ → ℚ) (hd : d ≤ k) :
    delta d f = ∑ i : Fin (k+1), f i.val * delta d (fun j => if j = i.val then 1 else 0) := by
  let F (i : Fin (k+1)) (j : ℕ) : ℚ := (if j = i.val then 1 else 0) * f i.val
  have h : ∀ j ≤ d, f j = ∑ i : Fin (k+1), F i j := by
    intro j hj
    let a : Fin (k+1) := ⟨j, by omega⟩
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [F, a]
    · intro i _ hi
      have hne : j ≠ i.val := fun he => hi (Fin.ext he.symm)
      simp [F, hne]
  rw [delta_congr h, delta_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold F
  rw [delta_scale, mul_comm]

def differences (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℚ :=
  Matrix.of fun i j => delta (k-j.val) (fun m => if m = i.val then 1 else 0)

lemma differences_mul (f : ℕ → ℕ → ℚ) (i j : Fin (k+1)) :
    ((Matrix.of (fun a b : Fin (k+1) => f (k-a.val) b.val)) * differences k) i j =
      delta (k-j.val) (f (k-i.val)) := by
  exact (delta_linear _ (Nat.sub_le _ _)).symm

lemma perm_drop {σ : W n} (h : σ ≠ 1) : ∃ j, σ j < j := by
  by_contra! hn
  apply h
  apply Equiv.Perm.ext
  intro i
  by_contra he
  have ht : i < σ i := lt_of_le_of_ne (hn i) (Ne.symm he)
  have hs : ∑ j : Fin n, j.val < ∑ j, (σ j).val :=
    sum_lt_sum (fun j _ => hn j) ⟨i, mem_univ _, ht⟩
  rw [Equiv.sum_comp σ Fin.val] at hs
  exact hs.false

lemma det_lower {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, i < j → M i j = 0) : M.det = ∏ i, M i i := by
  rw [Matrix.det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp
  · intro σ _ hσ
    obtain ⟨i, hi⟩ := perm_drop hσ
    rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ i) (h _ _ hi), mul_zero]

lemma det_upper {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, j < i → M i j = 0) : M.det = ∏ i, M i i := by
  exact (Matrix.det_transpose M).symm.trans (det_lower M.transpose (fun i j hij => h j i hij))

def mirror (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℚ :=
  Matrix.of fun i j => basisDiff k 0 (k-i.val) j.val

lemma mirror_det (k : ℕ) :
    (mirror k).det = ∏ i : Fin (k+1), (-1 : ℚ)^(k-i.val) := by
  rw [det_lower]
  · simp [mirror, basisDiff]
  · intro i j h
    have he : k-j.val < k-i.val := by omega
    simp [mirror, basisDiff, Nat.choose_eq_zero_of_lt he]

lemma mirror_diff (k : ℕ) : (mirror k).det * (differences k).det = 1 := by
  rw [← Matrix.det_mul, det_upper]
  · suffices ∀ i : Fin (k+1), (mirror k * differences k) i i = 1 by simp [this]
    intro i
    rw [mirror, differences_mul (fun s => basisDiff k 0 s),
      delta_basis (by omega) (by omega)]
    simp
  · intro i j h
    rw [mirror, differences_mul (fun s => basisDiff k 0 s),
      delta_basis (by omega) (by omega), useFalse (by omega)]

def falling (k j : ℕ) : ℚ := k.descFactorial j

def normEntry (k s j : ℕ) : ℚ :=
  ∑ z ∈ antidiagonal s, basisDiff k z.1 z.2 j * (falling k z.1 * falling k z.2)⁻¹

def diagonalSum (k s : ℕ) : ℚ :=
  ∑ z ∈ antidiagonal s, (s.choose z.1 : ℚ) * (falling k z.1 * falling k z.2)⁻¹

def normMatrix (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℚ :=
  Matrix.of fun i j => normEntry k (k-i.val) j.val

lemma norm_delta (hs : s ≤ d) (hd : d ≤ k) :
    delta d (normEntry k s) = if s = d then diagonalSum k s else 0 := by
  unfold normEntry
  rw [delta_sum (antidiagonal s)
    (fun z j => basisDiff k z.1 z.2 j * (falling k z.1 * falling k z.2)⁻¹)]
  by_cases he : s = d
  · subst d
    rw [useTrue rfl, diagonalSum]
    refine sum_congr rfl fun z hz => ?_
    have h := mem_antidiagonal.mp hz
    rw [delta_scale, delta_basis h.le hd, useTrue h]
  rw [useFalse he]
  refine sum_eq_zero fun z hz => ?_
  have h := mem_antidiagonal.mp hz
  rw [delta_scale, delta_basis (h.le.trans hs) hd, useFalse (by omega), zero_mul]

lemma norm_det (k : ℕ) :
    (normMatrix k).det = (∏ i : Fin (k+1), diagonalSum k (k-i.val)) * (mirror k).det := by
  have he : (normMatrix k * differences k).det =
      ∏ i : Fin (k+1), diagonalSum k (k-i.val) := by
    rw [det_upper]
    · refine prod_congr rfl fun i _ => ?_
      rw [normMatrix, differences_mul, norm_delta le_rfl (by omega), useTrue rfl]
    · intro i j hij
      rw [normMatrix, differences_mul, norm_delta (by omega) (by omega), useFalse (by omega)]
  rw [← he, Matrix.det_mul, mul_assoc, mul_comm (differences k).det, mirror_diff, mul_one]

end

/-! ### Negative binomial convolution and the scalar mass -/

section
open Finset Function
open scoped Classical
variable {k n i j a b d s : ℕ}

def negSum (m n s : ℕ) : ℕ := ∑ z ∈ antidiagonal s,
  (z.1+m).choose m * (z.2+n).choose n

lemma negSum_zero (n s : ℕ) : negSum 0 n s = (s+n+1).choose (n+1) := by
  unfold negSum
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, Nat.choose_zero_right, one_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Nat.sum_range_add_choose s n

lemma negSum_step (m n s : ℕ) : negSum (m+1) n (s+1) =
    negSum m n (s+1) + negSum (m+1) n s := by
  have he (m : ℕ) : negSum m n (s+1) = (s+1+n).choose n +
      ∑ z ∈ antidiagonal s, (z.1+1+m).choose m * (z.2+n).choose n := by
    rw [negSum, Finset.Nat.sum_antidiagonal_succ]
    simp
  rw [he, he, add_assoc _ _ (negSum (m+1) n s), negSum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← add_mul, show z.1+1+m = z.1+(m+1) by omega,
    show z.1+1+(m+1) = z.1+(m+1)+1 by omega, Nat.choose_succ_succ]

lemma negSum_eq (m n s : ℕ) : negSum m n s = (s+(m+n+1)).choose s := by
  induction m generalizing s with
    | zero => simp [negSum_zero, Nat.choose_symm_add (a := s) (b := n+1), add_assoc]
    | succ m ih => ?_
  induction s with
    | zero => simp [negSum]
    | succ s hs => ?_
  rw [negSum_step, ih, hs, show s+1+(m+n+1) = s+(m+1+n+1) by omega,
    show s+1+(m+1+n+1) = s+(m+1+n+1)+1 by omega, Nat.choose_succ_succ, add_comm]

lemma falling_pos (h : j ≤ k) : 0 < falling k j := by
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h)

lemma falling_split (h : a ≤ s) :
    falling k s = (((k-a).descFactorial (s-a) : ℕ) : ℚ) * falling k a := by
  unfold falling
  rw [← Nat.cast_mul, Nat.descFactorial_mul_descFactorial h]

lemma ratio_fall (h : a+b = s) (hs : s ≤ k) :
    falling k s / falling k a = (b.factorial : ℚ) * ((b+(k-s)).choose (k-s) : ℚ) := by
  have ha : a ≤ s := by omega
  rw [falling_split ha, mul_div_cancel_right₀ _ (falling_pos (ha.trans hs)).ne',
    show s-a=b by omega, show k-a = b+(k-s) by omega,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.choose_symm_add (a := b)]

lemma delta_identity (hs : s ≤ k) :
    diagonalSum k s * (falling k s)^2 =
      (s.factorial : ℚ) * ((2*k+1-s).choose s : ℚ) := by
  have he : 2*k+1-s = s+((k-s)+(k-s)+1) := by omega
  rw [he, ← negSum_eq, diagonalSum, sum_mul, negSum, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨a,b⟩ := z
  have hab : a+b = s := mem_antidiagonal.mp hz
  have hm : (s.choose a : ℚ) * a.factorial * b.factorial = s.factorial := by
    exact_mod_cast (show s.choose a * a.factorial * b.factorial = s.factorial by
      rw [← hab, Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial])
  change (s.choose a : ℚ) * (falling k a * falling k b)⁻¹ * (falling k s)^2 =
    (s.factorial : ℚ) * (((a+(k-s)).choose (k-s) * (b+(k-s)).choose (k-s) : ℕ) : ℚ)
  have h1 := ratio_fall hab hs
  have h2 := ratio_fall ((add_comm b a).trans hab) hs
  rw [Nat.cast_mul, ← hm]
  calc
    _ = (s.choose a : ℚ) * (falling k s / falling k a) * (falling k s / falling k b) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [h1, h2]; ring

lemma fac_split (n : ℕ) :
    ∏ i ∈ range (2*n), i.factorial =
      (∏ i ∈ range n, (2*i).factorial) * ∏ i ∈ range n, (2*i+1).factorial := by
  induction n with
    | zero => simp
    | succ n ih => ?_
  rw [show 2*(n+1) = 2*n+1+1 by omega, prod_range_succ, prod_range_succ _ (2*n), ih,
    prod_range_succ _ n, prod_range_succ _ n]
  ring

lemma prod_central (k : ℕ) :
    targetMass k * (∏ i ∈ range (k+1), i.factorial) * (∏ i ∈ range (k+1), i.factorial) =
      ∏ i ∈ range (k+1), (2*i).factorial := by
  have he : ∏ i ∈ range (k+1), i.centralBinom = targetMass k := by
    rw [← prod_range_mul_prod_Ico _ (show 1 ≤ k+1 by omega), Ico_add_one_right_eq_Icc]
    simp [Nat.centralBinom, targetMass]
  rw [← he, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2*i by omega)
  rwa [show 2*i-i=i by omega] at h

lemma prod_odd (k : ℕ) :
    (∏ s ∈ range (k+1), (2*k+1-s).choose s) *
      (∏ i ∈ range (k+1), i.factorial) * (∏ i ∈ range (k+1), (2*i+1).factorial) =
      ∏ i ∈ range (k+1), (k+1+i).factorial := by
  have he (f : ℕ → ℕ) : ∏ i ∈ range (k+1), f i = ∏ i ∈ range (k+1), f (k-i) := by
    simpa using (prod_range_reflect f (k+1)).symm
  rw [he (fun i => (2*i+1).factorial), he (fun i => (k+1+i).factorial),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show 2*(k-i)+1 = 2*k+1-i-i by omega, show k+1+(k-i) = 2*k+1-i by omega]
  exact Nat.choose_mul_factorial_mul_factorial (by omega)

lemma prod_diagonal (k : ℕ) : ∏ s ∈ range (k+1), (2*k+1-s).choose s = targetMass k := by
  have h := fac_split (k+1)
  rw [two_mul (k+1), prod_range_add, ← prod_central, ← prod_odd] at h
  have hm : 0 < ∏ i ∈ range (k+1), i.factorial := prod_pos fun _ _ => Nat.factorial_pos _
  have ho : 0 < ∏ i ∈ range (k+1), (2*i+1).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  apply Nat.mul_right_cancel ho
  apply Nat.mul_right_cancel hm
  apply Nat.mul_right_cancel hm
  convert h using 1 <;> ring

lemma sol_ratio (hj : j ≤ k) (a : ℕ) :
    sol k j a = (j.choose a : ℚ) * (falling k j / falling k a) := by
  rcases le_or_gt a j with h | h
  · rw [sol, falling_split h, mul_div_cancel_right₀ _ (falling_pos (h.trans hj)).ne']
  · rw [sol_gt k h, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

def colScale (k j : ℕ) : ℚ := (-1 : ℚ)^(k-j) * (falling k j * falling k (k-j))

lemma scalar_entry (hj : j ≤ k) (s : ℕ) :
    mix (sol k j) (reflected (RingHom.id ℚ) k (k-j)) s = colScale k j * normEntry k s j := by
  rw [mix, normEntry, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [reflected, RingHom.id_apply, tailSol, sol_ratio hj, sol_ratio (Nat.sub_le _ _), basisDiff,
    colScale, pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

lemma scalar_matrix_det (k : ℕ) :
    (coupling (RingHom.id ℚ) (sol k) k).det =
      (∏ i : Fin (k+1), colScale k i.val) * (normMatrix k).det := by
  rw [← Matrix.det_mul_row (fun i : Fin (k+1) => colScale k i.val)]
  congr 1
  ext i j
  exact scalar_entry (by omega) _

lemma prod_rev {R : Type} [CommMonoid R] (k : ℕ) (f : ℕ → R) :
    ∏ i : Fin (k+1), f (k-i.val) = ∏ i : Fin (k+1), f i.val := by
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  change f (k-i.val) = f i.rev.val
  rw [Fin.val_rev, Nat.add_sub_add_right]

lemma scale_det (k : ℕ) :
    (∏ i : Fin (k+1), colScale k i.val) * (mirror k).det =
      ∏ i : Fin (k+1), (falling k i.val)^2 := by
  rw [mirror_det, ← prod_mul_distrib]
  have he (j : ℕ) : colScale k j * (-1 : ℚ)^(k-j) = falling k j * falling k (k-j) := by
    rw [colScale, mul_right_comm, ← sq, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow, one_mul]
  simp only [he, prod_mul_distrib, prod_rev k (falling k), sq]

theorem scalar_mass (k : ℕ) :
    (coupling (RingHom.id ℚ) (sol k) k).det =
      (superFac (k+1) : ℚ) * targetMass k := by
  rw [scalar_matrix_det, norm_det, prod_rev k (diagonalSum k), ← mul_assoc, mul_right_comm,
    scale_det, mul_comm, ← prod_mul_distrib]
  have he : ∀ i : Fin (k+1), diagonalSum k i.val * (falling k i.val)^2 =
      (i.val.factorial : ℚ) * ((2*k+1-i.val).choose i.val : ℚ) := fun i => delta_identity (by omega)
  simp only [he, prod_mul_distrib, superFac, Nat.cast_prod]
  rw [Fin.prod_univ_eq_prod_range (fun s => ((2*k+1-s).choose s : ℚ)),
    ← Nat.cast_prod, ← Nat.cast_prod, prod_diagonal]

end

/-! ### The commutative operator algebra -/

section
open Finset Function
open scoped Classical
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}

noncomputable def opFamily (k : ℕ) : Fin (k+1) → Mat (k+1) ℚ :=
  monoX parameter

lemma all_comm (i j : Fin (k+1)) : Commute (opFamily k i) (opFamily k j) := by
  by_cases h : 0 < k
  · exact mono_comm h parameter_ne i j
  have ht : i = j := by omega
  rw [ht]

abbrev Op (k : ℕ) := ↥(generated (opFamily k))

lemma op_comm (A B : Op k) : A * B = B * A := by
  exact Subtype.ext (gen_pair all_comm A.property B.property).eq

noncomputable section
scoped instance commOp (k : ℕ) : CommRing (Op k) :=
  { (inferInstance : Ring (Op k)) with mul_comm := op_comm }
end

noncomputable def opMat (k : ℕ) : Op k →+* Mat (k+1) ℚ :=
  (generated (opFamily k)).val.toRingHom

noncomputable def scalarOp (k : ℕ) : ℚ →+* Op k := algebraMap ℚ (Op k)

noncomputable def opX (i : Fin (k+1)) : Op k := ⟨opFamily k i, gen_mem _ _⟩

@[simp] lemma op_x (i : Fin (k+1)) :
    opMat k (opX i) = monoX parameter i := by
  rfl

lemma op_scalar (k : ℕ) (x : ℚ) :
    opMat k (scalarOp k x) = x • (1 : Mat (k+1) ℚ) := by
  exact Algebra.algebraMap_eq_smul_one x

lemma op_inj (k : ℕ) : Injective (opMat k) := by
  exact fun _ _ h => Subtype.ext h

lemma op_row_inj {A : Op k} (h : opMat k A 1 = 0) : A = 0 := by
  apply op_inj k
  rw [map_zero]
  apply unit_controls (q := parameter) (z := 0) _ h
  intro i
  have hx := congrArg (opMat k) (op_comm A (opX i))
  rw [map_mul, map_mul, op_x] at hx
  simpa [Commute, SemiconjBy, fullX, keyDiag] using hx

noncomputable def prefixOp (k : ℕ) : ℕ → ℕ → Op k
  | 0 => fun a => if a = 0 then 1 else 0
  | j+1 => fun a => if h : j ≤ k then
      lag (prefixOp k j) a + opX ⟨j, Nat.lt_succ_of_le h⟩ * prefixOp k j a +
        scalarOp k (linkQ k j) * prefixOp k (j-1) a
    else 0
termination_by j => j

end

section
open Finset Function
open scoped Classical
variable {k a b i j d : ℕ} {s t x y : Fin (k+1)} {u v : W (k+1)}

lemma prefix_rec (k : ℕ) : recurrence k (scalarOp k) (prefixOp k) opX := by
  intro j a
  rw [prefixOp]
  simp only [depYes (show j.val ≤ k by omega)]

end

/-! ### A cyclic segment as a continuant row -/

section
open Finset Function
open scoped Classical
variable {k a b i j d : ℕ} {s t x y : Fin (k+1)} {u v : W (k+1)}

def rollVal (a j m : ℕ) : ℕ :=
  if m = j then a else if a ≤ m ∧ m < j then m+1 else m

lemma roll_bound (ha : a ≤ j) (hj : j ≤ k) (t : Fin (k+1)) : rollVal a j t.val < k+1 := by
  unfold rollVal
  split_ifs <;> omega

def rollFn (k : ℕ) {a j : ℕ} (ha : a ≤ j) (hj : j ≤ k) (t : Fin (k+1)) : Fin (k+1) :=
  ⟨rollVal a j t.val, roll_bound ha hj t⟩

lemma roll_inj (k : ℕ) (ha : a ≤ j) (hj : j ≤ k) : Injective (rollFn k ha hj) := by
  intro x y h
  have he := congrArg Fin.val h
  change rollVal a j x.val = rollVal a j y.val at he
  unfold rollVal at he
  split_ifs at he <;> omega

noncomputable def roll (k a j : ℕ) : W (k+1) :=
  if h : a ≤ j ∧ j ≤ k then
    Equiv.ofBijective (rollFn k h.1 h.2) (Finite.injective_iff_bijective.mp (roll_inj _ _ _))
  else 1

lemma roll_val (ha : a ≤ j) (hj : j ≤ k) (t : Fin (k+1)) :
    (roll k a j t).val = rollVal a j t.val := by
  rw [roll, depYes ⟨ha,hj⟩]
  rfl

@[simp] lemma roll_diag (k a : ℕ) : roll k a a = 1 := by
  by_cases ha : a ≤ k
  · apply Equiv.Perm.ext
    intro t
    apply Fin.ext
    rw [roll_val le_rfl ha, Equiv.Perm.one_apply, rollVal]
    split_ifs <;> omega
  · rw [roll, depNo (fun h => ha h.2)]

lemma roll_end (ha : a ≤ s.val) : (roll k a s.val s).val = a := by
  rw [roll_val ha (by omega), rollVal, useTrue rfl]

noncomputable def prefixRow (k j a : ℕ) : W (k+1) → ℚ :=
  if a ≤ j ∧ j ≤ k then point ℚ (roll k a j) else 0

lemma clear_adjacent (u : W (k+1)) (h : t.val = s.val + 1) : clearArc u s t := by
  intro i hi hj
  omega

lemma edge_row {n : ℕ} (q : Fin n → ℚ) (u : W n) (a b : Fin n) :
    edge q a b u = edgeWt q a b u • point ℚ (flipAt u a b) := by
  funext v
  simp [edge, point, mul_ite]

lemma roll_right (ha : a ≤ s.val) (ht : t.val = s.val + 1) :
    flipAt (roll k a s.val) s t = roll k a (s.val+1) := by
  apply Equiv.Perm.ext
  intro i
  apply Fin.ext
  rw [roll_val (show a ≤ s.val+1 by omega) (by omega)]
  by_cases hi : i = s
  · subst i
    rw [flip_left, roll_val ha (by omega)]
    unfold rollVal
    split_ifs <;> omega
  by_cases hi' : i = t
  · subst i
    rw [flip_right, roll_end ha, rollVal, useTrue ht]
  rw [flip_else _ hi hi', roll_val ha (by omega)]
  unfold rollVal
  split_ifs <;> omega

lemma roll_left (ha : a ≤ s.val) (ht : t.val+1 = a) :
    flipAt (roll k a s.val) t s = roll k (a-1) s.val := by
  apply Equiv.Perm.ext
  intro i
  apply Fin.ext
  rw [roll_val (show a-1 ≤ s.val by omega) (by omega)]
  by_cases hi : i = t
  · subst i
    rw [flip_left, roll_end ha]
    unfold rollVal
    split_ifs <;> omega
  by_cases hi' : i = s
  · subst i
    rw [flip_right, roll_val ha (by omega)]
    unfold rollVal
    split_ifs <;> omega
  rw [flip_else _ hi hi', roll_val ha (by omega)]
  unfold rollVal
  split_ifs <;> omega

lemma roll_down (ha : a < s.val) (ht : t.val+1 = s.val) :
    flipAt (roll k a s.val) t s = roll k a (s.val-1) := by
  have he := roll_right (s := t) (t := s) (a := a) (by omega) ht.symm
  rw [ht] at he
  rw [← he, flip_twice, ← ht, Nat.add_sub_cancel]

lemma roll_block_right (ha : a ≤ s.val) (hb : s.val+1 < t.val) :
    ¬clearArc (roll k a s.val) s t := by
  intro hc
  let p : Fin (k+1) := ⟨s.val+1, by omega⟩
  have hp : p.val = s.val+1 := rfl
  apply hc p (by omega) (by omega)
  left
  simp only [Fin.lt_def, roll_val ha (show s.val ≤ k by omega)]
  unfold rollVal
  split_ifs <;> omega

lemma roll_edge_right (ha : a ≤ s.val) (t : Fin (k+1)) :
    edge parameter s t (roll k a s.val) =
      if t.val = s.val + 1 then point ℚ (roll k a (s.val+1)) else 0 := by
  rw [edge_row]
  by_cases ht : t.val = s.val+1
  · have hu : roll k a s.val s < roll k a s.val t := by
      rw [Fin.lt_def, roll_end ha, roll_val ha (by omega), rollVal]
      split_ifs <;> omega
    rw [useTrue ht, edge_up parameter ⟨by omega,hu,clear_adjacent _ ht⟩,
      one_smul, roll_right ha ht]
  have hx : ¬(s < t ∧ clearArc (roll k a s.val) s t) := by
    rintro ⟨h, hc⟩
    exact roll_block_right ha (show s.val+1 < t.val by omega) hc
  rw [useFalse ht, edgeWt, useFalse hx, zero_smul]

lemma roll_block_left (ha : a ≤ s.val) (ht : t < s) (hne : t.val+1 ≠ a)
    (hne' : ¬(t.val+1 = s.val ∧ a < s.val)) :
    ¬clearArc (roll k a s.val) t s := by
  intro hc
  let p : Fin (k+1) := ⟨t.val+1, by omega⟩
  have hp : p.val = t.val+1 := rfl
  apply hc p (by omega) (by omega)
  simp only [between, Fin.lt_def, roll_val ha (show s.val ≤ k by omega)]
  unfold rollVal
  split_ifs <;> omega

lemma interval_step (h : s.val = t.val+1) : intervalQ parameter t s = parameter s := by
  have he : Ioc t s = {s} := by
    ext i
    rw [mem_Ioc, mem_singleton]
    omega
  rw [intervalQ, he, prod_singleton]

lemma roll_edge_left (ha : a ≤ s.val) (t : Fin (k+1)) :
    edge parameter t s (roll k a s.val) =
      (if t.val+1 = a then point ℚ (roll k (a-1) s.val) else 0) +
      (if t.val+1 = s.val then parameter s • prefixRow k (s.val-1) a else 0) := by
  rw [edge_row]
  by_cases h1 : t.val+1 = a
  · have h2 : rises (roll k a s.val) t s := by
      refine ⟨by omega, ?_, ?_⟩
      · rw [Fin.lt_def, roll_end ha, roll_val ha (by omega), rollVal]
        split_ifs <;> omega
      · intro i hi hs
        simp only [between, Fin.lt_def, roll_val ha (show s.val ≤ k by omega)]
        unfold rollVal
        split_ifs <;> omega
    rw [edge_up _ h2, one_smul, roll_left ha h1, useTrue h1]
    by_cases h3 : t.val+1 = s.val
    · rw [useTrue h3, prefixRow, useFalse (by omega), smul_zero, add_zero]
    · rw [useFalse h3, add_zero]
  rw [useFalse h1, zero_add]
  by_cases h2 : t.val+1 = s.val
  · have ht : a < s.val := by omega
    have hx : ¬ roll k a s.val t < roll k a s.val s := by
      rw [Fin.lt_def, roll_val ha (by omega), roll_end ha, rollVal]
      split_ifs <;> omega
    rw [useTrue h2, edgeWt, useTrue ⟨by omega, clear_adjacent _ h2.symm⟩,
      useFalse hx, interval_step h2.symm, roll_down ht h2, prefixRow, useTrue (by omega)]
  have hh : ¬(t < s ∧ clearArc (roll k a s.val) t s) := by
    rintro ⟨h, hc⟩
    exact roll_block_left ha h h1 (fun e => h2 e.1) hc
  rw [useFalse h2, edgeWt, useFalse hh, zero_smul]

lemma sum_eq_at {R : Type} [AddCommMonoid R] (v : R) (ha : a ≤ k) :
    ∑ t : Fin (k+1), (if t.val = a then v else 0) = v := by
  let z : Fin (k+1) := ⟨a, by omega⟩
  have hz : z.val = a := rfl
  rw [sum_eq_single_of_mem z (mem_univ _), useTrue hz]
  intro b _ hb
  exact useFalse fun h => hb (Fin.ext h)

lemma sum_previous {R : Type} [AddCommMonoid R] (v : R) (ha : a ≤ k) :
    ∑ t : Fin (k+1), (if t.val+1 = a then v else 0) = if a = 0 then 0 else v := by
  cases a with
    | zero => simp
    | succ a => ?_
  simpa using sum_eq_at v (show a ≤ k by omega)

lemma roll_action (ha : a ≤ s.val) :
    monoX parameter s (roll k a s.val) =
      prefixRow k (s.val+1) a -
        (lag (prefixRow k s.val) a + parameter s • prefixRow k (s.val-1) a) := by
  have hr : ∑ t, edge parameter s t (roll k a s.val) = prefixRow k (s.val+1) a := by
    simp_rw [roll_edge_right ha]
    by_cases h : s.val+1 ≤ k
    · rw [sum_eq_at _ h, prefixRow, useTrue (by omega)]
    rw [prefixRow, useFalse (by omega)]
    exact sum_eq_zero fun i _ => useFalse (by omega)
  have ha' : a ≤ k := by omega
  have hs : s.val ≤ k := by omega
  have hl : ∑ t, edge parameter t s (roll k a s.val) =
      lag (prefixRow k s.val) a + parameter s • prefixRow k (s.val-1) a := by
    simp_rw [roll_edge_left ha]
    have hm : prefixRow k s.val (a-1) = point ℚ (roll k (a-1) s.val) := useTrue (by omega)
    rw [sum_add_distrib, sum_previous _ ha', sum_previous _ hs, lag, hm]
    by_cases h : s.val = 0
    · simp [parameter, h]
    · rw [useFalse h]
  rw [← hr, ← hl]
  funext v
  simp only [monoX, Matrix.sum_apply, Matrix.sub_apply, sum_sub_distrib,
    Pi.sub_apply, Finset.sum_apply]

lemma prefixRow_step (s : Fin (k+1)) (ha : a ≤ k) :
    prefixRow k (s.val+1) a = lag (prefixRow k s.val) a +
      Matrix.vecMul (prefixRow k s.val a) (opFamily k s) +
        parameter s • prefixRow k (s.val-1) a := by
  by_cases h : a ≤ s.val
  · have he : prefixRow k s.val a = point ℚ (roll k a s.val) := useTrue ⟨h,by omega⟩
    rw [he, point_vec, opFamily, roll_action h]
    abel
  have h1 : prefixRow k s.val a = 0 := useFalse (by omega)
  have h2 : prefixRow k (s.val-1) a = 0 := useFalse (by omega)
  rw [h1, h2, Matrix.zero_vecMul, smul_zero, add_zero, add_zero, lag, useFalse (by omega)]
  rcases eq_or_lt_of_le (show s.val+1 ≤ a by omega) with he | he
  · subst a
    rw [Nat.add_sub_cancel, prefixRow, useTrue (by omega), prefixRow, useTrue (by omega),
      roll_diag, roll_diag]
  · rw [prefixRow, useFalse (by omega), prefixRow, useFalse (by omega)]

lemma op_step (s : Fin (k+1)) (a : ℕ) :
    opMat k (prefixOp k (s.val+1) a) =
      lag (fun b => opMat k (prefixOp k s.val b)) a +
        opMat k (prefixOp k s.val a) * opFamily k s +
        parameter s • opMat k (prefixOp k (s.val-1) a) := by
  rw [prefix_rec k s, op_comm (opX s), map_add, map_add, map_mul, map_mul, op_scalar,
    Matrix.smul_mul, Matrix.one_mul, op_x, link_fin]
  unfold opFamily
  unfold lag
  split <;> simp
  exact map_zero (opMat k)

lemma unit_row_step (s : Fin (k+1)) (a : ℕ) :
    opMat k (prefixOp k (s.val+1) a) 1 =
      lag (fun b => opMat k (prefixOp k s.val b) 1) a +
        Matrix.vecMul (opMat k (prefixOp k s.val a) 1) (opFamily k s) +
        parameter s • opMat k (prefixOp k (s.val-1) a) 1 := by
  rw [op_step]
  unfold lag
  split <;> rfl

lemma unit_row (hj : j ≤ k+1) (ha : a ≤ k) :
    opMat k (prefixOp k j a) 1 = prefixRow k j a := by
  induction j using Nat.strong_induction_on generalizing a with
    | h j ih => ?_
  cases j with
    | zero => ?_
    | succ j => ?_
  · rw [prefixOp]
    by_cases he : a = 0
    · subst a
      simp only [ite_true, map_one, prefixRow, useTrue (show 0 ≤ 0 ∧ 0 ≤ k by omega), roll_diag]
      exact funext fun _ => Matrix.one_apply
    · simp [he, prefixRow]
      rfl
  let s : Fin (k+1) := ⟨j,by omega⟩
  change opMat k (prefixOp k (s.val+1) a) 1 = prefixRow k (s.val+1) a
  have hs : s.val = j := rfl
  rw [unit_row_step, prefixRow_step s ha]
  simp only [lag, ih s.val (by omega) (by omega) ha,
    ih s.val (by omega) (by omega) (show a-1 ≤ k by omega),
    ih (s.val-1) (by omega) (by omega) ha]

lemma op_last (k : ℕ) : ∀ j ≤ k, prefixOp k (k+1) j = 0 := by
  intro j hj
  apply op_row_inj
  rw [unit_row le_rfl hj, prefixRow, useFalse (by omega)]

end

/-! ### Duality and the determinant eigenvector -/

section
open Finset Function
open scoped Classical
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}

def dualPerm (k : ℕ) : Equiv.Perm (W (k+1)) :=
  ⟨dualW, dualW, dual_invol, dual_invol⟩

lemma dual_flip (u : W (k+1)) (a b : Fin (k+1)) :
    dualW (flipAt u a b) = flipAt (dualW u) a b := by
  exact perm_flip _ _ _ _

lemma between_rev (x y z : Fin (k+1)) : between z.rev y.rev x.rev ↔ between x y z := by
  simp only [between, Fin.rev_lt_rev]
  tauto

lemma dual_arc (u : W (k+1)) (a b : Fin (k+1)) :
    clearArc (dualW (flipAt u a b)) a b ↔ clearArc u a b := by
  unfold clearArc
  apply forall_congr' fun i => ?_
  apply forall_congr' fun hi => ?_
  apply forall_congr' fun hi' => ?_
  rw [dual_apply, dual_apply, dual_apply, flip_left, flip_right, flip_else u hi.ne' hi'.ne,
    between_rev]

lemma dual_edgeWt (q : Fin (k+1) → ℚ) (u : W (k+1)) (a b : Fin (k+1)) :
    edgeWt q a b (dualW (flipAt u a b)) = edgeWt q a b u := by
  simp only [edgeWt, dual_arc, dual_apply, flip_left, flip_right, Fin.rev_lt_rev]

lemma dual_edge (q : Fin (k+1) → ℚ) (u v : W (k+1)) (a b : Fin (k+1)) :
    edge q a b u v = edge q a b (dualW v) (dualW u) := by
  have he : flipAt (dualW v) a b = dualW u ↔ flipAt u a b = v := by
    rw [← dual_flip, show dualW (flipAt v a b) = dualW u ↔ flipAt v a b = u from
      (dualPerm k).injective.eq_iff]
    exact ⟨fun h => by rw [← h, flip_twice], fun h => by rw [← h, flip_twice]⟩
  simp only [edge, move_apply, he]
  split
  · rename_i h
    subst v
    rw [dual_edgeWt]
  · rfl

lemma op_dual (u v : W (k+1)) (i : Fin (k+1)) :
    opFamily k i u v = opFamily k i (dualW v) (dualW u) := by
  simp only [opFamily, monoX, Matrix.sum_apply, Matrix.sub_apply]
  exact sum_congr rfl fun j _ => congrArg₂ (· - ·) (dual_edge _ u v i j) (dual_edge _ u v j i)

lemma op_transpose (f : W (k+1) → ℚ) (u : W (k+1)) (i : Fin (k+1)) :
    (opFamily k i).mulVec (fun v => f (dualW v)) u =
      Matrix.vecMul f (opFamily k i) (dualW u) := by
  change (∑ v, opFamily k i u v * f (dualW v)) = ∑ v, f v * opFamily k i v (dualW u)
  refine Fintype.sum_equiv (dualPerm k) _ _ fun v => ?_
  rw [op_dual, mul_comm]
  rfl

noncomputable def jac (k : ℕ) : Op k := (coupling (scalarOp k) (prefixOp k) k).det

noncomputable def spectrum (k : ℕ) (u : W (k+1)) : ℚ := opMat k (jac k) 1 (dualW u)

lemma jac_eq (i : Fin (k+1)) :
    opMat k (jac k) * opFamily k i = coord k i.val • opMat k (jac k) := by
  have h := congrArg (opMat k) (coupling_kills (prefix_rec k) (op_last k) i)
  rw [map_mul, map_mul, op_x, op_scalar, Matrix.smul_mul, Matrix.one_mul] at h
  exact h

lemma spectrum_eigen (i : Fin (k+1)) :
    (opFamily k i).mulVec (spectrum k) = coord k i.val • spectrum k := by
  funext u
  exact (op_transpose (opMat k (jac k) 1) u i).trans
    (congrArg (fun M : Mat (k+1) ℚ => M 1 (dualW u)) (jac_eq i))

end

section
open Finset Function
open scoped Classical
variable {k : ℕ} {a b i j x y : Fin (k+1)} {u v : W (k+1)}
variable {A B : Op k}

noncomputable def response (A : Op k) : ℚ := (opMat k A).mulVec (spectrum k) 1

lemma response_action (h : spectrum k 1 = 1) (A : Op k) :
    (opMat k A).mulVec (spectrum k) = response A • spectrum k := by
  obtain ⟨x,hx⟩ := gen_eigen (X := opFamily k) (x := fun i => coord k i.val)
    spectrum_eigen (A := opMat k A) A.property
  have he : response A = x := by
    rw [response, hx, Pi.smul_apply, smul_eq_mul, h, mul_one]
  rwa [he]

noncomputable def character (h : spectrum k 1 = 1) : Op k →+* ℚ := by
  refine { toFun := response
           map_one' := ?_
           map_mul' := ?_
           map_zero' := ?_
           map_add' := ?_ }
  · rw [response, map_one, Matrix.one_mulVec, h]
  · intro A B
    conv =>
      lhs
      rw [response, map_mul, ← Matrix.mulVec_mulVec, response_action h B, Matrix.mulVec_smul]
    exact mul_comm (response B) (response A)
  · rw [response, map_zero, Matrix.zero_mulVec]
    rfl
  · intro A B
    rw [response, map_add, Matrix.add_mulVec]
    rfl

lemma char_scalar (h : spectrum k 1 = 1) (x : ℚ) :
    character h (scalarOp k x) = x := by
  change response _ = _
  rw [response, op_scalar, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    h, mul_one]

lemma char_X (h : spectrum k 1 = 1) (i : Fin (k+1)) :
    character h (opX i) = coord k i.val := by
  change (opFamily k i).mulVec (spectrum k) 1 = _
  rw [spectrum_eigen, Pi.smul_apply, smul_eq_mul, h, mul_one]

lemma char_prefix (h : spectrum k 1 = 1) {j : ℕ} (hj : j ≤ k+1) (a : ℕ) :
    character h (prefixOp k j a) = sol k j a := by
  induction j using Nat.strong_induction_on generalizing a with
    | h j ih => ?_
  cases j with
    | zero => ?_
    | succ j => ?_
  · rw [prefixOp]
    by_cases ha : a = 0
    · subst a
      simp
    · rw [sol_gt k (Nat.pos_of_ne_zero ha)]
      simp only [useFalse ha]
      exact map_zero _
  let i : Fin (k+1) := ⟨j, by omega⟩
  have hi : i.val = j := rfl
  change character h (prefixOp k (i.val+1) a) = sol k (i.val+1) a
  rw [prefix_rec k i, sol_rec (show i.val ≤ k by omega), map_add, map_add, map_mul, map_mul,
    char_scalar, char_X, ih i.val (by omega) (by omega) a, ih (i.val-1) (by omega) (by omega) a]
  have hl : character h (lag (prefixOp k i.val) a) = lag (sol k i.val) a := by
    unfold lag
    split
    · exact map_zero _
    · exact ih i.val (by omega) (by omega) _
  rw [hl]

lemma spectrum_mass (h : spectrum k 1 = 1) :
    (∑ u, spectrum k u * spectrum k (dualW u)) = (superFac (k+1) : ℚ) * targetMass k := by
  have he : (character h).mapMatrix (coupling (scalarOp k) (prefixOp k) k) =
      coupling (RingHom.id ℚ) (sol k) k := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, coupling, Matrix.of_apply, mix, map_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [map_mul, char_prefix h (by omega), reflected, char_scalar]
    rfl
  have hs : character h (jac k) = _ := (RingHom.map_det (character h)
    (coupling (scalarOp k) (prefixOp k) k))
  rw [he, scalar_mass] at hs
  refine Eq.trans ?_ hs
  change _ = ∑ u, opMat k (jac k) 1 u * spectrum k u
  refine sum_congr rfl fun u _ => ?_
  have ht : spectrum k (dualW u) = opMat k (jac k) 1 u := by
    unfold spectrum
    rw [dual_invol]
  rw [ht, mul_comm]

lemma roll_cyc (k : ℕ) : roll k 0 k = cyc k := by
  apply Equiv.Perm.ext
  intro i
  apply Fin.ext
  have hl := Fin.val_last k
  rw [roll_val (Nat.zero_le _) le_rfl, rollVal, cyc_apply, Fin.val_add_one]
  split_ifs <;> omega

lemma roll_hop (hk : 0 < k) : roll k 1 k = hop (cyc k) 0 := by
  apply Equiv.Perm.ext
  intro i
  apply Fin.ext
  have hl := Fin.val_last k
  have h1 := val_one hk
  rw [roll_val hk le_rfl, rollVal, hop, zero_add, Equiv.Perm.mul_apply,
    ← roll_cyc k, Equiv.swap_apply_def]
  have he := roll_val (Nat.zero_le _) le_rfl (k := k) i
  rw [rollVal] at he
  have hz : (0 : Fin (k+1)).val = 0 := rfl
  split_ifs at * <;> omega

lemma roll_value (h : spectrum k 1 = 1) {a : ℕ} (ha : a ≤ k) :
    spectrum k (roll k a k) = sol k k a := by
  rw [← char_prefix h (Nat.le_succ _) a]
  change _ = dotProduct (opMat k (prefixOp k k a) 1) (spectrum k)
  rw [unit_row (Nat.le_succ _) ha, prefixRow, useTrue ⟨ha,le_rfl⟩, point_col]

lemma roll_one_value (hk : 0 < k) : sol k k 1 = (k.factorial : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [sol, Nat.descFactorial_self, Nat.factorial_succ]

lemma normalize_spectrum (hk : 0 < k) (h : spectrum k 1 = 1) : normalized k (spectrum k) := by
  refine ⟨h, ⟨fun i => coord k i.val, spectrum_eigen⟩, ?_, spectrum_mass h⟩
  apply wheel_of_eigen hk (x := fun i => coord k i.val) spectrum_eigen h
  · rw [← roll_cyc, roll_value h (Nat.zero_le _), sol_const, Nat.descFactorial_self]
    positivity
  · rw [← roll_hop hk, ← roll_cyc, roll_value h hk, roll_value h (Nat.zero_le _),
      sol_const, Nat.descFactorial_self, roll_one_value hk]

end

/-! ### Length bounds for the determinant expansion -/

section
open Finset Function
open scoped Classical
variable {k a b d e j : ℕ} {i t : Fin (k+1)} {u v w : W (k+1)} {A B : Op k}

def degreeLE (d : ℕ) (A : Op k) : Prop :=
  ∀ u v, len u + d < len v → opMat k A u v = 0

def degreeLT (d : ℕ) (A : Op k) : Prop :=
  ∀ u v, len u + d ≤ len v → opMat k A u v = 0

def peak (d : ℕ) (A : Op k) (u v : W (k+1)) : Prop :=
  len v = len u + d ∧ ∀ w, len u + d ≤ len w → opMat k A u w = point ℚ v w

lemma degreeLT.weaken (h : degreeLT d A) : degreeLE d A := by
  exact fun u v hv => h u v hv.le

lemma degreeLE.raise (h : degreeLE d A) (he : d < e) : degreeLT e A := by
  exact fun u v hv => h u v (by omega)

lemma degreeLT.zero (k d : ℕ) : degreeLT d (0 : Op k) := by
  intro u v _
  rw [map_zero, Matrix.zero_apply]

lemma degreeLE.one (k : ℕ) : degreeLE 0 (1 : Op k) := by
  intro u v h
  rw [map_one, Matrix.one_apply, useFalse]
  intro he
  rw [he] at h
  omega

lemma peak.one (u : W (k+1)) : peak 0 1 u u := by
  refine ⟨rfl, fun w _ => ?_⟩
  rw [map_one]
  rfl

lemma degreeLE.const (k : ℕ) (c : ℚ) : degreeLE 0 (scalarOp k c) := by
  intro u v h
  rw [op_scalar, Matrix.smul_apply, show (1 : Mat (k+1) ℚ) u v = 0 from
    by simpa using degreeLE.one k u v h, smul_zero]

lemma degreeLE.add (h : degreeLE d A) (g : degreeLE d B) : degreeLE d (A+B) := by
  intro u v hv
  rw [map_add, Matrix.add_apply, h u v hv, g u v hv, add_zero]

lemma degreeLT.add (h : degreeLT d A) (g : degreeLT d B) : degreeLT d (A+B) := by
  intro u v hv
  rw [map_add, Matrix.add_apply, h u v hv, g u v hv, add_zero]

lemma degreeLE.mul (h : degreeLE d A) (g : degreeLE e B) : degreeLE (d+e) (A*B) := by
  intro u v hv
  rw [map_mul, Matrix.mul_apply]
  refine sum_eq_zero fun w _ => ?_
  rcases le_or_gt (len w) (len u+d) with hw | hw
  · rw [g w v (by omega), mul_zero]
  · rw [h u w hw, zero_mul]

lemma degreeLT.mul (h : degreeLT d A) (g : degreeLE e B) : degreeLT (d+e) (A*B) := by
  intro u v hv
  rw [map_mul, Matrix.mul_apply]
  refine sum_eq_zero fun w _ => ?_
  rcases lt_or_ge (len w) (len u+d) with hw | hw
  · rw [g w v (by omega), mul_zero]
  · rw [h u w hw, zero_mul]

lemma peak.mul (h : peak d A u v) (g : peak e B v w) (hb : degreeLE e B) :
    peak (d+e) (A*B) u w := by
  refine ⟨by rw [g.1, h.1, add_assoc], ?_⟩
  intro z hz
  rw [map_mul, Matrix.mul_apply, sum_eq_single_of_mem v (mem_univ _)]
  · rw [h.2 v h.1.ge, point_self, one_mul, g.2 z (by rw [h.1, add_assoc]; exact hz)]
  · intro i _ hi
    rcases le_or_gt (len u+d) (len i) with hl | hl
    · rw [h.2 _ hl, point, useFalse (Ne.symm hi), zero_mul]
    · rw [hb i z (by omega), mul_zero]

lemma peak.add (h : peak d A u v) (g : degreeLT d B) : peak d (A+B) u v := by
  refine ⟨h.1, fun w hw => ?_⟩
  rw [map_add, Matrix.add_apply, h.2 _ hw, g u w hw, add_zero]

lemma degreeLE.sum {ι : Type} {f : ι → Op k} {I : Finset ι}
    (h : ∀ i ∈ I, degreeLE d (f i)) : degreeLE d (∑ i ∈ I, f i) := by
  intro u v hv
  rw [map_sum, Matrix.sum_apply]
  exact sum_eq_zero fun i hi => h i hi u v hv

lemma degreeLT.sum {ι : Type} {f : ι → Op k} {I : Finset ι}
    (h : ∀ i ∈ I, degreeLT d (f i)) : degreeLT d (∑ i ∈ I, f i) := by
  intro u v hv
  rw [map_sum, Matrix.sum_apply]
  exact sum_eq_zero fun i hi => h i hi u v hv

lemma degreeLE.prod {ι : Type} {f : ι → Op k} {D : ι → ℕ} (I : Finset ι)
    (h : ∀ i, degreeLE (D i) (f i)) : degreeLE (∑ i ∈ I, D i) (∏ i ∈ I, f i) := by
  induction I using Finset.induction_on with
    | empty => rw [sum_empty, prod_empty]; exact degreeLE.one _
    | insert i I hi ih => rw [sum_insert hi, prod_insert hi]; exact (h i).mul ih

lemma degreeLT.prod {ι : Type} {f : ι → Op k} {D : ι → ℕ} (I : Finset ι)
    (h : ∀ i, degreeLE (D i) (f i)) {i : ι} (hi : i ∈ I) (hl : degreeLT (D i) (f i)) :
    degreeLT (∑ i ∈ I, D i) (∏ i ∈ I, f i) := by
  rw [← add_sum_erase _ _ hi, ← mul_prod_erase _ _ hi]
  exact hl.mul (degreeLE.prod _ h)

lemma edge_peak (h : len u+1 ≤ len v) (i t : Fin (k+1)) :
    edge parameter i t u v = if rises u i t then point ℚ (flipAt u i t) v else 0 := by
  by_cases hr : rises u i t
  · rw [useTrue hr, edge_row, edge_up _ hr, one_smul]
  rw [useFalse hr, edge, move_apply]
  split
  swap
  · rfl
  rename_i he
  subst v
  rw [edgeWt, useFalse]
  rintro ⟨hi,hc⟩
  rcases lt_or_gt_of_ne (u.injective.ne hi.ne) with ht | ht
  · exact hr ⟨hi, ht, hc⟩
  · have := len_lower hi ht
    omega

lemma edge_ceiling (h : len u+1 < len v) (i t : Fin (k+1)) :
    edge parameter i t u v = 0 := by
  rw [edge_peak h.le]
  split
  · rename_i hr
    have he := len_rise hr
    exact useFalse (fun hx => by rw [hx] at he; omega)
  · rfl

lemma degree_X (i : Fin (k+1)) : degreeLE 1 (opX i) := by
  intro u v hv
  simp [op_x, monoX, Matrix.sum_apply, edge_ceiling hv]

lemma peak_X (hr : rises u i t) (hf : ∀ j, rises u i j → j = t)
    (hb : ∀ j, ¬ rises u j i) : peak 1 (opX i) u (flipAt u i t) := by
  refine ⟨len_rise hr, ?_⟩
  intro w hw
  rw [op_x, monoX, Matrix.sum_apply, sum_eq_single_of_mem t (mem_univ _)]
  · rw [Matrix.sub_apply, edge_peak hw, edge_peak hw, useTrue hr, useFalse (hb _), sub_zero]
  · intro j _ hj
    rw [Matrix.sub_apply, edge_peak hw, edge_peak hw, useFalse (fun h => hj (hf j h)),
      useFalse (hb _), sub_zero]

lemma prefix_degree (hj : j ≤ k) (a : ℕ) :
    degreeLE j (prefixOp k j a) ∧ (a ≠ 0 → degreeLT j (prefixOp k j a)) := by
  induction j using Nat.strong_induction_on generalizing a with
    | h j ih => ?_
  cases j with
    | zero => ?_
    | succ j => ?_
  · rw [prefixOp]
    by_cases ha : a = 0
    · subst a
      simp only [ite_true]
      exact ⟨degreeLE.one _, fun h => (h rfl).elim⟩
    · simp only [useFalse ha]
      exact ⟨(degreeLT.zero _ _).weaken, fun _ => degreeLT.zero _ _⟩
  let i : Fin (k+1) := ⟨j,by omega⟩
  have hi : i.val = j := rfl
  have hlag : degreeLT (i.val+1) (lag (prefixOp k i.val) a) := by
    unfold lag
    split
    · exact degreeLT.zero _ _
    · exact (ih i.val (by omega) (by omega) _).1.raise (by omega)
  have hq : degreeLT (i.val+1) (scalarOp k (linkQ k i.val) * prefixOp k (i.val-1) a) :=
    ((degreeLE.const k _).mul (ih (i.val-1) (by omega) (by omega) a).1).raise (by omega)
  have hs := ih i.val (by omega) (by omega) a
  change degreeLE (i.val+1) (prefixOp k (i.val+1) a) ∧
    (a ≠ 0 → degreeLT (i.val+1) (prefixOp k (i.val+1) a))
  rw [prefix_rec k i, mul_comm (opX i)]
  exact ⟨(hlag.weaken.add (hs.1.mul (degree_X i))).add hq.weaken,
    fun ha => (hlag.add ((hs.2 ha).mul (degree_X i))).add hq⟩

lemma prefix_peak_step (h : peak i.val (prefixOp k i.val 0) u v)
    (g : peak 1 (opX i) v w) : peak (i.val+1) (prefixOp k (i.val+1) 0) u w := by
  rw [prefix_rec k i, lag_zero, zero_add, mul_comm (opX i)]
  refine (h.mul g (degree_X i)).add ?_
  exact ((degreeLE.const k _).mul (prefix_degree (k := k)
    (show i.val-1 ≤ k by omega) 0).1).raise (by omega)

noncomputable def jacMatrix (k : ℕ) := coupling (scalarOp k) (prefixOp k) k

lemma coupling_degree (t i : Fin (k+1)) : degreeLE i.val (jacMatrix k t i) := by
  unfold jacMatrix coupling
  rw [Matrix.of_apply, mix]
  refine degreeLE.sum fun z _ => ?_
  exact (prefix_degree (show i.val ≤ k by omega) z.1).1.mul (degreeLE.const _ _)

lemma coupling_lower (h : t < i) : degreeLT i.val (jacMatrix k t i) := by
  unfold jacMatrix coupling
  rw [Matrix.of_apply, mix]
  refine degreeLT.sum fun z hz => ?_
  by_cases h1 : z.1 = 0
  · have he := mem_antidiagonal.mp hz
    have hg : k-i.val < z.2 := by omega
    rw [reflected, tailSol, sol_gt k hg, mul_zero, map_zero, mul_zero]
    exact degreeLT.zero _ _
  exact ((prefix_degree (show i.val ≤ k by omega) z.1).2 h1).mul (degreeLE.const _ _)

lemma coupling_peak (h : peak i.val (prefixOp k i.val 0) u v) :
    peak i.val (jacMatrix k i i) u v := by
  unfold jacMatrix coupling
  rw [Matrix.of_apply, mix]
  have hz : (0,k-i.val) ∈ antidiagonal (k-i.val) := mem_antidiagonal.mpr (zero_add _)
  rw [← add_sum_erase _ _ hz]
  have ht : reflected (scalarOp k) k (k-i.val) (k-i.val) = 1 := by
    rw [reflected, tailSol, sol_eq, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, map_one]
  simp only [ht, mul_one]
  refine h.add (degreeLT.sum fun z he => ?_)
  obtain ⟨hne,hm⟩ := mem_erase.mp he
  have hh := mem_antidiagonal.mp hm
  have h1 : z.1 ≠ 0 := fun hx => hne (Prod.ext hx (by omega))
  exact ((prefix_degree (show i.val ≤ k by omega) z.1).2 h1).mul (degreeLE.const _ _)

end

/-! ### The unique path of maximal length -/

section
open Finset Function
open scoped Classical
variable {k a b d e j : ℕ} {i t : Fin (k+1)} {u v w : W (k+1)} {A B : Op k}

def sorting (d j : ℕ) (u : W (k+1)) : Prop :=
  ∀ t, (u t).val = if d < t.val then k-t.val else if t.val < j then k-d+t.val+1
    else if t.val = j then k-d else k-d+t.val

lemma sorting_id (k : ℕ) : sorting k 0 (1 : W (k+1)) := by
  intro t
  rw [Equiv.Perm.one_apply]
  split_ifs <;> omega

lemma sorting_rev (h : sorting 0 0 u) : u = dualW 1 := by
  apply Equiv.Perm.ext
  intro t
  apply Fin.ext
  rw [h, dual_apply, Equiv.Perm.one_apply, Fin.val_rev]
  split_ifs <;> omega

lemma sorting_next (hd : d+1 ≤ k) (h : sorting (d+1) (d+1) u) : sorting d 0 u := by
  intro t
  rw [h]
  split_ifs <;> omega

lemma sorting_flip (h : sorting d i.val u) (hi : i.val < d) (ht : t.val = i.val+1) :
    sorting d (i.val+1) (flipAt u i t) := by
  intro x
  by_cases hx : x = i
  · subst x
    rw [flip_left, h]
    split_ifs <;> omega
  by_cases hx' : x = t
  · subst x
    rw [flip_right, h]
    split_ifs <;> omega
  rw [flip_else u hx hx', h]
  split_ifs <;> omega

lemma sorting_peak (h : sorting d i.val u) (hi : i.val < d) (hd : d ≤ k)
    (ht : t.val = i.val + 1) : peak 1 (opX i) u (flipAt u i t) := by
  have hx : (u i).val = k-d := by rw [h]; split_ifs <;> omega
  have hu : (u t).val = k-d+t.val := by rw [h]; split_ifs <;> omega
  have hit : i < t := by omega
  refine peak_X ⟨hit,by omega,clear_adjacent u ht⟩ ?_ ?_
  · intro j hj
    by_contra hn
    have hij := hj.1
    have hv := hj.2.1
    apply hj.2.2 t hit (by omega)
    left
    have he := h j
    split_ifs at he <;> omega
  · intro j hj
    have hv := hj.2.1
    have hij := hj.1
    have he := h j
    split_ifs at he <;> omega

lemma sorting_row (h : sorting d 0 u) (hd : d ≤ k) (hj : j ≤ d) :
    ∃ v : W (k+1), sorting d j v ∧ peak j (prefixOp k j 0) u v := by
  induction j with
    | zero => ?_
    | succ j ih => ?_
  · refine ⟨u,h,?_⟩
    rw [prefixOp]
    exact peak.one _
  obtain ⟨v,hv,hp⟩ := ih (by omega)
  let i : Fin (k+1) := ⟨j,by omega⟩
  let t : Fin (k+1) := ⟨j+1,by omega⟩
  have hi : i.val = j := rfl
  have ht : t.val = i.val+1 := rfl
  exact ⟨flipAt v i t, sorting_flip (i := i) hv (by omega) ht,
    prefix_peak_step (i := i) hp (sorting_peak hv (by omega) hd ht)⟩

lemma sorting_factor (h : sorting d 0 u) (hi : i.val = d) :
    ∃ v : W (k+1), sorting d d v ∧ peak i.val (jacMatrix k i i) u v := by
  subst d
  obtain ⟨v,hv,hp⟩ := sorting_row h (by omega) le_rfl
  exact ⟨v,hv,coupling_peak hp⟩

def columns (k d : ℕ) : Finset (Fin (k+1)) := univ.filter fun i => i.val ≤ d

lemma columns_zero (k : ℕ) : columns k 0 = {0} := by
  ext i
  simp [columns]

lemma columns_step (hi : i.val = d+1) : columns k (d+1) = insert i (columns k d) := by
  ext j
  simp only [columns, mem_insert, mem_filter, mem_univ, true_and]
  omega

lemma columns_all (k : ℕ) : columns k k = univ := by
  ext i
  simp only [columns, mem_filter, mem_univ, true_and, iff_true]
  omega

lemma sorting_product (h : sorting d 0 u) (hd : d ≤ k) :
    peak (∑ i ∈ columns k d, i.val) (∏ i ∈ columns k d, jacMatrix k i i) u (dualW 1) := by
  induction d generalizing u with
    | zero => ?_
    | succ d ih => ?_
  · rw [columns_zero, sum_singleton, prod_singleton]
    obtain ⟨v,hv,hp⟩ := sorting_factor (i := 0) h rfl
    rwa [sorting_rev hv] at hp
  let i : Fin (k+1) := ⟨d+1, by omega⟩
  have hi : i.val = d+1 := rfl
  have hn : i ∉ columns k d := by simp [columns, hi]
  obtain ⟨v,hv,hp⟩ := sorting_factor h hi
  have he := ih (sorting_next hd hv) (by omega)
  rw [columns_step hi, sum_insert hn, prod_insert hn]
  exact hp.mul he (degreeLE.prod (D := Fin.val) _ (fun i => coupling_degree i i))

lemma full_peak (k : ℕ) :
    peak (∑ i : Fin (k+1), i.val) (∏ i, jacMatrix k i i) 1 (dualW 1) := by
  have h := sorting_product (sorting_id k) le_rfl
  rwa [columns_all] at h

lemma other_terms {σ : W (k+1)} (hs : σ ≠ 1) :
    degreeLT (∑ i : Fin (k+1), i.val) (∏ i, jacMatrix k (σ i) i) := by
  obtain ⟨i,hi⟩ := perm_drop hs
  exact degreeLT.prod _ (fun j => coupling_degree (σ j) j) (mem_univ i) (coupling_lower hi)

lemma spectrum_one (k : ℕ) : spectrum k 1 = 1 := by
  have hp := full_peak k
  have he := hp.2 (dualW 1) hp.1.ge
  rw [point_self] at he
  change opMat k (jacMatrix k).det 1 (dualW 1) = 1
  rw [Matrix.det_apply', map_sum, Matrix.sum_apply, sum_eq_single_of_mem 1 (mem_univ _)]
  · simpa using he
  · intro σ _ hσ
    have hn := other_terms hσ
    let z := ((Equiv.Perm.sign σ : ℤ) : Op k)
    have hx : degreeLE 0 z := by
      have hz : z = scalarOp k ((Equiv.Perm.sign σ : ℤ) : ℚ) :=
        (map_intCast (scalarOp k) (Equiv.Perm.sign σ : ℤ)).symm
      rw [hz]
      exact degreeLE.const _ _
    rw [mul_comm]
    exact hn.mul hx 1 (dualW 1) hp.1.ge

end

/-! ### Conclusion -/

section
open Finset Function
open scoped Classical
variable {k a b d e j : ℕ} {i t : Fin (k+1)} {u v w : W (k+1)} {A B : Op k}

theorem solved (k : ℕ) (hk : 1 ≤ k)
    (φ π : OMA.S_arxiv_2512_24346_c2.Arr k → ℚ)
    (h : OMA.S_arxiv_2512_24346_c2.IsDimension φ)
    (hs : OMA.S_arxiv_2512_24346_c2.IsStationary φ π)
    (w : OMA.S_arxiv_2512_24346_c2.Arr k) :
    ∃ A : ℤ, π w = (A : ℚ) / ((∏ j ∈ Icc 1 k, j.centralBinom : ℕ) : ℚ) := by
  exact from_normalized hk (normalize_spectrum hk (spectrum_one k)) h hs w

end

end FlagWeights

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346_c2.main :=
  FlagWeights.solved
