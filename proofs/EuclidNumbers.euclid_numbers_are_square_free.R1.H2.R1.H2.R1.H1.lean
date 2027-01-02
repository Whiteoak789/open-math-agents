import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1_H2_R1

-- Step EuclidNumbers.euclid_numbers_are_square_free.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley
-- This is the formula of M. Lerch (1905) for the Fermat quotient,
-- M. Lerch, Zur Theorie des Fermatschen Quotienten, Mathematische Annalen 60 (1905), 471-490, https://doi.org/10.1007/BF01561092 ,
-- folded over the half interval by pairing k with q - k.

namespace LerchQuotientOakley

open Finset

lemma sq_zero (q : ℕ) : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

lemma lift_eq (q x y : ℕ) (h : (x : ZMod q) = (y : ZMod q)) :
    (q : ZMod (q ^ 2)) * x = (q : ZMod (q ^ 2)) * y := by
  have h' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).mul_left' q
  rw [← pow_two] at h'
  simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h'

lemma lin (q : ℕ) (s : Finset ℕ) (t : ℕ → ℕ) :
    (∏ k ∈ s, (1 + (q : ZMod (q ^ 2)) * t k)) =
      1 + (q : ZMod (q ^ 2)) * (↑(∑ k ∈ s, t k) : ZMod (q ^ 2)) := by
  have zero := sq_zero q
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, sum_insert hk, ih, Nat.cast_add]
    generalize (↑(∑ i ∈ s, t i) : ZMod (q ^ 2)) = x
    linear_combination x * (t k : ZMod (q ^ 2)) * zero

lemma nz (q k : ℕ) (h1 : 1 ≤ k) (h2 : k < q) : (k : ZMod q) ≠ 0 := by
  intro h
  exact absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff _ _).mp h)) (by omega)

lemma inv_pow (q : ℕ) [Fact q.Prime] (hq : 2 < q) (x : ZMod q) (hx : x ≠ 0) :
    x * x ^ (q - 2) = 1 := by
  rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hx

lemma mul_nz (q a k : ℕ) [Fact q.Prime] (ha : 1 ≤ a) (haq : a < q) (h1 : 1 ≤ k) (h2 : k < q) :
    ((a * k : ℕ) : ZMod q) ≠ 0 := by
  rw [Nat.cast_mul]
  exact mul_ne_zero (nz q a ha haq) (nz q k h1 h2)

lemma lerch (q a : ℕ) (hq : q.Prime) (hq2 : 2 < q) (ha : 1 ≤ a) (haq : a < q) :
    (a : ZMod (q ^ 2)) ^ (q - 1) =
      1 + (q : ZMod (q ^ 2)) *
        (↑(∑ k ∈ Ico 1 q, (a * k / q) * (a * k) ^ (q - 2)) : ZMod (q ^ 2)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hmod : ∀ k ∈ Ico 1 q, a * k % q ∈ Ico 1 q := by
    intro k hk
    rw [mem_Ico] at hk ⊢
    refine ⟨?_, Nat.mod_lt _ hq.pos⟩
    by_contra h
    have : a * k % q = 0 := by omega
    exact mul_nz q a k ha haq hk.1 hk.2
      ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero this))
  have hperm : ∏ k ∈ Ico 1 q, a * k % q = ∏ k ∈ Ico 1 q, k := by
    have hinj : Set.InjOn (fun k => a * k % q) (Ico 1 q : Finset ℕ) := by
      intro i hi j hj hij
      simp only [coe_Ico, Set.mem_Ico] at hi hj
      have e : ((a * i : ℕ) : ZMod q) = ((a * j : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hij
      rw [Nat.cast_mul, Nat.cast_mul] at e
      have e2 := mul_left_cancel₀ (nz q a ha haq) e
      have e3 : i % q = j % q := (ZMod.natCast_eq_natCast_iff _ _ _).mp e2
      rwa [Nat.mod_eq_of_lt hi.2, Nat.mod_eq_of_lt hj.2] at e3
    have himg : (Ico 1 q).image (fun k => a * k % q) = Ico 1 q := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        exact hmod k hk
      · rw [card_image_of_injOn hinj]
    calc ∏ k ∈ Ico 1 q, a * k % q = ∏ k ∈ (Ico 1 q).image (fun k => a * k % q), k := by
          rw [prod_image hinj]
      _ = _ := by rw [himg]
  have hterm : ∀ k ∈ Ico 1 q, (a : ZMod (q ^ 2)) * k =
      ((a * k % q : ℕ) : ZMod (q ^ 2)) *
        (1 + (q : ZMod (q ^ 2)) * (((a * k / q) * (a * k) ^ (q - 2) : ℕ) : ZMod (q ^ 2))) := by
    intro k hk
    rw [mem_Ico] at hk
    have e : ((a * k / q : ℕ) : ZMod q) =
        ((a * k % q * ((a * k / q) * (a * k) ^ (q - 2)) : ℕ) : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul (a * k / q)]
      rw [Nat.cast_pow]
      have := inv_pow q hq2 _ (mul_nz q a k ha haq hk.1 hk.2)
      linear_combination (-((a * k / q : ℕ) : ZMod q)) * this
    have e2 := lift_eq q _ _ e
    have e3 : ((a * k : ℕ) : ZMod (q ^ 2)) =
        ((a * k % q + q * (a * k / q) : ℕ) : ZMod (q ^ 2)) := by rw [Nat.mod_add_div]
    rw [Nat.cast_mul] at e3
    rw [e3, Nat.cast_add, Nat.cast_mul, e2, Nat.cast_mul]
    ring
  have hcop : Nat.Coprime (∏ k ∈ Ico 1 q, k) (q ^ 2) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro h
    exact prod_ne_zero_iff.mpr (fun k hk => nz q k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
      (by rw [← Nat.cast_prod]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h)
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  apply hu.mul_right_cancel
  have hprod := prod_congr rfl hterm
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, Nat.card_Ico, lin, ← Nat.cast_prod,
    ← Nat.cast_prod, hperm] at hprod
  rw [hprod, mul_comm]

lemma pair_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) (h : ℕ) :
    ∑ k ∈ Ico 1 (2 * h + 1), f k = ∑ k ∈ Icc 1 h, (f k + f (2 * h + 1 - k)) := by
  rw [← sum_Ico_consecutive f (show 1 ≤ h + 1 by omega) (show h + 1 ≤ 2 * h + 1 by omega),
    sum_add_distrib]
  congr 1
  apply sum_nbij' (fun k => 2 * h + 1 - k) (fun k => 2 * h + 1 - k)
  all_goals intro k hk; simp only [mem_Ico, mem_Icc] at hk ⊢
  all_goals first | omega | (congr 1; omega)

lemma pair_term (q a k : ℕ) (hq : q.Prime) (hq2 : 2 < q) (ha : 1 ≤ a) (haq : a < q)
    (h1 : 1 ≤ k) (h2 : k < q) :
    (((a * k / q) * (a * k) ^ (q - 2) + (a * (q - k) / q) * (a * (q - k)) ^ (q - 2) : ℕ) :
      ZMod q) =
    (((2 * (a * k / q) + (q + 1 - a)) * (a * k) ^ (q - 2) : ℕ) : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hr : a * k % q ≠ 0 := fun h =>
    mul_nz q a k ha haq h1 h2 ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h))
  have hrl := Nat.mod_lt (a * k) hq.pos
  have hdm := Nat.mod_add_div (a * k) q
  have hcl : a * k / q < a := by
    rw [Nat.div_lt_iff_lt_mul hq.pos]
    exact Nat.mul_lt_mul_of_pos_left h2 ha
  have hc : a * (q - k) / q = a - 1 - a * k / q := by
    apply Nat.div_eq_of_lt_le (k := a - 1 - a * k / q)
    · have e1 : a * (q - k) + a * k = a * q := by rw [← Nat.mul_add]; congr 1; omega
      have e2 : (a - 1 - a * k / q) * q + q * (a * k / q) + q = a * q := by
        rw [mul_comm q, ← Nat.add_mul, ← Nat.succ_mul]; congr 1; omega
      omega
    · have e1 : a * (q - k) + a * k = a * q := by rw [← Nat.mul_add]; congr 1; omega
      have e2 : (a - 1 - a * k / q + 1) * q + q * (a * k / q) = a * q := by
        rw [mul_comm q, ← Nat.add_mul]; congr 1; omega
      omega
  have hodd : Odd (q - 2) := by
    obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨t - 1, by omega⟩
  have hneg : ((q - k : ℕ) : ZMod q) = -(k : ZMod q) := by
    rw [Nat.cast_sub h2.le, ZMod.natCast_self, zero_sub]
  rw [hc]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hneg, mul_neg, hodd.neg_pow, Nat.cast_sub (by omega), Nat.cast_sub ha,
    Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
  push_cast
  ring

end LerchQuotientOakley

open LerchQuotientOakley Finset in
theorem OMA.solution : OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1_H2_R1.H1 := by
  intro q a hq hq2 ha haq
  have : Fact q.Prime := ⟨hq⟩
  have ha1 : 1 ≤ a := ha.pos
  have L := lerch q a hq hq2 ha1 haq
  have hm : 1 ≡ a ^ (q - 1) [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_one, Nat.cast_pow, ZMod.pow_card_sub_one_eq_one (nz q a ha1 haq)]
  have hpos : 1 ≤ a ^ (q - 1) := Nat.one_le_pow _ _ ha1
  have hd := (Nat.modEq_iff_dvd' hpos).mp hm
  set T := ∑ k ∈ Ico 1 q, (a * k / q) * (a * k) ^ (q - 2) with hT
  have h3 : a ^ (q - 1) ≡ 1 + q * T [MOD q ^ 2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact L
  have h4 : q * ((a ^ (q - 1) - 1) / q) ≡ q * T [MOD q * q] := by
    rw [Nat.mul_div_cancel' hd, ← pow_two]
    apply Nat.ModEq.add_left_cancel' 1
    rwa [Nat.add_sub_of_le hpos]
  refine (Nat.ModEq.mul_left_cancel' hq.ne_zero h4).trans ?_
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_sum, Nat.cast_sum]
  have hhalf : q = 2 * (q / 2) + 1 := by
    obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
    omega
  have P := pair_sum (fun k => (((a * k / q) * (a * k) ^ (q - 2) : ℕ) : ZMod q)) (q / 2)
  rw [← hhalf] at P
  rw [P]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  rw [← Nat.cast_add]
  exact pair_term q a k hq hq2 ha1 haq hk.1 (by omega)
