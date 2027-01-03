import OMAStatements.S_mo_413703_c3

/-!
The low-length identities use differential equations for the powers of the
three-variable quadratic and four-variable quartic in the squared variables.
The five-variable identity uses elementary symmetric functions. The general
formula follows by expanding the logarithm in even sign moments.
-/

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section

variable {ι : Type*} [DecidableEq ι]


set_option maxHeartbeats 1200000 in
abbrev Poly (ι : Type*) := MvPolynomial ι ℚ

set_option maxHeartbeats 1200000 in
def H (x y z w : Poly ι) : Poly ι :=
  2 * (x^2 + y^2 + z^2 + w^2) - (x+y+z+w)^2

set_option maxHeartbeats 1200000 in
def K (x y z w : Poly ι) : Poly ι :=
  H x y z w ^ 2 - 64*x*y*z*w

set_option maxHeartbeats 1200000 in
def diffOp (a : Poly ι) (i : ι) (f : Poly ι) : Poly ι :=
  2 * X i * pderiv i (pderiv i f) + a * pderiv i f

set_option maxHeartbeats 1200000 in
theorem pderiv_H (i j : ι) (z w : Poly ι) (h : i ≠ j)
    (hz : pderiv i z = 0) (hw : pderiv i w = 0) :
    pderiv i (H (X i) (X j) z w) = 4*X i - 2*(X i+X j+z+w) := by
  simp only [H, map_sub, map_add, pderiv_mul, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne h.symm, hz, hw, zero_mul, mul_zero, add_zero, zero_add]
  have h2 : pderiv i (2 : Poly ι) = 0 := by
    have ht : (2 : Poly ι) = C (2 : ℚ) := (map_ofNat C 2).symm
    rw [ht, pderiv_C]
  rw [h2]
  norm_num
  ring

set_option maxHeartbeats 1200000 in
theorem pderiv_K (i j k l : ι) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    pderiv i (K (X i) (X j) (X k) (X l)) =
    2 * H (X i) (X j) (X k) (X l) * (4*X i - 2*(X i+X j+X k+X l)) -
      64 * X j * X k * X l := by
  have h64 : pderiv i (64 : Poly ι) = 0 := by
    have ht : (64 : Poly ι) = C (64 : ℚ) := (map_ofNat C 64).symm
    rw [ht, pderiv_C]
  simp only [K, map_sub, pderiv_pow, pderiv_mul, h64, pderiv_X_self,
    pderiv_X_of_ne hij.symm, pderiv_X_of_ne hik.symm, pderiv_X_of_ne hil.symm,
    pderiv_H i j _ _ hij (pderiv_X_of_ne hik.symm) (pderiv_X_of_ne hil.symm)]
  ring

set_option maxHeartbeats 1200000 in
theorem diffOp_pow_aux (a : Poly ι) (i : ι) (f : Poly ι) (r : ℕ) :
    diffOp a i (f ^ (r + 2)) =
      ( (r : Poly ι) + 2) * f ^ r * (((r : Poly ι) + 1) * 2 * X i * (pderiv i f)^2 + f * diffOp a i f) := by
  have hr (n : ℕ) : pderiv i (n : Poly ι) = 0 := by
    rw [← map_natCast C, pderiv_C]
  simp only [diffOp, pderiv_pow, pderiv_mul, hr, zero_mul, zero_add]
  simp only [show r+2-1 = r+1 by omega, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat, pow_succ f r]
  ring

set_option maxHeartbeats 1200000 in
theorem K_swap (x y z w : Poly ι) : K x y z w = K y x z w := by
  unfold K H
  ring

set_option maxHeartbeats 1200000 in
theorem H_swap (x y z w : Poly ι) : H x y z w = H y x z w := by
  unfold H
  ring

set_option maxHeartbeats 1200000 in
theorem K_base_aux (i j k l : ι) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (a : Poly ι) :
    diffOp a i (K (X i) (X j) (X k) (X l)) - diffOp a j (K (X i) (X j) (X k) (X l)) =
      (X i - X j) * ((24 + 8 * a) * H (X i) (X j) (X k) (X l) +
        (64 + 64 * a) * X k * X l) := by
  have hconst (n : ℕ) (v : ι) : pderiv v (n : Poly ι) = 0 := by
    rw [← map_natCast C, pderiv_C]
  simp only [diffOp]
  conv_lhs =>
    arg 2
    rw [K_swap]
  rw [pderiv_K i j k l hij hik hil, pderiv_K j i k l hij.symm hjk hjl]
  simp only [map_add, map_sub, pderiv_mul, pderiv_X_self, pderiv_X_of_ne hij,
    pderiv_X_of_ne hij.symm, pderiv_X_of_ne hik.symm, pderiv_X_of_ne hil.symm,
    pderiv_X_of_ne hjk.symm, pderiv_X_of_ne hjl.symm,
    pderiv_H i j _ _ hij (pderiv_X_of_ne hik.symm) (pderiv_X_of_ne hil.symm),
    pderiv_H j i _ _ hij.symm (pderiv_X_of_ne hjk.symm) (pderiv_X_of_ne hjl.symm)]
  norm_num only [hconst]
  simp only [show pderiv i (2 : Poly ι) = 0 from hconst 2 i,
    show pderiv j (2 : Poly ι) = 0 from hconst 2 j,
    show pderiv i (4 : Poly ι) = 0 from hconst 4 i,
    show pderiv j (4 : Poly ι) = 0 from hconst 4 j,
    show pderiv i (64 : Poly ι) = 0 from hconst 64 i,
    show pderiv j (64 : Poly ι) = 0 from hconst 64 j]
  unfold H
  ring

set_option maxHeartbeats 1200000 in
theorem K_square_aux (i j k l : ι) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    X i * (pderiv i (K (X i) (X j) (X k) (X l)))^2 -
      X j * (pderiv j (K (X i) (X j) (X k) (X l)))^2 =
      (X i - X j) * (16 * H (X i) (X j) (X k) (X l) + 64 * X k * X l) *
        K (X i) (X j) (X k) (X l) := by
  conv_lhs =>
    arg 2
    arg 2
    arg 1
    rw [K_swap]
  rw [pderiv_K i j k l hij hik hil, pderiv_K j i k l hij.symm hjk hjl]
  unfold K H
  ring

set_option maxHeartbeats 1200000 in
theorem K_recurrence (i j k l : ι) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (r : ℕ) :
    let f := K (X i) (X j) (X k) (X l)
    let a : Poly ι := 1 - 4 * ((r : Poly ι) + 1)
    diffOp a i (f ^ (r + 1)) - diffOp a j (f ^ (r + 1)) =
      128 * ((r : Poly ι) + 1)^2 * (X j - X i) * X k * X l * f ^ r := by
  dsimp only
  cases r with
  | zero =>
    simp only [Nat.zero_eq, Nat.cast_zero, zero_add, pow_one, pow_zero, mul_one]
    rw [K_base_aux i j k l hij hik hil hjk hjl]
    ring
  | succ r =>
    change diffOp _ i (_ ^ (r + 2)) - diffOp _ j (_ ^ (r + 2)) = _
    rw [diffOp_pow_aux, diffOp_pow_aux]
    let f := K (X i) (X j) (X k) (X l)
    let a : Poly ι := 1 - 4 * ((r : Poly ι) + 1 + 1)
    simp only [Nat.cast_succ]
    calc
      _ = ((r : Poly ι) + 2) * f^r *
          (((r : Poly ι)+1) * 2 * (X i * (pderiv i f)^2 - X j * (pderiv j f)^2) +
             f * (diffOp a i f - diffOp a j f)) := by
        push_cast
        ring
      _ = _ := by
        dsimp only [f]
        rw [K_square_aux i j k l hij hik hil hjk hjl, K_base_aux i j k l hij hik hil hjk hjl]
        simp only [a]
        push_cast
        simp only [pow_succ _ r]
        ring

set_option maxHeartbeats 1200000 in
theorem coeff_diffOp (m : ℕ) (i : ι) (f : Poly ι) (e : ι →₀ ℕ) :
    (diffOp (C (1 - (m : ℚ))) i f).coeff e =
      ((e i : ℚ) + 1) * (2 * e i + 1 - m) * f.coeff (e + Finsupp.single i 1) := by
  unfold diffOp
  try simp only [AddMonoidAlgebra.coeff_add, Pi.add_apply]
  change (2 * X i * pderiv i (pderiv i f)).coeff e + (C (1 - (m : ℚ)) * pderiv i f).coeff e = _
  rw [show (2 : Poly ι) = C (2 : ℚ) by exact (map_ofNat C 2).symm,
    mul_assoc, coeff_C_mul, coeff_C_mul, coeff_pderiv, coeff_X_mul']
  by_cases hi : i ∈ e.support
  · rw [if_pos hi, coeff_pderiv, coeff_pderiv]
    have hle : Finsupp.single i 1 ≤ e := by
      simpa [Finsupp.single_le_iff, Finsupp.mem_support_iff, Nat.one_le_iff_ne_zero] using hi
    rw [tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.cast_sub (by simpa [Finsupp.single_le_iff] using hle)]
    push_cast
    ring
  · rw [if_neg hi]
    simp only [Finsupp.mem_support_iff, not_not] at hi
    simp [hi]

set_option maxHeartbeats 1200000 in
theorem coeff_unique (m : ℕ) (hm : Even m) (b : ι) (f : Poly ι)
    (hf : f.IsHomogeneous m) (hb : f.coeff (Finsupp.single b m) = 0)
    (hD : ∀ i j, diffOp (C (1 - (m : ℚ))) i f = diffOp (C (1 - (m : ℚ))) j f) :
    f = 0 := by
  ext e
  change f.coeff e = 0
  by_contra hn
  have hdeg : e.degree = m := by rw [Finsupp.degree_eq_weight_one]; exact hf hn
  suffices h : ∀ k (s : ι →₀ ℕ), s.degree = m → m - s b = k → f.coeff s = 0 by
    exact hn (h _ e hdeg rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hs hk
    classical
    by_cases hs' : s = Finsupp.single b m
    · simpa [hs'] using hb
    have hnz : ∃ i, i ≠ b ∧ 0 < s i := by
      by_contra! hz
      have heq : s = Finsupp.single b (s b) := by
        ext i
        by_cases hi : i = b
        · subst i
          simp
        · have : s i = 0 := Nat.eq_zero_of_le_zero (hz i hi)
          simp [Finsupp.single_eq_of_ne hi, this]
      rw [heq, Finsupp.degree_single] at hs
      exact hs' (heq.trans (by rw [hs]))
    obtain ⟨i, hib, hi⟩ := hnz
    let t := s - Finsupp.single i 1
    have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (by omega)
    have ht : t + Finsupp.single i 1 = s := tsub_add_cancel_of_le hle
    have htb : t b = s b := by simp [t, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hib.symm]
    have hdt : (t + Finsupp.single b 1).degree = m := by
      rw [← ht, map_add, Finsupp.degree_single] at hs
      rw [map_add, Finsupp.degree_single, hs]
    have hslt : s b < m := by
      have hle' : (Finsupp.single b (s b) + Finsupp.single i 1) ≤ s := by
        intro j
        by_cases hj : j = b
        · subst j
          simp [Finsupp.single_eq_of_ne hib.symm]
        · by_cases hj' : j = i
          · subst j
            simpa [Finsupp.single_eq_of_ne hib] using (Nat.succ_le_of_lt hi)
          · simp [Finsupp.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj']
      have hh := Finsupp.degree_mono hle'
      simp only [map_add, Finsupp.degree_single, hs] at hh
      omega
    have hsmall : m - (t + Finsupp.single b 1 : ι →₀ ℕ) b < k := by
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, htb]
      omega
    have hzero := ih _ hsmall _ hdt rfl
    have heq := congrArg (fun q : Poly ι => q.coeff t) (hD i b)
    simp only [coeff_diffOp, hzero, mul_zero, ht] at heq
    have hn1 : (t i : ℚ) + 1 ≠ 0 := by positivity
    have hn2 : 2 * (t i : ℚ) + 1 - m ≠ 0 := by
      intro h
      have he : (2 * t i + 1 : ℕ) = m := by exact_mod_cast (sub_eq_zero.mp h)
      obtain ⟨a, ha⟩ := hm
      omega
    exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero hn1 hn2)

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def alpha (m : ℕ) : ℚ := (1 - (m : ℚ)) / 2

def gammaWeight (m t : ℕ) : ℚ := (t.factorial : ℚ) * rise (alpha m) t

theorem alpha_add_ne_zero {m : ℕ} (hm : Even m) (t : ℕ) : alpha m + t ≠ 0 := by
  obtain ⟨r, hr⟩ := hm
  intro hh
  have he : (1 : ℚ) + 2 * t = m := by unfold alpha at hh; linarith
  have he' : 1 + 2 * t = m := by exact_mod_cast he
  omega

theorem gammaWeight_ne_zero {m : ℕ} (hm : Even m) (t : ℕ) : gammaWeight m t ≠ 0 :=
  mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr (fun j _ => alpha_add_ne_zero hm j))

theorem gammaWeight_succ (m t : ℕ) :
    gammaWeight m (t+1) = gammaWeight m t * (((t : ℚ) + 1) * (alpha m + t)) := by
  unfold gammaWeight rise
  rw [prod_range_succ, Nat.factorial_succ]
  push_cast
  ring

def coeffS (m : ℕ) (e : ι →₀ ℕ) : ℚ :=
  gammaWeight m m / ∏ i, gammaWeight m (e i)

def S (m : ℕ) : Poly ι :=
  letI : Fintype {p : ι →₀ ℕ // p.degree = m} :=
    (Finsupp.finite_of_degree_eq (σ := ι) m).fintype
  ∑ p : {p : ι →₀ ℕ // p.degree = m}, monomial p.val (coeffS m p.val)

theorem coeff_S (m : ℕ) (e : ι →₀ ℕ) :
    (S m).coeff e = if e.degree = m then coeffS m e else 0 := by
  classical
  unfold S
  rw [coeff_sum]
  by_cases he : e.degree = m
  · rw [if_pos he, sum_eq_single (⟨e,he⟩ : {p : ι →₀ ℕ // p.degree = m})]
    · simp [coeff_monomial]
    · intro u _ hu
      rw [coeff_monomial, if_neg]
      exact fun hh => hu (Subtype.ext hh)
    · simp
  · rw [if_neg he]
    apply sum_eq_zero
    intro u _
    rw [coeff_monomial, if_neg]
    exact fun hh => he (hh ▸ u.prop)

theorem S_homogeneous (m : ℕ) : (S m : Poly ι).IsHomogeneous m := by
  intro p hp
  change (Finsupp.weight (fun _ : ι => (1 : ℕ))) p = m
  rw [← Finsupp.degree_eq_weight_one]
  by_contra h
  exact hp (by simp [coeff_S, h])

theorem coeffS_pure (m : ℕ) (hm : Even m) (i : ι) :
    coeffS m (Finsupp.single i m) = 1 := by
  unfold coeffS
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [Finsupp.single_eq_same]
  rw [prod_eq_one, mul_one, div_self (gammaWeight_ne_zero hm m)]
  intro j hj
  rw [Finsupp.single_eq_of_ne (ne_of_mem_erase hj)]
  simp [gammaWeight, rise]

theorem prod_gamma_add_single (m : ℕ) (e : ι →₀ ℕ) (i : ι) :
    (∏ j, gammaWeight m ((e + Finsupp.single i 1 : ι →₀ ℕ) j)) =
      (∏ j, gammaWeight m (e j)) * (((e i : ℚ)+1) * (alpha m + e i)) := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => gammaWeight m (e j))
    (mem_univ i)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, gammaWeight_succ]
  have heq : (∏ j ∈ (univ : Finset ι).erase i, gammaWeight m (e j + Finsupp.single i 1 j)) =
      ∏ j ∈ (univ : Finset ι).erase i, gammaWeight m (e j) := by

    apply prod_congr rfl
    intro j hj
    rw [Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero]
  rw [heq]
  ring

theorem coeff_diffOp_S (m : ℕ) (hm : Even m) (e : ι →₀ ℕ) (i : ι) :
    (diffOp (C (1 - (m : ℚ))) i (S m : Poly ι)).coeff e =
      if e.degree + 1 = m then 2 * coeffS m e else 0 := by
  rw [coeff_diffOp m i (S m : Poly ι) e, coeff_S, map_add, Finsupp.degree_single]
  split_ifs with hi
  · unfold coeffS
    rw [prod_gamma_add_single]
    have h1 : (e i : ℚ) + 1 ≠ 0 := by positivity
    have h2 := alpha_add_ne_zero hm (e i)
    have h3 : (∏ i, gammaWeight m (e i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => gammaWeight_ne_zero hm (e j))
    field_simp
    unfold alpha
    ring
  · simp

theorem diffOp_S_eq (m : ℕ) (hm : Even m) (i j : ι) :
    diffOp (C (1 - (m : ℚ))) i (S m : Poly ι) =
      diffOp (C (1 - (m : ℚ))) j (S m : Poly ι) := by
  ext e
  rw [coeff_diffOp_S m hm e i, coeff_diffOp_S m hm e j]

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section

theorem fallTwo_rise (m t : ℕ) : fallTwo ((m : ℚ)-1) t = (-2 : ℚ)^t * rise (alpha m) t := by
  induction t with
  | zero => simp [fallTwo, rise]
  | succ t ih =>
    unfold fallTwo rise at *
    rw [prod_range_succ, prod_range_succ, pow_succ, ih]
    unfold alpha
    ring

theorem R_eq_coeffS {n : ℕ} (m : ℕ) (p : Fin n → ℕ) (hp : degree p = m)
    (hm : Even m) : OMA.S_mo_413703_c3.R m p = coeffS m (Finsupp.equivFunOnFinite.symm p) := by
  unfold OMA.S_mo_413703_c3.R coeffS gammaWeight
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, fallTwo_rise, prod_mul_distrib,
    prod_pow_eq_pow_sum, show ∑ i, p i = m from hp]
  have h2 : (-2 : ℚ)^m ≠ 0 := by positivity
  field_simp

theorem H_base_aux {ι : Type*} [DecidableEq ι] (i j k : ι) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (a : Poly ι) :
    diffOp a i (H (X i) (X j) (X k) 0) - diffOp a j (H (X i) (X j) (X k) 0) =
      (4 + 4*a) * (X i - X j) := by
  have hc (n : ℕ) (v : ι) : pderiv v (n : Poly ι) = 0 := by
    rw [← map_natCast C, pderiv_C]
  unfold diffOp
  conv_lhs =>
    arg 2
    rw [H_swap]
  rw [pderiv_H i j _ _ hij (pderiv_X_of_ne hik.symm) (map_zero _),
    pderiv_H j i _ _ hij.symm (pderiv_X_of_ne hjk.symm) (map_zero _)]
  simp only [map_sub, map_add, pderiv_mul, map_zero, pderiv_X_self, pderiv_X_of_ne hij,
    pderiv_X_of_ne hij.symm, pderiv_X_of_ne hik.symm, pderiv_X_of_ne hjk.symm]
  rw [show pderiv i (2 : Poly ι) = 0 from hc 2 i, show pderiv j (2 : Poly ι) = 0 from hc 2 j,
      show pderiv i (4 : Poly ι) = 0 from hc 4 i, show pderiv j (4 : Poly ι) = 0 from hc 4 j]
  ring

theorem H_square_aux {ι : Type*} [DecidableEq ι] (i j k : ι) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    X i * (pderiv i (H (X i) (X j) (X k) 0))^2 -
      X j * (pderiv j (H (X i) (X j) (X k) 0))^2 =
      (X i - X j) * 4 * H (X i) (X j) (X k) 0 := by
  conv_lhs =>
    arg 2
    arg 2
    arg 1
    rw [H_swap]
  rw [pderiv_H i j _ _ hij (pderiv_X_of_ne hik.symm) (map_zero _),
    pderiv_H j i _ _ hij.symm (pderiv_X_of_ne hjk.symm) (map_zero _)]
  unfold H
  ring

theorem H_deriv {ι : Type*} [DecidableEq ι] (i j k : ι) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (r : ℕ) :
    let f := H (X i) (X j) (X k) 0
    let a : Poly ι := 1 - 2 * (r : Poly ι)
    diffOp a i (f ^ r) = diffOp a j (f ^ r) := by
  dsimp only
  cases r with
  | zero => simp [diffOp]
  | succ r =>
    apply sub_eq_zero.mp
    cases r with
    | zero =>
      simp only [Nat.cast_succ, Nat.cast_zero, zero_add, pow_one]
      rw [H_base_aux i j k hij hik hjk]
      ring
    | succ r =>
      change diffOp _ i (_ ^ (r + 2)) - diffOp _ j (_ ^ (r + 2)) = _
      rw [diffOp_pow_aux, diffOp_pow_aux]
      simp only [Nat.cast_succ]
      let f := H (X i) (X j) (X k) 0
      let a : Poly ι := 1 - 2 * ((r : Poly ι) + 1 + 1)
      calc
        _ = ((r : Poly ι) + 2) * f^r *
            (((r : Poly ι)+1) * 2 * (X i * (pderiv i f)^2 - X j * (pderiv j f)^2) +
               f * (diffOp a i f - diffOp a j f)) := by ring
        _ = 0 := by
          dsimp only [a, f]
          rw [H_square_aux i j k hij hik hjk, H_base_aux i j k hij hik hjk]
          ring

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section

variable {ι : Type*} [DecidableEq ι]


set_option maxHeartbeats 1800000 in
theorem diffOp_X_mul_pow (i : ι) (a : Poly ι) (g : Poly ι) (j : ℕ) :
    diffOp a i (X i^(j+1) * g) =
      X i^(j+1) * diffOp (a + 4*((j : Poly ι)+1)) i g +
        ((j : Poly ι)+1) * (a + 2*(j : Poly ι)) * X i^j * g := by
  have hc (n : ℕ) : pderiv i (n : Poly ι) = 0 := by
    rw [← map_natCast C, pderiv_C]
  unfold diffOp
  simp only [pderiv_mul, pderiv_pow, pderiv_X_self, Nat.cast_succ, Nat.add_sub_cancel,
    mul_one, map_add, hc, map_one, pderiv_one, add_zero, zero_add]
  cases j with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, pow_one, zero_mul, mul_zero, zero_add, add_zero]
    ring
  | succ j =>
    simp only [Nat.cast_succ, Nat.succ_sub_one, Nat.add_sub_cancel]
    rw [show (j+1+1 : ℕ) = j+2 by omega, pow_succ (X i : Poly ι) (j+1),
      pow_succ (X i : Poly ι) j]
    ring

set_option maxHeartbeats 1800000 in
theorem diffOp_mul_of_const (i : ι) (a b f : Poly ι) (h : pderiv i b = 0) :
    diffOp a i (b*f) = b*diffOp a i f := by
  simp only [diffOp, pderiv_mul, h, zero_mul, zero_add]
  ring

set_option maxHeartbeats 1800000 in
theorem diffOp_shift (i : ι) (a b f : Poly ι) (j : ℕ) (hb : pderiv i b = 0) :
    diffOp a i ((X i*b)^(j+1)*f) =
      (X i*b)^(j+1) * diffOp (a + 4*((j : Poly ι)+1)) i f +
        ((j : Poly ι)+1) * (a + 2*(j : Poly ι)) * b * (X i*b)^j * f := by
  have hb' : pderiv i (b^(j+1)) = 0 := by simp [pderiv_pow, hb]
  rw [mul_pow, mul_assoc, mul_left_comm (X i^(j+1)) (b^(j+1)),
    diffOp_mul_of_const i a _ _ hb', diffOp_X_mul_pow, mul_pow]
  simp only [pow_succ b j]
  ring

set_option maxHeartbeats 1800000 in
theorem shift_diff (i j k l : ι) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (a : Poly ι) (u : ℕ) (f : Poly ι) :
    let e : Poly ι := X i * X j * X k * X l
    diffOp a i (e^(u+1)*f) - diffOp a j (e^(u+1)*f) =
      e^(u+1) * (diffOp (a + 4*((u : Poly ι)+1)) i f -
          diffOp (a + 4*((u : Poly ι)+1)) j f) +
        ((u : Poly ι)+1)*(a+2*(u : Poly ι))*(X j-X i)*X k*X l*e^u*f := by
  dsimp only
  have hi : pderiv i (X j * X k * X l : Poly ι) = 0 := by
    simp [pderiv_mul, pderiv_X_of_ne hij.symm, pderiv_X_of_ne hik.symm, pderiv_X_of_ne hil.symm]
  have hj : pderiv j (X i * X k * X l : Poly ι) = 0 := by
    simp [pderiv_mul, pderiv_X_of_ne hij, pderiv_X_of_ne hjk.symm, pderiv_X_of_ne hjl.symm]
  have ei : (X i * X j * X k * X l : Poly ι) = X i * (X j * X k * X l) := by ring
  have ej : (X i * X j * X k * X l : Poly ι) = X j * (X i * X k * X l) := by ring
  conv_lhs =>
    arg 1
    rw [ei, diffOp_shift i a _ _ u hi, ← ei]
  conv_lhs =>
    arg 2
    rw [ej, diffOp_shift j a _ _ u hj, ← ej]
  ring

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section

theorem rise_succ (a : ℚ) (j : ℕ) : rise a (j+1) = rise a j * (a+j) := by
  exact prod_range_succ _ _

theorem rise_add (a : ℚ) (j k : ℕ) : rise a (j+k) = rise a j * rise (a+j) k := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [← Nat.add_assoc, rise_succ, ih, rise_succ]
    push_cast
    ring

theorem rise_double (a : ℚ) (j : ℕ) :
    rise a (2*j) = (4 : ℚ)^j * rise (a/2) j * rise ((a+1)/2) j := by
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    rw [show 2 * (j+1) = (2*j+1)+1 by omega, rise_succ, rise_succ, ih, pow_succ,
      rise_succ, rise_succ]
    push_cast
    ring

theorem rise_quad (a : ℚ) (j : ℕ) :
    rise a (4*j) = (256 : ℚ)^j * rise (a/4) j * rise ((a+1)/4) j *
      rise ((a+2)/4) j * rise ((a+3)/4) j := by
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    rw [show 4*(j+1) = 4*j+1+1+1+1 by omega, rise_succ, rise_succ, rise_succ,
      rise_succ, ih, pow_succ, rise_succ, rise_succ, rise_succ, rise_succ]
    push_cast
    ring

theorem rise_reverse (a : ℚ) (n : ℕ) :
    rise (1-a-n) n = (-1)^n * rise a n := by
  unfold rise
  calc
    _ = ∏ j ∈ range n, (1 - a - (n : ℚ) + ((n - 1 - j : ℕ) : ℚ)) :=
      by cases n with
        | zero => simp
        | succ n => simpa only [Nat.add_sub_cancel] using (prod_flip (n := n) (fun j => (1 - a - (↑(n+1) : ℚ) + j))).symm
    _ = ∏ j ∈ range n, (-1 : ℚ) * (a + j) := by
      apply prod_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

theorem factorial_rise {n j : ℕ} (h : j ≤ n) :
    rise (-(n : ℚ)) j = (-1)^j * (n.factorial : ℚ) / (n-j).factorial := by
  induction j with
  | zero => simp [rise, div_self (by positivity : (n.factorial : ℚ) ≠ 0)]
  | succ j ih =>
    rw [rise_succ, ih (by omega), pow_succ]
    have he : n-j = (n-(j+1))+1 := by omega
    rw [he, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : ((n-(j+1) : ℕ) : ℚ)+1 ≠ 0 := by positivity
    have hfac : ((n-(j+1)).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring

theorem rise_neg_nat_zero {n j : ℕ} (h : n < j) : rise (-(n : ℚ)) j = 0 := by
  unfold rise
  exact prod_eq_zero (mem_range.mpr h) (by ring)

theorem very_well_poised_rat (a : ℚ) (j : ℕ) :
    rise (a-1) j * rise ((a+1)/2) j * rise (a+j-1) j =
      rise a (2*j) * rise ((a-1)/2) j := by
  have he : rise (a-1) j * rise (a+j-1) j = rise (a-1) (2*j) := by
    rw [two_mul, rise_add]
    congr 2
    ring
  rw [mul_right_comm, he, rise_double, rise_double]
  rw [show (a-1+1)/2 = a/2 by ring]
  ring

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section


set_option maxHeartbeats 2200000 in
def E4 : Poly (Fin 4) := ∏ i, X i

set_option maxHeartbeats 2200000 in
def H4 : Poly (Fin 4) := 2 * (∑ i : Fin 4, X i ^ 2) - (∑ i : Fin 4, X i)^2

set_option maxHeartbeats 2200000 in
def K4 : Poly (Fin 4) := H4^2 - 64*E4

set_option maxHeartbeats 2200000 in
theorem list_four {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Function.Bijective (![i,j,k,l] : Fin 4 → Fin 4) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all

set_option maxHeartbeats 2200000 in
theorem quartic_view {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    E4 = X i * X j * X k * X l ∧ K4 = K (X i) (X j) (X k) (X l) := by
  let e := Equiv.ofBijective _ (list_four hij hik hil hjk hjl hkl)
  have he : E4 = X i * X j * X k * X l := by
    unfold E4
    rw [← e.prod_comp]
    simp [Fin.prod_univ_four, e]
  have hh : H4 = H (X i) (X j) (X k) (X l) := by
    unfold H4 H
    rw [← e.sum_comp (fun i => (X i : Poly (Fin 4))^2), ← e.sum_comp X]
    simp [Fin.sum_univ_four, e]
  exact ⟨he, by rw [K4, he, hh]; unfold K; ring⟩

set_option maxHeartbeats 2200000 in
theorem complement_four (i j : Fin 4) (h : i ≠ j) :
    ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  revert i j
  decide

set_option maxHeartbeats 2200000 in
def W (r j : ℕ) : ℚ :=
  64^j * rise (-(r : ℚ)) j ^ 2 / (j.factorial * rise (alpha (4*r) + j - 1) j)

set_option maxHeartbeats 2200000 in
theorem W_zero (r : ℕ) : W r 0 = 1 := by simp [W, rise]

set_option maxHeartbeats 2200000 in
theorem W_succ (r j : ℕ) :
    ((j : ℚ)+1) * (2*(alpha (4*(r+1)) + j)) * W (r+1) (j+1) =
      128 * ((r : ℚ)+1)^2 * W r j := by
  let a := alpha (4*(r+1))
  have ha : a + (j+1 : ℕ) - 1 = a+j := by push_cast; ring
  have hs (b : ℚ) : rise b (j+1) = b * rise (b+1) j := by
    rw [add_comm, rise_add, rise_succ]
    simp [rise]
  have har : a + j + 1 = alpha (4*r) + j - 1 := by
    dsimp [a, alpha]
    push_cast
    ring
  have hn : a + (j : ℚ) ≠ 0 := alpha_add_ne_zero (by exact ⟨2*(r+1), by omega⟩) j
  have hnr : rise (alpha (4*r) + j - 1) j ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    have he : alpha (4*r)+(j : ℚ)-1+u = alpha (4*(r+1)) + (j+u+1 : ℕ) := by
      unfold alpha
      push_cast
      ring
    rw [he]
    exact alpha_add_ne_zero (by exact ⟨2*(r+1), by omega⟩) _
  unfold W
  change ((j : ℚ)+1) * (2*(a+j)) *
    (64^(j+1) * rise (-(↑(r+1) : ℚ)) (j+1)^2 / ((j+1).factorial * rise (a + (j+1 : ℕ)-1) (j+1))) = _
  rw [ha, hs (a+j), har, hs (-(↑(r+1) : ℚ))]
  have hr : -(↑(r+1) : ℚ) + 1 = -(r : ℚ) := by push_cast; ring
  rw [hr, pow_succ, Nat.factorial_succ]
  push_cast
  have hfac : (j.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

set_option maxHeartbeats 2200000 in
def KExpansion (r : ℕ) : Poly (Fin 4) :=
  ∑ j ∈ range (r+1), C (W r j) * E4^j * S (4*(r-j))

set_option maxHeartbeats 2200000 in
theorem diffOp_add {ι : Type*} [DecidableEq ι] (a : Poly ι) (i : ι) (f g : Poly ι) :
    diffOp a i (f+g) = diffOp a i f + diffOp a i g := by
  simp only [diffOp, map_add]
  ring

set_option maxHeartbeats 2200000 in
theorem diffOp_sum {ι A : Type*} [DecidableEq ι] (a : Poly ι) (i : ι) (s : Finset A) (f : A → Poly ι) :
    diffOp a i (∑ t ∈ s, f t) = ∑ t ∈ s, diffOp a i (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diffOp]
  | @insert t s ht ih => simp [sum_insert ht, diffOp_add, ih]

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section


set_option maxHeartbeats 3000000 in
theorem even_four (r : ℕ) : Even (4*r) := ⟨2*r, by omega⟩

set_option maxHeartbeats 3000000 in
theorem diffOp_sub {ι : Type*} [DecidableEq ι] (a : Poly ι) (i : ι) (f g : Poly ι) :
    diffOp a i (f-g) = diffOp a i f - diffOp a i g := by
  simp only [diffOp, map_sub]
  ring

set_option maxHeartbeats 3000000 in
theorem diffOp_C_mul {ι : Type*} [DecidableEq ι] (a : Poly ι) (i : ι)
    (q : ℚ) (f : Poly ι) :
    diffOp a i (C q*f) = C q*diffOp a i f := diffOp_mul_of_const _ _ _ _ pderiv_C

set_option maxHeartbeats 3000000 in
theorem KExpansion_diff (r : ℕ) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) :
    let a : ℚ := 1 - (4*(r+1) : ℕ)
    diffOp (C a) i (KExpansion (r+1)) - diffOp (C a) j (KExpansion (r+1)) =
      128 * ((r : Poly (Fin 4))+1)^2 * (X j-X i) * X k * X l * KExpansion r := by
  dsimp only
  let a : ℚ := 1 - (4*(r+1) : ℕ)
  let z : Poly (Fin 4) := (X j-X i)*X k*X l
  have he := (quartic_view hij hik hil hjk hjl hkl).1
  unfold KExpansion
  rw [diffOp_sum, diffOp_sum, ← sum_sub_distrib, sum_range_succ']
  simp only [W_zero, map_one, pow_zero, one_mul, Nat.sub_zero]
  rw [diffOp_S_eq _ (even_four _) i j, sub_self, add_zero]
  have heq : ∀ u ∈ range (r+1),
      diffOp (C a) i (C (W (r+1) (u+1)) * E4^(u+1) * S (4*(r+1-(u+1)))) -
      diffOp (C a) j (C (W (r+1) (u+1)) * E4^(u+1) * S (4*(r+1-(u+1)))) =
      (128 * ((r : Poly (Fin 4))+1)^2 * z) *
        (C (W r u) * E4^u * S (4*(r-u))) := by
    intro u hu
    have huu : u ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hu)
    rw [show r+1-(u+1) = r-u by omega]
    repeat rw [mul_assoc (C _) (E4^(u+1))]
    rw [diffOp_C_mul, diffOp_C_mul, ← mul_sub]
    have hD :
        diffOp (C a) i (E4^(u+1)*S (4*(r-u))) -
        diffOp (C a) j (E4^(u+1)*S (4*(r-u))) =
        E4^(u+1) *
          (diffOp (C a + 4*((u : Poly (Fin 4))+1)) i (S (4*(r-u))) -
            diffOp (C a + 4*((u : Poly (Fin 4))+1)) j (S (4*(r-u)))) +
          ((u : Poly (Fin 4))+1)*(C a+2*(u : Poly (Fin 4)))*z*E4^u*S (4*(r-u)) := by
      unfold z
      rw [he]
      convert shift_diff i j k l hij hik hil hjk hjl (C a) u (S (4*(r-u))) using 1 <;> ring
    have hA : C a + 4*((u : Poly (Fin 4))+1) = C (1 - (4*(r-u) : ℕ) : ℚ) := by
      calc
        _ = C (a + 4*((u : ℚ)+1)) := by simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
        _ = _ := by
          congr 1
          unfold a
          rw [show (↑(4*(r-u)) : ℚ) = 4*((r : ℚ)-u) by rw [Nat.cast_mul, Nat.cast_sub huu]; norm_num]
          push_cast
          ring
    rw [hD, hA, diffOp_S_eq _ (even_four _) i j, sub_self, mul_zero, zero_add]
    have hw := congrArg (C : ℚ →+* Poly (Fin 4)) (W_succ r u)
    have hu' : C a + 2*(u : Poly (Fin 4)) =
        C (2 * (alpha (4*(r+1)) + u)) := by
      unfold a alpha
      rw [← map_natCast (C : ℚ →+* Poly (Fin 4)), ← map_ofNat (C : ℚ →+* Poly (Fin 4)) 2,
        ← map_mul, ← map_add]
      congr 1
      push_cast
      ring
    rw [hu']
    simp only [map_mul, map_add, map_pow, map_one, map_natCast, map_ofNat] at hw ⊢
    linear_combination (z*E4^u*S (4*(r-u))) * hw
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  simpa only [z, a, mul_assoc] using heq u hu

set_option maxHeartbeats 3000000 in
theorem E4_eq_monomial : E4 = monomial (Finsupp.equivFunOnFinite.symm (1 : Fin 4 → ℕ)) (1 : ℚ) := by
  unfold E4
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

set_option maxHeartbeats 3000000 in
theorem KExpansion_hom (r : ℕ) : (KExpansion r).IsHomogeneous (4*r) := by
  have he : E4.IsHomogeneous 4 := by
    rw [E4_eq_monomial]
    apply isHomogeneous_monomial
    simp [Finsupp.degree_eq_sum]
  unfold KExpansion
  apply IsHomogeneous.sum
  intro j hj
  have h := ((he.pow j).C_mul (W r j)).mul (S_homogeneous (ι := Fin 4) (4*(r-j)))
  have hh : 4*j + 4*(r-j) = 4*r := by
    have := mem_range.mp hj
    omega
  convert h using 1 <;> omega

set_option maxHeartbeats 3000000 in
theorem KExpansion_pure (r : ℕ) (i : Fin 4) :
    (KExpansion r).coeff (Finsupp.single i (4*r)) = 1 := by
  unfold KExpansion
  rw [coeff_sum, sum_eq_single 0]
  · rw [W_zero, map_one, pow_zero, one_mul, one_mul, Nat.sub_zero, coeff_S,
      Finsupp.degree_single, if_pos rfl, coeffS_pure _ (even_four _) _]
  · intro j hj hj0
    rw [E4_eq_monomial, monomial_pow, one_pow, mul_assoc, coeff_C_mul, coeff_monomial_mul']
    rw [if_neg, mul_zero]
    intro h
    let k := i + 1
    have hk : k ≠ i := by
      dsimp [k]
      intro he
      have : (1 : Fin 4) = 0 := add_left_cancel (he.trans (add_zero i).symm)
      exact (by decide : (1 : Fin 4) ≠ 0) this
    have hle := h k
    change j * 1 ≤ Finsupp.single i (4*r) k at hle
    rw [Finsupp.single_eq_of_ne hk, mul_one] at hle
    omega
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.zero_lt_succ r)))

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section


set_option maxHeartbeats 1800000 in
abbrev PolyB (ι : Type*) := MvPolynomial ι ℚ

set_option maxHeartbeats 1800000 in
theorem prod_bool_fun_succ {R : Type*} [CommMonoid R] {n : ℕ}
    (f : (Fin (n+1) → Bool) → R) :
    (∏ s, f s) = (∏ s : Fin n → Bool, f (Fin.snoc s true)) *
      (∏ s : Fin n → Bool, f (Fin.snoc s false)) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).prod_comp, Fintype.prod_prod_type,
    Fintype.prod_bool]
  rfl

set_option maxHeartbeats 1800000 in
theorem prod_bool_fun_zero {R : Type*} [CommMonoid R] (f : (Fin 0 → Bool) → R) :
    (∏ s, f s) = f (fun i => Fin.elim0 i) := by
  refine Finset.prod_eq_single (fun i => Fin.elim0 i) ?_ ?_
  · intro b _ h
    exact False.elim (h (Subsingleton.elim _ _))
  · intro h
    exact False.elim (h (mem_univ _))

set_option maxHeartbeats 1800000 in
theorem Q_three : Q 2 = 2 * ((X 0 : PolyB (Fin 3))^4 + X 1^4 + X 2^4) -
    (X 0^2 + X 1^2 + X 2^2)^2 := by
  have aux : ∀ t : Bool, (Fin.snoc (α := fun _ : Fin 1 => Bool) (fun i : Fin 0 => Fin.elim0 i) t) (0 : Fin 1) = t :=
    fun t => by exact Fin.snoc_last (α := fun _ : Fin 1 => Bool) t (fun i : Fin 0 => Fin.elim0 i)
  simp only [Q, prod_bool_fun_succ, prod_bool_fun_zero, Fin.sum_univ_two,
    show (1 : Fin 2) = Fin.last 1 by rfl, show (0 : Fin 2) = (0 : Fin 1).castSucc by rfl,
    Fin.snoc_castSucc, Fin.snoc_last, aux, Bool.false_eq_true, ↓reduceIte]
  change ((X 2 + (X 0 + X 1)) * (X 2 + (-X 0 + X 1))) *
    ((X 2 + (X 0 + -X 1)) * (X 2 + (-X 0 + -X 1))) = _
  ring

set_option maxHeartbeats 1800000 in
theorem Q_four :
    let a : PolyB (Fin 4) := X 0
    let b : PolyB (Fin 4) := X 1
    let c : PolyB (Fin 4) := X 2
    let e : PolyB (Fin 4) := X 3
    Q 3 = (2 * (a^4+b^4+c^4+e^4) - (a^2+b^2+c^2+e^2)^2)^2 -
      64 * a^2*b^2*c^2*e^2 := by
  have aux : ∀ t : Bool, (Fin.snoc (α := fun _ : Fin 1 => Bool) (fun i : Fin 0 => Fin.elim0 i) t) (0 : Fin 1) = t :=
    fun t => by exact Fin.snoc_last (α := fun _ : Fin 1 => Bool) t (fun i : Fin 0 => Fin.elim0 i)
  dsimp only
  simp only [Q, prod_bool_fun_succ, prod_bool_fun_zero, Fin.sum_univ_three,
    show (2 : Fin 3) = Fin.last 2 by rfl, show (0 : Fin 3) = (0 : Fin 2).castSucc by rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc by rfl, Fin.snoc_castSucc, Fin.snoc_last,
    show (1 : Fin 2) = Fin.last 1 by rfl, show (0 : Fin 2) = (0 : Fin 1).castSucc by rfl,
    aux, Bool.false_eq_true, ↓reduceIte]
  rw [show ((0 : Fin 1).castSucc.castSucc.castSucc : Fin 4) = 0 by rfl,
    show ((Fin.last 1).castSucc.castSucc : Fin 4) = 1 by rfl,
    show ((Fin.last 2).castSucc : Fin 4) = 2 by rfl,
    show (Fin.last 3 : Fin 4) = 3 by rfl]
  ring


end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial

noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem eval_pure_eq_coeff (f : Poly ι) (n : ℕ) (h : f.IsHomogeneous n) (i : ι) :
    f.eval (Pi.single i 1) = f.coeff (Finsupp.single i n) := by
  classical
  rw [eval_eq', sum_eq_single (Finsupp.single i n)]
  · rw [prod_eq_one, mul_one]
    intro j _
    by_cases hj : j = i
    · subst j
      simp
    · simp [Finsupp.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
  · intro e he hne
    have hd : e.degree = n := by exact (h.degree_eq_sum_deg_support he).symm
    have hh : ∃ j, j ≠ i ∧ e j ≠ 0 := by
      by_contra! hz
      have he' : e = Finsupp.single i (e i) := by
        ext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [hz j hj, Finsupp.single_eq_of_ne hj]
      rw [he', Finsupp.degree_single] at hd
      exact hne (he'.trans (by rw [hd]))
    obtain ⟨j,hj,hj'⟩ := hh
    rw [prod_eq_zero (mem_univ j) (by simp [Pi.single_eq_of_ne hj, zero_pow hj']), mul_zero]
  · intro h'
    rw [notMem_support_iff.mp h', zero_mul]

theorem homogeneous_H4_aux (i j k l : ι) :
    (H (X i) (X j) (X k) (X l) : Poly ι).IsHomogeneous 2 := by
  unfold H
  apply IsHomogeneous.sub
  · rw [show (2 : Poly ι) = C (2 : ℚ) by exact (map_ofNat C 2).symm]
    exact ((((isHomogeneous_X_pow i 2).add (isHomogeneous_X_pow j 2)).add
      (isHomogeneous_X_pow k 2)).add (isHomogeneous_X_pow l 2)).C_mul _
  · simpa using ((((isHomogeneous_X ℚ i).add (isHomogeneous_X ℚ j)).add
      (isHomogeneous_X ℚ k)).add (isHomogeneous_X ℚ l)).pow 2

theorem homogeneous_H3_aux (i j k : ι) :
    (H (X i) (X j) (X k) 0 : Poly ι).IsHomogeneous 2 := by
  unfold H
  simp only [add_zero, zero_pow (by decide : 2 ≠ 0)]
  apply IsHomogeneous.sub
  · rw [show (2 : Poly ι) = C (2 : ℚ) by exact (map_ofNat C 2).symm]
    exact (((isHomogeneous_X_pow i 2).add (isHomogeneous_X_pow j 2)).add
      (isHomogeneous_X_pow k 2)).C_mul _
  · simpa using (((isHomogeneous_X ℚ i).add (isHomogeneous_X ℚ j)).add (isHomogeneous_X ℚ k)).pow 2

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section


set_option maxHeartbeats 2000000 in
def H3 : Poly (Fin 3) := H (X 0) (X 1) (X 2) 0

set_option maxHeartbeats 2000000 in
theorem H3_view (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    H3 = H (X i) (X j) (X k) 0 := by
  have h : Function.Bijective (![i,j,k] : Fin 3 → Fin 3) := by
    apply Finite.injective_iff_bijective.mp
    intro v w h
    fin_cases v <;> fin_cases w <;> simp_all
  let e := Equiv.ofBijective _ h
  unfold H3 H
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [← Fin.sum_univ_three (fun i : Fin 3 => (X i : Poly (Fin 3))^2)]
  rw [← Fin.sum_univ_three (X : Fin 3 → Poly (Fin 3))]
  rw [← e.sum_comp (fun i => (X i : Poly (Fin 3)) ^ 2), ← e.sum_comp X]
  simp [Fin.sum_univ_three, e]

set_option maxHeartbeats 2000000 in
theorem H3_hom (r : ℕ) : (H3^r).IsHomogeneous (2*r) :=
  (homogeneous_H3_aux (0 : Fin 3) 1 2).pow r

set_option maxHeartbeats 2000000 in
theorem H3_power_S (r : ℕ) : H3 ^ r = S (2*r) := by
  have he : Even (2*r) := ⟨r, by omega⟩
  apply sub_eq_zero.mp
  apply coeff_unique (2*r) he (0 : Fin 3)
  · exact (H3_hom r).sub (S_homogeneous _)
  · try simp only [AddMonoidAlgebra.coeff_sub, Pi.sub_apply, Finsupp.sub_apply]
    change (H3^r).coeff (Finsupp.single 0 (2*r)) - (S (2*r) : Poly (Fin 3)).coeff (Finsupp.single 0 (2*r)) = 0
    simp only [coeff_S, Finsupp.degree_single, ↓reduceIte,
        coeffS_pure _ he]
    rw [← eval_pure_eq_coeff _ _ (H3_hom r), map_pow]
    unfold H3 H
    norm_num [Pi.single_apply, show (2 : Fin 3) ≠ 0 by decide]
  · intro i j
    rw [diffOp_sub, diffOp_sub, diffOp_S_eq _ he i j]
    by_cases hij : i = j
    · subst j
      rfl
    · have h : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
        revert i j
        decide
      obtain ⟨k,hik,hjk⟩ := h
      rw [H3_view i j k hij hik hjk]
      have hm : C (1 - (↑(2*r) : ℚ)) = (1 - 2 * (r : Poly (Fin 3))) := by
        simp [Nat.cast_mul, Nat.cast_succ, map_ofNat]
      rw [hm, H_deriv i j k hij hik hjk r]

set_option maxHeartbeats 2000000 in
theorem Q3_expand : Q 2 = expand 2 H3 := by
  rw [Q_three]
  unfold H3 H
  simp [expand_X, map_pow, show (expand (R := ℚ) (σ := Fin 3) 2) 2 = 2 by exact map_ofNat _ 2]
  ring

set_option maxHeartbeats 2000000 in
theorem Q4_expand : Q 3 = expand 2 K4 := by
  rw [Q_four, (quartic_view (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2]
  unfold K H
  simp only [map_sub, map_mul, map_add, map_pow, expand_X, map_ofNat]
  ring

set_option maxHeartbeats 2000000 in
theorem K4_hom (r : ℕ) : (K4^r).IsHomogeneous (4*r) := by
  obtain ⟨he,hk⟩ := quartic_view (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply IsHomogeneous.pow
  have h₁ : (E4 : Poly (Fin 4)).IsHomogeneous 4 := by
    rw [he]
    exact (((isHomogeneous_X ℚ 0).mul (isHomogeneous_X _ _)).mul
      (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)
  have h₂ := (homogeneous_H4_aux (0 : Fin 4) 1 2 3).pow 2
  rw [hk]
  apply h₂.sub
  rw [show (64 * X 0 * X 1 * X 2 * X 3 : Poly (Fin 4)) = 64*E4 by rw [he]; ring, show (64 : Poly (Fin 4)) = C (64 : ℚ) from (map_ofNat C 64).symm]
  exact h₁.C_mul _

set_option maxHeartbeats 2000000 in
theorem K4_eval_pure (r : ℕ) :
    (K4^r).coeff (Finsupp.single 0 (4*r)) = 1 := by
  rw [← eval_pure_eq_coeff _ _ (K4_hom r), map_pow,
    (quartic_view (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2]
  unfold K H
  norm_num [Pi.single_apply,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]

set_option maxHeartbeats 2000000 in
theorem K4_power_expansion (r : ℕ) : K4^r = KExpansion r := by
  induction r with
  | zero =>
    unfold KExpansion
    simp only [pow_zero, zero_add, sum_range_one, W_zero, map_one, mul_one, one_mul,
      Nat.sub_zero, mul_zero]
    ext e
    rw [coeff_S]
    by_cases he : e = 0
    · subst e
      simp [coeffS, gammaWeight, rise, MvPolynomial.coeff_one]
    · have he' : e.degree ≠ 0 := fun h => he ((Finsupp.degree_eq_zero_iff e).mp h)
      simp [he, he', MvPolynomial.coeff_one, eq_comm]
  | succ r ih =>
    apply sub_eq_zero.mp
    apply coeff_unique (4*(r+1)) (even_four _) (0 : Fin 4)
    · exact (K4_hom _).sub (KExpansion_hom _)
    · try simp only [AddMonoidAlgebra.coeff_sub, Pi.sub_apply, Finsupp.sub_apply]
      change (K4^(r+1)).coeff (Finsupp.single 0 (4*(r+1))) -
        (KExpansion (r+1)).coeff (Finsupp.single 0 (4*(r+1))) = 0
      rw [K4_eval_pure, KExpansion_pure, sub_self]
    · intro i j
      by_cases hij : i = j
      · subst j
        rfl
      · obtain ⟨k,l,hik,hil,hjk,hjl,hkl⟩ := complement_four i j hij
        rw [diffOp_sub, diffOp_sub]
        have hE := KExpansion_diff r hij hik hil hjk hjl hkl
        dsimp only at hE
        have hK :
            diffOp (C (1 - (↑(4*(r+1)) : ℚ))) i (K4^(r+1)) -
            diffOp (C (1 - (↑(4*(r+1)) : ℚ))) j (K4^(r+1)) =
            128 * ((r : Poly (Fin 4))+1)^2 * (X j-X i) * X k * X l * KExpansion r := by
          have hm : C (1 - (↑(4*(r+1)) : ℚ)) = (1 - 4 * ((r : Poly (Fin 4))+1)) := by
            norm_num [Nat.cast_mul, Nat.cast_succ, map_ofNat]
          rw [hm, (quartic_view hij hik hil hjk hjl hkl).2, K_recurrence _ _ _ _ hij hik hil hjk hjl]
          rw [← (quartic_view hij hik hil hjk hjl hkl).2, ih]
        linear_combination hK - hE

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section


set_option maxHeartbeats 2600000 in
theorem alpha_shift {r j : ℕ} (hj : j ≤ r) :
    alpha (4*(r-j)) = alpha (4*r) + 2*j := by
  unfold alpha
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj]
  push_cast
  ring

set_option maxHeartbeats 2600000 in
theorem rise_nonzero (x : ℚ) (t : ℕ) (h : ∀ j : ℕ, x + j ≠ 0) :
    rise x t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => h i)

set_option maxHeartbeats 2600000 in
theorem alpha_translate_nonzero (r j t : ℕ) :
    rise (alpha (4*r) + (j : ℚ) - 1) t ≠ 0 := by
  apply rise_nonzero
  intro i h
  unfold alpha at h
  have he : (1 : ℚ) + 2 * (j+i) = 4*r + 2 := by push_cast at *; linarith
  have hn : 1 + 2 * (j+i) = 4*r + 2 := by exact_mod_cast he
  omega

set_option maxHeartbeats 2600000 in
theorem quarter_nonzero (r : ℕ) (l : ℤ) (h : Odd l) (j : ℕ) :
    rise ((l : ℚ)/4 - r) j ≠ 0 := by
  apply rise_nonzero
  intro t ht
  have he : (l : ℚ) + 4*t = 4*r := by linarith
  have hz : l + 4*(t : ℤ) = 4*r := by exact_mod_cast he
  obtain ⟨u,hu⟩ := h
  omega

set_option maxHeartbeats 2600000 in
theorem gamma_shift_top {r j : ℕ} (hj : j ≤ r) :
    gammaWeight (4*r) (4*r) =
      gammaWeight (4*(r-j)) (4*(r-j)) * rise (-(4*r : ℕ) : ℚ) (4*j) *
        rise (alpha (4*r)) (2*j)^2 := by
  have hM : 4*r-4*j = 4*(r-j) := by omega
  have hM' : 4*r = 2*j + 4*(r-j) + 2*j := by omega
  have hA : alpha (4*r) + (2*j+4*(r-j) : ℕ) =
      1 - alpha (4*r) - (2*j : ℕ) := by
    unfold alpha
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj]
    push_cast
    ring
  unfold gammaWeight
  rw [factorial_rise (by omega : 4*j ≤ 4*r), hM]
  have hp : (-1 : ℚ)^(4*j) = 1 := (even_four j).neg_one_pow
  have hp' : (-1 : ℚ)^(2*j) = 1 := (show Even (2*j) from ⟨j, by omega⟩).neg_one_pow
  have hr : rise (alpha (4*r)) (4*r) = rise (alpha (4*r)) (2*j)^2 *
      rise (alpha (4*(r-j))) (4*(r-j)) := by
    conv_lhs =>
      arg 2
      rw [hM']
    rw [rise_add, rise_add (alpha (4*r)) (2*j), hA, rise_reverse, hp', one_mul,
      alpha_shift hj]
    push_cast
    ring
  rw [hp, one_mul, hr]
  have hfac : ((4*(r-j)).factorial : ℚ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 2600000 in
theorem gamma_shift_one {r j e : ℕ} (hj : j ≤ r) (he : j ≤ e) :
    gammaWeight (4*r) e * rise (alpha (4*r) + e) j =
      (-1 : ℚ)^j * rise (-(e : ℚ)) j * rise (alpha (4*r)) (2*j) *
        gammaWeight (4*(r-j)) (e-j) := by
  have heq : e+j = 2*j+(e-j) := by omega
  have hr : rise (alpha (4*r)) e * rise (alpha (4*r) + e) j =
      rise (alpha (4*r)) (2*j) * rise (alpha (4*(r-j))) (e-j) := by
    rw [← rise_add, heq, rise_add, alpha_shift hj]
    push_cast
    rfl
  unfold gammaWeight
  rw [mul_assoc, hr, factorial_rise he]
  have hfac : ((e-j).factorial : ℚ) ≠ 0 := by positivity
  have hs : (-1 : ℚ)^j * (-1)^j = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_div_assoc, ← mul_assoc ((-1 : ℚ)^j), hs, one_mul]
  field_simp

set_option maxHeartbeats 2600000 in
theorem scalar_hyper (r j : ℕ) :
    W r j * rise (alpha (4*r)) (2*j)^2 =
      rise (-(4*r : ℕ) : ℚ) (4*j) *
        (rise (alpha (4*r)-1) j * rise (1+(alpha (4*r)-1)/2) j * rise (-(r : ℚ)) j /
          ((j.factorial : ℚ) * rise ((alpha (4*r)-1)/2) j * rise (alpha (4*r)+r) j)) := by
  let a := alpha (4*r)
  let p : ℚ := 1/4-r
  let q : ℚ := 3/4-r
  let b : ℚ := 1/2-r
  let c : ℚ := -1/4-r
  have hd : rise (-(4*r : ℕ) : ℚ) (4*j) =
      256^j * rise (-(r : ℚ)) j * rise p j * rise b j * rise q j := by
    rw [rise_quad]
    have h0 : -(↑(4*r) : ℚ)/4 = -(r : ℚ) := by push_cast; ring
    have h1 : (-(↑(4*r) : ℚ)+1)/4 = p := by dsimp [p]; push_cast; ring
    have h2 : (-(↑(4*r) : ℚ)+2)/4 = b := by dsimp [b]; push_cast; ring
    have h3 : (-(↑(4*r) : ℚ)+3)/4 = q := by dsimp [q]; push_cast; ring
    rw [h0,h1,h2,h3]
  have hp : a/2 = p := by dsimp [a, alpha, p]; push_cast; ring
  have hq : (a+1)/2 = q := by dsimp [a, alpha, q]; push_cast; ring
  have hb : a+r = b := by dsimp [a, alpha, b]; push_cast; ring
  have hc : (a-1)/2 = c := by dsimp [a, alpha, c]; push_cast; ring
  have hq' : 1+(a-1)/2 = (a+1)/2 := by ring
  have hu : rise a (2*j) = 4^j * rise p j * rise q j := by rw [rise_double, hp, hq]
  have hv := very_well_poised_rat a j
  rw [hu, hc, hq] at hv
  have hn1 := alpha_translate_nonzero r j j
  have hn2 : rise c j ≠ 0 := quarter_nonzero r (-1) (by decide) j
  have hn3 : rise b j ≠ 0 := alpha_translate_nonzero r (r+1) j
    |> fun h => by convert h using 2 <;> dsimp [alpha, b] <;> push_cast <;> ring
  have hf : (j.factorial : ℚ) ≠ 0 := by positivity
  rw [hd]
  change W r j * rise a (2*j)^2 = _
  rw [hq', hq, hb, hc, hu]
  unfold W
  change 64^j * rise (-(r : ℚ)) j ^ 2 / ((j.factorial : ℚ) * rise (a + j - 1) j) *
    (4^j * rise p j * rise q j)^2 =
      (256^j * rise (-(r : ℚ)) j * rise p j * rise b j * rise q j) *
        (rise (a-1) j * rise q j * rise (-(r : ℚ)) j /
        ((j.factorial : ℚ) * rise c j * rise b j))
  have hpow : (256 : ℚ)^j = 64^j * 4^j := by rw [← mul_pow]; norm_num
  rw [hpow]
  have hn1' : rise (a + (j : ℚ) - 1) j ≠ 0 := hn1
  generalize heq : (4 : ℚ)^j = v at hv ⊢
  field_simp [hn1', hn2, hn3, hf]
  linear_combination
    -(v * rise (-(r : ℚ)) j^2 * rise p j * rise q j) * hv

set_option maxHeartbeats 2600000 in
def harmonicScalar (r j : ℕ) : ℚ :=
  let a := alpha (4*r)
  rise (a-1) j * rise (1+(a-1)/2) j * rise (-(r : ℚ)) j /
    ((j.factorial : ℚ) * rise ((a-1)/2) j * rise (a+r) j)

set_option maxHeartbeats 2600000 in
def harmonicRatio (r j : ℕ) (e : Fin 4 →₀ ℕ) : ℚ :=
  (∏ i, rise (-(e i : ℚ)) j) / (∏ i, rise (alpha (4*r) + e i) j)

set_option maxHeartbeats 2600000 in
theorem harmonic_den_ne (r j : ℕ) (e : Fin 4 →₀ ℕ) :
    (∏ i, rise (alpha (4*r) + e i) j) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply rise_nonzero
  intro k
  rw [add_assoc, ← Nat.cast_add]
  exact alpha_add_ne_zero (even_four r) (e i + k)

set_option maxHeartbeats 2600000 in
theorem gamma_shift_prod {r j : ℕ} (hj : j ≤ r) (e : Fin 4 →₀ ℕ)
    (he : ∀ i, j ≤ e i) :
    (∏ i, gammaWeight (4*r) (e i)) * (∏ i, rise (alpha (4*r)+e i) j) =
      rise (alpha (4*r)) (2*j)^4 * (∏ i, rise (-(e i : ℚ)) j) *
        ∏ i, gammaWeight (4*(r-j)) (e i-j) := by
  rw [← prod_mul_distrib]
  simp_rw [gamma_shift_one hj (he _), prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← pow_mul, show j * 4 = 2*(j*2) by omega]
  rw [pow_mul, show (-1 : ℚ)^2 = 1 by norm_num, one_pow, one_mul]
  ring

set_option maxHeartbeats 2600000 in
theorem shift_term_formula {r j : ℕ} (hj : j ≤ r) (e : Fin 4 →₀ ℕ) (he : ∀ i, j ≤ e i) :
    W r j * coeffS (4*(r-j)) (Finsupp.equivFunOnFinite.symm fun i => e i-j) =
      coeffS (4*r) e * harmonicScalar r j * harmonicRatio r j e := by
  have htop := gamma_shift_top hj
  have hbot := gamma_shift_prod hj e he
  have hs : W r j * rise (alpha (4*r)) (2*j)^2 =
      rise (-(4*r : ℕ) : ℚ) (4*j) * harmonicScalar r j := scalar_hyper r j
  have hn : rise (alpha (4*r)) (2*j) ≠ 0 :=
    rise_nonzero _ _ (alpha_add_ne_zero (even_four r))
  have hg₁ : (∏ i, gammaWeight (4*r) (e i)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => gammaWeight_ne_zero (even_four r) _)
  have hg₂ : (∏ i, gammaWeight (4*(r-j)) (e i-j)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => gammaWeight_ne_zero (even_four (r-j)) _)
  unfold coeffS harmonicRatio
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  have heq : gammaWeight (4*r) (4*r) * harmonicScalar r j =
      gammaWeight (4*(r-j)) (4*(r-j)) * W r j * rise (alpha (4*r)) (2*j)^4 := by
    rw [htop]
    linear_combination -(gammaWeight (4*(r-j)) (4*(r-j)) * rise (alpha (4*r)) (2*j)^2) * hs
  rw [div_mul_eq_mul_div, heq]
  field_simp [hg₁, hg₂, harmonic_den_ne]
  linear_combination W r j * gammaWeight (4*(r-j)) (4*(r-j)) * hbot

set_option maxHeartbeats 2600000 in
theorem coeff_KExpansion (r : ℕ) (e : Fin 4 →₀ ℕ) (hd : e.degree = 4*r) :
    (KExpansion r).coeff e = coeffS (4*r) e *
      ∑ j ∈ range (r+1), harmonicScalar r j * harmonicRatio r j e := by
  unfold KExpansion
  rw [coeff_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [mul_assoc, coeff_C_mul, E4_eq_monomial, monomial_pow, one_pow, coeff_monomial_mul']
  let b : Fin 4 →₀ ℕ := j • Finsupp.equivFunOnFinite.symm (1 : Fin 4 → ℕ)
  have hb (i : Fin 4) : b i = j := by simp [b]
  by_cases h : ∀ i, j ≤ e i
  · have hbe : b ≤ e := fun i => hb i ▸ h i
    rw [if_pos hbe, one_mul, coeff_S]
    have hd' : (e-b).degree = 4*(r-j) := by
      have heq : e-b+b = e := tsub_add_cancel_of_le hbe
      have hp := congrArg Finsupp.degree heq
      have hb' : b.degree = 4*j := by simp [Finsupp.degree_eq_sum, hb, Nat.mul_comm]
      simp only [map_add, hd, hb'] at hp
      omega
    have heq : e-b = Finsupp.equivFunOnFinite.symm (fun i => e i-j) := by
      ext i
      simp [Finsupp.tsub_apply, hb]
    rw [if_pos hd', heq, shift_term_formula hj' e h]
    ring
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hbe : ¬ b ≤ e := fun hh => (Nat.not_le_of_gt hi) (hb i ▸ hh i)
    rw [if_neg hbe, mul_zero]
    unfold harmonicRatio
    rw [prod_eq_zero (mem_univ i) (rise_neg_nat_zero hi), zero_div, mul_zero, mul_zero]

set_option maxHeartbeats 2600000 in
theorem hyperFour_equiv (r : ℕ) (p : Fin 4 → ℕ) (hp : ∀ i, p i ≠ 0) :
    hyperFour (4*r) p = ∑ j ∈ range (r+1), harmonicScalar r j *
      harmonicRatio r j (Finsupp.equivFunOnFinite.symm p) := by
  unfold hyperFour harmonicScalar harmonicRatio
  have hq : 4*r/4 = r := by omega
  have hfilter : (univ.filter fun i : Fin 4 => p i ≠ 0) = univ :=
    filter_true_of_mem (fun i _ => hp i)
  simp only [hq, Finsupp.equivFunOnFinite_symm_apply_apply, hfilter]
  apply sum_congr rfl
  intro j _
  have ha : -((↑(4*r) : ℚ)-1)/2-1 = alpha (4*r)-1 := by unfold alpha; ring
  have hr : (↑(4*r) : ℚ)/4 = r := by push_cast; ring
  rw [ha, show -(↑(4*r) : ℚ)/4 = -(r : ℚ) by push_cast; ring, hr]
  simp_rw [show ∀ i : Fin 4, alpha (4*r)-1+(p i : ℚ)+1 = alpha (4*r)+p i from
    fun _ => by ring]
  rw [show alpha (4*r)-1+(r : ℚ)+1 = alpha (4*r)+r by ring]
  ring

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section


set_option maxHeartbeats 500000 in
abbrev P5 := PolyB (Fin 5)

set_option maxHeartbeats 500000 in
def subsetExp (s : Finset (Fin 5)) : Fin 5 →₀ ℕ :=
  Finsupp.indicator s (fun _ _ => 1)

set_option maxHeartbeats 500000 in
theorem subsetExp_apply (s : Finset (Fin 5)) (i : Fin 5) :
    subsetExp s i = if i ∈ s then 1 else 0 := by
  unfold subsetExp
  split_ifs with hi
  · exact Finsupp.indicator_of_mem hi (fun _ _ => (1 : ℕ))
  · exact Finsupp.indicator_of_notMem hi (fun _ _ => (1 : ℕ))

set_option maxHeartbeats 500000 in
def elementary5 (r : Fin 5) : P5 :=
  ∑ s : subsetsFive r, monomial (subsetExp s.val) (1 : ℚ)

set_option maxHeartbeats 500000 in
def base5 : P5 :=
  ∑ j : Fin 12, C (weightsFive j : ℚ) * ∏ r, elementary5 r ^ shapesFive j r

set_option maxHeartbeats 500000 in
theorem elementaryCount_coeff (t p : Fin 5 → ℕ) :
    (∏ r, elementary5 r ^ t r : P5).coeff (Finsupp.equivFunOnFinite.symm p) =
      elementaryCount t p := by
  classical
  unfold elementary5 elementaryCount
  simp_rw [sum_pow_eq_sum_piAntidiag, monomial_pow, one_pow, ← monomial_sum_prod, prod_const_one,
    ← map_natCast (C : ℚ →+* P5), C_mul_monomial, mul_one]
  rw [Finset.prod_univ_sum]
  simp_rw [← monomial_sum_prod, coeff_sum, coeff_monomial]
  rw [← sum_filter]
  apply sum_congr
  · ext m
    simp only [mem_filter, and_congr_right_iff]
    intro hm
    simp only [Finsupp.ext_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, nsmul_eq_mul, subsetExp_apply,
      mul_ite, mul_one, mul_zero, Nat.cast_id]
  · intro m hm
    congr 1

set_option maxHeartbeats 500000 in
theorem coeff_five_substitution {A : Type*} [Fintype A] [DecidableEq A]
    (w : A → ℚ) (shape : A → Fin 5 → ℕ) (k : ℕ) (p : Fin 5 → ℕ) :
    (((∑ j, C (w j) * ∏ r, elementary5 r ^ shape j r) : P5)^k).coeff
      (Finsupp.equivFunOnFinite.symm p) =
    ∑ b ∈ piAntidiag (univ : Finset A) k,
      (Nat.multinomial univ b : ℚ) * (∏ j, w j ^ b j) *
        elementaryCount (fun r => ∑ j, b j * shape j r) p := by
  classical
  rw [sum_pow_eq_sum_piAntidiag, coeff_sum]
  apply sum_congr rfl
  intro b hb
  simp only [mul_pow, ← map_pow, prod_mul_distrib, ← map_prod, ← map_natCast (C : ℚ →+* P5)]
  rw [← mul_assoc, ← map_mul, coeff_C_mul, mul_assoc]
  have hprod : (∏ j : A, (∏ r, elementary5 r ^ shape j r) ^ b j) =
      ∏ r, elementary5 r ^ (∑ j : A, b j * shape j r) := by
    calc
      _ = ∏ j : A, ∏ r, elementary5 r ^ (b j * shape j r) := by
        apply prod_congr rfl
        intro j _
        rw [← Finset.prod_pow]
        apply prod_congr rfl
        intro r _
        rw [Nat.mul_comm, pow_mul]
      _ = _ := by
        rw [Finset.prod_comm]
        exact prod_congr rfl (fun r _ => prod_pow_eq_pow_sum _ _ _)
  rw [hprod, elementaryCount_coeff]
  ring

set_option maxHeartbeats 500000 in
theorem fiveFormula_coeff (k : ℕ) (p : Fin 5 → ℕ) :
    (base5^k).coeff (Finsupp.equivFunOnFinite.symm p) = fiveFormula k p :=
  coeff_five_substitution (fun j => weightsFive j) shapesFive k p

set_option maxHeartbeats 500000 in
theorem elementary5_rename (r : Fin 5) (σ : Equiv.Perm (Fin 5)) :
    (elementary5 r).rename σ = elementary5 r := by
  classical
  have hp (s : Finset (Fin 5)) (e : Equiv.Perm (Fin 5))
      (hs : s ∈ (univ : Finset (Fin 5)).powersetCard (r.val+1)) :
      s.map e.toEmbedding ∈ (univ : Finset (Fin 5)).powersetCard (r.val+1) := by
    simpa using hs
  let e : subsetsFive r ≃ subsetsFive r :=
    { toFun := fun s => ⟨s.val.map σ.toEmbedding, hp s.val σ s.prop⟩
      invFun := fun s => ⟨s.val.map σ.symm.toEmbedding, hp s.val σ.symm s.prop⟩
      left_inv := by intro s; apply Subtype.ext; simp [map_map]
      right_inv := by intro s; apply Subtype.ext; simp [map_map] }
  unfold elementary5
  rw [map_sum]
  conv_rhs => rw [← e.sum_comp]
  apply sum_congr rfl
  intro s _
  rw [rename_monomial]
  apply congrArg (fun d => monomial d (1 : ℚ))
  apply Finsupp.ext
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [Finsupp.mapDomain_apply σ.injective, subsetExp_apply, subsetExp_apply]
  simp [e]

set_option maxHeartbeats 500000 in
theorem five_symmetry (k : ℕ) (p : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)) :
    fiveFormula k (p ∘ σ) = fiveFormula k p := by
  rw [← fiveFormula_coeff, ← fiveFormula_coeff]
  have hf : (base5 ^ k).rename σ = base5 ^ k := by
    unfold base5
    simp [elementary5_rename]
  have he : (Finsupp.equivFunOnFinite.symm (p ∘ σ)).mapDomain σ =
      (Finsupp.equivFunOnFinite.symm p : Fin 5 →₀ ℕ) := by
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [Finsupp.mapDomain_apply σ.injective]
    rfl
  rw [← coeff_rename_mapDomain σ σ.injective, hf, he]

set_option maxHeartbeats 500000 in
theorem elementary5_view (s : Fin 5 → P5) (r : Fin 5) :
    aeval s (elementary5 r) =
      ∑ f ∈ (univ : Finset (Fin 5)).powersetCard (r.val+1), ∏ i ∈ f, s i := by
  unfold elementary5
  rw [map_sum, ← Finset.sum_attach (s := (univ : Finset (Fin 5)).powersetCard (r.val+1))]
  rw [Finset.attach_eq_univ]
  apply sum_congr rfl
  intro f _
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [subsetExp_apply, pow_ite, pow_one, pow_zero]
  rw [← prod_filter]
  congr
  simp

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

noncomputable section

theorem base5_ring_identity {A : Type*} [CommRing A] (a b c x y : A) :
    let u := x^2+y^2
    let v := x^2*y^2
    let e1 := a+u
    let e2 := b+a*u+v
    let e3 := c+b*u+a*v
    let e4 := c*u+b*v
    let e5 := c*v
    let L := fun w => ((a+w^2)^2-4*(b+a*w^2))^2-64*c*w^2
    L (x+y) * L (x-y) =
      ((e1^2-4*e2)^2-64*e4)^2 - 2048*e5*(e1^3-4*e1*e2+8*e3) := by
  dsimp only
  let U := x^2+y^2
  let V := x*y
  let R := (U-a)^2-4*b
  let S := R + 4*V^2
  let J := 4*V*(U-a)
  let T := (R-4*V^2)^2-64*(c*U+b*V^2)
  have h₁ : (x+y)^2 = U+2*V := by unfold U V; ring
  have h₂ : (x-y)^2 = U-2*V := by unfold U V; ring
  have h₃ : x^2*y^2 = V^2 := by unfold V; ring
  rw [h₁, h₂, h₃]
  change (((a+(U+2*V))^2-4*(b+a*(U+2*V)))^2-64*c*(U+2*V)) *
      (((a+(U-2*V))^2-4*(b+a*(U-2*V)))^2-64*c*(U-2*V)) = _
  have hS₁ : (a+(U+2*V))^2-4*(b+a*(U+2*V)) = S+J := by unfold S J R; ring
  have hS₂ : (a+(U-2*V))^2-4*(b+a*(U-2*V)) = S-J := by unfold S J R; ring
  rw [hS₁,hS₂]
  have hP : S^2+J^2-64*c*U = T+2*J^2 := by unfold S J R T; ring
  have hP' : T+J^2-S^2 = -64*c*U := by linear_combination -hP
  have hT : ((a+U)^2-4*(b+a*U+V^2))^2-64*(c*U+b*V^2) = T := by unfold T R; ring
  have hZ : (a+U)^3-4*(a+U)*(b+a*U+V^2)+8*(c+b*U+a*V^2) =
      2*U*(U-a)^2-S*(U-a)+8*c := by unfold S R; ring
  change ((S+J)^2-64*c*(U+2*V))*((S-J)^2-64*c*(U-2*V)) =
    (((a+U)^2-4*(b+a*U+V^2))^2-64*(c*U+b*V^2))^2 -
      2048*(c*V^2)*((a+U)^3-4*(a+U)*(b+a*U+V^2)+8*(c+b*U+a*V^2))
  rw [hT,hZ]
  calc
    _ = (S^2+J^2-64*c*U)^2-(2*S*J-128*c*V)^2 := by ring
    _ = T^2 + 4*J^2*(T+J^2-S^2) + 512*c*V*S*J - 16384*c^2*V^2 := by rw [hP]; ring
    _ = _ := by rw [hP']; unfold J; ring

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section


set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2000 in
def firstA : P5 := (X 0)^2 + (X 1)^2 + (X 2)^2
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2000 in
def firstB : P5 := (X 0)^2*(X 1)^2 + (X 0)^2*(X 2)^2 + (X 1)^2*(X 2)^2
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2000 in
def firstC : P5 := (X 0)^2*(X 1)^2*(X 2)^2

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2000 in
def groupedK (w : P5) : P5 :=
  ((firstA+w^2)^2-4*(firstB+firstA*w^2))^2-64*firstC*w^2

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2000 in
def anchor5 (w : P5) : Fin 4 → P5 :=
  Fin.snoc (fun i : Fin 3 => X i.castSucc.castSucc) w

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2000 in
theorem anchor5_Q (w : P5) : aeval (anchor5 w) (Q 3) = groupedK w := by
  rw [Q_four]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, map_ofNat]
  have h0 : anchor5 w 0 = X 0 := rfl
  have h1 : anchor5 w 1 = X 1 := rfl
  have h2 : anchor5 w 2 = X 2 := rfl
  have h3 : anchor5 w 3 = w := rfl
  rw [h0,h1,h2,h3]
  unfold groupedK firstA firstB firstC
  ring

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2000 in
theorem Q5_group : Q 4 = groupedK (X 4+X 3) * groupedK (X 4-X 3) := by
  have hrow (b : Bool) (s : Fin 3 → Bool) :
      (X (Fin.last 4) + ∑ i : Fin 4, if (Fin.snoc (α := fun _ : Fin 4 => Bool) s b) i then X i.castSucc else -X i.castSucc : P5) =
      aeval (anchor5 (X 4 + if b then X 3 else -X 3))
        (X (Fin.last 3) + ∑ i : Fin 3, if s i then X i.castSucc else -X i.castSucc : PolyB (Fin 4)) := by
    rw [Fin.sum_univ_castSucc]
    have htop : (Fin.last 4 : Fin 5) = 4 := rfl
    have hnext : ((Fin.last 3).castSucc : Fin 5) = 3 := rfl
    have hlast (w : P5) : anchor5 w (Fin.last 3) = w := rfl
    have hkeep (w : P5) (i : Fin 3) : anchor5 w i.castSucc = X i.castSucc.castSucc :=
      Fin.snoc_castSucc _ _ _
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Fin.snoc_castSucc, Fin.snoc_last,
        htop, hnext, map_add, aeval_X, map_sum, apply_ite, map_neg, hlast, hkeep] <;>
      ring
  have hg (b : Bool) :
      (∏ s : Fin 3 → Bool, (X (Fin.last 4) +
        ∑ i : Fin 4, if (Fin.snoc (α := fun _ : Fin 4 => Bool) s b) i then X i.castSucc else -X i.castSucc : P5)) =
      groupedK (X 4 + if b then X 3 else -X 3) := by
    rw [← anchor5_Q, Q, map_prod]
    exact prod_congr rfl (fun s _ => hrow b s)
  rw [Q, prod_bool_fun_succ, hg, hg]
  simp [sub_eq_add_neg]

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2000 in
theorem base5_compact :
    let a := elementary5 0
    let b := elementary5 1
    let c := elementary5 2
    let d := elementary5 3
    let e := elementary5 4
    base5 = ((a^2-4*b)^2-64*d)^2-2048*e*(a^3-4*a*b+8*c) := by
  dsimp only
  unfold base5
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero,
    weightsFive, shapesFive, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num
  simp only [map_ofNat, map_neg, map_one, map_zero,
    show (2 : Fin 4).succ = (3 : Fin 5) by rfl,
    show (2 : Fin 3).succ.succ = (4 : Fin 5) by rfl]
  ring

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 2000 in
theorem Q5_expand : Q 4 = expand 2 base5 := by
  rw [Q5_group, base5_compact]
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat]
  have hmap : (expand 2 : P5 →ₐ[ℚ] P5) = aeval (fun i => X i ^ 2) := by
    apply algHom_ext
    intro i
    simp [expand_X]
  rw [hmap]
  simp only [elementary5_view]
  have hA : (∑ f ∈ (univ : Finset (Fin 5)).powersetCard 1, ∏ i ∈ f, (X i : P5)^2) =
      firstA + ((X 4 : P5)^2 + X 3^2) := by
    have hset : (univ : Finset (Fin 5)).powersetCard 1 = {{0},{1},{2},{3},{4}} := by decide
    rw [hset]
    simp (discharger := decide) only [sum_insert, sum_singleton, prod_singleton]
    unfold firstA
    ring
  have hB : (∑ f ∈ (univ : Finset (Fin 5)).powersetCard 2, ∏ i ∈ f, (X i : P5)^2) =
      firstB + firstA*((X 4 : P5)^2 + X 3^2) + X 4^2*X 3^2 := by
    have hset : (univ : Finset (Fin 5)).powersetCard 2 =
        {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}} := by decide
    rw [hset]
    simp (discharger := decide) only [sum_insert, sum_singleton, prod_insert, prod_singleton]
    unfold firstA firstB
    ring
  have hC : (∑ f ∈ (univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ f, (X i : P5)^2) =
      firstC + firstB*((X 4 : P5)^2+X 3^2) + firstA*(X 4^2*X 3^2) := by
    have hset : (univ : Finset (Fin 5)).powersetCard 3 =
        {{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4}} := by decide
    rw [hset]
    simp (discharger := decide) only [sum_insert, sum_singleton, prod_insert, prod_singleton]
    unfold firstA firstB firstC
    ring
  have hD : (∑ f ∈ (univ : Finset (Fin 5)).powersetCard 4, ∏ i ∈ f, (X i : P5)^2) =
      firstC*((X 4 : P5)^2+X 3^2)+firstB*(X 4^2*X 3^2) := by
    have hset : (univ : Finset (Fin 5)).powersetCard 4 =
        {{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}} := by decide
    rw [hset]
    simp (discharger := decide) only [sum_insert, sum_singleton, prod_insert, prod_singleton]
    unfold firstB firstC
    ring
  have hE : (∑ f ∈ (univ : Finset (Fin 5)).powersetCard 5, ∏ i ∈ f, (X i : P5)^2) =
      firstC*(X 4^2*X 3^2) := by
    have hset : (univ : Finset (Fin 5)).powersetCard 5 =
        {{0,1,2,3,4}} := by decide
    rw [hset]
    simp (discharger := decide) only [sum_singleton, prod_insert, prod_singleton]
    unfold firstC
    ring
  change groupedK (X 4+X 3) * groupedK (X 4-X 3) =
    (((∑ f ∈ (univ : Finset (Fin 5)).powersetCard 1, ∏ i ∈ f, (X i : P5)^2)^2 -
        4*(∑ f ∈ (univ : Finset (Fin 5)).powersetCard 2, ∏ i ∈ f, (X i : P5)^2))^2 -
          64*(∑ f ∈ (univ : Finset (Fin 5)).powersetCard 4, ∏ i ∈ f, (X i : P5)^2))^2 -
      2048*(∑ f ∈ (univ : Finset (Fin 5)).powersetCard 5, ∏ i ∈ f, (X i : P5)^2) *
        ((∑ f ∈ (univ : Finset (Fin 5)).powersetCard 1, ∏ i ∈ f, (X i : P5)^2)^3 -
          4*(∑ f ∈ (univ : Finset (Fin 5)).powersetCard 1, ∏ i ∈ f, (X i : P5)^2) *
             (∑ f ∈ (univ : Finset (Fin 5)).powersetCard 2, ∏ i ∈ f, (X i : P5)^2) +
          8*(∑ f ∈ (univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ f, (X i : P5)^2))
  rw [hA,hB,hC,hD,hE]
  exact base5_ring_identity firstA firstB firstC (X 4) (X 3)

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset
open PowerSeries

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℚ A]

def formalExp (p : PowerSeries A) : PowerSeries A :=
  (PowerSeries.exp A).subst p

theorem subst_at_zero_constant {p : PowerSeries A} (hp : constantCoeff p = 0)
    (f : PowerSeries A) : MvPowerSeries.constantCoeff (f.subst p) = constantCoeff f := by
  rw [PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hp)]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, smul_eq_mul]
  · intro j hj
    change coeff j f • MvPowerSeries.constantCoeff (p^j) = 0
    rw [map_pow, ← PowerSeries.constantCoeff_eq, hp, zero_pow hj, smul_zero]

theorem formalExp_const {p : PowerSeries A} (hp : constantCoeff p = 0) :
    constantCoeff (formalExp p) = 1 := by
  unfold formalExp
  change MvPowerSeries.constantCoeff (subst p (exp A)) = 1
  rw [subst_at_zero_constant hp, constantCoeff_exp]

theorem formalExp_deriv {p : PowerSeries A} (hp : constantCoeff p = 0) :
    derivative A (formalExp p) = formalExp p * derivative A p := by
  unfold formalExp
  rw [derivative_subst (HasSubst.of_constantCoeff_zero hp), derivative_exp]

theorem coeff_of_same_ode {f g a : PowerSeries A}
    (hf : derivative A f = f * a) (hg : derivative A g = g * a)
    (hc : constantCoeff f = constantCoeff g) :
    f = g := by
  have ht : IsAddTorsionFree A := IsAddTorsionFree.of_module_rat A
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using hc
    | succ n =>
      have he : coeff n (f*a) = coeff n (g*a) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply sum_congr rfl
        intro t ht
        have h : t.1 + t.2 = n := by simpa using ht
        have hlt : t.1 < n+1 := by omega
        rw [ih t.1 hlt]
      rw [← hf, ← hg, coeff_derivative, coeff_derivative] at he
      have hunit : IsUnit (n+1 : A) := by
        convert (isUnit_iff_ne_zero.mpr (by positivity : (n : ℚ)+1 ≠ 0)).map
          (algebraMap ℚ A) using 1 <;> push_cast <;> rfl
      exact hunit.mul_right_cancel (by simpa only [Nat.cast_succ] using he)

theorem formalExp_add {p q : PowerSeries A} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) : formalExp (p+q) = formalExp p * formalExp q := by
  have hpq : constantCoeff (p+q) = 0 := by simp [hp, hq]
  apply coeff_of_same_ode (a := derivative A (p+q))
  · exact formalExp_deriv hpq
  · rw [Derivation.leibniz, formalExp_deriv hp, formalExp_deriv hq, map_add]
    simp only [smul_eq_mul]
    ring
  · rw [formalExp_const hpq, map_mul, formalExp_const hp, formalExp_const hq, mul_one]

theorem formalExp_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries A)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 0) :
    formalExp (∑ i ∈ s, f i) = ∏ i ∈ s, formalExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty, formalExp, subst_zero_eq_C_constantCoeff, constantCoeff_exp, map_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, formalExp_add (hf i (mem_insert_self _ _)),
        ih (fun j hj => hf j (mem_insert_of_mem hj))]
    exact (map_sum constantCoeff _ _).trans (sum_eq_zero (fun j hj => hf j (mem_insert_of_mem hj)))

theorem log_deriv_mul_one_add_X :
    derivative A (PowerSeries.log A) * (1 + PowerSeries.X) = 1 := by
  rw [PowerSeries.deriv_log, mul_add, mul_one]
  ext n
  let g : PowerSeries A := PowerSeries.mk (fun i => algebraMap ℚ A ((-1 : ℚ)^i))
  change coeff n (g + g*X) = coeff n 1
  by_cases hn : n = 0
  · subst n
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [map_add, map_mul, constantCoeff_X, mul_zero, add_zero, map_one]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [g]
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hX : coeff (n+1) (g * X) = coeff n g := by
      simpa using PowerSeries.coeff_mul_X_pow g 1 n
    rw [map_add, hX]
    change coeff (n+1) g + coeff n g = _
    simp only [g, coeff_mk, pow_succ, map_mul, map_neg, map_one]
    rw [mul_neg_one, neg_add_cancel]
    simp

theorem formalExp_log : formalExp (PowerSeries.log A) = 1 + PowerSeries.X := by
  apply coeff_of_same_ode (a := derivative A (PowerSeries.log A))
  · exact formalExp_deriv PowerSeries.constantCoeff_log
  · rw [map_add, derivative_one, derivative_X, zero_add, mul_comm, log_deriv_mul_one_add_X]
  · rw [formalExp_const PowerSeries.constantCoeff_log, map_add, map_one, constantCoeff_X, add_zero]

theorem formalExp_log_subst {p : PowerSeries A} (hp : constantCoeff p = 0) :
    formalExp ((PowerSeries.log A).subst p) = 1 + p := by
  have hs := HasSubst.of_constantCoeff_zero hp
  unfold formalExp
  rw [← subst_comp_subst_apply HasSubst.log hs]
  change (formalExp (PowerSeries.log A)).subst p = 1+p
  rw [formalExp_log, subst_add hs, subst_X hs]
  rw [← coe_substAlgHom hs (R := A), map_one]

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section

def signQ (b : Bool) : ℚ := if b then 1 else -1

def signedLinear (d : ℕ) (s : Fin d → Bool) : MvPolynomial (Fin d) ℚ :=
  ∑ i, signQ (s i) • X i

theorem coeff_power_sum_signs (d j : ℕ) (e : Fin d →₀ ℕ) :
    (∑ s : Fin d → Bool, signedLinear d s ^ j).coeff e =
      if e.degree = j ∧ ∀ i, Even (e i) then
        (2 : ℚ)^d * (j.factorial : ℚ) / ∏ i, ((e i).factorial : ℚ)
      else 0 := by
  classical
  unfold signedLinear
  rw [coeff_sum]
  simp only [coeff_linearCombination_X_pow_of_fintype, show e.sum (fun _ m => m) = e.degree by rfl]
  by_cases he : e.degree = j
  · simp only [he, true_and, ↓reduceIte]
    simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [← mul_sum, ← Fintype.prod_sum (fun (i : Fin d) (b : Bool) => signQ b ^ e i)]
    have hbit (i : Fin d) :
        (∑ z : Bool, signQ z ^ e i) = if Even (e i) then 2 else 0 := by
      rw [Fintype.sum_bool]
      simp only [signQ, Bool.false_eq_true, ↓reduceIte, one_pow]
      split_ifs with hh
      · rw [hh.neg_one_pow]
        norm_num
      · have hodd : Odd (e i) := Nat.not_even_iff_odd.mp hh
        rw [hodd.neg_one_pow]
        norm_num
    simp_rw [hbit]
    by_cases h : ∀ i, Even (e i)
    · rw [if_pos h]
      simp only [h, ↓reduceIte, prod_const, card_univ, Fintype.card_fin]
      have hn := Nat.multinomial_spec (univ : Finset (Fin d)) e
      rw [← Finsupp.degree_eq_sum, he] at hn
      rw [eq_div_iff (prod_ne_zero_iff.mpr (fun i _ => by positivity)),
        Finsupp.multinomial_eq_of_support_subset (subset_univ e.support)]
      have hq : (∏ x, ((e x).factorial : ℚ)) * (Nat.multinomial univ e : ℚ) =
          (j.factorial : ℚ) := by exact_mod_cast hn
      rw [mul_comm (2 ^ d : ℚ), mul_assoc, ← hq]
      ring
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero, if_neg (fun hh => hi (hh i))]
  · simp [he]

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset
open OMA.S_mo_413703_c3

noncomputable section

abbrev PS (d : ℕ) := PowerSeries (MvPolynomial (Fin d) ℚ)

def PScoeff {d : ℕ} (f : PS d) (n : ℕ) (e : Fin d →₀ ℕ) : ℚ :=
  (PowerSeries.coeff n f).coeff e

def CropEq {d : ℕ} (p : Fin d →₀ ℕ) (f g : PS d) : Prop :=
  ∀ n e, e ≤ p → PScoeff f n e = PScoeff g n e

theorem crop_mul {d : ℕ} {p : Fin d →₀ ℕ} {f g u v : PS d}
    (hf : CropEq p f g) (hu : CropEq p u v) : CropEq p (f*u) (g*v) := by
  intro n e he
  unfold PScoeff
  simp only [PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
  apply sum_congr rfl
  intro t ht
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply sum_congr rfl
  intro b hb
  have hs : b.1+b.2 = e := by simpa using hb
  have hl : b.1 ≤ e := hs ▸ le_self_add
  have hr : b.2 ≤ e := hs ▸ le_add_self
  rw [show (PowerSeries.coeff t.1 f).coeff b.1 = _ from hf t.1 b.1 (hl.trans he),
      show (PowerSeries.coeff t.2 u).coeff b.2 = _ from hu t.2 b.2 (hr.trans he)]
  rfl

theorem crop_pow {d : ℕ} {p : Fin d →₀ ℕ} {f g : PS d}
    (h : CropEq p f g) (k : ℕ) : CropEq p (f^k) (g^k) := by
  induction k with
  | zero => simp [CropEq]
  | succ k ih => simpa only [pow_succ] using crop_mul ih h

theorem crop_exp {d : ℕ} {p : Fin d →₀ ℕ} {f g : PS d}
    (h : CropEq p f g) (hf : PowerSeries.constantCoeff f = 0)
    (hg : PowerSeries.constantCoeff g = 0) : CropEq p (formalExp f) (formalExp g) := by
  intro n e he
  unfold PScoeff formalExp
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero hf),
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero hg)]
  have hbound (b : PS d) (hb : PowerSeries.constantCoeff b = 0) :
      Function.support (fun j : ℕ => PowerSeries.coeff j (PowerSeries.exp (MvPolynomial (Fin d) ℚ))
          • PowerSeries.coeff n (b ^ j)) ⊆ ↑(range (n+1)) := by
    intro j hj
    apply mem_range.mpr
    by_contra hnj
    apply hj
    have hz : PowerSeries.coeff n (b ^ j) = 0 := by
      apply PowerSeries.coeff_of_lt_order
      have hjn : (n : ENat) < (j : ENat) := by exact_mod_cast (show n < j by omega)
      exact hjn.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero j hb)
    change _ • PowerSeries.coeff n (b ^ j) = 0
    rw [hz, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ (hbound f hf), finsum_eq_sum_of_support_subset _ (hbound g hg)]
  simp only [MvPolynomial.coeff_sum, PowerSeries.coeff_exp, MvPolynomial.algebraMap_eq,
    smul_eq_mul, MvPolynomial.coeff_C_mul]
  apply sum_congr rfl
  intro j _
  congr 1
  exact crop_pow h j n e he

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset
open OMA.S_mo_413703_c3
open scoped PowerSeries

noncomputable section

abbrev PolyG (d : ℕ) := MvPolynomial (Fin d) ℚ

def logSum (d : ℕ) : PS d :=
  ∑ s : Fin d → Bool, PowerSeries.rescale (signedLinear d s) (PowerSeries.log (PolyG d))

def logWeight (d : ℕ) (p : Fin d → ℕ) : ℚ :=
  -(2 : ℚ)^d * ((2 * degree p - 1).factorial : ℚ) / (∏ i, ((2 * p i).factorial : ℚ))

def PSmono {d : ℕ} (n : ℕ) (e : Fin d →₀ ℕ) (q : ℚ) : PS d :=
  PowerSeries.C (MvPolynomial.monomial e q) * PowerSeries.X^n

theorem PSmono_coeff {d : ℕ} (n k : ℕ) (e b : Fin d →₀ ℕ) (q : ℚ) :
    PScoeff (PSmono n e q) k b = if k = n ∧ b = e then q else 0 := by
  simp only [PScoeff, PSmono, PowerSeries.coeff_C_mul_X_pow]
  by_cases h : k = n
  · simp [h, MvPolynomial.coeff_monomial, eq_comm]
  · simp [h]

theorem PSmono_mul {d : ℕ} (n k : ℕ) (e b : Fin d →₀ ℕ) (q r : ℚ) :
    PSmono n e q * PSmono k b r = PSmono (n+k) (e+b) (q*r) := by
  unfold PSmono
  rw [mul_mul_mul_comm, ← map_mul, MvPolynomial.monomial_mul, ← pow_add]

theorem PSmono_pow {d : ℕ} (n : ℕ) (e : Fin d →₀ ℕ) (q : ℚ) (r : ℕ) :
    PSmono n e q ^ r = PSmono (r*n) (r • e) (q^r) := by
  unfold PSmono
  rw [mul_pow, ← map_pow, MvPolynomial.monomial_pow, ← pow_mul, Nat.mul_comm n r]

def logGrid {d : ℕ} (p : Fin d → ℕ) : PS d :=
  ∑ a : ↥(evenVectors p), PSmono (2 * degree a.val) (twice a.val) (logWeight d a.val)

theorem logSum_coeff {d : ℕ} (e : Fin d →₀ ℕ) (n : ℕ) :
    PScoeff (logSum d) n e =
      if n ≠ 0 ∧ e.degree = n ∧ ∀ i, Even (e i) then
        -(2 : ℚ)^d * ((n-1).factorial : ℚ) / ∏ i, ((e i).factorial : ℚ)
      else 0 := by
  unfold logSum PScoeff
  simp only [map_sum, PowerSeries.coeff_rescale, PowerSeries.coeff_log]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, ne_eq, not_false_eq_true, true_and, MvPolynomial.algebraMap_eq]
    simp_rw [mul_comm (_ ^ n), ← mul_sum, MvPolynomial.coeff_C_mul]
    rw [coeff_power_sum_signs]
    split_ifs with he
    · have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn
      have heven : Even n := by
        rw [← he.1, Finsupp.degree_eq_sum]
        exact Finset.even_sum _ (fun i _ => he.2 i)
      have hh : (-1 : ℚ)^(n+1) = -1 := by rw [pow_succ, heven.neg_one_pow, one_mul]
      rw [hh, show n = (n-1)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
      simp only [Nat.add_sub_cancel]
      field_simp
    · ring

theorem twice_apply {d : ℕ} (p : Fin d → ℕ) (i : Fin d) : twice p i = 2*p i := rfl

theorem degree_twice {d : ℕ} (p : Fin d → ℕ) :
    (twice p).degree = 2*degree p := by
  rw [Finsupp.degree_eq_sum, degree, mul_sum]
  rfl

theorem twice_injective {d : ℕ} : Function.Injective (twice (n := d)) := by
  intro p q h
  funext i
  have hh := congrArg (fun e : Fin d →₀ ℕ => e i) h
  simp only [twice_apply] at hh
  omega

theorem log_crop {d : ℕ} (p : Fin d → ℕ) : CropEq (twice p) (logSum d) (logGrid p) := by
  classical
  intro n e he
  rw [logSum_coeff]
  unfold logGrid PScoeff
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [show ∀ a : ↥(evenVectors p), (PowerSeries.coeff n
      (PSmono (2*degree a.val) (twice a.val) (logWeight d a.val))).coeff e =
      if n = 2*degree a.val ∧ e = twice a.val then logWeight d a.val else 0 from
      fun a => PSmono_coeff _ _ _ _ _]
  split_ifs with h
  · let a : Fin d → ℕ := fun i => e i / 2
    have htw : twice a = e := by
      ext i
      obtain ⟨z,hz⟩ := h.2.2 i
      simp only [twice_apply, a]
      omega
    have ha : a ∈ evenVectors p := by
      simp only [evenVectors, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
      refine ⟨fun i => ?_, ?_⟩
      · have hh := he i
        rw [← htw, twice_apply, twice_apply] at hh
        omega
      · intro hz
        have : e.degree = 0 := by rw [← htw, degree_twice, hz]; simp [degree]
        omega
    have hd : n = 2*degree a := by rw [← h.2.1, ← htw, degree_twice]
    rw [sum_eq_single (⟨a, ha⟩ : ↥(evenVectors p))]
    · rw [if_pos ⟨hd, htw.symm⟩]
      rw [← htw, hd]
      simp only [twice_apply, logWeight]
    · intro b _ hb
      rw [if_neg]
      exact fun hh => hb (Subtype.ext (twice_injective (hh.2.symm.trans htw.symm)))
    · simp
  · symm
    apply sum_eq_zero
    intro a _
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    apply h
    refine ⟨?_, degree_twice _, fun i => ⟨a.val i, by simp [twice_apply]; omega⟩⟩
    have ha : a.val ≠ 0 := (mem_filter.mp a.prop).2
    intro hz
    apply ha
    funext i
    have hdeg : degree a.val = 0 := by omega
    have hle : a.val i ≤ degree a.val :=
      single_le_sum (fun j _ => Nat.zero_le (a.val j)) (mem_univ i)
    exact Nat.eq_zero_of_le_zero (hdeg ▸ hle)

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset
open OMA.S_mo_413703_c3
open scoped PowerSeries

noncomputable section

theorem PSmono_const {d : ℕ} (n : ℕ) (hn : n ≠ 0) (e : Fin d →₀ ℕ) (q : ℚ) :
    PowerSeries.constantCoeff (PSmono n e q) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PSmono, PowerSeries.coeff_C_mul_X_pow, Ne.symm hn]

theorem PSmono_prod {d : ℕ} {α : Type*} (s : Finset α) (n : α → ℕ)
    (e : α → Fin d →₀ ℕ) (q : α → ℚ) :
    (∏ j ∈ s, PSmono (n j) (e j) (q j)) =
      PSmono (∑ j ∈ s, n j) (∑ j ∈ s, e j) (∏ j ∈ s, q j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PSmono]
  | @insert i u hi ih => simp only [prod_insert hi, sum_insert hi, ih, PSmono_mul]

theorem logWeight_exp_coeff {d : ℕ} (a : Fin d → ℕ) (hdeg : degree a ≠ 0)
    (n : ℕ) :
    PowerSeries.coeff n (formalExp (PSmono (2*degree a) (twice a) (logWeight d a))) =
    if 2*degree a ∣ n then
      MvPolynomial.monomial ((n/(2*degree a)) • twice a)
        (logWeight d a ^ (n/(2*degree a)) / (n/(2*degree a)).factorial)
    else 0 := by
  let N := 2*degree a
  let q := logWeight d a
  have hN : N ≠ 0 := by dsimp [N]; omega
  change PowerSeries.coeff n (formalExp (PSmono N (twice a) q)) = _
  unfold formalExp
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero
    (PSmono_const _ hN _ _))]
  simp_rw [PSmono_pow, PSmono, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_exp,
    MvPolynomial.algebraMap_eq]
  split_ifs with h
  · rw [finsum_eq_single _ (n/N)]
    · rw [Nat.div_mul_cancel h, if_pos rfl, smul_eq_mul, MvPolynomial.C_mul_monomial]
      dsimp [q, N]
      ring
    · intro j hj
      rw [if_neg, smul_zero]
      intro he
      apply hj
      rw [he, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hN)]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro j
    rw [if_neg, smul_zero]
    exact fun he => h (he ▸ dvd_mul_left _ _)

theorem crop_prod {d : ℕ} {p : Fin d →₀ ℕ} {α : Type*} (s : Finset α) (f g : α → PS d)
    (h : ∀ i ∈ s, CropEq p (f i) (g i)) :
    CropEq p (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CropEq]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact crop_mul (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem degree_pos_of_ne_zero {d : ℕ} {a : Fin d → ℕ} (h : a ≠ 0) : 0 < degree a := by
  by_contra! hh
  apply h
  funext i
  have hi : a i ≤ degree a := single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)
  simpa using hi.trans hh

theorem formalExp_grid_factor {d : ℕ} (a p : Fin d → ℕ) (ha : a ≠ 0) :
    CropEq (twice p)
      (formalExp (PSmono (2*degree a) (twice a) (logWeight d a)))
      (∑ j ∈ range (degree p + 1),
        PSmono (j*(2*degree a)) (j • twice a) (logWeight d a ^ j / j.factorial)) := by
  have hd : 0 < degree a := degree_pos_of_ne_zero ha
  intro n e he
  unfold PScoeff
  rw [logWeight_exp_coeff a hd.ne', map_sum, MvPolynomial.coeff_sum]
  simp_rw [show ∀ j, (PowerSeries.coeff n
      (PSmono (j*(2*degree a)) (j • twice a) (logWeight d a ^ j / j.factorial))).coeff e =
        if n = j*(2*degree a) ∧ e = j • twice a then logWeight d a ^ j / j.factorial else 0
      from fun _ => PSmono_coeff _ _ _ _ _]
  by_cases hn : 2*degree a ∣ n
  · rw [if_pos hn, MvPolynomial.coeff_monomial]
    let j := n/(2*degree a)
    have hj : n = j*(2*degree a) := (Nat.div_mul_cancel hn).symm
    by_cases hj' : j ≤ degree p
    · rw [sum_eq_single j]
      · simp only [hj, true_and, Nat.mul_div_cancel _ (show 0 < 2*degree a by omega)]
        by_cases hh : j • twice a = e
        · simp [hh]
        · simp [hh, Ne.symm hh]
      · intro u hu hne
        rw [if_neg]
        exact fun hh => hne (Nat.eq_of_mul_eq_mul_right (by omega) (hh.1.symm.trans hj))
      · intro hh
        exact (hh (mem_range.mpr (by omega))).elim
    · rw [if_neg]
      · symm
        apply sum_eq_zero
        intro u hu
        rw [if_neg]
        intro hh
        have heq : u = j := Nat.eq_of_mul_eq_mul_right (by omega) (hh.1.symm.trans hj)
        exact hj' (heq ▸ Nat.lt_succ_iff.mp (mem_range.mp hu))
      · intro heq
        change j • twice a = e at heq
        have hle := Finsupp.degree_mono he
        rw [← heq, map_nsmul, degree_twice, degree_twice, nsmul_eq_mul] at hle
        have hbound : j * 2 ≤ j * (2 * degree a) :=
          Nat.mul_le_mul_left j (by omega)
        change j*(2*degree a) ≤ 2*degree p at hle
        have hh := le_trans hbound hle
        exact hj' (by omega)
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    intro j hj
    rw [if_neg]
    exact fun hh => hn (hh.1 ▸ dvd_mul_left _ _)

theorem logGrid_exp_coeff {d : ℕ} (p : Fin d → ℕ) :
    PScoeff (formalExp (logGrid p)) (2*degree p) (twice p) = momentFormula d p := by
  classical
  let A := ↥(evenVectors p)
  let f (a : A) := PSmono (2*degree a.val) (twice a.val) (logWeight d a.val)
  let g (a : A) := ∑ j ∈ range (degree p + 1),
    PSmono (j*(2*degree a.val)) (j • twice a.val) (logWeight d a.val ^ j / j.factorial)
  have ha (a : A) : a.val ≠ 0 := (mem_filter.mp a.prop).2
  have hc (a : A) : PowerSeries.constantCoeff (f a) = 0 := by
    apply PSmono_const
    have := degree_pos_of_ne_zero (ha a)
    omega
  rw [show logGrid p = ∑ a : A, f a from rfl, formalExp_sum _ f (fun i _ => hc i)]
  rw [crop_prod univ (fun a : A => formalExp (f a)) g
    (fun a _ => formalExp_grid_factor a.val p (ha a)) _ _ le_rfl]
  unfold g
  rw [Finset.prod_univ_sum]
  simp_rw [PSmono_prod]
  unfold PScoeff
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [show ∀ m : A → ℕ, (PowerSeries.coeff (2*degree p)
    (PSmono (∑ a, m a * (2 * degree a.val)) (∑ a, m a • twice a.val)
      (∏ a, logWeight d a.val ^ m a / (m a).factorial))).coeff (twice p) =
      if 2*degree p = (∑ a, m a * (2 * degree a.val)) ∧
        twice p = (∑ a, m a • twice a.val)
      then (∏ a, logWeight d a.val ^ m a / (m a).factorial) else 0 from
      fun _ => PSmono_coeff _ _ _ _ _]
  rw [← sum_filter]
  unfold momentFormula
  change _ = ∑ m ∈ Fintype.piFinset (fun _ : A => range (degree p + 1)) with
    (∀ i, (∑ a, m a * a.val i) = p i), ∏ a, logWeight d a.val ^ m a / (m a).factorial
  apply sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [mem_filter, and_congr_right_iff]
  intro hm
  have heq : twice p = (∑ a : A, m a • twice a.val) ↔
      ∀ i, (∑ a : A, m a * a.val i) = p i := by
    simp only [Finsupp.ext_iff, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      nsmul_eq_mul, twice_apply, Nat.cast_id]
    simp_rw [mul_left_comm _ 2, ← mul_sum]
    exact forall_congr' (fun i => by omega)
  constructor
  · exact fun h => heq.mp h.2
  · intro h
    have hb := heq.mpr h
    refine ⟨?_,hb⟩
    have hd := congrArg Finsupp.degree hb
    simp only [map_sum, map_nsmul, nsmul_eq_mul, degree_twice] at hd
    exact hd

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section


set_option maxHeartbeats 1800000 in
def tagX (d : ℕ) : Fin (d+1) → PS d :=
  Fin.snoc (fun i : Fin d => PSmono 1 (Finsupp.single i 1) 1) 1

set_option maxHeartbeats 1800000 in
def prefixExp {d : ℕ} (e : Fin (d+1) →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin d => e i.castSucc)

set_option maxHeartbeats 1800000 in
theorem tag_monomial (d : ℕ) (e : Fin (d+1) →₀ ℕ) (q : ℚ) :
    aeval (tagX d) (monomial e q) =
      PSmono (prefixExp e).degree (prefixExp e) q := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
  simp only [tagX, Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
  simp_rw [PSmono_pow, mul_one, one_pow]
  rw [PSmono_prod]
  have he : (∑ i : Fin d, e i.castSucc • Finsupp.single i 1) = prefixExp e := by
    ext i
    rw [Finsupp.finsetSum_apply, sum_eq_single i]
    · simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.single_eq_same, mul_one,
        prefixExp, Finsupp.equivFunOnFinite_symm_apply_apply, Nat.cast_id]
    · intro j _ hj
      simp only [Finsupp.smul_apply, Finsupp.single_eq_of_ne hj.symm, smul_zero]
    · intro hh
      exact False.elim (hh (mem_univ _))
  rw [he, Finsupp.degree_eq_sum]
  have hh : (algebraMap ℚ (PS d)) q = PSmono 0 0 q := by
    rw [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
    rw [PSmono, pow_zero, mul_one]
    rfl
  rw [hh, PSmono_mul]
  simp [prefixExp]

set_option maxHeartbeats 1800000 in
theorem Q_hom (d : ℕ) : (Q d).IsHomogeneous (2^d) := by
  unfold Q
  have hh (s : Fin d → Bool) :
      (X (Fin.last d) + ∑ i : Fin d, if s i then X i.castSucc else -X i.castSucc :
        MvPolynomial (Fin (d+1)) ℚ).IsHomogeneous 1 := by
    apply (isHomogeneous_X ℚ _).add
    apply IsHomogeneous.sum
    intro i _
    split_ifs
    · exact isHomogeneous_X ℚ _
    · exact (isHomogeneous_X ℚ _).neg
  have hw := IsHomogeneous.prod (univ : Finset (Fin d → Bool)) _ (fun _ => 1) (fun s _ => hh s)
  simpa using hw

set_option maxHeartbeats 1800000 in
theorem tag_coeff (d : ℕ) (hd : 2 ≤ d) (p : Fin (d+1) → ℕ)
    (hp : degree p = 2^(d-1)) :
    PScoeff (aeval (tagX d) (Q d)) (2*degree (fun i => p i.castSucc))
      (twice (fun i => p i.castSucc)) = coeff p := by
  classical
  have hdeg : (twice p).degree = 2^d := by
    rw [degree_twice, hp, ← pow_succ']
    congr 1
    omega
  unfold OMA.S_mo_413703_c3.coeff
  have hsum := congrArg (aeval (tagX d)) (Q d).as_sum
  rw [hsum]
  unfold PScoeff
  simp only [map_sum, tag_monomial, coeff_sum]
  simp_rw [show ∀ e : Fin (d+1) →₀ ℕ, (PowerSeries.coeff (2*degree (fun i => p i.castSucc))
      (PSmono (prefixExp e).degree (prefixExp e) ((Q d).coeff e))).coeff
      (twice (fun i => p i.castSucc)) = _ from
    fun e => PSmono_coeff _ _ _ _ _]
  rw [sum_eq_single (twice p)]
  · have he : prefixExp (twice p) = twice (fun i => p i.castSucc) := rfl
    rw [he, degree_twice, if_pos ⟨rfl,rfl⟩]
  · intro e he hne
    rw [if_neg]
    rintro ⟨hn,hprefix⟩
    have h₁ := (Q_hom d).degree_eq_sum_deg_support he
    have h₂ : e.degree = 2^d := h₁.symm
    apply hne
    have hcast (i : Fin d) : e i.castSucc = twice p i.castSucc := by
      exact congrArg (fun a : Fin d →₀ ℕ => a i) hprefix.symm
    ext i
    obtain ⟨j,rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · exact hcast j
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc, sum_congr rfl (fun i _ => hcast i)] at h₂
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc] at hdeg
      omega
  · intro h
    rw [notMem_support_iff.mp h]
    simp

set_option maxHeartbeats 1800000 in
theorem logSum_eq_tag (d : ℕ) :
    formalExp (logSum d) = aeval (tagX d) (Q d) := by
  classical
  have hz (s : Fin d → Bool) :
      PowerSeries.constantCoeff (signedLinear d s • PowerSeries.X : PS d) = 0 := by simp
  have hc (s : Fin d → Bool) :
      PowerSeries.constantCoeff (PowerSeries.rescale (signedLinear d s) (PowerSeries.log (PolyG d))) = 0 := by
    rw [PowerSeries.rescale_eq_subst]
    change MvPowerSeries.constantCoeff _ = 0
    rw [subst_at_zero_constant (hz s), PowerSeries.constantCoeff_log]
  unfold logSum Q
  rw [formalExp_sum _ _ (fun s _ => hc s), map_prod]
  apply prod_congr rfl
  intro s _
  rw [PowerSeries.rescale_eq_subst, formalExp_log_subst (hz s), map_add, map_sum]
  simp only [apply_ite, map_neg, aeval_X, tagX, Fin.snoc_last, Fin.snoc_castSucc]
  congr 1
  unfold signedLinear
  rw [Finset.sum_smul]
  apply sum_congr rfl
  intro i _
  cases hb : s i <;>
    simp [hb, signQ, PSmono, PowerSeries.smul_eq_C_mul, map_neg, smul_eq_mul, MvPolynomial.X]

set_option maxHeartbeats 1800000 in
theorem general_formula (d : ℕ) (hd : 2 ≤ d) (p : Fin (d+1) → ℕ)
    (hp : degree p = 2^(d-1)) : coeff p = momentFormula d (fun i => p i.castSucc) := by
  let a : Fin d → ℕ := fun i => p i.castSucc
  have hlog : PowerSeries.constantCoeff (logSum d) = 0 := by
    unfold logSum
    rw [map_sum]
    apply sum_eq_zero
    intro s _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_log, mul_zero]
  have hgrid : PowerSeries.constantCoeff (logGrid a) = 0 := by
    unfold logGrid
    rw [map_sum]
    apply sum_eq_zero
    intro t _
    have h := degree_pos_of_ne_zero ((mem_filter.mp t.prop).2)
    exact PSmono_const _ (by omega) _ _
  rw [← tag_coeff d hd p hp, ← logSum_eq_tag,
    crop_exp (log_crop a) hlog hgrid _ _ le_rfl, logGrid_exp_coeff]

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section

abbrev PolyR (ι : Type*) := MvPolynomial ι ℚ

theorem kill_last (d : ℕ) (h : 1 ≤ d) :
    (Q (d+1)).killCompl (Fin.castSucc_injective (d+1)) = Q d ^ 2 := by
  classical
  let A : PolyR (Fin (d+2)) →ₐ[ℚ] PolyR (Fin (d+1)) :=
    killCompl (Fin.castSucc_injective (d+1))
  have hX (i : Fin (d+1)) : A (X i.castSucc) = X i := by
    simpa [A] using killCompl_rename_app (R := ℚ) (Fin.castSucc_injective (d+1)) (X i)
  have hlast : A (X (Fin.last (d+1))) = 0 := by
    have hr : Fin.last (d+1) ∉ Set.range (Fin.castSucc : Fin (d+1) → Fin (d+2)) :=
      fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi
    simp [A, killCompl, hr]
  unfold Q
  change A (∏ s : Fin (d+1) → Bool, (X (Fin.last (d+1)) +
    ∑ i : Fin (d+1), if s i then X i.castSucc else -X i.castSucc)) = _
  rw [map_prod]
  simp only [map_add, map_sum, hlast, zero_add, apply_ite A, map_neg, hX]
  rw [← (Fin.snocEquiv (fun _ : Fin (d+1) => Bool)).prod_comp]
  rw [Fintype.prod_prod_type]
  have he (b : Bool) (s : Fin d → Bool) :
      (Fin.snocEquiv (fun _ : Fin (d+1) => Bool)) (b,s) = Fin.snoc s b := rfl
  simp only [he, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Fintype.prod_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, if_true]
  let L (s : Fin d → Bool) : PolyR (Fin (d+1)) :=
    X (Fin.last d) + ∑ i : Fin d, if s i then X i.castSucc else -X i.castSucc
  let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
    Equiv.piCongrRight (fun _ => Equiv.swap false true)
  have hs (s : Fin d → Bool) :
      (∑ i : Fin d, if s i then X (R := ℚ) i.castSucc else -X i.castSucc) - X (Fin.last d) =
        -L (e s) := by
    simp only [L, e, Equiv.piCongrRight_apply, neg_add, ← sum_neg_distrib]
    rw [sub_eq_add_neg, add_comm _ (-(X (Fin.last d) : PolyR (Fin (d+1))))]
    congr 1
    apply sum_congr rfl
    intro i _
    cases hb : s i <;> simp [hb]
  simp_rw [← sub_eq_add_neg, hs, add_comm _ (X (Fin.last d))]
  rw [Finset.prod_neg, e.prod_comp]
  have heven : Even (Fintype.card (Fin d → Bool)) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    refine ⟨2^t, ?_⟩
    rw [pow_succ]
    omega
  rw [card_univ, heven.neg_one_pow, one_mul]
  exact (pow_two _).symm

theorem killCompl_comp_general {α β γ : Type*} {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (killCompl (R := ℚ) hf).comp (killCompl hg) = killCompl (hg.comp hf) := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply]
  by_cases hi : i ∈ Set.range (g ∘ f)
  · obtain ⟨j, rfl⟩ := hi
    change killCompl hf (killCompl hg (X (g (f j)))) = _
    rw [show (X (g (f j)) : PolyR γ) = rename (R := ℚ) g (rename f (X j)) by simp,
      killCompl_rename_app, killCompl_rename_app]
    simpa using (killCompl_rename_app (R := ℚ) (hg.comp hf) (X j)).symm
  · have hzero : killCompl (R := ℚ) (hg.comp hf) (X i) = 0 := by
      simp only [killCompl, aeval_X, dif_neg hi]
    rw [hzero]
    by_cases hj : i ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hj
      rw [show (X (g j) : PolyR γ) = rename g (X j) by simp, killCompl_rename_app]
      have hf' : j ∉ Set.range f := fun ⟨k,hk⟩ => hi ⟨k, congrArg g hk⟩
      simp only [killCompl, aeval_X, dif_neg hf']
    · rw [show killCompl (R := ℚ) hg (X i) = 0 by simp only [killCompl, aeval_X, dif_neg hj], map_zero]

theorem kill_to_prefix (d k : ℕ) (hk : 1 ≤ k) (h : k ≤ d) :
    (Q d).killCompl (Fin.castLE_injective (Nat.succ_le_succ h)) = Q k ^ (2^(d-k)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd : k ≤ d
    · have hh : 1 ≤ d := hk.trans hd
      have he : ((Fin.castSucc : Fin (d+1) → Fin (d+2)) ∘
          Fin.castLE (Nat.succ_le_succ hd)) = Fin.castLE (Nat.succ_le_succ h) := rfl
      change (Q (d+1)).killCompl ((Fin.castSucc_injective (d+1)).comp (Fin.castLE_injective (Nat.succ_le_succ hd))) = _
      have hcomp := killCompl_comp_general (Fin.castLE_injective (Nat.succ_le_succ hd))
        (Fin.castSucc_injective (d+1))
      simp only [← hcomp, AlgHom.comp_apply, kill_last d hh, map_pow, ih hd]
      rw [← pow_mul, show d+1-k = (d-k)+1 by omega, pow_succ]
    · have he : k = d + 1 := by omega
      subst k
      simp only [Nat.sub_self, pow_zero, pow_one]
      ext e
      rw [coeff_killCompl]
      congr 1
      exact Finsupp.mapDomain_id

theorem outside_prefix_zero {d k : ℕ} (p : Fin d → ℕ) (hp : Antitone p)
    (hl : length p ≤ k) (i : Fin d) (hi : k ≤ i.val) : p i = 0 := by
  classical
  by_contra hne
  have hsub : (univ : Finset (Fin (i.val+1))).image (Fin.castLE (Nat.succ_le_of_lt i.isLt)) ⊆
      univ.filter (fun j : Fin d => p j ≠ 0) := by
    intro j hj
    obtain ⟨u, _, rfl⟩ := mem_image.mp hj
    have hu : Fin.castLE (Nat.succ_le_of_lt i.isLt) u ≤ i := by
      change u.val ≤ i.val
      omega
    have := hp hu
    simp
    omega
  have H := card_le_card hsub
  rw [card_image_of_injective _ (Fin.castLE_injective _), card_univ, Fintype.card_fin] at H
  change i.val + 1 ≤ length p at H
  omega

theorem coeff_prefix {d k : ℕ} (p : Fin (d+1) → ℕ) (hs : Antitone p)
    (hlen : length p ≤ k+1) (hk : 1 ≤ k) (hd : k ≤ d) :
    coeff p =
      (Q k ^ (2^(d-k))).coeff (twice (fun i => p (Fin.castLE (Nat.succ_le_succ hd) i))) := by
  unfold OMA.S_mo_413703_c3.coeff
  rw [← kill_to_prefix d k hk hd, coeff_killCompl]
  congr 1
  apply Finsupp.ext
  intro i
  by_cases hi : i.val < k+1
  · let j : Fin (k+1) := ⟨i.val, hi⟩
    have he : i = Fin.castLE (Nat.succ_le_succ hd) j := by rfl
    rw [he, Finsupp.mapDomain_apply (Fin.castLE_injective _)]
    rfl
  · have hp := outside_prefix_zero p hs hlen i (by omega)
    have he : i ∉ Set.range (Fin.castLE (Nat.succ_le_succ hd)) := by
      intro hf
      rcases hf with ⟨j,hj⟩
      exact hi (hj ▸ j.isLt)
    rw [Finsupp.mapDomain_notin_range _ _ he]
    simp [twice, hp]


theorem length_bound {n : ℕ} (p : Fin n → ℕ) : length p ≤ n := by
  unfold length
  simpa using card_filter_le (s := (univ : Finset (Fin n))) (p := fun i => p i ≠ 0)

theorem sum_prefix {k n : ℕ} (h : k ≤ n) (p : Fin n → ℕ) (hp : Antitone p)
    (hl : length p ≤ k) : degree (fun i => p (Fin.castLE h i)) = degree p := by
  unfold degree
  rw [← sum_image (g := Fin.castLE h) (f := p)
    (fun _ _ _ _ hh => Fin.castLE_injective h hh)]
  apply sum_subset (subset_univ _)
  intro i _ hi
  apply outside_prefix_zero p hp hl i
  by_contra! hh
  exact hi (mem_image.mpr ⟨⟨i.val,hh⟩, mem_univ _, rfl⟩)

theorem prod_prefix {k n : ℕ} {A : Type*} [CommMonoid A] (f : ℕ → A) (hf : f 0 = 1)
    (h : k ≤ n) (p : Fin n → ℕ) (hp : Antitone p) (hl : length p ≤ k) :
    (∏ i : Fin k, f (p (Fin.castLE h i))) = ∏ i, f (p i) := by
  rw [← prod_image (g := Fin.castLE h) (f := fun i => f (p i))
    (fun _ _ _ _ hh => Fin.castLE_injective h hh)]
  apply prod_subset (subset_univ _)
  intro i _ hi
  rw [outside_prefix_zero p hp hl i, hf]
  by_contra! hh
  exact hi (mem_image.mpr ⟨⟨i.val,hh⟩, mem_univ _, rfl⟩)

theorem R_prefix {k n : ℕ} (h : k ≤ n) (p : Fin n → ℕ) (hp : Antitone p)
    (hl : length p ≤ k) (m : ℕ) :
    OMA.S_mo_413703_c3.R m (fun i => p (Fin.castLE h i)) = OMA.S_mo_413703_c3.R m p := by
  unfold OMA.S_mo_413703_c3.R
  rw [prod_prefix (fun t => (t.factorial : ℚ)) rfl h p hp hl,
    prod_prefix (fallTwo ((m : ℚ)-1)) (by simp [fallTwo]) h p hp hl]

theorem prefix_nonzero {k n : ℕ} (h : k ≤ n) (p : Fin n → ℕ) (hp : Antitone p)
    (hl : length p = k) (i : Fin k) : p (Fin.castLE h i) ≠ 0 := by
  classical
  by_contra hi
  have hh : (univ.filter fun j => p j ≠ 0) ⊆
      (univ : Finset (Fin i.val)).image (Fin.castLE (i.isLt.le.trans h)) := by
    intro j hj
    apply mem_image.mpr
    have hjl : j.val < i.val := by
      by_contra! hj'
      have ht : Fin.castLE h i ≤ j := hj'
      have := hp ht
      exact (mem_filter.mp hj).2 (by omega)
    exact ⟨⟨j.val,hjl⟩,mem_univ _,rfl⟩
  have H := card_le_card hh
  rw [card_image_of_injective _ (Fin.castLE_injective _), card_univ, Fintype.card_fin] at H
  change length p ≤ i.val at H
  omega

theorem hyper_prefix {k n : ℕ} (h : k ≤ n) (p : Fin n → ℕ) (hp : Antitone p)
    (hl : length p = k) (m : ℕ) :
    hyperFour m p = hyperFour m (fun i => p (Fin.castLE h i)) := by
  classical
  have he : (univ.filter fun i : Fin n => p i ≠ 0) =
      (univ : Finset (Fin k)).image (Fin.castLE h) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hi
      have hlt : i.val < k := by
        by_contra! hh
        exact hi (outside_prefix_zero p hp hl.le i hh)
      exact ⟨⟨i.val,hlt⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact prefix_nonzero h p hp hl j
  unfold hyperFour
  rw [he]
  rw [filter_true_of_mem (fun i _ => prefix_nonzero h p hp hl i)]
  apply sum_congr rfl
  intro j hj
  rw [prod_image (fun _ _ _ _ hh => Fin.castLE_injective h hh),
    prod_image (fun _ _ _ _ hh => Fin.castLE_injective h hh)]

end

end OMA.P_mo_413703_c3

namespace OMA.P_mo_413703_c3

open Finset MvPolynomial
open OMA.S_mo_413703_c3

noncomputable section

theorem expand_coeff_pow {n : ℕ} (q : Poly (Fin n)) (r : ℕ) (p : Fin n → ℕ) :
    ((expand 2 q) ^ r).coeff (twice p) =
      (q^r).coeff (Finsupp.equivFunOnFinite.symm p) := by
  rw [← map_pow]
  have h : twice p = 2 • Finsupp.equivFunOnFinite.symm p := by
    ext i
    rfl
  rw [h, coeff_expand_smul _ (by decide)]

theorem case_three (d : ℕ) (hd : 2 ≤ d) (p : Fin (d+1) → ℕ) (hs : Antitone p)
    (hp : degree p = 2^(d-1)) (hl : length p ≤ 3) :
    coeff p = OMA.S_mo_413703_c3.R (2^(d-1)) p := by
  let r := 2^(d-2)
  let p' : Fin 3 → ℕ := fun i => p (Fin.castLE (Nat.succ_le_succ hd) i)
  have hm : 2^(d-1) = 2*r := by
    unfold r
    rw [show d-1 = (d-2)+1 by omega, pow_succ']
  have hs' : degree p' = 2*r := by
    rw [sum_prefix (Nat.succ_le_succ hd) p hs hl, hp, hm]
  rw [coeff_prefix p hs hl (by decide : 1 ≤ 2) hd, Q3_expand, expand_coeff_pow,
    H3_power_S, coeff_S, Finsupp.degree_eq_sum]
  change (if degree p' = 2*r then coeffS (2*r) (Finsupp.equivFunOnFinite.symm p') else 0) = _
  rw [if_pos hs', ← R_eq_coeffS _ _ hs' (show Even (2*r) from ⟨r, by omega⟩), hm]
  exact R_prefix (Nat.succ_le_succ hd) p hs hl _

theorem case_four (d : ℕ) (hd : 2 ≤ d) (p : Fin (d+1) → ℕ) (hs : Antitone p)
    (hp : degree p = 2^(d-1)) (hl : length p = 4) :
    coeff p = OMA.S_mo_413703_c3.R (2^(d-1)) p * hyperFour (2^(d-1)) p := by
  have hd' : 3 ≤ d := by have := length_bound p; omega
  let r := 2^(d-3)
  let p' : Fin 4 → ℕ := fun i => p (Fin.castLE (Nat.succ_le_succ hd') i)
  have hm : 2^(d-1) = 4*r := by
    unfold r
    rw [show d-1 = 2+(d-3) by omega, pow_add]
    rfl
  have hs' : degree p' = 4*r := by
    rw [sum_prefix (Nat.succ_le_succ hd') p hs hl.le, hp, hm]
  have he : (Finsupp.equivFunOnFinite.symm p').degree = 4*r := by
    rw [Finsupp.degree_eq_sum]
    exact hs'
  rw [coeff_prefix p hs hl.le (by decide : 1 ≤ 3) hd', Q4_expand, expand_coeff_pow,
    K4_power_expansion, coeff_KExpansion _ _ he,
    ← R_eq_coeffS _ _ hs' (even_four _),
    ← hyperFour_equiv _ p' (prefix_nonzero (Nat.succ_le_succ hd') p hs hl),
    hm, R_prefix (Nat.succ_le_succ hd') p hs hl.le, hyper_prefix (Nat.succ_le_succ hd') p hs hl]

theorem case_five (d : ℕ) (p : Fin (d+1) → ℕ) (hs : Antitone p)
    (hl : length p = 5) (h : 5 ≤ d+1) :
    coeff p = fiveFormula (2^(d-4)) (fun i => p (Fin.castLE h i)) := by
  have hd : 4 ≤ d := by omega
  rw [coeff_prefix p hs hl.le (by decide : 1 ≤ 4) hd, Q5_expand, expand_coeff_pow,
    fiveFormula_coeff]

end
end OMA.P_mo_413703_c3

theorem OMA.solution : type_of% @OMA.S_mo_413703_c3.main := by
  refine ⟨?_, OMA.P_mo_413703_c3.five_symmetry⟩
  intro d hd p hs hp
  refine ⟨?_, OMA.P_mo_413703_c3.case_four d hd p hs hp,
    OMA.P_mo_413703_c3.case_five d p hs, OMA.P_mo_413703_c3.general_formula d hd p hp⟩
  intro hl
  exact OMA.P_mo_413703_c3.case_three d hd p hs hp (by omega)
