import OMAStatements.S_mo_470929

/-!
# Positive coefficients in Wang's signed Stirling–Delannoy sum

Source: Zhi Wang, MathOverflow 470929. Lee, Vindas-Meléndez and Wang identify
the regular-snake Ehrhart numerator with the Delannoy row (Theorem 4.8).
Li and Rahmani's width-two pseudoforest result gives another route through
order polynomials. The argument below works directly with the row recurrence.

After replacing the series variable by its square, put U = 1/(1−w) and
V = 1/(1+w). The recurrence shows that the numerator, normalized by (U+V)^(2n),
is U^(2n) plus a natural-number combination of monomials in U and V. The identity
2UV = U+V reduces the mixed poles to pure ones. Their even coefficients are
binomial polynomials in the half-index, strictly positive in every degree
through the pole order minus one.
-/

namespace OMA.Wang
open Finset OMA.S_mo_470929

section
open Polynomial

theorem coeff_desc (d j : ℕ) :
    (descPochhammer ℚ d).coeff j = (-1)^(d+j)*d.stirlingFirst j := by
  induction d generalizing j with
  | zero => cases j <;> simp [coeff_one]
  | succ d ih =>
    rw [descPochhammer_succ_right, mul_sub, coeff_sub, ← C_eq_natCast,
      coeff_mul_C]
    cases j with
    | zero => cases d <;> simp [ih]
    | succ j =>
      rw [coeff_mul_X, ih, ih, Nat.stirlingFirst_succ_succ]
      push_cast
      ring

theorem shift_coeff (d m : ℕ) (u : ℚ) :
    ((descPochhammer ℚ d).comp (X+C u)).coeff m =
      ∑ j ∈ Icc m d, (signedFirst d j : ℚ)*j.choose m*u^(j-m) := by
  rw [(descPochhammer ℚ d).as_sum_range' (d+1) (by simp), Polynomial.sum_comp, finsetSum_coeff]
  refine (sum_subset (fun j hj => mem_range_succ_iff.2 (mem_Icc.1 hj).2)
    fun j hj h => ?_).symm.trans (sum_congr rfl fun j hj => ?_)
  · simp [coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (show j < m by simp at hj h; omega)]
  · rw [monomial_comp, coeff_C_mul, coeff_X_add_C_pow, coeff_desc, signedFirst,
      show d+j = d-j+2*j by simp at hj; omega]
    simp [pow_add, pow_mul]
    ring

noncomputable def T (n : ℕ) : ℚ[X] :=
  ∑ i ∈ range (n+1), C (delannoy (n-i) i : ℚ) *
    (descPochhammer ℚ (2*n+2)).comp (X+C (((2*n+2 : ℕ):ℚ)-i))
end

open PowerSeries
open Polynomial hiding X C expand_X expand_C

noncomputable def U : ℚ⟦X⟧ := mk 1
noncomputable def V : ℚ⟦X⟧ := rescale (-1) U

theorem U_id : U*(1-X) = 1 := mk_one_mul_one_sub_eq_one ℚ

theorem V_id : V*(1+X) = 1 := by
  simpa [V, rescale_X] using congrArg (rescale (-1 : ℚ)) U_id

theorem poles_id : 2*U*V = U+V := by linear_combination V*U_id+U*V_id

def Good (s : ℚ⟦X⟧) (k : ℕ) : Prop := ∃ H : ℚ[X],
  (∀ x : ℕ, H.eval (x:ℚ) = PowerSeries.coeff (2*x) s) ∧
  ∀ m, 0 ≤ H.coeff m ∧ (m < k → 0 < H.coeff m)

theorem good_add {s t a b} (h : Good s a) (g : Good t b) : Good (s+t) (max a b) := by
  obtain ⟨P, hP, pP⟩ := h
  obtain ⟨Q, hQ, pQ⟩ := g
  refine ⟨P+Q, fun x => by simp [hP, hQ], fun m => ?_⟩
  rw [coeff_add]
  refine ⟨add_nonneg (pP m).1 (pQ m).1, fun hm => ?_⟩
  rcases lt_max_iff.1 hm with h | h
  · linarith [(pP m).2 h, (pQ m).1]
  · linarith [(pP m).1, (pQ m).2 h]

theorem U_good (a : ℕ) : Good (U^(a+1)) (a+1) := by
  induction a with
  | zero => exact ⟨1, by simp [U], fun m => by cases m <;> simp [Polynomial.coeff_one]⟩
  | succ a ih =>
    obtain ⟨H, hH, pH⟩ := ih
    have hc : (0:ℚ) < 2/(a+1) := by positivity
    refine ⟨H*(Polynomial.C (2/((a:ℚ)+1))*Polynomial.X+1), fun x => ?_, fun m => ?_⟩
    · have := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq (a+2*x) a)
      simp [hH, U, mk_one_pow_eq_mk_choose_add, add_right_comm a 1] at this ⊢
      field_simp
      linear_combination this
    · have h : 0 ≤ (H*Polynomial.X).coeff m := by cases m <;> simp [(pH _).1]
      rw [mul_add, mul_one, mul_left_comm, coeff_add, Polynomial.coeff_C_mul]
      refine ⟨add_nonneg (mul_nonneg hc.le h) (pH m).1, fun hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le h) ((pH m).2 hm)
      · rw [coeff_mul_X]
        exact add_pos_of_pos_of_nonneg (mul_pos hc ((pH a).2 a.lt_succ_self)) (pH _).1

theorem V_good (a : ℕ) : Good (V^(a+1)) (a+1) := by
  simpa [Good, V, ← map_pow, coeff_rescale, pow_mul] using U_good a

theorem mixed_good : ∀ a b : ℕ, 0 < a+b → Good (U^a*V^b) (max a b)
  | 0, b+1, _ => by simpa using V_good b
  | a+1, 0, _ => by simpa using U_good a
  | a+1, b+1, _ => by
    obtain ⟨H, hH, pH⟩ :=
      good_add (mixed_good a (b+1) (by omega)) (mixed_good (a+1) b (by omega))
    rw [show U^a*V^(b+1)+U^(a+1)*V^b = 2*(U^(a+1)*V^(b+1)) by
      linear_combination -(U^a*V^b)*poles_id] at hH
    refine ⟨Polynomial.C (1/2)*H, fun x => by simp [hH, two_mul]; ring, fun m => ?_⟩
    rw [Polynomial.coeff_C_mul]
    exact ⟨mul_nonneg (by norm_num) (pH m).1,
      fun hm => mul_pos (by norm_num) ((pH m).2 (by omega))⟩

noncomputable def row (n : ℕ) (t : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  ∑ i ∈ range (n+1), delannoy (n-i) i*t^i

theorem row_recurrence (n t) : row (n+2) t = (1+t)*row (n+1) t+t*row n t := by
  have a := sum_range_succ' (fun i => (delannoy (n+1-i) i : ℚ⟦X⟧)*t^i) (n+1)
  have b := sum_range_succ (fun i => (delannoy (n+1-i) i : ℚ⟦X⟧)*t^i) (n+1)
  have h : ∀ i ∈ range (n+1), (delannoy (n+1-i) (i+1) : ℚ⟦X⟧)*t^(i+1) =
      delannoy (n-i) (i+1)*t^(i+1)+t*(delannoy (n+1-i) i*t^i+delannoy (n-i) i*t^i) := by
    intro i hi
    rw [Nat.succ_sub (mem_range_succ_iff.1 hi), delannoy]
    push_cast
    ring
  unfold row
  rw [sum_range_succ', sum_range_succ]
  simp [delannoy] at a b ⊢
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, sum_add_distrib]
  linear_combination -a-t*b

noncomputable def mix (n : ℕ) : ℚ⟦X⟧ := row n (X^2)*(U+V)^(2*n)

noncomputable def S := Subsemiring.closure {U, V}

theorem positive_mix (n : ℕ) : mix n-U^(2*n) ∈ S ∧ mix (n+1)-U^2*mix n ∈ S := by
  have hU : U ∈ S := Subsemiring.subset_closure (by simp)
  have hV : V ∈ S := Subsemiring.subset_closure (by simp)
  have two : (2:ℚ⟦X⟧) ∈ S := ofNat_mem S 2
  have h : X*(U+V) = U-V := by linear_combination V_id-U_id
  induction n with
  | zero =>
    have e : mix 1-U^2*mix 0 = (U+V)^2+(X*(U+V))^2-U^2 := by
      simp [mix, row, sum_range_succ, delannoy]
      ring
    rw [e, h]
    refine ⟨by simp [mix, row, delannoy], ?_⟩
    convert add_mem (pow_mem hU 2) (mul_mem two (pow_mem hV 2)) using 1
    ring
  | succ n ih =>
    have hm : mix n ∈ S := by simpa using add_mem ih.1 (pow_mem hU (2*n))
    have e : mix (n+2) =
        ((U+V)^2+(X*(U+V))^2)*mix (n+1)+(X*(U+V))^2*(U+V)^2*mix n := by
      unfold mix
      rw [row_recurrence]
      ring
    constructor
    · convert add_mem (mul_mem (pow_mem hU 2) ih.1) ih.2 using 1
      ring
    · convert add_mem (mul_mem (add_mem (pow_mem hU 2) (mul_mem two (pow_mem hV 2))) ih.2)
        (mul_mem (add_mem (mul_mem two (pow_mem hU 4)) (pow_mem hV 4)) hm) using 1
      rw [e, h]
      ring

theorem form_good {s} (h : s ∈ S) : Good (U^3*V^3*s) 0 := by
  rw [S, Subsemiring.mem_closure_iff] at h
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 hx
    obtain ⟨H, hH, pH⟩ := mixed_good (3+a) (3+b) (by omega)
    exact ⟨H, fun x => by rw [hH]; ring_nf, fun m => ⟨(pH m).1, by simp⟩⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ f g => simpa only [mul_add, max_self] using good_add f g

theorem pole_main (n : ℕ) : Good (U^3*V^3*mix n) (2*n+3) := by
  convert good_add (mixed_good (2*n+3) 3 (by omega)) (form_good (positive_mix n).1) using 1
  · ring
  · omega

theorem doubled_U : expand 2 two_ne_zero U = U*V :=
  left_inv_eq_right_inv (a := 1-X^2)
    (by simpa [expand_X] using congrArg (expand 2 two_ne_zero) U_id)
    (by linear_combination V*(1+X)*U_id+V_id)

theorem wang (n m : ℕ) (hm : m ≤ 2*n+2) : 0 < (T n).coeff m := by
  obtain ⟨H, hH, pH⟩ := pole_main n
  have key : T n = Polynomial.C (((2*n+2).factorial : ℚ)/4^n)*H := by
    refine eq_of_infinite_eval_eq _ _
      (((Set.Ici_infinite n).image Nat.cast_injective.injOn).mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    have E : U^3*V^3*mix n = expand 2 two_ne_zero (row n X*U^(2*n+3)*C (4^n)) := by
      have h : expand 2 two_ne_zero (row n X) = row n (X^2) := by simp [row]
      rw [map_mul, map_mul, map_pow, h, doubled_U, expand_C, map_pow, map_ofNat, mix,
        ← poles_id, pow_mul]
      ring
    show eval _ _ = eval _ _
    rw [T, eval_finsetSum, eval_mul, eval_C, hH, E, PowerSeries.coeff_expand_mul, PowerSeries.coeff_mul_C,
      row, sum_mul, map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hix : i ≤ x := (mem_range_succ_iff.1 hi).trans hx
    rw [eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C,
      ← map_natCast (PowerSeries.C (R := ℚ)), mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', if_pos hix, U, mk_one_pow_eq_mk_choose_add, coeff_mk,
      show (x:ℚ)+(((2*n+2 : ℕ):ℚ)-i) = ((2*n+2+(x-i) : ℕ):ℚ) by
        push_cast [Nat.cast_sub hix]; ring,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  rw [key, Polynomial.coeff_C_mul]
  exact mul_pos (by positivity) ((pH m).2 (by omega))

end OMA.Wang

theorem OMA.solution : type_of% @OMA.S_mo_470929.main := fun n _ m hm => by
  have h := OMA.Wang.wang n m hm
  simp only [OMA.Wang.T, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    OMA.Wang.shift_coeff] at h
  dsimp only
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_pos h (by positivity)
