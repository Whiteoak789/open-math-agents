import OMAStatements.S_oeis_a103138_c2
import Mathlib

/-!
Credit: @asieke (reusing `coeffS`, `schroeder_eq`, and the ODE recurrence argument from the merged
v1 proof of `oeis-a103138`; problem statement credit @jes5199, @yhay81).
-/

open OMA.S_oeis_a103138_c2 PowerSeries
open Finset hiding mk

private def S : ℤ⟦X⟧ := mk 1

private noncomputable def gf : ℤ⟦X⟧ := (1 - X * sNeg) * (X * sNeg)

private noncomputable def delannoyF : ℤ⟦X⟧ := X * (1 + X) * S

private theorem coeffS (m n : ℕ) :
    coeff m (S ^ (n + 1)) = ((m + n).choose n : ℤ) := by
  induction n generalizing m with
  | zero => simp [S]
  | succ n ih =>
    rw [pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (S ^ (n + 1)) * coeff j S)]
    have sc (j) : coeff j S = 1 := by simp [S]
    simp only [ih, sc, mul_one]
    rw [← Nat.cast_sum, Nat.sum_range_add_choose, Nat.add_assoc]

-- The defining sum is obtained by substituting X/(1-X)^2 into the Catalan series.
private theorem schroeder_eq : (1 + X) * sNeg + X * sNeg ^ 2 = 1 := by
  let g := X * S ^ 2
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff g = 0 by simp [g])
  let cat := map (Nat.castRingHom ℤ) catalanSeries
  let T : ℤ⟦X⟧ := substAlgHom hs cat
  have ht : T ^ 2 * g + 1 = T := by
    have c := congrArg (map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
    simp only [map_add, map_mul, map_one, map_pow, map_X] at c
    simpa only [map_add, map_mul, map_pow, map_one, substAlgHom_X] using
      congrArg (substAlgHom hs) c
  have coeffST (n : ℕ) : coeff n (T * S) = (schroeder n : ℤ) := by
    unfold T
    rw [eq_X_pow_mul_shift_add_trunc (n + 1) cat, map_add,
      map_mul (substAlgHom (R := ℤ) hs), map_pow,
      substAlgHom_X, add_mul, map_add]
    have tail (U : ℤ⟦X⟧) : coeff n (g ^ (n + 1) * U * S) = 0 := by
      simp [g, mul_pow, mul_assoc, coeff_X_pow_mul']
    rw [tail, zero_add, substAlgHom_coe]
    change coeff n ((trunc (n + 1) cat).eval₂ C g * S) = _
    rw [eval₂_trunc_eq_sum_range, sum_mul, map_sum, schroeder, Nat.cast_sum]
    apply sum_congr rfl
    intro k hk
    have le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold cat
    rw [coeff_map, catalanSeries_coeff, mul_assoc, coeff_C_mul]
    unfold g
    rw [mul_pow, mul_assoc, ← pow_mul, ← pow_succ, coeff_X_pow_mul', if_pos le, coeffS,
      show n - k + 2 * k = n + k by omega, Nat.choose_symm_of_eq_add (show n + k = 2 * k + (n - k) by omega)]
    simp
  have eq : sNeg = rescale (-1) (T * S) := by ext; simp only [sNeg, coeff_mk, coeff_rescale, coeffST]
  have pos : (1 - X) * (T * S) - X * (T * S) ^ 2 = 1 := by
    unfold g at ht
    have inv : S * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℤ
    linear_combination T * inv - ht
  rw [eq]
  simpa [rescale_neg_one_X] using congrArg (rescale (-1)) pos

private theorem delannoyRect_zero_right (r : ℕ) : delannoyRect r 0 = 1 := by
  cases r <;> simp [delannoyRect]

private theorem delannoy_diag (n : ℕ) : delannoy n n = 1 := by
  simp [delannoy, delannoyRect]

private theorem delannoy_col_step (k : ℕ) :
    (1 - X) * mk (fun n => delannoy n (k + 1)) = X * (1 + X) * mk (fun n => delannoy n k) := by
  have hrhs : X * (1 + X) * mk (fun n => delannoy n k) =
      X * mk (fun n => delannoy n k) + X * (X * mk (fun n => delannoy n k)) := by ring
  rw [hrhs, sub_mul, one_mul]
  ext n
  rcases n with _ | _ | n
  · simp [delannoy]
  · simp [delannoy]
    cases k <;> simp [delannoyRect]
  · simp only [map_sub, map_add, coeff_succ_X_mul, coeff_mk]
    by_cases h1 : k ≤ n
    · have h2 : k + 1 ≤ n + 2 := by omega
      have h3 : k + 1 ≤ n + 1 := by omega
      have h4 : k ≤ n + 1 := by omega
      simp only [delannoy, if_pos h1, if_pos h2, if_pos h3, if_pos h4]
      have hr1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
      have hr2 : n + 1 - (k + 1) = n - k := by omega
      have hr3 : n + 1 - k = (n - k) + 1 := by omega
      rw [hr1, hr2, hr3, delannoyRect]
      ring
    · by_cases h2 : k = n + 1
      · subst h2
        simp [delannoy, delannoyRect]
      · have h3 : ¬ (k + 1 ≤ n + 2) := by omega
        have h4 : ¬ (k + 1 ≤ n + 1) := by omega
        have h5 : ¬ (k ≤ n + 1) := by omega
        simp [delannoy, h1, h3, h4, h5]

private theorem delannoy_col_gf (k : ℕ) :
    mk (fun n => delannoy n k) = S * delannoyF ^ k := by
  induction k with
  | zero =>
    ext n
    simp [delannoy, delannoyRect_zero_right, S]
  | succ k ih =>
    have inv : S * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℤ
    have hstep := delannoy_col_step k
    rw [ih] at hstep
    unfold delannoyF at hstep ⊢
    linear_combination S * hstep - mk (fun n => delannoy n (k + 1)) * inv

private theorem S_mul_subst_gf :
    S * substAlgHom (HasSubst.of_constantCoeff_zero' (show constantCoeff delannoyF = 0 by simp [delannoyF])) gf = X := by
  have hf := HasSubst.of_constantCoeff_zero' (show constantCoeff delannoyF = 0 by simp [delannoyF])
  let U := X * sNeg
  let V := substAlgHom hf U
  have quad : U ^ 2 + (1 + X) * U = X := by
    unfold U
    linear_combination X * schroeder_eq
  have hV : V ^ 2 + (1 + delannoyF) * V = delannoyF := by
    simpa only [V, map_add, map_mul, map_pow, map_one, substAlgHom_X] using
      congrArg (substAlgHom hf) quad
  have inv : S * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℤ
  have hfact : (V - X) * ((1 - X) * V + (1 + X)) = 0 := by
    have hf' : delannoyF * (1 - X) = X * (1 + X) := by
      unfold delannoyF
      linear_combination X * (1 + X) * inv
    linear_combination (1 - X) * hV - (V - 1) * hf'
  have hV0 : constantCoeff V = 0 := by
    have hV' : V = delannoyF * substAlgHom hf sNeg := by
      simp [V, U, substAlgHom_X]
    rw [hV']
    simp [delannoyF]
  have hne : (1 - X) * V + (1 + X) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp [hV0] at hc
  have hVX : V = X := sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hne)
  have hsub : substAlgHom hf gf = (1 - X) * X := by
    change substAlgHom hf ((1 - U) * U) = _
    simp only [map_mul, map_sub, map_one]
    change (1 - V) * V = _
    rw [hVX]
  rw [hsub]
  linear_combination X * inv

private theorem gf_delannoy_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), delannoy n k * coeff k gf = if n = 1 then 1 else 0 := by
  have hf := HasSubst.of_constantCoeff_zero' (show constantCoeff delannoyF = 0 by simp [delannoyF])
  have h := congrArg (coeff n) S_mul_subst_gf
  rw [coeff_X] at h
  rw [← h]
  conv_rhs => rw [eq_X_pow_mul_shift_add_trunc (n + 1) gf]
  rw [map_add, map_mul (substAlgHom (R := ℤ) hf), map_pow, substAlgHom_X, mul_add, map_add]
  have tail (W : ℤ⟦X⟧) : coeff n (S * (delannoyF ^ (n + 1) * W)) = 0 := by
    have hpow : S * (delannoyF ^ (n + 1) * W) = X ^ (n + 1) * (S * ((1 + X) * S) ^ (n + 1) * W) := by
      unfold delannoyF
      have : (X * (1 + X) * S) ^ (n + 1) = X ^ (n + 1) * ((1 + X) * S) ^ (n + 1) := by
        rw [mul_assoc, mul_pow]
      rw [this]
      ring
    rw [hpow, coeff_X_pow_mul']
    simp
  rw [tail, zero_add, substAlgHom_coe]
  change _ = coeff n (S * (trunc (n + 1) gf).eval₂ C delannoyF)
  rw [eval₂_trunc_eq_sum_range, mul_sum, map_sum]
  apply sum_congr rfl
  intro k _
  have hcol := congrArg (coeff n) (delannoy_col_gf k)
  rw [coeff_mk] at hcol
  rw [show S * (C (coeff k gf) * delannoyF ^ k) = C (coeff k gf) * (S * delannoyF ^ k) by ring,
    coeff_C_mul, ← hcol, mul_comm]

private theorem a_delannoy_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), delannoy n k * a k = if n = 1 then 1 else 0 := by
  have ha0 : a 0 = 0 := by rw [a]; rfl
  have ha1 : a 1 = 1 := by rw [a]; rfl
  rcases n with _ | _ | n
  · simp [ha0]
  · simp [Finset.sum_range_succ, ha0, ha1, delannoy, delannoyRect]
  · rw [Finset.sum_range_succ, delannoy_diag, one_mul]
    have ha : a (n + 2) = -(∑ k ∈ Finset.range (n + 2), delannoy (n + 2) k * a k) := by
      rw [a, if_neg (by omega), if_neg (by omega)]
      exact congrArg Neg.neg
        (Finset.sum_attach (Finset.range (n + 2)) (fun k => delannoy (n + 2) k * a k))
    rw [ha, add_neg_cancel]
    simp

private theorem a_eq_coeff_gf (n : ℕ) : a n = coeff n gf := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := a_delannoy_sum n
    have h2 := gf_delannoy_sum n
    have heq : ∑ k ∈ Finset.range (n + 1), delannoy n k * a k =
        ∑ k ∈ Finset.range (n + 1), delannoy n k * coeff k gf := h1.trans h2.symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ, delannoy_diag, one_mul, one_mul] at heq
    have hsum : ∑ k ∈ Finset.range n, delannoy n k * a k =
        ∑ k ∈ Finset.range n, delannoy n k * coeff k gf := by
      apply sum_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk)]
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a103138_c2.main := by
  have hmk : PowerSeries.mk a = gf := by
    ext n
    simp [a_eq_coeff_gf]
  refine ⟨hmk, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let U := X * sNeg
  have quad : U ^ 2 + (1 + X) * U = X := by
    unfold U
    linear_combination X * schroeder_eq
  have lin : gf = (2 + X) * U - X := by
    change (1 - U) * U = _
    linear_combination -quad
  let B := 2 * U + 1 + X
  let P : ℤ⟦X⟧ := 1 + 6 * X + X ^ 2
  have sq : B ^ 2 = P := by unfold B P; linear_combination 4 * quad
  have ode : 2 * P * d⁄dX ℤ B = d⁄dX ℤ P * B := by rw [← sq]; simp; ring
  have e : (2 + 13 * X + 8 * X ^ 2 + X ^ 3) * d⁄dX ℤ gf - (7 + 11 * X + 2 * X ^ 2) * gf = 2 - 6 * X := by
    rw [lin]
    simp [B, P, ← map_ofNat C, -eq_intCast] at ode ⊢
    simp at ode ⊢
    apply mul_left_cancel₀ (show (4 : ℤ⟦X⟧) ≠ 0 by
      intro h; simpa [← map_ofNat C, -eq_intCast] using congrArg constantCoeff h)
    linear_combination (2 + X) ^ 2 * ode
  have deriv (j : ℕ) : coeff j (X * d⁄dX ℤ gf) = (j : ℤ) * a j := by
    cases j <;> simp [coeff_derivative, a_eq_coeff_gf, mul_comm]
  have h := congrArg (coeff (m + 2)) e
  simp [← map_ofNat C, -eq_intCast, add_mul, pow_succ, mul_assoc, deriv, coeff_derivative] at h
  simp [a_eq_coeff_gf] at h ⊢
  linarith only [h]
