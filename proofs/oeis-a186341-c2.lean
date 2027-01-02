import OMAStatements.S_oeis_a186341_c2

-- Problem: oeis-a186341-c2
-- Upstream: open-math-agents statements/oeis-a186341-c2.lean (declaration OMA.S_oeis_a186341_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We identify the generating function `A(X) = ∑ a(n) X^n` as `(1 - X)⁻¹ * G(X² / (1 - X))`
via the hockey-stick identity for `(1 - X)⁻(k+1)` and `PowerSeries.subst`. Substituting into
the quadratic equation for `G` yields `P₂ A² + P₁ A + P₀ = 0`, hence `(2 P₂ A + P₁)² = Δ`.
Differentiating with `PowerSeries.derivative ℚ` gives a first-order linear ODE
`Q₁ A' + Q₀ A = MR` with `deg MR = 7 < 9`, whose `X^n` coefficient for `n ≥ 9` is
exactly Mathar's 9th-order linear recurrence.
-/

namespace OMA.P1

open PowerSeries
open OMA.S_oeis_a186341_c2

private lemma sum_choose_hockey (k m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (k + i).choose k = (k + m + 1).choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + (m + 1) + 1 = (k + m + 1) + 1 := by omega
    have h2 : k + (m + 1) = k + m + 1 := by omega
    rw [h1, h2]
    conv_rhs => rw [Nat.choose_succ_succ]
    rw [add_comm]

private lemma inv_one_sub_X_mul : (1 - (X : ℚ⟦X⟧)) * (1 - (X : ℚ⟦X⟧))⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [constantCoeff_X]

private lemma coeff_inv_one_sub_X (n : ℕ) :
    coeff n ((1 - (X : ℚ⟦X⟧))⁻¹) = 1 := by
  induction n with
  | zero =>
    have h := congrArg (coeff 0) inv_one_sub_X_mul
    simp only [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_zero_one] at h
    exact h
  | succ n ih =>
    have h := congrArg (coeff (n + 1)) inv_one_sub_X_mul
    simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_one,
      Nat.succ_ne_zero, if_false] at h
    linarith

private lemma coeff_inv_one_sub_X_pow (k : ℕ) :
    ∀ n : ℕ, coeff n ((1 - (X : ℚ⟦X⟧))⁻¹ ^ (k + 1)) = ((n + k).choose k : ℚ) := by
  induction k with
  | zero =>
    intro n
    simp [coeff_inv_one_sub_X]
  | succ k ih =>
    intro n
    rw [pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        coeff i ((1 - (X : ℚ⟦X⟧))⁻¹ ^ (k + 1)) * coeff j ((1 - (X : ℚ⟦X⟧))⁻¹))]
    have hsum : ∑ i ∈ Finset.range (n + 1),
        coeff i ((1 - (X : ℚ⟦X⟧))⁻¹ ^ (k + 1)) * coeff (n - i) ((1 - (X : ℚ⟦X⟧))⁻¹) =
        ∑ i ∈ Finset.range (n + 1), (((i + k).choose k : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih i, coeff_inv_one_sub_X, mul_one]
    rw [hsum]
    have hh := sum_choose_hockey k n
    have hhQ : ∑ i ∈ Finset.range (n + 1), (((k + i).choose k : ℕ) : ℚ) =
        (((k + n + 1).choose (k + 1) : ℕ) : ℚ) := by exact_mod_cast hh
    have hcomm : ∑ i ∈ Finset.range (n + 1), (((i + k).choose k : ℕ) : ℚ) =
        ∑ i ∈ Finset.range (n + 1), (((k + i).choose k : ℕ) : ℚ) :=
      Finset.sum_congr rfl fun i _ => by rw [add_comm]
    rw [hcomm, hhQ]
    congr 2; omega

private lemma coeff_X_pow_mul_inv (k n : ℕ) :
    coeff n ((1 - (X : ℚ⟦X⟧))⁻¹ * ((X : ℚ⟦X⟧) ^ 2 * (1 - (X : ℚ⟦X⟧))⁻¹) ^ k) =
      if 2 * k ≤ n then ((n - k).choose k : ℚ) else 0 := by
  have heq : (1 - (X : ℚ⟦X⟧))⁻¹ * ((X : ℚ⟦X⟧) ^ 2 * (1 - (X : ℚ⟦X⟧))⁻¹) ^ k =
      (X : ℚ⟦X⟧) ^ (2 * k) * (1 - (X : ℚ⟦X⟧))⁻¹ ^ (k + 1) := by
    rw [mul_pow, ← pow_mul, pow_succ]; ring
  rw [heq, coeff_X_pow_mul']
  by_cases h : 2 * k ≤ n
  · rw [if_pos h, if_pos h, coeff_inv_one_sub_X_pow]
    congr 2; omega
  · rw [if_neg h, if_neg h]

private lemma A_eq_subst (G : ℚ⟦X⟧) :
    let u : ℚ⟦X⟧ := (X : ℚ⟦X⟧) ^ 2 * (1 - (X : ℚ⟦X⟧))⁻¹
    PowerSeries.mk (a G) = (1 - (X : ℚ⟦X⟧))⁻¹ * PowerSeries.subst u G := by
  intro u
  have hu0 : constantCoeff u = 0 := by
    simp [u, map_mul, map_pow, constantCoeff_X]
  have hhas : HasSubst u := HasSubst.of_constantCoeff_zero hu0
  ext n
  rw [coeff_mk, coeff_mul]
  -- Evaluate coeff n ((1 - X)⁻¹ * subst u G) directly by expanding (1 - X)⁻¹ * u^k
  have hmul_subst : coeff n ((1 - (X : ℚ⟦X⟧))⁻¹ * PowerSeries.subst u G) =
      ∑ k ∈ Finset.range (n / 2 + 1), coeff k G *
        coeff n ((1 - (X : ℚ⟦X⟧))⁻¹ * u ^ k) := by
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        coeff i (1 - (X : ℚ⟦X⟧))⁻¹ * coeff j (PowerSeries.subst u G))]
    have h1 : ∑ i ∈ Finset.range (n + 1), coeff i (1 - (X : ℚ⟦X⟧))⁻¹ * coeff (n - i) (PowerSeries.subst u G) =
        ∑ i ∈ Finset.range (n + 1), coeff i (1 - (X : ℚ⟦X⟧))⁻¹ *
          ∑ k ∈ Finset.range (n / 2 + 1), coeff k G * coeff (n - i) (u ^ k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi2 : n - i ≤ n := Nat.sub_le n i
      congr 1
      change MvPowerSeries.coeff (Finsupp.single () (n - i)) (PowerSeries.subst u G) = _
      rw [PowerSeries.coeff_subst hhas]
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (n / 2 + 1))]
      · refine Finset.sum_congr rfl fun k _ => by rfl
      · intro k hk
        simp only [Function.mem_support, smul_eq_mul, ne_eq] at hk
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        have h2k : ¬ (2 * k ≤ n - i) := by omega
        have hpow : u ^ k = (X : ℚ⟦X⟧) ^ (2 * k) * (1 - (X : ℚ⟦X⟧))⁻¹ ^ k := by
          simp only [u, mul_pow, ← pow_mul]
        have hz : MvPowerSeries.coeff (Finsupp.single () (n - i)) (u ^ k) = 0 := by
          change coeff (n - i) (u ^ k) = 0
          rw [hpow, coeff_X_pow_mul', if_neg h2k]
        exact hk (by rw [hz, mul_zero])
    rw [h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        coeff i (1 - (X : ℚ⟦X⟧))⁻¹ * coeff j (u ^ k)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [← coeff_mul, hmul_subst]
  unfold a
  refine Finset.sum_congr rfl fun k hk => ?_
  have h2k : 2 * k ≤ n := by
    have := Finset.mem_range.mp hk; omega
  rw [coeff_X_pow_mul_inv k n, if_pos h2k, mul_comm]

private lemma quad_elim (x A u B : ℚ⟦X⟧)
    (hsub : u * (2 * u - 1) * B ^ 2 + (1 - 3 * u) * B = 1 - 2 * u)
    (h1X : (1 - x) * A = B)
    (hu1 : (1 - x) * u = x ^ 2) :
    (1 - x) * ((x ^ 2 * (2 * x ^ 2 + x - 1) * (1 - x)) * A ^ 2 +
      ((1 - x - 3 * x ^ 2) * (1 - x)) * A + (-(1 - x - 2 * x ^ 2))) = 0 := by
  have hmul : (1 - x) ^ 2 * (u * (2 * u - 1) * B ^ 2 + (1 - 3 * u) * B) =
      (1 - x) ^ 2 * (1 - 2 * u) := congrArg ((1 - x) ^ 2 * ·) hsub
  have hL1 : (1 - x) ^ 2 * (u * (2 * u - 1)) = x ^ 2 * (2 * x ^ 2 + x - 1) := by
    linear_combination (2 * (1 - x) * u + 2 * x ^ 2 - (1 - x)) * hu1
  have hL2 : (1 - x) ^ 2 * (1 - 3 * u) = (1 - x) * (1 - x - 3 * x ^ 2) := by
    linear_combination -3 * (1 - x) * hu1
  have hR : (1 - x) ^ 2 * (1 - 2 * u) = (1 - x) * (1 - x - 2 * x ^ 2) := by
    linear_combination -2 * (1 - x) * hu1
  have hmul' : (1 - x) ^ 2 * (u * (2 * u - 1)) * B ^ 2 +
      (1 - x) ^ 2 * (1 - 3 * u) * B = (1 - x) ^ 2 * (1 - 2 * u) := by
    linear_combination hmul
  rw [hL1, hL2, hR, ← h1X] at hmul'
  linear_combination hmul'

private lemma A_quad_eq (G : ℚ⟦X⟧)
    (hG : X * (2 * X - 1) * G ^ 2 + (1 - 3 * X) * G = 1 - 2 * X) :
    (X ^ 2 * (2 * X ^ 2 + X - 1) * (1 - X)) * (PowerSeries.mk (a G)) ^ 2 +
    ((1 - X - 3 * X ^ 2) * (1 - X)) * PowerSeries.mk (a G) +
    (-(1 - X - 2 * X ^ 2)) = 0 := by
  let u : ℚ⟦X⟧ := X ^ 2 * (1 - X)⁻¹
  have hu0 : constantCoeff u = 0 := by simp [u, map_mul, map_pow, constantCoeff_X]
  have hhas : HasSubst u := HasSubst.of_constantCoeff_zero hu0
  have hA : PowerSeries.mk (a G) = (1 - X)⁻¹ * PowerSeries.subst u G := A_eq_subst G
  have hsub := congrArg (PowerSeries.substAlgHom hhas) hG
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at hsub
  have hsubX : PowerSeries.substAlgHom hhas (X : ℚ⟦X⟧) = u := by
    rw [PowerSeries.coe_substAlgHom]
    exact PowerSeries.subst_X hhas
  rw [hsubX] at hsub
  have h1X : (1 - (X : ℚ⟦X⟧)) * PowerSeries.mk (a G) = PowerSeries.substAlgHom hhas G := by
    rw [hA, ← mul_assoc, inv_one_sub_X_mul, one_mul, PowerSeries.coe_substAlgHom]
  have hu1 : (1 - (X : ℚ⟦X⟧)) * u = X ^ 2 := by
    calc (1 - (X : ℚ⟦X⟧)) * (X ^ 2 * (1 - X)⁻¹)
        = X ^ 2 * ((1 - X) * (1 - X)⁻¹) := by ring
      _ = X ^ 2 := by rw [inv_one_sub_X_mul, mul_one]
  have hprod := quad_elim X (PowerSeries.mk (a G)) u (PowerSeries.substAlgHom hhas G) hsub h1X hu1
  have h1X_ne : (1 - (X : ℚ⟦X⟧)) ≠ 0 := by
    intro hz
    have := congrArg (coeff 0) hz
    simp [constantCoeff_X] at this
  exact (mul_eq_zero.mp hprod).resolve_left h1X_ne

private lemma deriv_X_pow (k : ℕ) :
    (d⁄dX ℚ) ((X : ℚ⟦X⟧) ^ k) = (k : ℚ) • (X : ℚ⟦X⟧) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, ih]
    have hDX : (d⁄dX ℚ) (X : ℚ⟦X⟧) = 1 := by
      ext n
      rw [coeff_derivative, coeff_X, coeff_one]
      cases n <;> simp
    rw [hDX, smul_eq_mul, smul_eq_mul, mul_one]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Algebra.smul_def, map_natCast]
      rw [pow_succ]
      push_cast
      ring

private lemma coeff_ofNat_mul (m : ℕ) [m.AtLeastTwo] (n : ℕ) (F : ℚ⟦X⟧) :
    coeff n ((OfNat.ofNat m : ℚ⟦X⟧) * F) = (OfNat.ofNat m : ℚ) * coeff n F := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

private lemma deriv_ofNat_mul (m : ℕ) [m.AtLeastTwo] (F : ℚ⟦X⟧) :
    (d⁄dX ℚ) ((OfNat.ofNat m : ℚ⟦X⟧) * F) = (OfNat.ofNat m : ℚ⟦X⟧) * (d⁄dX ℚ) F := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

private lemma deriv_ofNat (m : ℕ) [m.AtLeastTwo] :
    (d⁄dX ℚ) (OfNat.ofNat m : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧), ← map_natCast (algebraMap ℚ ℚ⟦X⟧), Derivation.map_algebraMap]

private lemma deriv_X_eq : (d⁄dX ℚ) (X : ℚ⟦X⟧) = 1 := by
  ext n
  rw [coeff_derivative, coeff_X, coeff_one]
  cases n <;> simp

private lemma coeff_X_pow_mul_self (k n : ℕ) (F : ℚ⟦X⟧) (h : k ≤ n) :
    coeff n ((X : ℚ⟦X⟧) ^ k * F) = coeff (n - k) F := by
  rw [coeff_X_pow_mul', if_pos h]

private lemma coeff_X_pow_mul_deriv (k n : ℕ) (F : ℚ⟦X⟧) (h : k ≤ n) :
    coeff n ((X : ℚ⟦X⟧) ^ (k + 1) * (d⁄dX ℚ) F) = ((n : ℚ) - (k : ℚ)) * coeff (n - k) F := by
  by_cases hk : k + 1 ≤ n
  · rw [coeff_X_pow_mul_self (k + 1) n _ hk, coeff_derivative]
    have h1 : n - (k + 1) + 1 = n - k := by omega
    rw [h1, mul_comm]
    congr 1
    have hsub : ((n - (k + 1) : ℕ) : ℚ) = (n : ℚ) - ((k + 1 : ℕ) : ℚ) := Nat.cast_sub hk
    rw [hsub]; push_cast; ring
  · have hnk : n = k := by omega
    subst hnk
    rw [coeff_X_pow_mul', if_neg (by omega)]
    ring

theorem sol_aux : ∀ G : ℚ⟦X⟧,
    X * (2 * X - 1) * G ^ 2 + (1 - 3 * X) * G = 1 - 2 * X →
    ∀ n : ℕ, 9 ≤ n →
      ((n : ℚ) + 2) * a G n + (-5 * (n : ℚ) - 5) * a G (n - 1) + (-2 * (n : ℚ) + 6) * a G (n - 2)
        + (38 * (n : ℚ) - 59) * a G (n - 3) + (-22 * (n : ℚ) + 41) * a G (n - 4)
        + (-88 * (n : ℚ) + 324) * a G (n - 5) + (57 * (n : ℚ) - 237) * a G (n - 6)
        + (87 * (n : ℚ) - 492) * a G (n - 7) + (-34 * (n : ℚ) + 196) * a G (n - 8)
        + (-32 * (n : ℚ) + 240) * a G (n - 9) = 0 := by
  intro G hG n hn
  let A : ℚ⟦X⟧ := PowerSeries.mk (a G)
  let P2 : ℚ⟦X⟧ := X ^ 2 * (2 * X ^ 2 + X - 1) * (1 - X)
  let P1 : ℚ⟦X⟧ := (1 - X - 3 * X ^ 2) * (1 - X)
  let P0 : ℚ⟦X⟧ := -(1 - X - 2 * X ^ 2)
  have hquad : P2 * A ^ 2 + P1 * A + P0 = 0 := A_quad_eq G hG
  let Δ : ℚ⟦X⟧ := P1 ^ 2 - 4 * P2 * P0
  let S : ℚ⟦X⟧ := 2 * P2 * A + P1
  have hS2 : S ^ 2 = Δ := by
    simp only [S, Δ]
    linear_combination 4 * P2 * hquad
  let D := d⁄dX ℚ
  have hD_S2 : D (S ^ 2) = D Δ := congrArg D hS2
  have hDS2_eq : D (S ^ 2) = 2 * S * D S := by
    rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
  rw [hDS2_eq] at hD_S2
  have hlin0 : 2 * Δ * D S = D Δ * S := by
    have hmul := congrArg (S * ·) hD_S2
    have : S * (2 * S * D S) = 2 * S ^ 2 * D S := by ring
    rw [this, hS2] at hmul
    linear_combination hmul
  have hDS : D S = 2 * P2 * D A + 2 * D P2 * A + D P1 := by
    dsimp only [D]
    have hS' : S = 2 * (P2 * A) + P1 := by simp only [S]; ring
    rw [hS', map_add, deriv_ofNat_mul, Derivation.leibniz]
    simp only [smul_eq_mul]; ring
  have hD_P2 : D P2 = -2 * X + 6 * X ^ 2 + 4 * X ^ 3 - 10 * X ^ 4 := by
    dsimp only [D]
    have hP2_exp : P2 = -X ^ 2 + 2 * X ^ 3 + X ^ 4 - 2 * X ^ 5 := by simp only [P2]; ring
    rw [hP2_exp]
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, smul_eq_mul, deriv_X_pow,
      Algebra.smul_def, map_natCast]
    rw [deriv_ofNat 2]
    norm_num; ring
  have hD_P1 : D P1 = -2 - 4 * X + 9 * X ^ 2 := by
    dsimp only [D]
    have hP1_exp : P1 = 1 - 2 * X - 2 * X ^ 2 + 3 * X ^ 3 := by simp only [P1]; ring
    rw [hP1_exp]
    simp only [map_sub, map_add, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      deriv_X_eq, deriv_X_pow, Algebra.smul_def, map_natCast]
    rw [deriv_ofNat 2, deriv_ofNat 3]
    norm_num; ring
  have hD_Δ : D Δ = -4 - 8 * X + 78 * X ^ 2 - 16 * X ^ 3 - 200 * X ^ 4 + 54 * X ^ 5 + 112 * X ^ 6 := by
    dsimp only [D]
    have hΔ_exp : Δ = 1 - 4 * X - 4 * X ^ 2 + 26 * X ^ 3 - 4 * X ^ 4 - 40 * X ^ 5 + 9 * X ^ 6 + 16 * X ^ 7 := by
      simp only [Δ, P1, P2, P0]; ring
    rw [hΔ_exp]
    simp only [map_sub, map_add, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      deriv_X_eq, deriv_X_pow, Algebra.smul_def, map_natCast]
    rw [deriv_ofNat 4, deriv_ofNat 26, deriv_ofNat 40, deriv_ofNat 9, deriv_ofNat 16]
    norm_num; ring
  let Q1 : ℚ⟦X⟧ := X - 5 * X ^ 2 - 2 * X ^ 3 + 38 * X ^ 4 - 22 * X ^ 5 - 88 * X ^ 6 +
    57 * X ^ 7 + 87 * X ^ 8 - 34 * X ^ 9 - 32 * X ^ 10
  let Q0 : ℚ⟦X⟧ := 2 - 10 * X + 2 * X ^ 2 + 55 * X ^ 3 - 47 * X ^ 4 - 116 * X ^ 5 +
    105 * X ^ 6 + 117 * X ^ 7 - 76 * X ^ 8 - 48 * X ^ 9
  let MR : ℚ⟦X⟧ := 2 - 7 * X - X ^ 2 + 20 * X ^ 3 + 5 * X ^ 4 - 31 * X ^ 5 -
    12 * X ^ 6 + 12 * X ^ 7
  have hfact : (4 * X * (X - 1)) * (Q1 * D A + Q0 * A - MR) = 0 := by
    rw [hDS] at hlin0
    have h4 : 4 * Δ * P2 * D A + (4 * Δ * D P2 - 2 * D Δ * P2) * A - (D Δ * P1 - 2 * Δ * D P1) = 0 := by
      simp only [S] at hlin0
      linear_combination hlin0
    have hpoly1 : 4 * Δ * P2 = 4 * X * (X - 1) * Q1 := by
      simp only [Δ, P1, P2, P0, Q1]; ring
    have hpoly0 : 4 * Δ * D P2 - 2 * D Δ * P2 = 4 * X * (X - 1) * Q0 := by
      rw [hD_P2, hD_Δ]; simp only [Δ, P1, P2, P0, Q0]; ring
    have hpolyR : D Δ * P1 - 2 * Δ * D P1 = 4 * X * (X - 1) * MR := by
      rw [hD_P1, hD_Δ]; simp only [Δ, P1, P2, P0, MR]; ring
    rw [hpoly1, hpoly0, hpolyR] at h4
    linear_combination h4
  have hfac_ne : (4 * (X : ℚ⟦X⟧) * (X - 1)) ≠ 0 := by
    intro hz
    have h1 := congrArg (coeff 1) hz
    have hexp : 4 * (X : ℚ⟦X⟧) * (X - 1) = 4 * X ^ 2 - 4 * X := by ring
    rw [hexp, map_sub, coeff_ofNat_mul, coeff_ofNat_mul, coeff_X_pow, coeff_X] at h1
    norm_num at h1
  have hODE : Q1 * D A + Q0 * A = MR := sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hfac_ne)
  have hcoeff := congrArg (coeff n) hODE
  have hMR0 : coeff n MR = 0 := by
    have hMR' : MR = (2 : ℚ) • (1 : ℚ⟦X⟧) - (7 : ℚ) • X - X ^ 2 + (20 : ℚ) • X ^ 3 + (5 : ℚ) • X ^ 4 -
        (31 : ℚ) • X ^ 5 - (12 : ℚ) • X ^ 6 + (12 : ℚ) • X ^ 7 := by
      simp only [MR, Algebra.smul_def, map_ofNat]; ring
    rw [hMR']
    simp only [map_sub, map_add, map_smul, coeff_one, coeff_X, coeff_X_pow]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    have h7 : n ≠ 7 := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  rw [hMR0] at hcoeff
  have hLHS : coeff n (Q1 * D A + Q0 * A) =
      ((n : ℚ) + 2) * a G n + (-5 * (n : ℚ) - 5) * a G (n - 1) + (-2 * (n : ℚ) + 6) * a G (n - 2)
        + (38 * (n : ℚ) - 59) * a G (n - 3) + (-22 * (n : ℚ) + 41) * a G (n - 4)
        + (-88 * (n : ℚ) + 324) * a G (n - 5) + (57 * (n : ℚ) - 237) * a G (n - 6)
        + (87 * (n : ℚ) - 492) * a G (n - 7) + (-34 * (n : ℚ) + 196) * a G (n - 8)
        + (-32 * (n : ℚ) + 240) * a G (n - 9) := by
    have hQ1A : Q1 * D A =
        X ^ 1 * D A - (5 : ℚ) • (X ^ 2 * D A) - (2 : ℚ) • (X ^ 3 * D A) + (38 : ℚ) • (X ^ 4 * D A) -
        (22 : ℚ) • (X ^ 5 * D A) - (88 : ℚ) • (X ^ 6 * D A) + (57 : ℚ) • (X ^ 7 * D A) +
        (87 : ℚ) • (X ^ 8 * D A) - (34 : ℚ) • (X ^ 9 * D A) - (32 : ℚ) • (X ^ 10 * D A) := by
      simp only [Q1, Algebra.smul_def, map_ofNat]; ring
    have hQ0A : Q0 * A =
        (2 : ℚ) • A - (10 : ℚ) • (X ^ 1 * A) + (2 : ℚ) • (X ^ 2 * A) + (55 : ℚ) • (X ^ 3 * A) -
        (47 : ℚ) • (X ^ 4 * A) - (116 : ℚ) • (X ^ 5 * A) + (105 : ℚ) • (X ^ 6 * A) +
        (117 : ℚ) • (X ^ 7 * A) - (76 : ℚ) • (X ^ 8 * A) - (48 : ℚ) • (X ^ 9 * A) := by
      simp only [Q0, Algebra.smul_def, map_ofNat]; ring
    rw [hQ1A, hQ0A]
    dsimp only [D]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    have hD0 := coeff_X_pow_mul_deriv 0 n A (by omega)
    have hD1 := coeff_X_pow_mul_deriv 1 n A (by omega)
    have hD2 := coeff_X_pow_mul_deriv 2 n A (by omega)
    have hD3 := coeff_X_pow_mul_deriv 3 n A (by omega)
    have hD4 := coeff_X_pow_mul_deriv 4 n A (by omega)
    have hD5 := coeff_X_pow_mul_deriv 5 n A (by omega)
    have hD6 := coeff_X_pow_mul_deriv 6 n A (by omega)
    have hD7 := coeff_X_pow_mul_deriv 7 n A (by omega)
    have hD8 := coeff_X_pow_mul_deriv 8 n A (by omega)
    have hD9 := coeff_X_pow_mul_deriv 9 n A (by omega)
    have hA1 := coeff_X_pow_mul_self 1 n A (by omega)
    have hA2 := coeff_X_pow_mul_self 2 n A (by omega)
    have hA3 := coeff_X_pow_mul_self 3 n A (by omega)
    have hA4 := coeff_X_pow_mul_self 4 n A (by omega)
    have hA5 := coeff_X_pow_mul_self 5 n A (by omega)
    have hA6 := coeff_X_pow_mul_self 6 n A (by omega)
    have hA7 := coeff_X_pow_mul_self 7 n A (by omega)
    have hA8 := coeff_X_pow_mul_self 8 n A (by omega)
    have hA9 := coeff_X_pow_mul_self 9 n A (by omega)
    dsimp only [Nat.reduceAdd] at hD0 hD1 hD2 hD3 hD4 hD5 hD6 hD7 hD8 hD9
    rw [hD0, hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9,
      hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9]
    simp only [A, coeff_mk, Nat.sub_zero]
    push_cast
    ring
  rw [← hLHS]
  exact hcoeff


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a186341_c2.main := OMA.P1.sol_aux
