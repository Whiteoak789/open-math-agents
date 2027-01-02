import OMAStatements.S_mo_360463_c2

open OMA.S_mo_360463_c2
open PowerSeries Finset
open scoped TensorProduct PowerSeries CharTwo

namespace OMA.P_mo_360463_c2

abbrev T := DualSteenrod ⊗[F₂] HomologyMO
instance : CharP T 2 := (Algebra.charP_iff F₂ T 2).mp inferInstance

noncomputable abbrev l : DualSteenrod →+* T := Algebra.TensorProduct.includeLeftRingHom
noncomputable abbrev r : HomologyMO →+* T := Algebra.TensorProduct.includeRight.toRingHom

theorem cp {A : Type*} [CommRing A] [CharP A 2] (f : A⟦X⟧) (j n : ℕ) :
    coeff n (f ^ (2 ^ j)) = if 2 ^ j ∣ n then coeff (n / 2 ^ j) f ^ (2 ^ j) else 0 := by
  have h := MvPowerSeries.map_iterateFrobenius_expand (p := 2) (by decide : 2 ≠ 0) f j
  change (PowerSeries.expand (2 ^ j) (by positivity) f).map (iterateFrobenius A 2 j) = _ at h
  rw [← h, coeff_map, coeff_expand]
  split_ifs <;> simp [iterateFrobenius_def]

theorem csub {A : Type*} [CommRing A] {x : A⟦X⟧} (hx : x.constantCoeff = 0)
    (f : A⟦X⟧) (n : ℕ) :
    coeff n (f.subst x) = ∑ k ∈ range (n + 1), coeff k f * coeff n (x ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hx), finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · simp [smul_eq_mul]
  · intro k hk
    by_contra h
    apply hk
    change coeff k f • coeff n (x ^ k) = 0
    rw [coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast (show n < k by simpa using h))
      (le_order_pow_of_constantCoeff_eq_zero k hx)), smul_zero]

noncomputable def sparse {A : Type*} [CommRing A] (a : ℕ → A) : A⟦X⟧ :=
  PowerSeries.mk fun n => ∑ i ∈ range (n + 1), if 2 ^ i = n then a i else 0

theorem sparse_coeff {A : Type*} [CommRing A] (a : ℕ → A) (i : ℕ) :
    coeff (2 ^ i) (sparse a) = a i := by
  rw [sparse, coeff_mk, sum_eq_single i]
  · simp
  · intro k hk hki
    simp [show 2 ^ k ≠ (2 : ℕ) ^ i by
      exact fun h => hki (Nat.pow_right_injective (by decide : 2 ≤ 2) h)]
  · exact fun h => (h (mem_range.mpr (by have := Nat.lt_two_pow_self (n := i); omega))).elim

theorem sparse_zero {A : Type*} [CommRing A] (a : ℕ → A) {n : ℕ}
    (h : ∀ i : ℕ, 2 ^ i ≠ n) : coeff n (sparse a) = 0 := by
  simp [sparse, h, coeff_mk]

theorem sparse_const {A : Type*} [CommRing A] (a : ℕ → A) :
    (sparse a).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  exact sparse_zero a (fun i => pow_ne_zero i (by decide))

theorem sparse_deriv {A : Type*} [CommRing A] [CharP A 2] (a : ℕ → A)
    (ha : a 0 = 1) : derivative A (sparse a) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative]
  cases n with
  | zero => have h := sparse_coeff a 0
            simpa [show coeff 1 (sparse a) = a 0 from h] using ha
  | succ n =>
    simp only [coeff_one, Nat.succ_ne_zero, if_false]
    by_cases h : ∃ i : ℕ, 2 ^ i = n + 2
    · obtain ⟨i, hi⟩ := h
      cases i with
      | zero => simp at hi
      | succ i =>
        rw [← Nat.cast_succ]
        change coeff (n + 2) (sparse a) * ((n + 2 : ℕ) : A) = 0
        rw [← hi, Nat.cast_pow, CharP.cast_eq_zero A 2, zero_pow (Nat.succ_ne_zero _), mul_zero]
    · rw [sparse_zero a (by simpa using h), zero_mul]

noncomputable abbrev B : HomologyMO⟦X⟧ := PowerSeries.mk b
noncomputable abbrev N : HomologyMO⟦X⟧ := PowerSeries.mk z

theorem b_const : B.constantCoeff = 1 := by rw [← coeff_zero_eq_constantCoeff, coeff_mk, b]

theorem nb : N * B = derivative HomologyMO (X * B) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_succ_X_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  cases n with
  | zero => simp [b, z]
  | succ n =>
    rw [sum_range_succ, sum_range_succ', Nat.sub_self, b, mul_one]
    simp only [Nat.sub_zero, z.eq_1, one_mul]
    have hz := z.eq_2 n
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => b (n - k) * z (k + 1)) n] at hz
    rw [hz]
    simp_rw [show ∀ k : ℕ, n + 1 - (k + 1) = n - k by omega,
      mul_comm (z (_ + 1)) (b _)]
    linear_combination CharTwo.add_self_eq_zero
      (∑ k ∈ range n, b (n - k) * z (k + 1))

theorem dmap {A D : Type*} [CommRing A] [CommRing D] (f : A →+* D) (g : A⟦X⟧) :
    (derivative A g).map f = derivative D (g.map f) := by
  ext n
  simp only [coeff_map, coeff_derivative, map_mul, map_natCast, map_add, map_one]


theorem d2 {A : Type*} [CommRing A] [CharP A 2] (f : A⟦X⟧) :
    derivative A (derivative A f) = 0 := by
  ext n
  simp only [coeff_derivative, map_zero]
  have h : ((n + 1 : ℕ) : A) * ((n + 2 : ℕ) : A) = 0 := by
    rcases Nat.even_or_odd (n + 1) with ⟨k,h⟩ | ⟨k,h⟩
    · rw [h, Nat.cast_add, CharTwo.add_self_eq_zero, zero_mul]
    · have e : n + 2 = 2 * (k + 1) := by omega
      rw [e, Nat.cast_mul, CharP.cast_eq_zero A 2, zero_mul, mul_zero]
  rw [← Nat.cast_succ, ← Nat.cast_succ]
  change coeff (n + 2) f * ((n + 2 : ℕ) : A) * ((n + 1 : ℕ) : A) = 0
  rw [mul_assoc, mul_comm _ ((n + 1 : ℕ) : A), h, mul_zero]

set_option maxHeartbeats 600000 in
theorem z_double (n : ℕ) : z (2 * n) = z n ^ 2 := by
  have hu : IsUnit B := isUnit_iff_constantCoeff.mpr (b_const ▸ isUnit_one)
  have he := congrArg (derivative HomologyMO) nb
  rw [Derivation.leibniz, d2] at he
  have hB : X * derivative HomologyMO B = (N - 1) * B := by
    rw [sub_mul, one_mul, nb, Derivation.leibniz, derivative_X]
    simp [smul_eq_mul]
  have he' : B * derivative HomologyMO N = -(N * derivative HomologyMO B) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [smul_eq_mul, add_comm] using he
  have H : X * derivative HomologyMO N = N - N ^ 2 := by
    apply hu.mul_left_inj.mp
    calc
      (X * derivative HomologyMO N) * B = X * (-(N * derivative HomologyMO B)) := by
        rw [mul_assoc, mul_comm (derivative HomologyMO N) B, he']
      _ = (N - N ^ 2) * B := by
        rw [mul_neg, mul_left_comm X, hB]
        ring
  have hc := congrArg (coeff (2 * n)) H
  cases n with
  | zero => simp [z]
  | succ n =>
    have e : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have hsq := cp N 1 (2 * (n + 1))
    norm_num only [pow_one] at hsq
    rw [if_pos (dvd_mul_right 2 _), Nat.mul_div_cancel_left _ (by decide)] at hsq
    nth_rw 1 [e] at hc
    rw [coeff_succ_X_mul, coeff_derivative, ← Nat.cast_succ, ← e, map_sub, hsq] at hc
    change coeff (2 * (n + 1)) N * (((2 * (n + 1) : ℕ) : HomologyMO)) = _ at hc
    rw [Nat.cast_mul, CharP.cast_eq_zero HomologyMO 2, zero_mul, mul_zero] at hc
    simpa only [coeff_mk] using (sub_eq_zero.mp hc.symm)

theorem z_scale (i n : ℕ) : z (2 ^ i * n) = z n ^ (2 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, z_double, ih, ← pow_mul, mul_comm (2 ^ i) 2]

theorem diag {A : Type*} [CommRing A] [CharP A 2] {x : A⟦X⟧}
    (h0 : x.constantCoeff = 0) (h1 : derivative A x = 1) (j k : ℕ) :
    coeff (2 ^ j - 1) (x ^ k) = if k = 2 ^ j - 1 then 1 else 0 := by
  haveI : CharP A⟦X⟧ 2 := charP_of_injective_ringHom (f := PowerSeries.C) C_injective 2
  induction j generalizing k with
  | zero => cases k <;> simp [coeff_zero_eq_constantCoeff, h0]
  | succ j ih =>
    have hp : 0 < (2 : ℕ) ^ j := by positivity
    have e : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by rw [pow_succ']; omega
    rw [e]
    have h := congrArg (coeff (2 * (2 ^ j - 1))) (derivative_pow x k)
    rw [coeff_derivative] at h
    rw [Nat.cast_mul,
      CharP.cast_eq_zero A 2, zero_mul, zero_add, mul_one, h1, mul_one] at h
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [h, hm]
      simp [CharTwo.add_self_eq_zero,
        show m + m ≠ 2 * (2 ^ j - 1) + 1 by omega]
    · have hm' : k = m + m + 1 := by omega
      rw [h, hm']
      have he : (m + m + 1 : A⟦X⟧) = 1 := by simp [CharTwo.add_self_eq_zero]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, he, one_mul]
      have em : m + m + 1 - 1 = m * 2 := by omega
      rw [em, pow_mul, show (2 : ℕ) = 2 ^ 1 by decide, cp (x ^ m) 1]
      norm_num only [pow_one]
      rw [if_pos (dvd_mul_right 2 _), Nat.mul_div_cancel_left _ (by decide), ih]
      split <;> simp_all <;> omega


theorem sparse_weight {A : Type*} [CommRing A] (a f : ℕ → A) (n : ℕ) :
    ∑ k ∈ range (n + 1), coeff k (sparse a) * f k =
    ∑ i ∈ range (n + 1), if 2 ^ i ≤ n then a i * f (2 ^ i) else 0 := by
  simp only [sparse, coeff_mk, sum_mul]
  have h : ∀ k ∈ range (n + 1),
      ∑ i ∈ range (k + 1), (if 2 ^ i = k then a i else 0) * f k =
      ∑ i ∈ range (n + 1), (if 2 ^ i = k then a i else 0) * f k := by
    intro k hk
    apply sum_subset (range_mono (by simpa using hk))
    intro i hi hik
    rw [if_neg (by
      intro e
      have := Nat.lt_two_pow_self (n := i)
      simp only [mem_range, not_lt] at hik
      omega), zero_mul]
  rw [sum_congr rfl h, sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases h : 2 ^ i ≤ n
  · rw [if_pos h, sum_eq_single (2 ^ i)]
    · simp
    · intro k hk hne
      simp [Ne.symm hne]
    · simp [mem_range, h]
  · rw [if_neg h]
    apply sum_eq_zero
    intro k hk
    simp [show 2 ^ i ≠ k by simp only [mem_range] at hk; omega]

theorem weight_pow {A : Type*} [CommRing A] (a f : ℕ → A) (j : ℕ) :
    ∑ k ∈ range (2 ^ j + 1), coeff k (sparse a) * f k =
      ∑ i ∈ range (j + 1), a i * f (2 ^ i) := by
  rw [sparse_weight]
  symm
  apply Eq.trans (sum_congr rfl (fun i hi => (if_pos
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).2 (by simpa using hi))).symm))
  apply sum_subset (range_mono (by have := Nat.lt_two_pow_self (n := j); omega))
  intro i hi hj
  rw [if_neg]
  simpa [Nat.pow_le_pow_iff_right (by decide : 1 < 2), mem_range] using hj

theorem power_split {j i : ℕ} (h : i ≤ j) :
    (2 : ℕ) ^ i ∣ 2 ^ j ∧ 2 ^ j / 2 ^ i = 2 ^ (j - i) := by
  have e : (2 : ℕ) ^ j = 2 ^ i * 2 ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  constructor
  · exact ⟨_, e⟩
  · exact e ▸ Nat.mul_div_cancel_left _ (by positivity)

noncomputable abbrev S : T⟦X⟧ := sparse (l ∘ xi)
noncomputable abbrev Y : T⟦X⟧ := sparse (l ∘ zeta)

theorem inverse : Y.subst S = X := by
  apply PowerSeries.ext
  intro n
  rw [csub (sparse_const _)]
  by_cases h : ∃ j : ℕ, 2 ^ j = n
  · obtain ⟨j, rfl⟩ := h
    rw [weight_pow]
    have hsum : ∀ i ∈ range (j + 1), coeff (2 ^ j) (S ^ (2 ^ i)) =
        (l (xi (j - i))) ^ (2 ^ i) := by
      intro i hi
      have h := power_split (show i ≤ j by simpa using hi)
      rw [cp, if_pos h.1, h.2, sparse_coeff]
      rfl
    simp_rw [sum_congr rfl (fun i hi => congrArg (fun c => (l ∘ zeta) i * c) (hsum i hi))]
    cases j with
    | zero => simp [zeta.eq_1, xi, coeff_X, Algebra.TensorProduct.one_def]
    | succ j =>
      rw [sum_range_succ]
      simp only [Function.comp_apply, Nat.sub_self, xi.eq_1, map_one, one_pow, mul_one]
      have hh := zeta.eq_2 j
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => zeta k * xi (j + 1 - k) ^ (2 ^ k)) (j + 1)] at hh
      rw [hh, map_sum]
      simp only [map_mul, map_pow, CharTwo.add_self_eq_zero, coeff_X]
      have hj : (2 : ℕ) ^ (j + 1) ≠ 1 := by rw [pow_succ']; have := Nat.two_pow_pos j; omega
      simp [hj]
  · rw [sparse_weight, coeff_X, if_neg (fun e => h ⟨0, by simpa using e.symm⟩)]
    apply sum_eq_zero
    intro i hi
    split_ifs
    · rw [cp]
      split_ifs with hd
      · rw [sparse_zero]
        · simp
        · intro k hk
          apply h
          use i + k
          rw [pow_add, hk, Nat.mul_div_cancel' hd]
      · simp
    · rfl

theorem mapS : xiSeries.map l = S := by
  apply PowerSeries.ext
  intro n
  simp [coeff_map, xiSeries, sparse, coeff_mk, map_sum, apply_ite]

theorem coact_series :
    ((X * B).map rho.toRingHom) = ( (X * B).map r ).subst S := by
  apply PowerSeries.ext
  intro n
  rw [csub (sparse_const _), coeff_map]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mk, sum_range_succ']
    simp only [coeff_map, coeff_succ_X_mul, coeff_mk, map_mul, map_X,
      coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X,
      zero_mul, mul_zero, add_zero]
    cases n with
    | zero =>
      have h := sparse_coeff (l ∘ xi) 0
      change coeff 1 S = l (xi 0) at h
      simp [b, h, xi, Algebra.TensorProduct.one_def]
    | succ n =>
      change rho (MvPolynomial.X n) = _
      simp only [rho, MvPolynomial.aeval_X]
      apply sum_congr rfl
      intro k hk
      change _ = r (b k) * coeff (n + 2) (S ^ (k + 1))
      rw [← mapS, ← map_pow, coeff_map, mul_comm]
      change _ = (_ ⊗ₜ[F₂] (1 : HomologyMO)) * ((1 : DualSteenrod) ⊗ₜ[F₂] b k)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]


theorem coact_newton :
    S * (N.map rho.toRingHom) = X * ((N.map r).subst S) := by
  have hs : HasSubst S := HasSubst.of_constantCoeff_zero (sparse_const _)
  have hd := congrArg (derivative T) coact_series
  rw [← dmap, ← nb, map_mul, derivative_subst hs, ← dmap, ← nb,
    map_mul, subst_mul hs, sparse_deriv (l ∘ xi) (show l (xi 0) = 1 by rw [xi, map_one]), mul_one] at hd
  have hb : X * (B.map rho.toRingHom) = S * ((B.map r).subst S) := by
    simpa only [map_mul, map_X, subst_mul hs, subst_X hs] using coact_series
  have hu : IsUnit (B.map rho.toRingHom) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_mk, b, map_one]
    exact isUnit_one
  apply hu.mul_left_inj.mp
  calc
    (S * (N.map rho.toRingHom)) * (B.map rho.toRingHom) =
        ((N.map r).subst S) * (S * ((B.map r).subst S)) := by
      rw [mul_assoc, hd]
      ac_rfl
    _ = (X * ((N.map r).subst S)) * (B.map rho.toRingHom) := by rw [← hb]; ac_rfl

noncomputable def shift (g : T⟦X⟧) : T⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) g

theorem shift_eq (g : T⟦X⟧) (hg : g.constantCoeff = 0) : X * shift g = g := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff, hg]
  | succ n => rw [coeff_succ_X_mul, shift, coeff_mk]

theorem cancelS (v w : T⟦X⟧) (h : S * v = S * w) : v = w := by
  have hu : IsUnit (shift S) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [← coeff_zero_eq_constantCoeff, shift, coeff_mk]
    have e := sparse_coeff (l ∘ xi) 0
    rw [show coeff 1 S = l (xi 0) from e, xi, map_one]
    exact isUnit_one
  rw [← shift_eq S (sparse_const _), mul_assoc, mul_assoc, X_mul_inj] at h
  exact hu.mul_right_inj.mp h

theorem shift_subst :
    (N.map rho.toRingHom) = (shift (Y * N.map r)).subst S := by
  apply cancelS
  rw [coact_newton]
  have h := congrArg (fun g : T⟦X⟧ => g.subst S)
    (shift_eq (Y * N.map r) (by simp [sparse_const]))
  have hs : HasSubst S := HasSubst.of_constantCoeff_zero (sparse_const _)
  simpa only [subst_mul hs, subst_X hs, inverse] using h.symm

theorem main_eq (j : ℕ) : rho (z (2 ^ j - 1)) =
    ∑ i ∈ range (j + 1), zeta i ⊗ₜ[F₂] (z (2 ^ (j - i) - 1) ^ (2 ^ i)) := by
  have h := congrArg (coeff (2 ^ j - 1)) shift_subst
  have hd := sparse_deriv (l ∘ xi) (show l (xi 0) = 1 by rw [xi, map_one])
  rw [coeff_map, coeff_mk, csub (sparse_const _)] at h
  simp_rw [diag (sparse_const _) hd j, mul_ite, mul_one, mul_zero] at h
  rw [sum_ite_eq', if_pos (mem_range.mpr (Nat.lt_succ_self _)), shift, coeff_mk] at h
  have ep : 2 ^ j - 1 + 1 = 2 ^ j := by have := Nat.two_pow_pos j; omega
  rw [ep, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, weight_pow] at h
  change rho.toRingHom _ = _
  rw [h]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ j := by simpa using hi
  have e : (2 : ℕ) ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hi']
  rw [coeff_map, coeff_mk, e, z_scale]
  change (_ ⊗ₜ[F₂] (1 : HomologyMO)) * ((1 : DualSteenrod) ⊗ₜ[F₂] _) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end OMA.P_mo_360463_c2

theorem OMA.solution : type_of% @OMA.S_mo_360463_c2.main :=
  OMA.P_mo_360463_c2.main_eq
