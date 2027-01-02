import OMAStatements.S_mo_429681_c3

open scoped UpperHalfPlane MatrixGroups Manifold Real
open Complex Polynomial Filter Topology
open OMA.S_mo_429681_c3

namespace OMA.P_mo_429681_c3

-- Part 1: Formal power series existence and uniqueness

lemma formalTheta_constantCoeff : PowerSeries.constantCoeff formalTheta = 1 := by
  simp [formalTheta, PowerSeries.constantCoeff_mk]

lemma powerSeries_eq_of_pow_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {B₁ B₂ : PowerSeries R} {d : ℕ} (hd : 0 < d)
    (h1 : PowerSeries.constantCoeff B₁ = 1) (h2 : PowerSeries.constantCoeff B₂ = 1)
    (hpow : B₁ ^ d = B₂ ^ d) : B₁ = B₂ := by
  have hsub : (B₁ - B₂) * ∑ i ∈ Finset.range d, B₁ ^ i * B₂ ^ (d - 1 - i) = 0 := by
    rw [mul_comm, geom_sum₂_mul, hpow, sub_self]
  have hne : ∑ i ∈ Finset.range d, B₁ ^ i * B₂ ^ (d - 1 - i) ≠ 0 := by
    intro hz
    have hc := congrArg PowerSeries.constantCoeff hz
    simp only [map_sum, map_mul, map_pow, h1, h2, one_pow, mul_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, map_zero] at hc
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)

lemma coeff_pow_eq_of_lt {R : Type*} [CommRing R] (f g : PowerSeries R) (d n : ℕ)
    (h : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff n (f ^ d) = PowerSeries.coeff n (g ^ d) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≤ n := by omega
    have hp2 : p.2 ≤ n := by omega
    rw [ih p.1 (fun k hk => h k (le_trans hk hp1)), h p.2 hp2]

lemma coeff_pow_add_monomial {R : Type*} [CommRing R] (g : PowerSeries R) (n d : ℕ) (c : R)
    (hn : 0 < n) (hg0 : PowerSeries.constantCoeff g = 1) :
    PowerSeries.coeff n ((g + PowerSeries.monomial n c) ^ d) =
      PowerSeries.coeff n (g ^ d) + (d : R) * c := by
  induction d with
  | zero =>
    simp [Nat.ne_of_gt hn]
  | succ d ih =>
    rw [pow_succ, pow_succ, mul_add, map_add]
    have h1 : PowerSeries.coeff n (g ^ d * PowerSeries.monomial n c) = c := by
      rw [PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (0, n)]
      · simp [PowerSeries.coeff_monomial, PowerSeries.coeff_zero_eq_constantCoeff, hg0]
      · intro p hp hne
        have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hp2 : p.2 ≠ n := by
          intro h2; apply hne; ext <;> omega
        simp [PowerSeries.coeff_monomial, hp2]
      · simp
    have h3 : PowerSeries.coeff n (((g + PowerSeries.monomial n c) ^ d - g ^ d) * PowerSeries.monomial n c) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = n
      · have hp1 : p.1 = 0 := by omega
        have hmc0 : PowerSeries.constantCoeff (PowerSeries.monomial n c) = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]
          simp [Nat.ne_of_gt hn, Nat.ne_of_lt hn]
        rw [hp1, hp2]
        simp [PowerSeries.coeff_zero_eq_constantCoeff, hmc0]
      · simp [PowerSeries.coeff_monomial, hp2]
    have h4 : PowerSeries.coeff n ((g + PowerSeries.monomial n c) ^ d * PowerSeries.monomial n c) = c := by
      have : (g + PowerSeries.monomial n c) ^ d * PowerSeries.monomial n c =
          ((g + PowerSeries.monomial n c) ^ d - g ^ d) * PowerSeries.monomial n c +
          g ^ d * PowerSeries.monomial n c := by ring
      rw [this, map_add, h3, h1, zero_add]
    have h5 : PowerSeries.coeff n ((g + PowerSeries.monomial n c) ^ d * g) =
        PowerSeries.coeff n (g ^ d * g) + (d : R) * c := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hsplit : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 ((g + PowerSeries.monomial n c) ^ d) * PowerSeries.coeff p.2 g =
          PowerSeries.coeff p.1 (g ^ d) * PowerSeries.coeff p.2 g +
          if p = (n, 0) then (d : R) * c else 0 := by
        intro p hp
        have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = n
        · have hp2 : p.2 = 0 := by omega
          have hpeq : p = (n, 0) := Prod.ext hp1 hp2
          rw [hpeq, if_pos rfl]
          simp only [ih, PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_one]
        · have hpeq : p ≠ (n, 0) := fun h => hp1 (congrArg Prod.fst h)
          rw [if_neg hpeq, add_zero]
          have hce : PowerSeries.coeff p.1 ((g + PowerSeries.monomial n c) ^ d) =
              PowerSeries.coeff p.1 (g ^ d) := by
            apply coeff_pow_eq_of_lt
            intro k hk
            simp [PowerSeries.coeff_monomial, show k ≠ n by omega]
          rw [hce]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      simp
    rw [h5, h4]
    push_cast
    ring

noncomputable def nthRootCoeff (A : PowerSeries ℚ) (d : ℕ) : ℕ → ℚ :=
  Nat.strongRec fun n ih =>
    if hn : n = 0 then 1
    else
      let g : PowerSeries ℚ := PowerSeries.mk fun k => if hk : k < n then ih k hk else 0
      (PowerSeries.coeff n A - PowerSeries.coeff n (g ^ d)) / (d : ℚ)

lemma nthRootCoeff_zero (A : PowerSeries ℚ) (d : ℕ) : nthRootCoeff A d 0 = 1 := by
  unfold nthRootCoeff
  rw [Nat.strongRec_eq]
  simp

lemma exists_nthRoot (A : PowerSeries ℚ) (hA : PowerSeries.constantCoeff A = 1)
    {d : ℕ} (hd : 0 < d) :
    ∃ B : PowerSeries ℚ, PowerSeries.constantCoeff B = 1 ∧ B ^ d = A := by
  let B : PowerSeries ℚ := PowerSeries.mk (nthRootCoeff A d)
  refine ⟨B, by simp [B, nthRootCoeff_zero], ?_⟩
  ext n
  by_cases hn : n = 0
  · subst hn
    simp [PowerSeries.coeff_zero_eq_constantCoeff, B, nthRootCoeff_zero, hA]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let g : PowerSeries ℚ := PowerSeries.mk fun k => if k < n then nthRootCoeff A d k else 0
    have hg0 : PowerSeries.constantCoeff g = 1 := by
      simp [g, hn_pos, nthRootCoeff_zero]
    have hBeq : ∀ k ≤ n, PowerSeries.coeff k B =
        PowerSeries.coeff k (g + PowerSeries.monomial n (nthRootCoeff A d n)) := by
      intro k hk
      simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_monomial, B, g]
      by_cases hkn : k = n
      · subst hkn; simp
      · have hklt : k < n := lt_of_le_of_ne hk hkn
        simp [hklt, hkn]
    rw [coeff_pow_eq_of_lt B (g + PowerSeries.monomial n (nthRootCoeff A d n)) d n hBeq]
    rw [coeff_pow_add_monomial g n d (nthRootCoeff A d n) hn_pos hg0]
    have hdef : nthRootCoeff A d n = (PowerSeries.coeff n A - PowerSeries.coeff n (g ^ d)) / (d : ℚ) := by
      conv_lhs => unfold nthRootCoeff; rw [Nat.strongRec_eq]
      simp only [hn, ↓reduceDIte]
      rfl
    rw [hdef]
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    field_simp [hdq]
    ring

lemma existsUnique_isFormalThetaPow (r : ℚ) :
    ∃! B : PowerSeries ℚ, IsFormalThetaPow r B := by
  have hd : 0 < (2 * r).den := (2 * r).pos
  have huniq : ∀ B₁ B₂ : PowerSeries ℚ, IsFormalThetaPow r B₁ → IsFormalThetaPow r B₂ → B₁ = B₂ := by
    intro B₁ B₂ h1 h2
    unfold IsFormalThetaPow at h1 h2
    split_ifs at h1 h2 with hnum
    · exact powerSeries_eq_of_pow_eq hd h1.1 h2.1 (h1.2.trans h2.2.symm)
    · have hne : formalTheta ^ (-(2 * r).num).toNat ≠ 0 := by
        intro h0
        have hc := congrArg PowerSeries.constantCoeff h0
        simp [formalTheta_constantCoeff] at hc
      have hpow : B₁ ^ (2 * r).den = B₂ ^ (2 * r).den :=
        mul_right_cancel₀ hne (h1.2.trans h2.2.symm)
      exact powerSeries_eq_of_pow_eq hd h1.1 h2.1 hpow
  by_cases hnum : 0 ≤ (2 * r).num
  · have hA : PowerSeries.constantCoeff (formalTheta ^ (2 * r).num.toNat) = 1 := by
      simp [formalTheta_constantCoeff]
    rcases exists_nthRoot (formalTheta ^ (2 * r).num.toNat) hA hd with ⟨B, hB0, hBd⟩
    refine ⟨B, ⟨hB0, by rw [if_pos hnum]; exact hBd⟩, fun B' hB' => huniq B' B hB' ⟨hB0, by rw [if_pos hnum]; exact hBd⟩⟩
  · have hu : IsUnit (formalTheta ^ (-(2 * r).num).toNat) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [formalTheta_constantCoeff]
    rcases hu with ⟨u, hu⟩
    have hmul_u : (u : PowerSeries ℚ) * (↑u⁻¹ : PowerSeries ℚ) = 1 := by
      have := congrArg (fun x : (PowerSeries ℚ)ˣ => (x : PowerSeries ℚ)) (mul_inv_cancel u)
      simpa using this
    have hinv_u : (↑u⁻¹ : PowerSeries ℚ) * (u : PowerSeries ℚ) = 1 := by
      have := congrArg (fun x : (PowerSeries ℚ)ˣ => (x : PowerSeries ℚ)) (inv_mul_cancel u)
      simpa using this
    have hinv0 : PowerSeries.constantCoeff (↑u⁻¹ : PowerSeries ℚ) = 1 := by
      have hm := congrArg PowerSeries.constantCoeff hmul_u
      simp only [map_mul, map_one] at hm
      have hu0 : PowerSeries.constantCoeff (u : PowerSeries ℚ) = 1 := by
        rw [hu]; simp [formalTheta_constantCoeff]
      rw [hu0, one_mul] at hm
      exact hm
    rcases exists_nthRoot (↑u⁻¹ : PowerSeries ℚ) hinv0 hd with ⟨B, hB0, hBd⟩
    have hmul1 : B ^ (2 * r).den * formalTheta ^ (-(2 * r).num).toNat = 1 := by
      rw [hBd, ← hu]
      exact hinv_u
    have hB : IsFormalThetaPow r B := ⟨hB0, by rw [if_neg hnum]; exact hmul1⟩
    exact ⟨B, hB, fun B' hB' => huniq B' B hB' hB⟩

-- Part 2: Finite Jacobi triple product and holomorphic logarithm on the open unit disk

def IsPalindromic (P : Polynomial ℂ) (d : ℕ) : Prop :=
  (∀ k, d < k → P.coeff k = 0) ∧ ∀ k ≤ d, P.coeff (d - k) = P.coeff k

lemma isPalindromic_one : IsPalindromic 1 0 := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [coeff_one]; simp [Nat.ne_of_gt hk]
  · interval_cases k; rfl

lemma isPalindromic_quad (a : ℂ) :
    IsPalindromic ((1 + C a * X) * (X + C a)) 2 := by
  have hP : (1 + C a * X) * (X + C a) = C a + C (1 + a ^ 2) * X + C a * X ^ 2 := by
    simp only [map_add, map_one, map_pow]; ring
  rw [hP]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    have h0 : k ≠ 0 := by omega
    have h1 : 1 ≠ k := by omega
    have h2 : k ≠ 2 := by omega
    simp [h0, h1, h2]
  · interval_cases k <;> simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow] <;> norm_num

lemma isPalindromic_mul {P Q : Polynomial ℂ} {d₁ d₂ : ℕ}
    (hP : IsPalindromic P d₁) (hQ : IsPalindromic Q d₂) :
    IsPalindromic (P * Q) (d₁ + d₂) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : d₁ < p.1
    · rw [hP.1 p.1 h1, zero_mul]
    · have h2 : d₂ < p.2 := by omega
      rw [hQ.1 p.2 h2, mul_zero]
  · rw [coeff_mul, coeff_mul]
    have hrew : ∀ m ≤ d₁ + d₂,
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, P.coeff p.1 * Q.coeff p.2 =
        ∑ p ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun p => p.1 + p.2 = m),
          P.coeff p.1 * Q.coeff p.2 := by
      intro m _
      symm
      apply Finset.sum_subset
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hp.2
      · intro p hp hnot
        have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hsum, and_true,
          not_and_or, not_lt] at hnot
        rcases hnot with h1 | h2
        · rw [hP.1 p.1 (by omega), zero_mul]
        · rw [hQ.1 p.2 (by omega), mul_zero]
    rw [hrew (d₁ + d₂ - k) (Nat.sub_le _ _), hrew k hk]
    refine Finset.sum_nbij (fun p => (d₁ - p.1, d₂ - p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      ext <;> omega
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      refine ⟨(d₁ - q.1, d₂ - q.2), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · ext <;> simp <;> omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [hP.2 p.1 (by omega), hQ.2 p.2 (by omega)]

noncomputable def jacobiPoly (q : ℂ) (N : ℕ) : Polynomial ℂ :=
  ∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * m - 1)) * X) * (X + C (q ^ (2 * m - 1)))

lemma jacobiPoly_zero (q : ℂ) : jacobiPoly q 0 = 1 := by
  simp [jacobiPoly]

lemma jacobiPoly_succ (q : ℂ) (N : ℕ) :
    jacobiPoly q (N + 1) =
      jacobiPoly q N * ((1 + C (q ^ (2 * N + 1)) * X) * (X + C (q ^ (2 * N + 1)))) := by
  unfold jacobiPoly
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  have h2 : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
  rw [h2, mul_comm]

lemma jacobiPoly_isPalindromic (q : ℂ) (N : ℕ) : IsPalindromic (jacobiPoly q N) (2 * N) := by
  induction N with
  | zero => simpa [jacobiPoly_zero] using isPalindromic_one
  | succ N ih =>
    rw [jacobiPoly_succ, show 2 * (N + 1) = 2 * N + 2 by omega]
    exact isPalindromic_mul ih (isPalindromic_quad _)

lemma jacobiPoly_coeff_top (q : ℂ) (N : ℕ) : (jacobiPoly q N).coeff (2 * N) = q ^ (N ^ 2) := by
  induction N with
  | zero => simp [jacobiPoly_zero]
  | succ N ih =>
    rw [jacobiPoly_succ]
    have hP := jacobiPoly_isPalindromic q N
    have hQ := isPalindromic_quad (q ^ (2 * N + 1))
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, coeff_mul]
    rw [Finset.sum_eq_single (2 * N, 2)]
    · rw [ih]
      have hq2 : ((1 + C (q ^ (2 * N + 1)) * X) * (X + C (q ^ (2 * N + 1)))).coeff 2 = q ^ (2 * N + 1) := by
        have hrew : (1 + C (q ^ (2 * N + 1)) * X) * (X + C (q ^ (2 * N + 1))) =
            C (q ^ (2 * N + 1)) + C (1 + (q ^ (2 * N + 1)) ^ 2) * X + C (q ^ (2 * N + 1)) * X ^ 2 := by
          simp only [map_add, map_one, map_pow]; ring
        rw [hrew]; simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]; norm_num
      rw [hq2, ← pow_add]
      congr 1; ring
    · intro p hp hne
      have hsum : p.1 + p.2 = 2 * N + 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h1 : 2 * N < p.1
      · rw [hP.1 p.1 h1, zero_mul]
      · have h2 : 2 < p.2 := by
          by_contra hle
          apply hne; ext <;> omega
        rw [hQ.1 p.2 h2, mul_zero]
    · simp

lemma jacobiPoly_func_eq (q : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    (X + C (q ^ (2 * N - 1))) * (jacobiPoly q N).comp (C (q ^ 2) * X) =
      C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * X) * jacobiPoly q N := by
  unfold jacobiPoly
  rw [Polynomial.prod_comp]
  have hsplit : ∀ f g : ℕ → Polynomial ℂ,
      ∏ m ∈ Finset.Icc 1 N, (f m * g m) = (∏ m ∈ Finset.Icc 1 N, f m) * (∏ m ∈ Finset.Icc 1 N, g m) :=
    fun f g => Finset.prod_mul_distrib
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.C_comp,
    Polynomial.X_comp]
  rw [hsplit, hsplit]
  have hA : (1 + C q * X) * ∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * m - 1)) * (C (q ^ 2) * X)) =
      (1 + C (q ^ (2 * N + 1)) * X) * ∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * m - 1)) * X) := by
    have h1 : ∀ m ∈ Finset.Icc 1 N,
        1 + C (q ^ (2 * m - 1)) * (C (q ^ 2) * X) = 1 + C (q ^ (2 * (m + 1) - 1)) * X := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [← mul_assoc, ← map_mul, ← pow_add, show 2 * m - 1 + 2 = 2 * (m + 1) - 1 by omega]
    rw [Finset.prod_congr rfl h1]
    have hshift : ∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * (m + 1) - 1)) * X) =
        ∏ k ∈ Finset.Icc 2 (N + 1), (1 + C (q ^ (2 * k - 1)) * X) := by
      refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, by simp; omega, by omega⟩
      · intro m _; rfl
    rw [hshift]
    have hIcc1 : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hL : (1 + C q * X) * ∏ k ∈ Finset.Icc 2 (N + 1), (1 + C (q ^ (2 * k - 1)) * X) =
        ∏ k ∈ Finset.Icc 1 (N + 1), (1 + C (q ^ (2 * k - 1)) * X) := by
      rw [hIcc1, Finset.prod_insert (by simp)]
      simp
    rw [hL, hIcc2, Finset.prod_insert (by simp)]
    simp [show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
  have hB : (X + C (q ^ (2 * N - 1))) * ∏ m ∈ Finset.Icc 1 N, (C (q ^ 2) * X + C (q ^ (2 * m - 1))) =
      C (q ^ (2 * N - 1)) * (1 + C q * X) * ∏ m ∈ Finset.Icc 1 N, (X + C (q ^ (2 * m - 1))) := by
    have hIcc1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.prod_insert (by simp)]
    have hfirst : C (q ^ 2) * X + C (q ^ (2 * 1 - 1)) = C q * (1 + C q * X) := by
      simp only [pow_two, map_mul]; ring
    rw [hfirst]
    have hrest : ∏ m ∈ Finset.Icc 2 N, (C (q ^ 2) * X + C (q ^ (2 * m - 1))) =
        C (q ^ (2 * (N - 1))) * ∏ k ∈ Finset.Icc 1 (N - 1), (X + C (q ^ (2 * k - 1))) := by
      have hfac : ∀ m ∈ Finset.Icc 2 N,
          C (q ^ 2) * X + C (q ^ (2 * m - 1)) = C (q ^ 2) * (X + C (q ^ (2 * (m - 1) - 1))) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        rw [mul_add, ← map_mul, ← pow_add, show 2 + (2 * (m - 1) - 1) = 2 * m - 1 by omega]
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]
      have hcard : (Finset.Icc 2 N).card = N - 1 := by simp
      rw [hcard, ← map_pow, ← pow_mul]
      congr 1
      refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k + 1, by simp; omega, by omega⟩
      · intro m _; rfl
    rw [hrest]
    have hIccN : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hNnot : N ∉ Finset.Icc 1 (N - 1) := by simp; omega
    have hprodN : (X + C (q ^ (2 * N - 1))) * ∏ k ∈ Finset.Icc 1 (N - 1), (X + C (q ^ (2 * k - 1))) =
        ∏ k ∈ Finset.Icc 1 N, (X + C (q ^ (2 * k - 1))) := by
      rw [hIccN, Finset.prod_insert hNnot]
    have hpow : C q * C (q ^ (2 * (N - 1))) = C (q ^ (2 * N - 1)) := by
      rw [← map_mul, ← pow_succ', show 2 * (N - 1) + 1 = 2 * N - 1 by omega]
    calc (X + C (q ^ (2 * N - 1))) * (C q * (1 + C q * X) *
            (C (q ^ (2 * (N - 1))) * ∏ k ∈ Finset.Icc 1 (N - 1), (X + C (q ^ (2 * k - 1)))))
        = (C q * C (q ^ (2 * (N - 1)))) * (1 + C q * X) *
            ((X + C (q ^ (2 * N - 1))) * ∏ k ∈ Finset.Icc 1 (N - 1), (X + C (q ^ (2 * k - 1)))) := by ring
      _ = C (q ^ (2 * N - 1)) * (1 + C q * X) * ∏ k ∈ Finset.Icc 1 N, (X + C (q ^ (2 * k - 1))) := by
          rw [hpow, hprodN]
      _ = C (q ^ (2 * N - 1)) * (1 + C q * X) * ∏ m ∈ insert 1 (Finset.Icc 2 N), (X + C (q ^ (2 * m - 1))) := by
          rw [← hIcc1]
  calc (X + C (q ^ (2 * N - 1))) *
        ((∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * m - 1)) * (C (q ^ 2) * X))) *
          ∏ m ∈ Finset.Icc 1 N, (C (q ^ 2) * X + C (q ^ (2 * m - 1))))
      = (∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * m - 1)) * (C (q ^ 2) * X))) *
        ((X + C (q ^ (2 * N - 1))) *
          ∏ m ∈ Finset.Icc 1 N, (C (q ^ 2) * X + C (q ^ (2 * m - 1)))) := by ring
    _ = (∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * m - 1)) * (C (q ^ 2) * X))) *
        (C (q ^ (2 * N - 1)) * (1 + C q * X) *
          ∏ m ∈ Finset.Icc 1 N, (X + C (q ^ (2 * m - 1)))) := by rw [hB]
    _ = C (q ^ (2 * N - 1)) *
        ((1 + C q * X) * ∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * m - 1)) * (C (q ^ 2) * X))) *
        ∏ m ∈ Finset.Icc 1 N, (X + C (q ^ (2 * m - 1))) := by ring
    _ = C (q ^ (2 * N - 1)) *
        ((1 + C (q ^ (2 * N + 1)) * X) * ∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * m - 1)) * X)) *
        ∏ m ∈ Finset.Icc 1 N, (X + C (q ^ (2 * m - 1))) := by rw [hA]
    _ = C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * X) *
        ((∏ m ∈ Finset.Icc 1 N, (1 + C (q ^ (2 * m - 1)) * X)) *
          ∏ m ∈ Finset.Icc 1 N, (X + C (q ^ (2 * m - 1)))) := by ring

lemma coeff_comp_C_mul_X (P : Polynomial ℂ) (a : ℂ) (k : ℕ) :
    (P.comp (C a * X)).coeff k = a ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n b =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow]
    have h1 : C b * (C (a ^ n) * X ^ n) = C (b * a ^ n) * X ^ n := by
      rw [← mul_assoc, ← map_mul]
    rw [h1, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp [mul_comm]
    · have h' : n ≠ k := Ne.symm h
      simp [h, h']

lemma jacobiPoly_coeff_formula {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) (n : ℕ) (hn : n ≤ N) :
    (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k))) * (jacobiPoly q N).coeff (N + n) =
      q ^ (n ^ 2) *
        (∏ k ∈ Finset.Icc (N - n + 1) N, (1 - q ^ (2 * k))) *
        (∏ k ∈ Finset.Icc (N + n + 1) (2 * N), (1 - q ^ (2 * k))) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpoly : ∀ M : ℕ, jacobiPoly 0 M = X ^ M := by
      intro M
      induction M with
      | zero => simp [jacobiPoly_zero]
      | succ M ih =>
        rw [jacobiPoly_succ, ih]
        simp [pow_succ]
    rw [hpoly N]
    have hprod1 : ∏ k ∈ Finset.Icc 1 N, (1 - (0 : ℂ) ^ (2 * k)) = 1 := by
      apply Finset.prod_eq_one; intro k hk
      rw [Finset.mem_Icc] at hk; rw [zero_pow (by omega)]; ring
    have hprod2 : ∏ k ∈ Finset.Icc (N - n + 1) N, (1 - (0 : ℂ) ^ (2 * k)) = 1 := by
      apply Finset.prod_eq_one; intro k hk
      rw [Finset.mem_Icc] at hk; rw [zero_pow (by omega)]; ring
    have hprod3 : ∏ k ∈ Finset.Icc (N + n + 1) (2 * N), (1 - (0 : ℂ) ^ (2 * k)) = 1 := by
      apply Finset.prod_eq_one; intro k hk
      rw [Finset.mem_Icc] at hk; rw [zero_pow (by omega)]; ring
    rw [hprod1, hprod2, hprod3, one_mul, mul_one, mul_one, coeff_X_pow]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg (by omega), zero_pow (by positivity)]
  · by_cases hN0 : N = 0
    · subst hN0; have : n = 0 := by omega
      subst this; simp [jacobiPoly_zero]
    · have hN1 : 1 ≤ N := by omega
      have hrec : ∀ j, 1 ≤ j → j ≤ N →
          (1 - q ^ (2 * N + 2 * j)) * (jacobiPoly q N).coeff (N + j) =
            q ^ (2 * j - 1) * (1 - q ^ (2 * N - 2 * j + 2)) *
              (jacobiPoly q N).coeff (N + j - 1) := by
        intro j hj1 hjN
        have hfe := congrArg (fun P => P.coeff (N + j)) (jacobiPoly_func_eq q N hN1)
        have hNj : N + j = (N + j - 1) + 1 := by omega
        have hL : ((X + C (q ^ (2 * N - 1))) * (jacobiPoly q N).comp (C (q ^ 2) * X)).coeff (N + j) =
            q ^ (2 * (N + j - 1)) * (jacobiPoly q N).coeff (N + j - 1) +
            q ^ (2 * N - 1) * q ^ (2 * (N + j)) * (jacobiPoly q N).coeff (N + j) := by
          rw [add_mul, coeff_add, coeff_C_mul]
          have hX : (X * (jacobiPoly q N).comp (C (q ^ 2) * X)).coeff (N + j) =
              ((jacobiPoly q N).comp (C (q ^ 2) * X)).coeff (N + j - 1) := by
            conv_lhs => rw [hNj]
            exact coeff_X_mul _ _
          rw [hX, coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← pow_mul, ← pow_mul]
          ring
        have hR : (C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * X) * jacobiPoly q N).coeff (N + j) =
            q ^ (2 * N - 1) * (jacobiPoly q N).coeff (N + j) +
            q ^ (2 * N - 1) * q ^ (2 * N + 1) * (jacobiPoly q N).coeff (N + j - 1) := by
          have hrew : C (q ^ (2 * N - 1)) * (1 + C (q ^ (2 * N + 1)) * X) * jacobiPoly q N =
              C (q ^ (2 * N - 1)) * jacobiPoly q N +
              C (q ^ (2 * N - 1) * q ^ (2 * N + 1)) * (X * jacobiPoly q N) := by
            rw [map_mul]; ring
          rw [hrew, coeff_add, coeff_C_mul, coeff_C_mul]
          have hX : (X * jacobiPoly q N).coeff (N + j) = (jacobiPoly q N).coeff (N + j - 1) := by
            conv_lhs => rw [hNj]
            exact coeff_X_mul _ _
          rw [hX]
        rw [hL, hR] at hfe
        have hqpow : q ^ (2 * N - 1) ≠ 0 := pow_ne_zero _ hq0
        apply mul_left_cancel₀ hqpow
        have hp1 : q ^ (2 * N - 1) * q ^ (2 * j - 1) = q ^ (2 * (N + j - 1)) := by
          rw [← pow_add]; congr 1; omega
        have hp2 : q ^ (2 * N - 1) * q ^ (2 * j - 1) * q ^ (2 * N - 2 * j + 2) =
            q ^ (2 * N - 1) * q ^ (2 * N + 1) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hp3 : q ^ (2 * N - 1) * q ^ (2 * N + 2 * j) = q ^ (2 * N - 1) * q ^ (2 * (N + j)) := by
          congr 2; omega
        linear_combination -hfe - (jacobiPoly q N).coeff (N + j) * hp3 -
          (jacobiPoly q N).coeff (N + j - 1) * hp1 + (jacobiPoly q N).coeff (N + j - 1) * hp2
      have hback : ∀ d, d ≤ N →
          (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k))) * (jacobiPoly q N).coeff (N + (N - d)) =
            q ^ ((N - d) ^ 2) *
              (∏ k ∈ Finset.Icc (N - (N - d) + 1) N, (1 - q ^ (2 * k))) *
              (∏ k ∈ Finset.Icc (N + (N - d) + 1) (2 * N), (1 - q ^ (2 * k))) := by
        intro d
        induction d with
        | zero =>
          intro _
          simp only [Nat.sub_zero, show N + N = 2 * N by omega, jacobiPoly_coeff_top]
          have hI1 : Finset.Icc (N - N + 1) N = Finset.Icc 1 N := by congr 1; omega
          have hI2 : Finset.Icc (2 * N + 1) (2 * N) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hI1, hI2, Finset.prod_empty, mul_one, mul_comm]
        | succ d ih =>
          intro hd
          have ih' := ih (by omega)
          set j := N - d
          have hj1 : 1 ≤ j := by omega
          have hjN : j ≤ N := by omega
          have hsub : N - (d + 1) = j - 1 := by omega
          rw [hsub]
          have hfactor_ne : q ^ (2 * j - 1) * (1 - q ^ (2 * N - 2 * j + 2)) ≠ 0 := by
            apply mul_ne_zero (pow_ne_zero _ hq0)
            intro h0
            have h1 : q ^ (2 * N - 2 * j + 2) = 1 := sub_eq_zero.mp h0 |>.symm
            have hnrm := congrArg norm h1
            rw [norm_pow, norm_one] at hnrm
            have hlt : ‖q‖ ^ (2 * N - 2 * j + 2) < 1 :=
              pow_lt_one₀ (norm_nonneg q) hq (by omega)
            linarith
          apply mul_left_cancel₀ hfactor_ne
          have hrec_j := hrec j hj1 hjN
          have hLHS : q ^ (2 * j - 1) * (1 - q ^ (2 * N - 2 * j + 2)) *
              ((∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k))) * (jacobiPoly q N).coeff (N + (j - 1))) =
              (1 - q ^ (2 * N + 2 * j)) *
                ((∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k))) * (jacobiPoly q N).coeff (N + j)) := by
            have hidx : N + (j - 1) = N + j - 1 := by omega
            rw [hidx]
            linear_combination (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k))) * (-hrec_j)
          rw [hLHS, ih']
          have hpowj : q ^ (j ^ 2) = q ^ (2 * j - 1) * q ^ ((j - 1) ^ 2) := by
            rw [← pow_add]; congr 1
            have hm : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
            rcases hm with ⟨m, hm⟩
            rw [hm]
            have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
            have h2 : m + 1 - 1 = m := by omega
            rw [h1, h2]; ring
          have hIccA : Finset.Icc (N - j + 1) N = insert (N - j + 1) (Finset.Icc (N - (j - 1) + 1) N) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hAnot : N - j + 1 ∉ Finset.Icc (N - (j - 1) + 1) N := by simp; omega
          have hprodA : ∏ k ∈ Finset.Icc (N - j + 1) N, (1 - q ^ (2 * k)) =
              (1 - q ^ (2 * N - 2 * j + 2)) * ∏ k ∈ Finset.Icc (N - (j - 1) + 1) N, (1 - q ^ (2 * k)) := by
            rw [hIccA, Finset.prod_insert hAnot]
            rw [show 2 * (N - j + 1) = 2 * N - 2 * j + 2 by omega]
          have hIccB : Finset.Icc (N + (j - 1) + 1) (2 * N) =
              insert (N + j) (Finset.Icc (N + j + 1) (2 * N)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hBnot : N + j ∉ Finset.Icc (N + j + 1) (2 * N) := by simp
          have hprodB : ∏ k ∈ Finset.Icc (N + (j - 1) + 1) (2 * N), (1 - q ^ (2 * k)) =
              (1 - q ^ (2 * N + 2 * j)) * ∏ k ∈ Finset.Icc (N + j + 1) (2 * N), (1 - q ^ (2 * k)) := by
            rw [hIccB, Finset.prod_insert hBnot]
            rw [show 2 * (N + j) = 2 * N + 2 * j by omega]
          rw [hpowj, hprodA, hprodB]; ring
      have hfin := hback (N - n) (Nat.sub_le N n)
      rw [Nat.sub_sub_self hn] at hfin
      exact hfin

lemma finite_jacobi_triple_product {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    ∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) * (1 + q ^ (2 * k - 1)) ^ 2 =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        q ^ (n.natAbs ^ 2) *
          (∏ k ∈ Finset.Icc (N - n.natAbs + 1) N, (1 - q ^ (2 * k))) *
          (∏ k ∈ Finset.Icc (N + n.natAbs + 1) (2 * N), (1 - q ^ (2 * k))) := by
  have heval : (jacobiPoly q N).eval 1 = ∏ k ∈ Finset.Icc 1 N, (1 + q ^ (2 * k - 1)) ^ 2 := by
    unfold jacobiPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp; ring
  have hsum_eval : (jacobiPoly q N).eval 1 = ∑ k ∈ Finset.range (2 * N + 1), (jacobiPoly q N).coeff k := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt _ (Nat.lt_succ_self (2 * N)))]
    · simp
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact (jacobiPoly_isPalindromic q N).1
  rw [Finset.prod_mul_distrib, ← heval, hsum_eval, Finset.mul_sum]
  refine Finset.sum_nbij (fun k => (k : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
    omega
  · intro a _ b _ h; dsimp only at h; omega
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn
    refine ⟨(n + N).toNat, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]; omega
    · dsimp only; omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    have hpal := (jacobiPoly_isPalindromic q N).2
    have hcoeff : (jacobiPoly q N).coeff k = (jacobiPoly q N).coeff (N + ((k : ℤ) - (N : ℤ)).natAbs) := by
      by_cases hkn : N ≤ k
      · congr 1; omega
      · have hsym := hpal k (by omega)
        rw [← hsym]; congr 1; omega
    rw [hcoeff]
    exact jacobiPoly_coeff_formula hq N ((k : ℤ) - (N : ℤ)).natAbs (by omega)

noncomputable def thetaLogTerm (m : ℕ) (q : ℂ) : ℂ :=
  Complex.log (1 - q ^ (2 * (m + 1))) + 2 * Complex.log (1 + q ^ (2 * m + 1))

noncomputable def thetaLog (q : ℂ) : ℂ :=
  ∑' m : ℕ, thetaLogTerm m q

noncomputable def thetaDisk (q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (n.natAbs ^ 2)

lemma norm_log_one_add_le_of_le {w : ℂ} {r : ℝ} (hr : r < 1) (hw : ‖w‖ ≤ r) :
    ‖Complex.log (1 + w)‖ ≤ (1 + 1 / (2 * (1 - r))) * ‖w‖ := by
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw hr
  have h1 := Complex.norm_log_one_add_le hw1
  have hrpos : 0 < 1 - r := sub_pos.mpr hr
  have hle : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ 1 / (2 * (1 - r)) * ‖w‖ := by
    have h1r : (1 - ‖w‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ hrpos (sub_le_sub_left hw 1)
    have h2 : ‖w‖ ^ 2 ≤ ‖w‖ := by
      rw [sq]; exact mul_le_of_le_one_left (norm_nonneg w) (le_of_lt hw1)
    calc ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2
        ≤ ‖w‖ * (1 - r)⁻¹ / 2 := by gcongr
      _ = 1 / (2 * (1 - r)) * ‖w‖ := by field_simp [ne_of_gt hrpos]
  linarith

lemma norm_thetaLogTerm_le {q : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hq : ‖q‖ ≤ r) (m : ℕ) :
    ‖thetaLogTerm m q‖ ≤ 3 * (1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1) := by
  have hC : 0 ≤ 1 + 1 / (2 * (1 - r)) := by
    have : 0 < 1 - r := sub_pos.mpr hr1
    positivity
  have hq1 : ‖-q ^ (2 * (m + 1))‖ ≤ r := by
    rw [norm_neg, norm_pow]
    calc ‖q‖ ^ (2 * (m + 1)) ≤ r ^ (2 * (m + 1)) := pow_le_pow_left₀ (norm_nonneg q) hq _
      _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)
      _ = r := pow_one r
  have hq2 : ‖q ^ (2 * m + 1)‖ ≤ r := by
    rw [norm_pow]
    calc ‖q‖ ^ (2 * m + 1) ≤ r ^ (2 * m + 1) := pow_le_pow_left₀ (norm_nonneg q) hq _
      _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)
      _ = r := pow_one r
  have h1 : ‖Complex.log (1 - q ^ (2 * (m + 1)))‖ ≤ (1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1) := by
    rw [sub_eq_add_neg]
    calc ‖Complex.log (1 + -q ^ (2 * (m + 1)))‖
        ≤ (1 + 1 / (2 * (1 - r))) * ‖-q ^ (2 * (m + 1))‖ := norm_log_one_add_le_of_le hr1 hq1
      _ = (1 + 1 / (2 * (1 - r))) * ‖q‖ ^ (2 * (m + 1)) := by rw [norm_neg, norm_pow]
      _ ≤ (1 + 1 / (2 * (1 - r))) * r ^ (2 * (m + 1)) := by gcongr
      _ ≤ (1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)) hC
  have h2 : ‖Complex.log (1 + q ^ (2 * m + 1))‖ ≤ (1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1) := by
    calc ‖Complex.log (1 + q ^ (2 * m + 1))‖
        ≤ (1 + 1 / (2 * (1 - r))) * ‖q ^ (2 * m + 1)‖ := norm_log_one_add_le_of_le hr1 hq2
      _ = (1 + 1 / (2 * (1 - r))) * ‖q‖ ^ (2 * m + 1) := by rw [norm_pow]
      _ ≤ (1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1) := by gcongr
  unfold thetaLogTerm
  calc ‖Complex.log (1 - q ^ (2 * (m + 1))) + 2 * Complex.log (1 + q ^ (2 * m + 1))‖
      ≤ ‖Complex.log (1 - q ^ (2 * (m + 1)))‖ + ‖(2 : ℂ) * Complex.log (1 + q ^ (2 * m + 1))‖ :=
        norm_add_le _ _
    _ = ‖Complex.log (1 - q ^ (2 * (m + 1)))‖ + 2 * ‖Complex.log (1 + q ^ (2 * m + 1))‖ := by
        rw [norm_mul, Complex.norm_ofNat]
    _ ≤ (1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1) + 2 * ((1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1)) := by
        linarith
    _ = 3 * (1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1) := by ring

lemma summable_thetaLogTerm {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun m => thetaLogTerm m q) := by
  have hgeom : Summable (fun m : ℕ => 3 * (1 + 1 / (2 * (1 - ‖q‖))) * ‖q‖ ^ (2 * m + 1)) := by
    have h1 : Summable (fun m : ℕ => (‖q‖ ^ 2) ^ m) :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg q])
    have h2 : (fun m : ℕ => 3 * (1 + 1 / (2 * (1 - ‖q‖))) * ‖q‖ ^ (2 * m + 1)) =
        (fun m : ℕ => (3 * (1 + 1 / (2 * (1 - ‖q‖))) * ‖q‖) * (‖q‖ ^ 2) ^ m) := by
      ext m; rw [← pow_mul, pow_succ]; ring
    rw [h2]; exact h1.mul_left _
  exact Summable.of_norm_bounded hgeom (norm_thetaLogTerm_le (norm_nonneg q) hq le_rfl)

lemma thetaLog_zero : thetaLog 0 = 0 := by
  unfold thetaLog thetaLogTerm
  simp

lemma differentiableAt_thetaLogTerm (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (thetaLogTerm m) q := by
  unfold thetaLogTerm
  have h1 : 1 - q ^ (2 * (m + 1)) ∈ Complex.slitPlane := by
    left
    have hlt : ‖q ^ (2 * (m + 1))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hre : (q ^ (2 * (m + 1))).re ≤ ‖q ^ (2 * (m + 1))‖ := Complex.re_le_norm _
    simp only [sub_re, one_re]; linarith
  have h2 : 1 + q ^ (2 * m + 1) ∈ Complex.slitPlane := by
    left
    have hlt : ‖q ^ (2 * m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hre : -(q ^ (2 * m + 1)).re ≤ ‖q ^ (2 * m + 1)‖ := by
      have := Complex.re_le_norm (-(q ^ (2 * m + 1)))
      simpa using this
    simp only [add_re, one_re]; linarith
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => 1 - z ^ (2 * (m + 1))) q :=
    (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.pow (2 * (m + 1)))
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => 1 + z ^ (2 * m + 1)) q :=
    (differentiableAt_const (1 : ℂ)).add (differentiableAt_id.pow (2 * m + 1))
  exact (hd1.clog h1).add ((differentiableAt_const (2 : ℂ)).mul (hd2.clog h2))

lemma differentiableOn_thetaLog : DifferentiableOn ℂ thetaLog (Metric.ball 0 1) := by
  intro q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg q]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : ‖q‖ < r := by dsimp [r]; linarith
  have hgeom : Summable (fun m : ℕ => 3 * (1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1)) := by
    have h1 : Summable (fun m : ℕ => (r ^ 2) ^ m) :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith)
    have h2 : (fun m : ℕ => 3 * (1 + 1 / (2 * (1 - r))) * r ^ (2 * m + 1)) =
        (fun m : ℕ => (3 * (1 + 1 / (2 * (1 - r))) * r) * (r ^ 2) ^ m) := by
      ext m; rw [← pow_mul, pow_succ]; ring
    rw [h2]; exact h1.mul_left _
  have hunif : TendstoUniformlyOn
      (fun N : ℕ => fun z => ∑ m ∈ Finset.range N, thetaLogTerm m z)
      thetaLog atTop (Metric.ball 0 r) :=
    tendstoUniformlyOn_tsum_nat hgeom (f := fun m z => thetaLogTerm m z)
      (s := Metric.ball 0 r) fun m z hz => by
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact norm_thetaLogTerm_le hr0 hr1 (le_of_lt hz) m
  have hdiff_r : DifferentiableOn ℂ thetaLog (Metric.ball 0 r) := by
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn ?_ Metric.isOpen_ball
    filter_upwards with N
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz1 : ‖z‖ < 1 := lt_trans hz hr1
    exact (DifferentiableAt.fun_sum fun m _ => differentiableAt_thetaLogTerm m hz1).differentiableWithinAt
  have hmem : q ∈ Metric.ball 0 r := by rw [Metric.mem_ball, dist_zero_right]; exact hqr
  exact (hdiff_r.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableWithinAt

lemma norm_prod_one_sub_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∏ k ∈ s, (1 - a k)‖ ≤ Real.exp (∑ k ∈ s, ‖a k‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, norm_mul, Real.exp_add]
    have h1 : ‖1 - a i‖ ≤ Real.exp ‖a i‖ := by
      calc ‖1 - a i‖ ≤ ‖(1 : ℂ)‖ + ‖a i‖ := norm_sub_le _ _
        _ = 1 + ‖a i‖ := by simp
        _ ≤ Real.exp ‖a i‖ := by linarith [Real.add_one_le_exp ‖a i‖]
    exact mul_le_mul h1 ih (norm_nonneg _) (Real.exp_nonneg _)

lemma norm_prod_one_sub_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ k ∈ s, (1 - a k)) - 1‖ ≤ Real.exp (∑ k ∈ s, ‖a k‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
    have hrew : (1 - a i) * (∏ k ∈ s, (1 - a k)) - 1 =
        ((∏ k ∈ s, (1 - a k)) - 1) - a i * (∏ k ∈ s, (1 - a k)) := by ring
    rw [hrew]
    have h1 := norm_prod_one_sub_le s a
    have h2 : ‖a i‖ ≤ Real.exp ‖a i‖ - 1 := by linarith [Real.add_one_le_exp ‖a i‖]
    have h3 : ‖((∏ k ∈ s, (1 - a k)) - 1) - a i * (∏ k ∈ s, (1 - a k))‖ ≤
        ‖(∏ k ∈ s, (1 - a k)) - 1‖ + ‖a i‖ * ‖∏ k ∈ s, (1 - a k)‖ := by
      calc _ ≤ ‖(∏ k ∈ s, (1 - a k)) - 1‖ + ‖a i * (∏ k ∈ s, (1 - a k))‖ := norm_sub_le _ _
        _ = _ := by rw [norm_mul]
    have h4 : ‖a i‖ * ‖∏ k ∈ s, (1 - a k)‖ ≤ (Real.exp ‖a i‖ - 1) * Real.exp (∑ k ∈ s, ‖a k‖) :=
      mul_le_mul h2 h1 (norm_nonneg _) (by linarith [Real.add_one_le_exp ‖a i‖, norm_nonneg (a i)])
    linarith

lemma cexp_thetaLog_eq_thetaDisk {q : ℂ} (hq : ‖q‖ < 1) :
    cexp (thetaLog q) = thetaDisk q := by
  have hsumL := (summable_thetaLogTerm hq).hasSum
  have hlimL : Tendsto (fun N : ℕ => cexp (∑ m ∈ Finset.range N, thetaLogTerm m q))
      atTop (𝓝 (cexp (thetaLog q))) :=
    (Complex.continuous_exp.tendsto _).comp hsumL.tendsto_sum_nat
  have hL_eq : ∀ N : ℕ, cexp (∑ m ∈ Finset.range N, thetaLogTerm m q) =
      ∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) * (1 + q ^ (2 * k - 1)) ^ 2 := by
    intro N
    rw [Complex.exp_sum]
    refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
    · intro a _ b _ h; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, by simp; omega, by omega⟩
    · intro m _
      unfold thetaLogTerm
      rw [Complex.exp_add, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul]
      have hne1 : 1 - q ^ (2 * (m + 1)) ≠ 0 := by
        intro h0
        have h1 : q ^ (2 * (m + 1)) = 1 := sub_eq_zero.mp h0 |>.symm
        have := congrArg norm h1
        rw [norm_pow, norm_one] at this
        linarith [pow_lt_one₀ (norm_nonneg q) hq (show 2 * (m + 1) ≠ 0 by omega)]
      have hne2 : 1 + q ^ (2 * m + 1) ≠ 0 := by
        intro h0
        have h1 : q ^ (2 * m + 1) = -1 := eq_neg_of_add_eq_zero_right h0
        have := congrArg norm h1
        rw [norm_pow, norm_neg, norm_one] at this
        linarith [pow_lt_one₀ (norm_nonneg q) hq (show 2 * m + 1 ≠ 0 by omega)]
      rw [Complex.exp_log hne1, Complex.exp_log hne2]
      have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2m]
  set g : ℕ → ℤ → ℂ := fun N n =>
    if n ∈ Finset.Icc (-(N : ℤ)) N then
      q ^ (n.natAbs ^ 2) *
        (∏ k ∈ Finset.Icc (N - n.natAbs + 1) N, (1 - q ^ (2 * k))) *
        (∏ k ∈ Finset.Icc (N + n.natAbs + 1) (2 * N), (1 - q ^ (2 * k)))
    else 0
  have hRHS_eq : ∀ N : ℕ, cexp (∑ m ∈ Finset.range N, thetaLogTerm m q) = ∑' n : ℤ, g N n := by
    intro N
    rw [hL_eq N, finite_jacobi_triple_product hq N]
    rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only [g]; rw [if_pos hn]
    · intro n hn; dsimp only [g]; rw [if_neg hn]
  have hgeom2 : Summable (fun k : ℕ => ‖q‖ ^ (2 * k)) := by
    have : (fun k : ℕ => ‖q‖ ^ (2 * k)) = (fun k : ℕ => (‖q‖ ^ 2) ^ k) := by
      ext k; rw [pow_mul]
    rw [this]; exact summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg q])
  set C : ℝ := Real.exp (∑' k : ℕ, ‖q‖ ^ (2 * k))
  have hbound_prod : ∀ s : Finset ℕ, ‖∏ k ∈ s, (1 - q ^ (2 * k))‖ ≤ C := by
    intro s
    calc ‖∏ k ∈ s, (1 - q ^ (2 * k))‖
        ≤ Real.exp (∑ k ∈ s, ‖q ^ (2 * k)‖) := norm_prod_one_sub_le s _
      _ = Real.exp (∑ k ∈ s, ‖q‖ ^ (2 * k)) := by simp [norm_pow]
      _ ≤ Real.exp (∑' k : ℕ, ‖q‖ ^ (2 * k)) :=
        Real.exp_le_exp.mpr (hgeom2.sum_le_tsum s (fun _ _ => by positivity))
  have hbound_g : ∀ N n, ‖g N n‖ ≤ C ^ 2 * ‖q‖ ^ (n.natAbs ^ 2) := by
    intro N n
    dsimp only [g]
    split_ifs
    · rw [norm_mul, norm_mul, norm_pow]
      have h1 := hbound_prod (Finset.Icc (N - n.natAbs + 1) N)
      have h2 := hbound_prod (Finset.Icc (N + n.natAbs + 1) (2 * N))
      have hC0 : 0 ≤ C := Real.exp_nonneg _
      have hmul : ‖∏ k ∈ Finset.Icc (N - n.natAbs + 1) N, (1 - q ^ (2 * k))‖ *
          ‖∏ k ∈ Finset.Icc (N + n.natAbs + 1) (2 * N), (1 - q ^ (2 * k))‖ ≤ C ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) hC0
      calc ‖q‖ ^ (n.natAbs ^ 2) *
            ‖∏ k ∈ Finset.Icc (N - n.natAbs + 1) N, (1 - q ^ (2 * k))‖ *
            ‖∏ k ∈ Finset.Icc (N + n.natAbs + 1) (2 * N), (1 - q ^ (2 * k))‖
          = ‖q‖ ^ (n.natAbs ^ 2) *
            (‖∏ k ∈ Finset.Icc (N - n.natAbs + 1) N, (1 - q ^ (2 * k))‖ *
              ‖∏ k ∈ Finset.Icc (N + n.natAbs + 1) (2 * N), (1 - q ^ (2 * k))‖) := by ring
        _ ≤ ‖q‖ ^ (n.natAbs ^ 2) * C ^ 2 :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = C ^ 2 * ‖q‖ ^ (n.natAbs ^ 2) := by ring
    · rw [norm_zero]; positivity
  have hsum_dom : Summable (fun n : ℤ => C ^ 2 * ‖q‖ ^ (n.natAbs ^ 2)) := by
    apply Summable.mul_left
    have hnat : Summable (fun m : ℕ => ‖q‖ ^ (m ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
      exact pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) (Nat.le_self_pow (by omega) m)
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hnat, by simpa using hnat⟩
  have hpt : ∀ n : ℤ, Tendsto (fun N => g N n) atTop (𝓝 (q ^ (n.natAbs ^ 2))) := by
    intro n
    have htail : ∀ (a : ℕ → ℕ) (b : ℕ → ℕ),
        Tendsto a atTop atTop →
        Tendsto (fun N => ∏ k ∈ Finset.Icc (a N) (b N), (1 - q ^ (2 * k))) atTop (𝓝 1) := by
      intro a b ha
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hgeom_tail : Tendsto (fun M : ℕ => Real.exp (∑' k : ℕ, ‖q‖ ^ (2 * (k + M))) - 1)
          atTop (𝓝 (Real.exp 0 - 1)) := by
        have hsum_shift : Tendsto (fun M : ℕ => ∑' k : ℕ, ‖q‖ ^ (2 * (k + M))) atTop (𝓝 0) := by
          have hrew : (fun M : ℕ => ∑' k : ℕ, ‖q‖ ^ (2 * (k + M))) =
              (fun M : ℕ => ‖q‖ ^ (2 * M) * ∑' k : ℕ, ‖q‖ ^ (2 * k)) := by
            ext M
            rw [← tsum_mul_left]
            congr 1; ext k; rw [mul_add, pow_add]; ring
          rw [hrew]
          have hqM : Tendsto (fun M : ℕ => ‖q‖ ^ (2 * M)) atTop (𝓝 0) := by
            have : (fun M : ℕ => ‖q‖ ^ (2 * M)) = (fun M : ℕ => (‖q‖ ^ 2) ^ M) := by
              ext M; rw [pow_mul]
            rw [this]
            exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith [norm_nonneg q])
          simpa using hqM.mul_const (∑' k : ℕ, ‖q‖ ^ (2 * k))
        exact ((Real.continuous_exp.tendsto 0).comp hsum_shift).sub_const 1
      simp only [Real.exp_zero, sub_self] at hgeom_tail
      rw [Metric.tendsto_atTop] at hgeom_tail
      rcases hgeom_tail ε hε with ⟨M₀, hM₀⟩
      have hN₀ := Filter.tendsto_atTop.mp ha M₀
      rw [Filter.eventually_atTop] at hN₀
      rcases hN₀ with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm]
      have h1 := norm_prod_one_sub_sub_one_le (Finset.Icc (a N) (b N)) (fun k => q ^ (2 * k))
      have h2 : ∑ k ∈ Finset.Icc (a N) (b N), ‖q ^ (2 * k)‖ ≤
          ∑' k : ℕ, ‖q‖ ^ (2 * (k + M₀)) := by
        have hM_le : M₀ ≤ a N := hN₀ N hN
        have hsum_eq : ∑ k ∈ Finset.Icc (a N) (b N), ‖q ^ (2 * k)‖ =
            ∑ k ∈ (Finset.Icc (a N) (b N)).image (fun k => k - M₀), ‖q‖ ^ (2 * (k + M₀)) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            rw [norm_pow, Nat.sub_add_cancel (le_trans hM_le hk.1)]
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
            dsimp only at hxy
            omega
        rw [hsum_eq]
        have hs : Summable (fun k : ℕ => ‖q‖ ^ (2 * (k + M₀))) := by
          have : (fun k : ℕ => ‖q‖ ^ (2 * (k + M₀))) = (fun k : ℕ => ‖q‖ ^ (2 * M₀) * ‖q‖ ^ (2 * k)) := by
            ext k; rw [mul_add, pow_add]; ring
          rw [this]; exact hgeom2.mul_left _
        exact hs.sum_le_tsum _ (fun _ _ => by positivity)
      have h3 := hM₀ M₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have : 0 ≤ ∑' k : ℕ, ‖q‖ ^ (2 * (k + M₀)) := tsum_nonneg (fun _ => by positivity)
        linarith [Real.add_one_le_exp (∑' k : ℕ, ‖q‖ ^ (2 * (k + M₀)))])] at h3
      calc ‖(∏ k ∈ Finset.Icc (a N) (b N), (1 - q ^ (2 * k))) - 1‖
          ≤ Real.exp (∑ k ∈ Finset.Icc (a N) (b N), ‖q ^ (2 * k)‖) - 1 := h1
        _ ≤ Real.exp (∑' k : ℕ, ‖q‖ ^ (2 * (k + M₀))) - 1 := by gcongr
        _ < ε := h3
    have h1 := htail (fun N => N - n.natAbs + 1) (fun N => N) (by
      rw [Filter.tendsto_atTop]
      intro M
      rw [Filter.eventually_atTop]
      exact ⟨M + n.natAbs, fun N hN => by omega⟩)
    have h2 := htail (fun N => N + n.natAbs + 1) (fun N => 2 * N) (by
      rw [Filter.tendsto_atTop]
      intro M
      rw [Filter.eventually_atTop]
      exact ⟨M, fun N hN => by omega⟩)
    have hprod : Tendsto (fun N => q ^ (n.natAbs ^ 2) *
        (∏ k ∈ Finset.Icc (N - n.natAbs + 1) N, (1 - q ^ (2 * k))) *
        (∏ k ∈ Finset.Icc (N + n.natAbs + 1) (2 * N), (1 - q ^ (2 * k))))
        atTop (𝓝 (q ^ (n.natAbs ^ 2) * 1 * 1)) :=
      (h1.const_mul _).mul h2
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n.natAbs] with N hN
    have hmem : n ∈ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc]; omega
    dsimp only [g]; rw [if_pos hmem]
  have hlimR : Tendsto (fun N => ∑' n : ℤ, g N n) atTop (𝓝 (thetaDisk q)) := by
    unfold thetaDisk
    exact tendsto_tsum_of_dominated_convergence hsum_dom hpt (Eventually.of_forall hbound_g)
  have hlimL' : Tendsto (fun N => ∑' n : ℤ, g N n) atTop (𝓝 (cexp (thetaLog q))) := by
    simpa only [← hRHS_eq] using hlimL
  exact tendsto_nhds_unique hlimL' hlimR

-- Part 3: Power series convergence and Taylor coefficient matching

lemma thetaDisk_eq_thetaFun (z : ℍ) :
    thetaDisk (cexp (2 * π * I * (z : ℂ))) = thetaFun z := by
  unfold thetaDisk thetaFun jacobiTheta
  congr 1
  ext n
  rw [← Complex.exp_nat_mul]
  congr 1
  have hsq : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    push_cast
    rcases Int.natAbs_eq n with h | h
    · have hc := congrArg (Int.cast (R := ℂ)) h
      simp only [Int.cast_natCast] at hc
      rw [hc]
    · have hc := congrArg (Int.cast (R := ℂ)) h
      simp only [Int.cast_neg, Int.cast_natCast] at hc
      rw [hc]; ring
  rw [hsq]
  ring

lemma hasSum_formalTheta_thetaDisk {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n formalTheta : ℚ) : ℂ) * q ^ n) (thetaDisk q) ∧
    Summable (fun n : ℕ => ‖((PowerSeries.coeff n formalTheta : ℚ) : ℂ) * q ^ n‖) := by
  have hnat_norm : Summable (fun m : ℕ => ‖q‖ ^ (m ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    exact pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) (Nat.le_self_pow (by omega) m)
  have hnat_sum : Summable (fun m : ℕ => q ^ (m ^ 2)) :=
    Summable.of_norm (by simpa [norm_pow] using hnat_norm)
  have hpos_sum : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) :=
    hnat_sum.comp_injective (show Function.Injective (fun k : ℕ => k + 1) from fun a b h => by dsimp only at h; omega)
  have htd : thetaDisk q = 1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
    unfold thetaDisk
    have h1 : Summable (fun n : ℕ => q ^ ((n : ℤ).natAbs ^ 2)) := by simpa using hnat_sum
    have h2 : Summable (fun n : ℕ => q ^ ((-((n : ℤ) + 1)).natAbs ^ 2)) := by
      refine hpos_sum.congr fun k => ?_
      have : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
      rw [this]
    have hts := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => q ^ (n.natAbs ^ 2)) h1 h2
    rw [hts]
    have h1eq : (∑' n : ℕ, q ^ ((n : ℤ).natAbs ^ 2)) = 1 + ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
      have heq : (fun n : ℕ => q ^ ((n : ℤ).natAbs ^ 2)) = fun n => q ^ (n ^ 2) := by
        ext n; simp
      rw [heq, hnat_sum.tsum_eq_zero_add]
      simp
    have h2eq : (∑' n : ℕ, q ^ ((-((n : ℤ) + 1)).natAbs ^ 2)) = ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
      have heq : (fun n : ℕ => q ^ ((-((n : ℤ) + 1)).natAbs ^ 2)) = fun k => q ^ ((k + 1) ^ 2) := by
        ext k
        have : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
        rw [this]
      rw [heq]
    rw [h1eq, h2eq]; ring
  have hsq_hasSum : HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else 2) * q ^ (m ^ 2)) (thetaDisk q) := by
    rw [htd]
    have hs : Summable (fun m : ℕ => (if m = 0 then (1 : ℂ) else 2) * q ^ (m ^ 2)) := by
      have hdom : Summable (fun m : ℕ => (2 : ℝ) * ‖q‖ ^ (m ^ 2)) := hnat_norm.mul_left 2
      refine Summable.of_norm_bounded hdom fun m => ?_
      rw [norm_mul, norm_pow]
      have hqn : 0 ≤ ‖q‖ ^ (m ^ 2) := pow_nonneg (norm_nonneg q) _
      split_ifs <;> simp <;> linarith
    have hteq : (∑' m : ℕ, (if m = 0 then (1 : ℂ) else 2) * q ^ (m ^ 2)) =
        1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
      rw [hs.tsum_eq_zero_add]
      simp [tsum_mul_left]
    rw [← hteq]
    exact hs.hasSum
  have hinj : Function.Injective (fun m : ℕ => m ^ 2) := by
    intro a b h
    have h1 : a * a = b * b := by simpa [sq] using h
    have h2 := congrArg Nat.sqrt h1
    simpa [Nat.sqrt_eq] using h2
  have hsum : HasSum (fun n : ℕ => ((PowerSeries.coeff n formalTheta : ℚ) : ℂ) * q ^ n) (thetaDisk q) := by
    have hzero : ∀ n ∉ Set.range (fun m : ℕ => m ^ 2),
        ((PowerSeries.coeff n formalTheta : ℚ) : ℂ) * q ^ n = 0 := by
      intro n hn
      simp only [Set.mem_range, not_exists] at hn
      simp only [formalTheta, PowerSeries.coeff_mk]
      have h0 : n ≠ 0 := fun h => hn 0 (by simp [h])
      have hrt : ¬ (Nat.sqrt n * Nat.sqrt n = n) := fun h => hn (Nat.sqrt n) (by simpa [sq] using h)
      simp [h0, hrt]
    rw [← hinj.hasSum_iff hzero]
    refine hsq_hasSum.congr_fun fun m => ?_
    simp only [Function.comp_apply, formalTheta, PowerSeries.coeff_mk]
    by_cases hm : m = 0
    · subst hm; simp
    · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
      have hrt : Nat.sqrt (m ^ 2) * Nat.sqrt (m ^ 2) = m ^ 2 := by
        rw [sq, Nat.sqrt_eq]
      rw [if_neg hm, if_neg hm2, if_pos hrt]
      norm_num
  have hnorm : Summable (fun n : ℕ => ‖((PowerSeries.coeff n formalTheta : ℚ) : ℂ) * q ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
    rw [norm_mul, norm_pow]
    have hcoeff_le : ‖((PowerSeries.coeff n formalTheta : ℚ) : ℂ)‖ ≤ 2 := by
      simp only [formalTheta, PowerSeries.coeff_mk]
      split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
  exact ⟨hsum, hnorm⟩

lemma hasSum_powerSeries_mul {A B : PowerSeries ℂ} {f g : ℂ → ℂ} {R : ℝ}
    (hf : ∀ q, ‖q‖ < R → HasSum (fun n => PowerSeries.coeff n A * q ^ n) (f q) ∧
      Summable (fun n => ‖PowerSeries.coeff n A * q ^ n‖))
    (hg : ∀ q, ‖q‖ < R → HasSum (fun n => PowerSeries.coeff n B * q ^ n) (g q) ∧
      Summable (fun n => ‖PowerSeries.coeff n B * q ^ n‖)) :
    ∀ q, ‖q‖ < R → HasSum (fun n => PowerSeries.coeff n (A * B) * q ^ n) (f q * g q) ∧
      Summable (fun n => ‖PowerSeries.coeff n (A * B) * q ^ n‖) := by
  intro q hq
  rcases hf q hq with ⟨hf1, hf2⟩
  rcases hg q hq with ⟨hg1, hg2⟩
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖PowerSeries.coeff p.1 A * q ^ p.1‖ *
      ‖PowerSeries.coeff p.2 B * q ^ p.2‖) :=
    hf2.mul_of_nonneg hg2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hanti_norm : Summable (fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖PowerSeries.coeff kl.1 A * q ^ kl.1‖ * ‖PowerSeries.coeff kl.2 B * q ^ kl.2‖) := by
    let e : (n : ℕ) × { p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal n } ≃ ℕ × ℕ :=
      { toFun := fun x => x.2.1
        invFun := fun p => ⟨p.1 + p.2, ⟨p, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := fun ⟨n, ⟨p, hp⟩⟩ => by
          have hn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          subst hn; rfl
        right_inv := fun _ => rfl }
    have hs : Summable (fun x : (n : ℕ) × { p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal n } =>
        ‖PowerSeries.coeff x.2.1.1 A * q ^ x.2.1.1‖ * ‖PowerSeries.coeff x.2.1.2 B * q ^ x.2.1.2‖) :=
      (e.summable_iff).mpr hprod_norm
    have h2 : Summable (fun n => ∑' x : { p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal n },
        ‖PowerSeries.coeff x.1.1 A * q ^ x.1.1‖ * ‖PowerSeries.coeff x.1.2 B * q ^ x.1.2‖) :=
      hs.sigma
    refine h2.congr fun n => ?_
    rw [tsum_fintype]
    exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n)
      (fun p : ℕ × ℕ => ‖PowerSeries.coeff p.1 A * q ^ p.1‖ * ‖PowerSeries.coeff p.2 B * q ^ p.2‖)
  have hAB_norm : Summable (fun n => ‖PowerSeries.coeff n (A * B) * q ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hanti_norm
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    calc ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff kl.1 A * PowerSeries.coeff kl.2 B * q ^ n‖
        ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖PowerSeries.coeff kl.1 A * PowerSeries.coeff kl.2 B * q ^ n‖ :=
          norm_sum_le _ _
      _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
            ‖PowerSeries.coeff kl.1 A * q ^ kl.1‖ * ‖PowerSeries.coeff kl.2 B * q ^ kl.2‖ := by
          refine Finset.sum_congr rfl fun kl hkl => ?_
          have hsum : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
          rw [← hsum, pow_add, ← norm_mul]
          congr 1; ring
  refine ⟨?_, hAB_norm⟩
  have hsum_AB : Summable (fun n => PowerSeries.coeff n (A * B) * q ^ n) :=
    Summable.of_norm hAB_norm
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf2 hg2
  rw [hf1.tsum_eq, hg1.tsum_eq] at htsum
  have hcongr : (∑' n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.coeff kl.1 A * q ^ kl.1) * (PowerSeries.coeff kl.2 B * q ^ kl.2)) =
      ∑' n, PowerSeries.coeff n (A * B) * q ^ n := by
    congr 1; ext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hsum : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [← hsum, pow_add]; ring
  rw [hcongr] at htsum
  rw [htsum]
  exact hsum_AB.hasSum

lemma hasSum_powerSeries_pow {A : PowerSeries ℂ} {f : ℂ → ℂ} {R : ℝ}
    (hf : ∀ q, ‖q‖ < R → HasSum (fun n => PowerSeries.coeff n A * q ^ n) (f q) ∧
      Summable (fun n => ‖PowerSeries.coeff n A * q ^ n‖)) (k : ℕ) :
    ∀ q, ‖q‖ < R → HasSum (fun n => PowerSeries.coeff n (A ^ k) * q ^ n) (f q ^ k) ∧
      Summable (fun n => ‖PowerSeries.coeff n (A ^ k) * q ^ n‖) := by
  induction k with
  | zero =>
    intro q _
    constructor
    · rw [pow_zero, pow_zero]
      have h1 : (fun n : ℕ => PowerSeries.coeff n (1 : PowerSeries ℂ) * q ^ n) =
          fun n => if n = 0 then 1 else 0 := by
        ext n; by_cases hn : n = 0 <;> simp [hn, PowerSeries.coeff_one]
      rw [h1]; exact hasSum_ite_eq 0 1
    · rw [pow_zero]
      have h1 : (fun n : ℕ => ‖PowerSeries.coeff n (1 : PowerSeries ℂ) * q ^ n‖) =
          fun n => if n = 0 then 1 else 0 := by
        ext n; by_cases hn : n = 0 <;> simp [hn, PowerSeries.coeff_one]
      rw [h1]; exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  | succ k ih =>
    intro q hq
    rw [pow_succ, pow_succ]
    exact hasSum_powerSeries_mul ih hf q hq

lemma powerSeries_eq_of_hasSum_eq {A B : PowerSeries ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hA : ∀ q, ‖q‖ < R → HasSum (fun n => PowerSeries.coeff n A * q ^ n) (f q) ∧
      Summable (fun n => ‖PowerSeries.coeff n A * q ^ n‖))
    (hB : ∀ q, ‖q‖ < R → HasSum (fun n => PowerSeries.coeff n B * q ^ n) (f q) ∧
      Summable (fun n => ‖PowerSeries.coeff n B * q ^ n‖)) :
    A = B := by
  set c : ℕ → ℂ := fun n => PowerSeries.coeff n A - PowerSeries.coeff n B
  have hc0 : ∀ q, ‖q‖ < R → HasSum (fun n => c n * q ^ n) 0 ∧ Summable (fun n => ‖c n * q ^ n‖) := by
    intro q hq
    rcases hA q hq with ⟨hA1, hA2⟩
    rcases hB q hq with ⟨hB1, hB2⟩
    constructor
    · have hsub := hA1.sub hB1
      rw [sub_self] at hsub
      exact hsub.congr_fun fun n => by simp [c, sub_mul]
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hA2.add hB2)
      have : c n * q ^ n = PowerSeries.coeff n A * q ^ n - PowerSeries.coeff n B * q ^ n := by
        simp [c, sub_mul]
      rw [this]; exact norm_sub_le _ _
  have hall : ∀ n : ℕ, c n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      set r0 : ℝ := R / 2
      have hr0_pos : 0 < r0 := half_pos hR
      have hr0_lt : r0 < R := half_lt_self hR
      have hnorm_r0 : Summable (fun k => ‖c k‖ * r0 ^ k) := by
        have h := (hc0 (r0 : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0_pos)]; exact hr0_lt)).2
        refine h.congr fun k => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0_pos)]
      have htail_r0 : Summable (fun j => ‖c (n + 1 + j)‖ * r0 ^ j) := by
        have h1 : Summable (fun j => ‖c (n + 1 + j)‖ * r0 ^ (n + 1 + j)) :=
          hnorm_r0.comp_injective
            (show Function.Injective (fun j => n + 1 + j) from fun a b h => by dsimp only at h; omega)
        have h2 : (fun j => ‖c (n + 1 + j)‖ * r0 ^ j) =
            fun j => (r0 ^ (n + 1))⁻¹ * (‖c (n + 1 + j)‖ * r0 ^ (n + 1 + j)) := by
          ext j
          have hr0n : r0 ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (ne_of_gt hr0_pos)
          rw [pow_add r0 (n + 1) j]
          have hmul : (r0 ^ (n + 1))⁻¹ * (‖c (n + 1 + j)‖ * (r0 ^ (n + 1) * r0 ^ j)) =
              ((r0 ^ (n + 1))⁻¹ * r0 ^ (n + 1)) * (‖c (n + 1 + j)‖ * r0 ^ j) := by ring
          rw [hmul, inv_mul_cancel₀ hr0n, one_mul]
        rw [h2]; exact h1.mul_left _
      set M : ℝ := ∑' j, ‖c (n + 1 + j)‖ * r0 ^ j
      have hM0 : 0 ≤ M := tsum_nonneg (fun _ => by positivity)
      have hbound : ∀ t : ℝ, 0 < t → t ≤ r0 → ‖c n‖ ≤ t * M := by
        intro t ht0 htr0
        have htR : ‖(t : ℂ)‖ < R := by
          rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
          exact lt_of_le_of_lt htr0 hr0_lt
        rcases hc0 (t : ℂ) htR with ⟨hsum0, hnormt⟩
        have htsum0 : ∑' k, c k * (t : ℂ) ^ k = 0 := hsum0.tsum_eq
        have hshift1 : ∑' k, c k * (t : ℂ) ^ k = ∑' j, c (n + j) * (t : ℂ) ^ (n + j) := by
          rw [← (Summable.of_norm hnormt).sum_add_tsum_nat_add n]
          have hpre : ∑ k ∈ Finset.range n, c k * (t : ℂ) ^ k = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [ih k (Finset.mem_range.mp hk), zero_mul]
          rw [hpre, zero_add]
          congr 1; ext j; rw [add_comm]
        rw [hshift1] at htsum0
        have hs_shift : Summable (fun j => c (n + j) * (t : ℂ) ^ (n + j)) :=
          (Summable.of_norm hnormt).comp_injective
            (show Function.Injective (fun j => n + j) from fun a b h => by dsimp only at h; omega)
        rw [hs_shift.tsum_eq_zero_add] at htsum0
        have hfac : ∀ j, c (n + (j + 1)) * (t : ℂ) ^ (n + (j + 1)) =
            (t : ℂ) ^ n * ((t : ℂ) * (c (n + 1 + j) * (t : ℂ) ^ j)) := by
          intro j
          rw [show n + (j + 1) = n + 1 + j by omega, pow_add, pow_add, pow_one]; ring
        simp only [add_zero, hfac, tsum_mul_left] at htsum0
        have htn : (t : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (ne_of_gt ht0))
        have hcn : c n = -((t : ℂ) * ∑' j, c (n + 1 + j) * (t : ℂ) ^ j) := by
          apply eq_neg_of_add_eq_zero_left
          apply mul_left_cancel₀ htn
          rw [mul_zero, mul_add, mul_comm ((t : ℂ) ^ n) (c n)]
          exact htsum0
        rw [hcn, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt ht0)
        have hsum_t_norm : Summable (fun j => ‖c (n + 1 + j) * (t : ℂ) ^ j‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) htail_r0
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
          gcongr
        calc ‖∑' j, c (n + 1 + j) * (t : ℂ) ^ j‖
            ≤ ∑' j, ‖c (n + 1 + j) * (t : ℂ) ^ j‖ := norm_tsum_le_tsum_norm hsum_t_norm
          _ ≤ ∑' j, ‖c (n + 1 + j)‖ * r0 ^ j := by
              refine Summable.tsum_le_tsum (fun j => ?_) hsum_t_norm htail_r0
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
              gcongr
      by_contra hne
      have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
      let t := min r0 (‖c n‖ / (2 * (M + 1)))
      have ht0 : 0 < t := lt_min hr0_pos (div_pos hpos (by linarith))
      have hle := hbound t ht0 (min_le_left _ _)
      have hlt : t * M < ‖c n‖ := by
        have ht2 : t ≤ ‖c n‖ / (2 * (M + 1)) := min_le_right _ _
        calc t * M ≤ (‖c n‖ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right ht2 hM0
          _ < (‖c n‖ / (2 * (M + 1))) * (2 * (M + 1)) := by
              apply mul_lt_mul_of_pos_left (by linarith) (div_pos hpos (by linarith))
          _ = ‖c n‖ := div_mul_cancel₀ _ (by linarith)
      linarith
  ext n
  exact sub_eq_zero.mp (hall n)

noncomputable def thetaPowDisk (r : ℚ) (q : ℂ) : ℂ :=
  cexp (2 * (r : ℂ) * thetaLog q)

lemma differentiableOn_thetaPowDisk (r : ℚ) :
    DifferentiableOn ℂ (thetaPowDisk r) (Metric.ball 0 1) := by
  intro q hq
  have hL := differentiableOn_thetaLog.differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  exact ((differentiableAt_const (2 * (r : ℂ))).mul hL).cexp.differentiableWithinAt

lemma thetaPowDisk_zero (r : ℚ) : thetaPowDisk r 0 = 1 := by
  simp [thetaPowDisk, thetaLog_zero]

lemma thetaPowDisk_relation (r : ℚ) {q : ℂ} (hq : ‖q‖ < 1) :
    if 0 ≤ (2 * r).num then
      thetaPowDisk r q ^ (2 * r).den = thetaDisk q ^ (2 * r).num.toNat
    else
      thetaPowDisk r q ^ (2 * r).den * thetaDisk q ^ (-(2 * r).num).toNat = 1 := by
  have hrat : ((2 * r).den : ℂ) * (2 * (r : ℂ)) = ((2 * r).num : ℂ) := by
    have hq_rat : ((2 * r).den : ℚ) * (2 * r) = ((2 * r).num : ℚ) := by
      have := Rat.mul_den_eq_num (2 * r)
      linarith [mul_comm (2 * r) ((2 * r).den : ℚ)]
    have hc := congrArg (Rat.cast (K := ℂ)) hq_rat
    push_cast at hc
    exact hc
  rw [← cexp_thetaLog_eq_thetaDisk hq]
  unfold thetaPowDisk
  split_ifs with hnum
  · rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    have hcast : ((2 * r).num.toNat : ℂ) = ((2 * r).num : ℂ) := by
      have : ((2 * r).num.toNat : ℤ) = (2 * r).num := Int.toNat_of_nonneg hnum
      exact_mod_cast this
    rw [hcast, ← hrat]; ring
  · rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hcast : ((-(2 * r).num).toNat : ℂ) = -((2 * r).num : ℂ) := by
      have : ((-(2 * r).num).toNat : ℤ) = -(2 * r).num := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hzero : ((2 * r).den : ℂ) * (2 * (r : ℂ) * thetaLog q) +
        ((-(2 * r).num).toNat : ℂ) * thetaLog q = 0 := by
      rw [hcast, ← hrat]; ring
    rw [hzero, Complex.exp_zero]

lemma hasSum_thetaPowDisk (r : ℚ) (B : PowerSeries ℚ) (hB : IsFormalThetaPow r B) :
    ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ => ((PowerSeries.coeff n B : ℚ) : ℂ) * q ^ n) (thetaPowDisk r q) := by
  let half : NNReal := ⟨1 / 2, by norm_num⟩
  have hhalf_pos : (0 : NNReal) < half := by change (0 : ℝ) < 1 / 2; norm_num
  have hsub_half : Metric.closedBall (0 : ℂ) half ⊆ Metric.ball 0 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hx (by change (1 / 2 : ℝ) < 1; norm_num)
  let pF := cauchyPowerSeries (thetaPowDisk r) 0 half
  have hpF_half : HasFPowerSeriesOnBall (thetaPowDisk r) pF 0 half :=
    ((differentiableOn_thetaPowDisk r).mono hsub_half).hasFPowerSeriesOnBall hhalf_pos
  let C_r : PowerSeries ℂ := PowerSeries.mk fun n => pF n (fun _ => 1)
  have hCr_hasSum : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n => PowerSeries.coeff n C_r * q ^ n) (thetaPowDisk r q) ∧
      Summable (fun n => ‖PowerSeries.coeff n C_r * q ^ n‖) := by
    intro q hq
    let R : NNReal := ⟨(‖q‖ + 1) / 2, by linarith [norm_nonneg q]⟩
    have hR_pos : (0 : NNReal) < R := by change (0 : ℝ) < (‖q‖ + 1) / 2; linarith [norm_nonneg q]
    have hR_lt1 : (R : ℝ) < 1 := by change (‖q‖ + 1) / 2 < 1; linarith
    have hqR : ‖q‖ < (R : ℝ) := by change ‖q‖ < (‖q‖ + 1) / 2; linarith
    have hsubR : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hx hR_lt1
    have hpR : HasFPowerSeriesOnBall (thetaPowDisk r) (cauchyPowerSeries (thetaPowDisk r) 0 R) 0 R :=
      ((differentiableOn_thetaPowDisk r).mono hsubR).hasFPowerSeriesOnBall hR_pos
    have hpeq : cauchyPowerSeries (thetaPowDisk r) 0 R = pF :=
      hpR.hasFPowerSeriesAt.eq_formalMultilinearSeries hpF_half.hasFPowerSeriesAt
    rw [hpeq] at hpR
    have hq_eball : q ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      exact_mod_cast hqR
    have hterm_eq : ∀ n : ℕ, pF n (fun _ => q) = PowerSeries.coeff n C_r * q ^ n := by
      intro n
      have hsmul : (fun _ : Fin n => q) = fun _ : Fin n => q • (1 : ℂ) := by ext; simp
      rw [hsmul, (pF n).map_smul_univ]
      simp [C_r, PowerSeries.coeff_mk, mul_comm]
    have h1 := hpR.hasSum hq_eball
    rw [zero_add] at h1
    rw [show (fun n : ℕ => pF n (fun _ => q)) = (fun n => PowerSeries.coeff n C_r * q ^ n) from funext hterm_eq] at h1
    have hq_rad : q ∈ Metric.eball (0 : ℂ) pF.radius :=
      Metric.eball_subset_eball hpR.r_le hq_eball
    have h2 := pF.summable_norm_apply hq_rad
    exact ⟨h1, h2.congr fun n => congrArg norm (hterm_eq n)⟩
  -- Match C_r with B.map (algebraMap ℚ ℂ)
  have hCr0 : PowerSeries.constantCoeff C_r = 1 := by
    simp only [C_r, PowerSeries.constantCoeff_mk]
    have h0 := hpF_half.coeff_zero (fun _ : Fin 0 => (1 : ℂ))
    rw [h0, thetaPowDisk_zero]
  let B_c : PowerSeries ℂ := B.map (algebraMap ℚ ℂ)
  let Θ_c : PowerSeries ℂ := formalTheta.map (algebraMap ℚ ℂ)
  have hBc0 : PowerSeries.constantCoeff B_c = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hB.1, map_one]
  have hΘc_hasSum : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n => PowerSeries.coeff n Θ_c * q ^ n) (thetaDisk q) ∧
      Summable (fun n => ‖PowerSeries.coeff n Θ_c * q ^ n‖) := by
    intro q hq
    simpa [Θ_c, PowerSeries.coeff_map] using hasSum_formalTheta_thetaDisk hq
  have hCr_eq_Bc : C_r = B_c := by
    have hd : 0 < (2 * r).den := (2 * r).pos
    by_cases hnum : 0 ≤ (2 * r).num
    · have hBpow : B_c ^ (2 * r).den = Θ_c ^ (2 * r).num.toNat := by
        have h1 := hB.2
        rw [if_pos hnum] at h1
        have h2 := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) h1
        simpa [B_c, Θ_c, map_pow] using h2
      have hCrpow : C_r ^ (2 * r).den = Θ_c ^ (2 * r).num.toNat := by
        refine powerSeries_eq_of_hasSum_eq (R := 1) (f := fun q => thetaDisk q ^ (2 * r).num.toNat)
          zero_lt_one ?_ (hasSum_powerSeries_pow hΘc_hasSum (2 * r).num.toNat)
        intro q hq
        have hrel := thetaPowDisk_relation r hq
        rw [if_pos hnum] at hrel
        simpa [hrel] using hasSum_powerSeries_pow hCr_hasSum (2 * r).den q hq
      exact powerSeries_eq_of_pow_eq hd hCr0 hBc0 (hCrpow.trans hBpow.symm)
    · have hBmul : B_c ^ (2 * r).den * Θ_c ^ (-(2 * r).num).toNat = 1 := by
        have h1 := hB.2
        rw [if_neg hnum] at h1
        have h2 := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) h1
        simpa [B_c, Θ_c, map_mul, map_pow] using h2
      have hCrmul : C_r ^ (2 * r).den * Θ_c ^ (-(2 * r).num).toNat = 1 := by
        have h1_hasSum : ∀ q : ℂ, ‖q‖ < 1 →
            HasSum (fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) * q ^ n) 1 ∧
            Summable (fun n => ‖PowerSeries.coeff n (1 : PowerSeries ℂ) * q ^ n‖) := by
          simpa using hasSum_powerSeries_pow hCr_hasSum 0
        refine powerSeries_eq_of_hasSum_eq (R := 1) (f := fun _ => 1) zero_lt_one ?_ h1_hasSum
        intro q hq
        have hrel := thetaPowDisk_relation r hq
        rw [if_neg hnum] at hrel
        simpa [hrel] using hasSum_powerSeries_mul
          (hasSum_powerSeries_pow hCr_hasSum (2 * r).den)
          (hasSum_powerSeries_pow hΘc_hasSum (-(2 * r).num).toNat) q hq
      have hΘne : Θ_c ^ (-(2 * r).num).toNat ≠ 0 := by
        intro h0
        have hc := congrArg PowerSeries.constantCoeff h0
        have hΘ0 : PowerSeries.constantCoeff Θ_c = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
            PowerSeries.coeff_zero_eq_constantCoeff, formalTheta_constantCoeff, map_one]
        simp [hΘ0] at hc
      have hpow : C_r ^ (2 * r).den = B_c ^ (2 * r).den :=
        mul_right_cancel₀ hΘne (hCrmul.trans hBmul.symm)
      exact powerSeries_eq_of_pow_eq hd hCr0 hBc0 hpow
  intro q hq
  have h1 := (hCr_hasSum q hq).1
  rw [hCr_eq_Bc] at h1
  simpa [B_c, PowerSeries.coeff_map] using h1

-- Part 4: Generators of Γ₀(4), θ⁴ transformation, and multiplier systems

def matU : SL(2, ℤ) :=
  ⟨!![1, 0; 4, 1], by decide⟩

lemma Gamma0_four_le_closure :
    CongruenceSubgroup.Gamma0 4 ≤ Subgroup.closure ({-1, ModularGroup.T, matU} : Set SL(2, ℤ)) := by
  set H := Subgroup.closure ({-1, ModularGroup.T, matU} : Set SL(2, ℤ))
  have hneg : (-1 : SL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  have hT : ModularGroup.T ∈ H := Subgroup.subset_closure (by simp)
  have hU : matU ∈ H := Subgroup.subset_closure (by simp)
  have haux : ∀ m : ℕ, ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 4 → (γ 1 0).natAbs = m → γ ∈ H := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro γ hγ hm
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.prop
        rw [Matrix.det_fin_two] at this
        exact this
      have hc4 : (4 : ℤ) ∣ γ 1 0 := by
        rw [CongruenceSubgroup.Gamma0_mem] at hγ
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).mp hγ
      by_cases hm0 : m = 0
      · have hc0 : γ 1 0 = 0 := Int.natAbs_eq_zero.mp (hm.trans hm0)
        rw [hc0, mul_zero, sub_zero] at hdet
        have ha1 : γ 0 0 = 1 ∨ γ 0 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
        rcases ha1 with ha | ha
        · have hd : γ 1 1 = 1 := by nlinarith
          have hγeq : γ = ModularGroup.T ^ (γ 0 1) := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hc0, hd]
          rw [hγeq]; exact Subgroup.zpow_mem H hT _
        · have hd : γ 1 1 = -1 := by nlinarith
          have hγeq : γ = (-1 : SL(2, ℤ)) * ModularGroup.T ^ (-(γ 0 1)) := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hc0, hd]
          rw [hγeq]; exact H.mul_mem hneg (Subgroup.zpow_mem H hT _)
      · have hc_ne : γ 1 0 ≠ 0 := by
          intro h; apply hm0; rw [← hm, h]; rfl
        rcases hc4 with ⟨c₁, hc1⟩
        have hc1_ne : c₁ ≠ 0 := by omega
        set c := γ 1 0
        set d := γ 1 1
        have hodd : ¬ (2 : ℤ) ∣ d := by
          intro ⟨r, hr⟩
          have : (2 : ℤ) ∣ 1 := by
            rw [← hdet, hr, hc1]; exact ⟨γ 0 0 * r - γ 0 1 * (2 * c₁), by ring⟩
          omega
        have hexk : ∃ k : ℤ, (d + k * c).natAbs < 2 * c₁.natAbs := by
          let M : ℤ := c.natAbs
          have hMpos : 0 < M := by
            have := Int.natAbs_pos.mpr hc_ne
            dsimp [M]; omega
          let r := d % M
          have hr0 : 0 ≤ r := Int.emod_nonneg d (ne_of_gt hMpos)
          have hrM : r < M := Int.emod_lt_of_pos d hMpos
          have hMeq : M = 4 * (c₁.natAbs : ℤ) := by
            change (c.natAbs : ℤ) = 4 * (c₁.natAbs : ℤ)
            rw [hc1, Int.natAbs_mul]; norm_num
          have hdiv : r + M * (d / M) = d :=
            ((Int.ediv_emod_unique'' (ne_of_gt hMpos)).mp ⟨rfl, rfl⟩).1
          have hr_odd : ¬ (2 : ℤ) ∣ r := by
            intro ⟨t, ht⟩
            apply hodd
            refine ⟨2 * (c₁.natAbs : ℤ) * (d / M) + t, ?_⟩
            linear_combination -hdiv + (d / M) * hMeq + ht
          by_cases hhalf : r ≤ 2 * (c₁.natAbs : ℤ)
          · have hlt : r < 2 * (c₁.natAbs : ℤ) := by
              rcases lt_or_eq_of_le hhalf with h | h
              · exact h
              · exfalso; apply hr_odd; rw [h]; exact ⟨c₁.natAbs, by ring⟩
            refine ⟨if 0 ≤ c then -(d / M) else (d / M), ?_⟩
            have hkc : d + (if 0 ≤ c then -(d / M) else d / M) * c = r := by
              split_ifs with hcpos
              · have hM' : M = c := Int.natAbs_of_nonneg hcpos
                linear_combination -hdiv + (d / M) * hM'
              · have hM' : M = -c := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hcpos)
                linear_combination -hdiv + (d / M) * hM'
            rw [hkc]; omega
          · push_neg at hhalf
            refine ⟨if 0 ≤ c then -(d / M + 1) else (d / M + 1), ?_⟩
            have hkc : d + (if 0 ≤ c then -(d / M + 1) else d / M + 1) * c = r - M := by
              split_ifs with hcpos
              · have hM' : M = c := Int.natAbs_of_nonneg hcpos
                linear_combination -hdiv + (d / M + 1) * hM'
              · have hM' : M = -c := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hcpos)
                linear_combination -hdiv + (d / M + 1) * hM'
            rw [hkc]; omega
        rcases hexk with ⟨k, hk⟩
        set γ₁ : SL(2, ℤ) := γ * ModularGroup.T ^ k
        have hγ1_c : γ₁ 1 0 = c := by
          simp [γ₁, Matrix.mul_apply, ModularGroup.coe_T_zpow, c]
        have hγ1_d : γ₁ 1 1 = d + k * c := by
          simp [γ₁, Matrix.mul_apply, ModularGroup.coe_T_zpow, c, d]; ring
        have hd'_ne : γ₁ 1 1 ≠ 0 := by
          intro h0
          rw [hγ1_d] at h0
          apply hodd
          have : d = -(k * c) := by linarith
          rw [this, hc1]
          exact ⟨-(k * (2 * c₁)), by ring⟩
        have hγ1_d_lt : (γ₁ 1 1).natAbs < 2 * c₁.natAbs := by rw [hγ1_d]; exact hk
        let s : ℤ := if (0 < c₁ ∧ 0 < γ₁ 1 1) ∨ (c₁ < 0 ∧ γ₁ 1 1 < 0) then -1 else 1
        set γ₂ : SL(2, ℤ) := γ₁ * matU ^ s
        have hmatU_zpow : ∀ t : ℤ, (matU ^ t : SL(2, ℤ)) =
            ⟨!![1, 0; 4 * t, 1], by simp [Matrix.det_fin_two]⟩ := by
          intro t
          have hnat : ∀ n : ℕ, (matU ^ n : SL(2, ℤ)) =
              ⟨!![1, 0; 4 * (n : ℤ), 1], by simp [Matrix.det_fin_two]⟩ := by
            intro n; induction n with
            | zero => ext i j; fin_cases i <;> fin_cases j <;> decide
            | succ n ihn =>
              rw [pow_succ, ihn]
              apply Subtype.ext; ext i j
              change (!![1, 0; 4 * (n : ℤ), 1] * matU.1) i j = !![1, 0; 4 * ((n + 1 : ℕ) : ℤ), 1] i j
              fin_cases i <;> fin_cases j <;>
                simp [matU, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
          cases t with
          | ofNat n => simpa using hnat n
          | negSucc n =>
            rw [zpow_negSucc, hnat (n + 1)]
            symm
            apply eq_inv_of_mul_eq_one_right
            apply Subtype.ext; ext i j
            change (!![1, 0; 4 * ((n + 1 : ℕ) : ℤ), 1] * !![1, 0; 4 * Int.negSucc n, 1]) i j =
              (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, Int.negSucc_eq] <;> ring
        have hγ2_c : γ₂ 1 0 = 4 * (c₁ + s * γ₁ 1 1) := by
          have : γ₂ 1 0 = γ₁ 1 0 + 4 * s * γ₁ 1 1 := by
            change (γ₁.1 * (matU ^ s).1) 1 0 = γ₁ 1 0 + 4 * s * γ₁ 1 1
            rw [hmatU_zpow s]
            simp [Matrix.mul_apply, Fin.sum_univ_two]
            ring
          rw [this, hγ1_c, hc1]; ring
        have hγ2_mem : γ₂ ∈ CongruenceSubgroup.Gamma0 4 := by
          rw [CongruenceSubgroup.Gamma0_mem, hγ2_c, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact dvd_mul_right 4 _
        have hγ2_lt : (γ₂ 1 0).natAbs < m := by
          rw [← hm, hγ2_c]
          change (4 * (c₁ + s * γ₁ 1 1)).natAbs < c.natAbs
          rw [hc1, Int.natAbs_mul, Int.natAbs_mul]
          have h4 : (4 : ℤ).natAbs = 4 := rfl
          rw [h4]
          have hs_lt : (c₁ + s * γ₁ 1 1).natAbs < c₁.natAbs := by
            dsimp [s]
            split_ifs with hsame <;> omega
          omega
        have hγ2_in : γ₂ ∈ H := ih _ hγ2_lt γ₂ hγ2_mem rfl
        have hγ_eq : γ = γ₂ * matU ^ (-s) * ModularGroup.T ^ (-k) := by
          simp [γ₂, γ₁, mul_assoc]
        rw [hγ_eq]
        exact H.mul_mem (H.mul_mem hγ2_in (Subgroup.zpow_mem H hU _)) (Subgroup.zpow_mem H hT _)
  intro γ hγ
  exact haux (γ 1 0).natAbs γ hγ rfl

def slDenom (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)

lemma slDenom_ne_zero (γ : SL(2, ℤ)) (z : ℍ) : slDenom γ z ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
  simpa [slDenom, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h

lemma coe_sl_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ)) / slDenom γ z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [slDenom]

lemma slDenom_mul (γ₁ γ₂ : SL(2, ℤ)) (z : ℍ) :
    slDenom (γ₁ * γ₂) z = slDenom γ₁ (γ₂ • z) * slDenom γ₂ z := by
  have h2 := slDenom_ne_zero γ₂ z
  rw [slDenom, slDenom, coe_sl_smul]
  have hc : ((γ₁ * γ₂ : SL(2, ℤ)) 1 0 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hd : ((γ₁ * γ₂ : SL(2, ℤ)) 1 1 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 1 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 1 : ℂ) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hc, hd]
  field_simp [h2]
  simp [slDenom]; ring

lemma slDenom_one (z : ℍ) : slDenom 1 z = 1 := by
  simp [slDenom]

lemma slDenom_neg_one (z : ℍ) : slDenom (-1) z = -1 := by
  simp [slDenom]

lemma thetaFun_pow4_neg_one (z : ℍ) :
    thetaFun ((-1 : SL(2, ℤ)) • z) ^ 4 = slDenom (-1) z ^ 2 * thetaFun z ^ 4 := by
  have hsmul : (-1 : SL(2, ℤ)) • z = z := by
    apply UpperHalfPlane.ext
    rw [coe_sl_smul]
    simp [slDenom]
  rw [hsmul, slDenom_neg_one]
  ring

lemma thetaFun_pow4_T (z : ℍ) :
    thetaFun (ModularGroup.T • z) ^ 4 = slDenom ModularGroup.T z ^ 2 * thetaFun z ^ 4 := by
  have hsmul : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul]
    simp [add_comm]
  have hd : slDenom ModularGroup.T z = 1 := by
    simp [slDenom, ModularGroup.T]
  rw [thetaFun, thetaFun, hsmul, hd]
  have h2 : 2 * ((z : ℂ) + 1) = 2 + 2 * (z : ℂ) := by ring
  rw [h2, jacobiTheta_two_add]
  ring

lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw
    rw [Complex.zero_cpow (by norm_num), zero_pow (by norm_num)]
  · rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have : (2 : ℕ) * (Complex.log w * (1 / 2 : ℂ)) = Complex.log w := by push_cast; ring
    rw [this, Complex.exp_log hw]

lemma thetaFun_pow4_U (z : ℍ) :
    thetaFun (matU • z) ^ 4 = slDenom matU z ^ 2 * thetaFun z ^ 4 := by
  let τ : ℍ := ⟨2 * (z : ℂ), by simp [z.im_pos]⟩
  have hτ_coe : (τ : ℂ) = 2 * (z : ℂ) := rfl
  let τ₁ : ℍ := ModularGroup.S • τ
  let τ₂ : ℍ := (ModularGroup.T ^ (-2 : ℤ)) • τ₁
  let τ₃ : ℍ := ModularGroup.S • τ₂
  have hτ1_coe : (τ₁ : ℂ) = -(τ : ℂ)⁻¹ := by
    change ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹
    rw [UpperHalfPlane.modular_S_smul]
    simp
  have hτ2_coe : (τ₂ : ℂ) = -2 + (τ₁ : ℂ) := by
    change (((ModularGroup.T ^ (-2 : ℤ)) • τ₁ : ℍ) : ℂ) = -2 + (τ₁ : ℂ)
    rw [UpperHalfPlane.modular_T_zpow_smul]
    simp
  have hτ3_coe : (τ₃ : ℂ) = -(τ₂ : ℂ)⁻¹ := by
    change ((ModularGroup.S • τ₂ : ℍ) : ℂ) = -(τ₂ : ℂ)⁻¹
    rw [UpperHalfPlane.modular_S_smul]
    simp
  have hUz : 2 * ((matU • z : ℍ) : ℂ) = (τ₃ : ℂ) := by
    rw [coe_sl_smul, hτ3_coe, hτ2_coe, hτ1_coe, hτ_coe]
    have h4z : (4 : ℂ) * (z : ℂ) + 1 ≠ 0 := by
      simpa [slDenom, matU] using slDenom_ne_zero matU z
    have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
    have hmatU : ((matU 0 0 : ℂ) * (z : ℂ) + (matU 0 1 : ℂ)) / slDenom matU z =
        (z : ℂ) / (4 * (z : ℂ) + 1) := by
      simp [slDenom, matU]
    have hrew : -2 + -(2 * (z : ℂ))⁻¹ = -(4 * (z : ℂ) + 1) / (2 * (z : ℂ)) := by
      field_simp [hz0]; ring
    rw [hmatU, hrew, inv_div]
    field_simp [h4z, hz0]
  have hS1 : jacobiTheta (τ₁ : ℂ) = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta (τ : ℂ) :=
    jacobiTheta_S_smul τ
  have hT2 : jacobiTheta (τ₂ : ℂ) = jacobiTheta (τ₁ : ℂ) := by
    rw [hτ2_coe]
    have := jacobiTheta_two_add (-2 + (τ₁ : ℂ))
    simpa [add_assoc] using this.symm
  have hS2 : jacobiTheta (τ₃ : ℂ) = (-I * (τ₂ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta (τ₂ : ℂ) :=
    jacobiTheta_S_smul τ₂
  have htheta_eq : thetaFun (matU • z) =
      (-I * (τ₂ : ℂ)) ^ (1 / 2 : ℂ) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * thetaFun z := by
    rw [thetaFun, hUz, hS2, hT2, hS1, thetaFun, ← hτ_coe]
    ring
  have hsq : thetaFun (matU • z) ^ 2 = slDenom matU z * thetaFun z ^ 2 := by
    rw [htheta_eq, mul_pow, mul_pow, cpow_half_sq, cpow_half_sq]
    have hprod : (-I * (τ₂ : ℂ)) * (-I * (τ : ℂ)) = slDenom matU z := by
      rw [hτ2_coe, hτ1_coe, hτ_coe]
      have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
      simp only [slDenom, matU, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_fin_const, Int.cast_one, Int.cast_ofNat]
      have h1 : (-I * (-2 + -(2 * (z : ℂ))⁻¹)) * (-I * (2 * (z : ℂ))) =
          (I * I) * ((-2 + -(2 * (z : ℂ))⁻¹) * (2 * (z : ℂ))) := by ring
      rw [h1, I_mul_I]
      field_simp [hz0]
      ring
    rw [hprod]
  calc thetaFun (matU • z) ^ 4
      = (thetaFun (matU • z) ^ 2) ^ 2 := by ring
    _ = (slDenom matU z * thetaFun z ^ 2) ^ 2 := by rw [hsq]
    _ = slDenom matU z ^ 2 * thetaFun z ^ 4 := by ring

lemma thetaFun_pow4_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    thetaFun (γ • z) ^ 4 = slDenom γ z ^ 2 * thetaFun z ^ 4 := by
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∀ w : ℍ, thetaFun (g • w) ^ 4 = slDenom g w ^ 2 * thetaFun w ^ 4}
      one_mem' := fun w => by simp [slDenom_one]
      mul_mem' := fun {a b} ha hb w => by
        rw [mul_smul, ha (b • w), hb w, slDenom_mul]; ring
      inv_mem' := fun {a} ha w => by
        have h1 := ha (a⁻¹ • w)
        rw [smul_inv_smul] at h1
        have hcoc := slDenom_mul a a⁻¹ w
        rw [mul_inv_cancel, slDenom_one] at hcoc
        have hne : slDenom a (a⁻¹ • w) ≠ 0 := slDenom_ne_zero a (a⁻¹ • w)
        have hinv : slDenom a⁻¹ w = (slDenom a (a⁻¹ • w))⁻¹ := eq_inv_of_mul_eq_one_right hcoc.symm
        rw [hinv, inv_pow, h1]
        field_simp [hne] }
  have hle : Subgroup.closure ({-1, ModularGroup.T, matU} : Set SL(2, ℤ)) ≤ S := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact thetaFun_pow4_neg_one
    · exact thetaFun_pow4_T
    · exact thetaFun_pow4_U
  exact hle (Gamma0_four_le_closure hγ) z

lemma continuous_log_slDenom (γ : SL(2, ℤ)) :
    Continuous (fun z : ℍ => Complex.log (slDenom γ z)) := by
  by_cases hc : γ 1 0 = 0
  · have hconst : (fun z : ℍ => Complex.log (slDenom γ z)) = fun _ => Complex.log (γ 1 1 : ℂ) := by
      ext z; simp [slDenom, hc]
    rw [hconst]; exact continuous_const
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    have hslit : slDenom γ z ∈ Complex.slitPlane := by
      right
      simp only [slDenom, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
      have hcz : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
      exact mul_ne_zero hcz (ne_of_gt z.im_pos)
    have hcont_d : ContinuousAt (fun w : ℍ => slDenom γ w) z := by
      unfold slDenom
      exact (continuousAt_const.mul UpperHalfPlane.continuous_coe.continuousAt).add continuousAt_const
    have hlog : ContinuousAt Complex.log (slDenom γ z) :=
      (differentiableAt_id.clog hslit).continuousAt
    exact hlog.comp hcont_d

lemma exists_const_int_mul_two_pi_I {h : ℍ → ℂ} (hcont : Continuous h)
    (hexp : ∀ z : ℍ, cexp (h z) = 1) :
    ∃ n : ℤ, ∀ z : ℍ, h z = (n : ℂ) * (2 * π * I) := by
  have hint : ∀ z : ℍ, ∃ k : ℤ, h z = (k : ℂ) * (2 * π * I) := fun z =>
    Complex.exp_eq_one_iff.mp (hexp z)
  let g : ℍ → ℝ := fun z => (h z / (2 * π * I)).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp (hcont.div_const (2 * π * I))
  have hg_int : ∀ z : ℍ, ∀ k : ℤ, h z = (k : ℂ) * (2 * π * I) → g z = (k : ℝ) := by
    intro z k hk
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
      exact Complex.I_ne_zero
    simp [g, hk, mul_div_cancel_right₀ _ h2pi]
  rcases hint UpperHalfPlane.I with ⟨n, hn⟩
  refine ⟨n, fun z => ?_⟩
  have hU_clopen : IsClopen {w : ℍ | g w = (n : ℝ)} := by
    constructor
    · exact isClosed_eq hg_cont continuous_const
    · have heq : {w : ℍ | g w = (n : ℝ)} = g ⁻¹' Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioo]
        constructor
        · intro hw; rw [hw]; constructor <;> linarith
        · intro ⟨h1, h2⟩
          rcases hint w with ⟨k, hk⟩
          rw [hg_int w k hk] at h1 h2 ⊢
          have hkn : k = n := by
            have hlt1 : (n : ℤ) - 1 < k := by
              by_contra hle; push_neg at hle
              have : (k : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hle
              linarith
            have hlt2 : k < (n : ℤ) + 1 := by
              by_contra hle; push_neg at hle
              have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
              linarith
            omega
          exact_mod_cast hkn
      rw [heq]
      exact isOpen_Ioo.preimage hg_cont
  have hne : ({w : ℍ | g w = (n : ℝ)} : Set ℍ).Nonempty :=
    ⟨UpperHalfPlane.I, hg_int UpperHalfPlane.I n hn⟩
  have huniv : {w : ℍ | g w = (n : ℝ)} = Set.univ :=
    hU_clopen.eq_univ hne
  have hgz : g z = (n : ℝ) := by
    have : z ∈ {w : ℍ | g w = (n : ℝ)} := by rw [huniv]; trivial
    exact this
  rcases hint z with ⟨k, hk⟩
  have hkn : (k : ℝ) = (n : ℝ) := (hg_int z k hk).symm.trans hgz
  have hkeq : k = n := by exact_mod_cast hkn
  rw [hk, hkeq]

noncomputable def qMap (z : ℍ) : ℂ :=
  cexp (2 * π * I * (z : ℂ))

lemma norm_qMap_lt_one (z : ℍ) : ‖qMap z‖ < 1 := by
  unfold qMap
  rw [Complex.norm_exp]
  have hre : (2 * π * I * (z : ℂ)).re = -2 * Real.pi * z.im := by
    simp [mul_re, mul_im]
  rw [hre, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos, z.im_pos]

lemma thetaDisk_qMap (z : ℍ) : thetaDisk (qMap z) = thetaFun z :=
  thetaDisk_eq_thetaFun z

lemma continuous_thetaLog_qMap : Continuous (fun z : ℍ => thetaLog (qMap z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hq : qMap z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; exact norm_qMap_lt_one z
  have hL : ContinuousAt thetaLog (qMap z) :=
    (differentiableOn_thetaLog.differentiableAt (Metric.isOpen_ball.mem_nhds hq)).continuousAt
  have hq_cont : ContinuousAt qMap z := by
    unfold qMap
    exact Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul UpperHalfPlane.continuous_coe.continuousAt)
  exact hL.comp hq_cont

lemma exists_thetaLog_shift (γ : CongruenceSubgroup.Gamma0 4) :
    ∃ n : ℤ, ∀ z : ℍ,
      4 * thetaLog (qMap ((γ : SL(2, ℤ)) • z)) - 4 * thetaLog (qMap z) -
        2 * Complex.log (slDenom (γ : SL(2, ℤ)) z) = (n : ℂ) * (2 * π * I) := by
  let h : ℍ → ℂ := fun z =>
    4 * thetaLog (qMap ((γ : SL(2, ℤ)) • z)) - 4 * thetaLog (qMap z) -
      2 * Complex.log (slDenom (γ : SL(2, ℤ)) z)
  have hsmul_cont : Continuous (fun z : ℍ => (γ : SL(2, ℤ)) • z) :=
    continuous_const_smul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ : SL(2, ℤ)))
  have hcont : Continuous h := by
    exact ((continuous_const.mul (continuous_thetaLog_qMap.comp hsmul_cont)).sub
      (continuous_const.mul continuous_thetaLog_qMap)).sub
      (continuous_const.mul (continuous_log_slDenom (γ : SL(2, ℤ))))
  have hexp : ∀ z : ℍ, cexp (h z) = 1 := by
    intro z
    dsimp only [h]
    rw [Complex.exp_sub, Complex.exp_sub]
    have h4a : cexp (4 * thetaLog (qMap ((γ : SL(2, ℤ)) • z))) = thetaFun ((γ : SL(2, ℤ)) • z) ^ 4 := by
      rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
        cexp_thetaLog_eq_thetaDisk (norm_qMap_lt_one _), thetaDisk_qMap]
    have h4b : cexp (4 * thetaLog (qMap z)) = thetaFun z ^ 4 := by
      rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
        cexp_thetaLog_eq_thetaDisk (norm_qMap_lt_one _), thetaDisk_qMap]
    have h2d : cexp (2 * Complex.log (slDenom (γ : SL(2, ℤ)) z)) = slDenom (γ : SL(2, ℤ)) z ^ 2 := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
        Complex.exp_log (slDenom_ne_zero _ _)]
    have hth_ne : thetaFun z ≠ 0 := by
      rw [← thetaDisk_qMap, ← cexp_thetaLog_eq_thetaDisk (norm_qMap_lt_one z)]
      exact Complex.exp_ne_zero _
    have hd_ne : slDenom (γ : SL(2, ℤ)) z ≠ 0 := slDenom_ne_zero _ _
    rw [h4a, h4b, h2d, thetaFun_pow4_Gamma0 γ.2 z]
    field_simp [hth_ne, hd_ne]
  exact exists_const_int_mul_two_pi_I hcont hexp

noncomputable def thetaPowFun (r : ℚ) (z : ℍ) : ℂ :=
  thetaPowDisk r (qMap z)

noncomputable def thetaMultiplier (r : ℚ) (γ : CongruenceSubgroup.Gamma0 4) : ℂ :=
  cexp (π * I * (r : ℂ) * ((Classical.choose (exists_thetaLog_shift γ) : ℤ) : ℂ))

lemma thetaPowFun_transform (r : ℚ) (γ : CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    thetaPowFun r ((γ : SL(2, ℤ)) • z) =
      thetaMultiplier r γ * automorphyFactor r (γ : SL(2, ℤ)) z * thetaPowFun r z := by
  set n : ℤ := Classical.choose (exists_thetaLog_shift γ)
  have hn := Classical.choose_spec (exists_thetaLog_shift γ) z
  have hL : 2 * (r : ℂ) * thetaLog (qMap ((γ : SL(2, ℤ)) • z)) =
      π * I * (r : ℂ) * (n : ℂ) + Complex.log (slDenom (γ : SL(2, ℤ)) z) * (r : ℂ) +
      2 * (r : ℂ) * thetaLog (qMap z) := by
    linear_combination ((r : ℂ) / 2) * hn
  unfold thetaPowFun thetaPowDisk thetaMultiplier automorphyFactor
  change cexp (2 * (r : ℂ) * thetaLog (qMap ((γ : SL(2, ℤ)) • z))) =
    cexp (π * I * (r : ℂ) * (n : ℂ)) * (slDenom (γ : SL(2, ℤ)) z) ^ (r : ℂ) *
      cexp (2 * (r : ℂ) * thetaLog (qMap z))
  rw [Complex.cpow_def_of_ne_zero (slDenom_ne_zero _ _), ← Complex.exp_add, ← Complex.exp_add, hL]

lemma isMultiplierSystem_thetaMultiplier (r : ℚ) :
    IsMultiplierSystem (CongruenceSubgroup.Gamma0 4) r (thetaMultiplier r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ
    unfold thetaMultiplier
    set n : ℤ := Classical.choose (exists_thetaLog_shift γ)
    have harg : π * I * (r : ℂ) * (n : ℂ) = ((Real.pi * (r : ℝ) * (n : ℝ) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  · intro γ
    unfold thetaMultiplier
    set n : ℤ := Classical.choose (exists_thetaLog_shift γ)
    rw [← Complex.exp_nat_mul]
    have hrat : (r.den : ℂ) * (r : ℂ) = (r.num : ℂ) := by
      have h1 : (r.den : ℚ) * r = (r.num : ℚ) := by
        have := Rat.mul_den_eq_num r
        linarith [mul_comm r (r.den : ℚ)]
      have h2 := congrArg (Rat.cast (K := ℂ)) h1
      push_cast at h2; exact h2
    have harg : ((2 * r.den : ℕ) : ℂ) * (π * I * (r : ℂ) * (n : ℂ)) =
        ((r.num * n : ℤ) : ℂ) * (2 * π * I) := by
      push_cast
      linear_combination (2 * π * I * (n : ℂ)) * hrat
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · intro γ₁ γ₂ z
    have h1 := thetaPowFun_transform r (γ₁ * γ₂) z
    have h2 := thetaPowFun_transform r γ₁ ((γ₂ : SL(2, ℤ)) • z)
    have h3 := thetaPowFun_transform r γ₂ z
    have hsmul : ((γ₁ * γ₂ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) • z =
        (γ₁ : SL(2, ℤ)) • ((γ₂ : SL(2, ℤ)) • z) := by
      change ((γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ))) • z = _
      exact mul_smul _ _ _
    rw [hsmul, h2, h3] at h1
    have hne : thetaPowFun r z ≠ 0 := Complex.exp_ne_zero _
    apply mul_right_cancel₀ hne
    linear_combination -h1

-- Part 5: Cusp behavior and exact characterization 0 ≤ r

def matSigma : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

lemma exists_coset_rep (α : SL(2, ℤ)) :
    ∃ γ ∈ CongruenceSubgroup.Gamma0 4,
      α = γ * 1 ∨
      (∃ k : Fin 4, α = γ * (ModularGroup.S * ModularGroup.T ^ (k : ℤ))) ∨
      α = γ * matSigma := by
  have hdet : α 0 0 * α 1 1 - α 0 1 * α 1 0 = 1 := by
    have := α.prop; rw [Matrix.det_fin_two] at this; exact this
  set c := α 1 0
  set d := α 1 1
  have hmod : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · refine ⟨α, ?_, Or.inl (mul_one α).symm⟩
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero h0
  · let k : Fin 4 := ⟨(d % 4).toNat, by omega⟩
    let M : SL(2, ℤ) := ⟨!![(k : ℤ), 1; -1, 0], by simp [Matrix.det_fin_two]⟩
    have hST_inv : (ModularGroup.S * ModularGroup.T ^ (k : ℤ))⁻¹ = M := by
      symm
      apply eq_inv_of_mul_eq_one_right
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;>
        simp [M, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨α * M, ?_, Or.inr (Or.inl ⟨k, by rw [← hST_inv]; simp [mul_assoc]⟩)⟩
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc_val : (α * M : SL(2, ℤ)) 1 0 = c * (k : ℤ) - d := by
      change (α.1 * M.1) 1 0 = c * (k : ℤ) - d
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, c, d]; ring
    rw [hc_val]
    have hk_eq : ((k : ℕ) : ℤ) = d % 4 := by
      change ((d % 4).toNat : ℤ) = d % 4; omega
    rw [hk_eq]
    have hc_div : c = 4 * (c / 4) + 1 := by omega
    have hd_div : d = 4 * (d / 4) + d % 4 := by omega
    refine ⟨(c / 4) * (d % 4) - d / 4, ?_⟩
    linear_combination (d % 4) * hc_div - hd_div
  · let M : SL(2, ℤ) := ⟨!![1, 0; -2, 1], by decide⟩
    have hsig_inv : matSigma⁻¹ = M := by
      symm; apply eq_inv_of_mul_eq_one_right
      ext i j; fin_cases i <;> fin_cases j <;> decide
    refine ⟨α * M, ?_, Or.inr (Or.inr (by rw [← hsig_inv]; simp [mul_assoc]))⟩
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc_val : (α * M : SL(2, ℤ)) 1 0 = c - 2 * d := by
      change (α.1 * M.1) 1 0 = c - 2 * d
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, c, d]; ring
    rw [hc_val]
    have hd_odd : d % 2 = 1 := by
      by_contra h
      have hd2 : (2 : ℤ) ∣ d := Int.dvd_of_emod_eq_zero (by omega)
      have hc2 : (2 : ℤ) ∣ c := Int.dvd_of_emod_eq_zero (by omega)
      rcases hd2 with ⟨r, hr⟩; rcases hc2 with ⟨s, hs⟩
      have h1 : α 0 0 * (2 * r) - α 0 1 * (2 * s) = 1 := by rw [← hr, ← hs]; exact hdet
      have h2 : (2 : ℤ) ∣ 1 := ⟨α 0 0 * r - α 0 1 * s, by linarith⟩
      omega
    have : (c - 2 * d) % 4 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero this
  · let k : Fin 4 := ⟨((-d) % 4).toNat, by omega⟩
    let M : SL(2, ℤ) := ⟨!![(k : ℤ), 1; -1, 0], by simp [Matrix.det_fin_two]⟩
    have hST_inv : (ModularGroup.S * ModularGroup.T ^ (k : ℤ))⁻¹ = M := by
      symm
      apply eq_inv_of_mul_eq_one_right
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;>
        simp [M, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨α * M, ?_, Or.inr (Or.inl ⟨k, by rw [← hST_inv]; simp [mul_assoc]⟩)⟩
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc_val : (α * M : SL(2, ℤ)) 1 0 = c * (k : ℤ) - d := by
      change (α.1 * M.1) 1 0 = c * (k : ℤ) - d
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, c, d]; ring
    rw [hc_val]
    have hk_eq : ((k : ℕ) : ℤ) = (-d) % 4 := by
      change (((-d) % 4).toNat : ℤ) = (-d) % 4; omega
    rw [hk_eq]
    have hc_div : c = 4 * (c / 4) + 3 := by omega
    have hd_div : -d = 4 * ((-d) / 4) + (-d) % 4 := by omega
    refine ⟨(c / 4) * ((-d) % 4) + (-d) % 4 + (-d) / 4, ?_⟩
    linear_combination ((-d) % 4) * hc_div + hd_div

lemma jacobiTheta_one_add {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (1 + τ) = 2 * jacobiTheta (4 * τ) - jacobiTheta τ := by
  have h1 : Summable (fun n : ℤ => cexp (π * I * (n : ℂ) ^ 2 * (1 + τ))) := by
    have := hasSum_jacobiTheta₂_term 0 (show 0 < (1 + τ).im by simpa using hτ)
    simpa [jacobiTheta₂_term] using this.summable
  have h2 : Summable (fun n : ℤ => cexp (π * I * (n : ℂ) ^ 2 * τ)) := by
    have := hasSum_jacobiTheta₂_term 0 hτ
    simpa [jacobiTheta₂_term] using this.summable
  have hsplit : ∀ (f : ℤ → ℂ), Summable f →
      (∑' n : ℤ, f n) = (∑' m : ℤ, f (2 * m)) + (∑' m : ℤ, f (2 * m + 1)) := by
    intro f hf
    have he : Summable (fun m : ℤ => f (2 * m)) :=
      hf.comp_injective (show Function.Injective (fun m : ℤ => 2 * m) from fun a b h => by dsimp only at h; omega)
    have ho : Summable (fun m : ℤ => f (2 * m + 1)) :=
      hf.comp_injective (show Function.Injective (fun m : ℤ => 2 * m + 1) from fun a b h => by dsimp only at h; omega)
    let e : ℤ ⊕ ℤ ≃ ℤ :=
      { toFun := Sum.elim (fun m => 2 * m) (fun m => 2 * m + 1)
        invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
        left_inv := fun x => by
          cases x with
          | inl m => simp
          | inr m =>
            have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
            simp [hmod, hdiv]
        right_inv := fun n => by
          by_cases h : n % 2 = 0 <;> simp [h] <;> omega }
    rw [← e.tsum_eq f]
    exact Summable.tsum_sum (f := f ∘ e) he ho
  have heven : ∀ m : ℤ, cexp (π * I * ((2 * m : ℤ) : ℂ) ^ 2 * (1 + τ)) =
      cexp (π * I * (m : ℂ) ^ 2 * (4 * τ)) := by
    intro m
    have harg : π * I * ((2 * m : ℤ) : ℂ) ^ 2 * (1 + τ) =
        π * I * (m : ℂ) ^ 2 * (4 * τ) + ((2 * m ^ 2 : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hodd : ∀ m : ℤ, cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (1 + τ)) =
      -cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ) := by
    intro m
    have harg : π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (1 + τ) =
        π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ + π * I +
        ((2 * m ^ 2 + 2 * m : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I, mul_neg_one]
  have heven2 : ∀ m : ℤ, cexp (π * I * ((2 * m : ℤ) : ℂ) ^ 2 * τ) =
      cexp (π * I * (m : ℂ) ^ 2 * (4 * τ)) := by
    intro m; congr 1; push_cast; ring
  unfold jacobiTheta
  rw [hsplit _ h1, hsplit _ h2]
  simp only [heven, hodd, heven2, tsum_neg]
  ring

lemma thetaFun_sigma_identity (z : ℍ) :
    thetaFun (matSigma • z) =
      (-I * (2 * (z : ℂ) + 1)) ^ (1 / 2 : ℂ) *
        (jacobiTheta ((2 * (z : ℂ) + 1) / 4) - jacobiTheta (2 * (z : ℂ) + 1)) := by
  let w : ℍ := ⟨2 * (z : ℂ) + 1, by simp [z.im_pos]⟩
  have hw_coe : (w : ℂ) = 2 * (z : ℂ) + 1 := rfl
  let w4 : ℍ := ⟨(2 * (z : ℂ) + 1) / 4, by
    have : ((2 * (z : ℂ) + 1) / 4).im = z.im / 2 := by
      simp [div_ofNat_im]; ring
    linarith [z.im_pos]⟩
  have hw4_coe : (w4 : ℂ) = (2 * (z : ℂ) + 1) / 4 := rfl
  have hsig : 2 * ((matSigma • z : ℍ) : ℂ) = 1 + (-(w : ℂ)⁻¹) := by
    rw [coe_sl_smul, hw_coe]
    have hne : (2 : ℂ) * (z : ℂ) + 1 ≠ 0 := by
      simpa [slDenom, matSigma] using slDenom_ne_zero matSigma z
    simp only [slDenom, matSigma, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_fin_const, Int.cast_one, Int.cast_zero,
      Int.cast_ofNat, one_mul, add_zero]
    field_simp [hne]; ring
  have hSw : (-(w : ℂ)⁻¹) = (ModularGroup.S • w : ℍ) := by
    change -(w : ℂ)⁻¹ = ((ModularGroup.S • w : ℍ) : ℂ)
    rw [UpperHalfPlane.modular_S_smul]; simp
  have hSw4 : 4 * (-(w : ℂ)⁻¹) = (ModularGroup.S • w4 : ℍ) := by
    change 4 * (-(w : ℂ)⁻¹) = ((ModularGroup.S • w4 : ℍ) : ℂ)
    rw [UpperHalfPlane.modular_S_smul]
    simp only [UpperHalfPlane.coe_mk, hw_coe, hw4_coe]
    have hne : (2 : ℂ) * (z : ℂ) + 1 ≠ 0 := by
      simpa [slDenom, matSigma] using slDenom_ne_zero matSigma z
    field_simp [hne]
  rw [thetaFun, hsig, jacobiTheta_one_add (by rw [hSw]; exact (ModularGroup.S • w).im_pos)]
  rw [hSw4, hSw, jacobiTheta_S_smul w4, jacobiTheta_S_smul w, hw4_coe, hw_coe]
  have hscale : 2 * (-I * ((2 * (z : ℂ) + 1) / 4)) ^ (1 / 2 : ℂ) =
      (-I * (2 * (z : ℂ) + 1)) ^ (1 / 2 : ℂ) := by
    have hx : -I * (2 * (z : ℂ) + 1) ≠ 0 := by
      apply mul_ne_zero (by simp)
      simpa [slDenom, matSigma] using slDenom_ne_zero matSigma z
    have hrew : -I * ((2 * (z : ℂ) + 1) / 4) = ((1 / 4 : ℝ) : ℂ) * (-I * (2 * (z : ℂ) + 1)) := by
      push_cast; ring
    have hne4 : ((1 / 4 : ℝ) : ℂ) * (-I * (2 * (z : ℂ) + 1)) ≠ 0 :=
      mul_ne_zero (by norm_num) hx
    rw [hrew, Complex.cpow_def_of_ne_zero hne4, Complex.cpow_def_of_ne_zero hx,
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 4) hx, add_mul, Complex.exp_add]
    have h14 : cexp (((Real.log (1 / 4) : ℝ) : ℂ) * (1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
      have harg : ((Real.log (1 / 4) : ℝ) : ℂ) * (1 / 2 : ℂ) =
          (((Real.log (1 / 4) * (1 / 2) : ℝ) : ℂ)) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp]
      have : Real.exp (Real.log (1 / 4) * (1 / 2)) = 1 / 2 := by
        rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← Real.sqrt_eq_rpow]
        norm_num
      rw [this]; push_cast; rfl
    rw [h14]; ring
  rw [← mul_assoc, hscale]
  ring

lemma norm_thetaFun_sigma_bounds {z : ℍ} (hz : 1 ≤ z.im) :
    Real.exp (-Real.pi * z.im / 2) ≤
      ‖2 * (z : ℂ) + 1‖ ^ (-(1 / 2 : ℝ)) * ‖thetaFun (matSigma • z)‖ ∧
    ‖2 * (z : ℂ) + 1‖ ^ (-(1 / 2 : ℝ)) * ‖thetaFun (matSigma • z)‖ ≤
      3 * Real.exp (-Real.pi * z.im / 2) := by
  have hdiff : jacobiTheta ((2 * (z : ℂ) + 1) / 4) - jacobiTheta (2 * (z : ℂ) + 1) =
      2 * cexp (π * I / 4) * cexp (π * I * (z : ℂ) / 2) *
        (1 + ∑' k : ℕ, cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2)) := by
    have h4 : Summable (fun n : ℤ => cexp (π * I * (n : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4))) := by
      have him4 : 0 < ((2 * (z : ℂ) + 1) / 4).im := by
        have : ((2 * (z : ℂ) + 1) / 4).im = z.im / 2 := by simp [div_ofNat_im]; ring
        linarith [z.im_pos]
      have := hasSum_jacobiTheta₂_term 0 him4
      simpa [jacobiTheta₂_term] using this.summable
    have hsplit : (∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4))) =
        (∑' m : ℤ, cexp (π * I * ((2 * m : ℤ) : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4))) +
        (∑' m : ℤ, cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4))) := by
      let e : ℤ ⊕ ℤ ≃ ℤ :=
        { toFun := Sum.elim (fun m => 2 * m) (fun m => 2 * m + 1)
          invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
          left_inv := fun x => by
            cases x with
            | inl m => simp
            | inr m =>
              have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
              have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
              simp [hmod, hdiv]
          right_inv := fun n => by
            by_cases h : n % 2 = 0 <;> simp [h] <;> omega }
      rw [← e.tsum_eq]
      have he_inj : Function.Injective (fun m : ℤ => 2 * m) := fun a b h => by dsimp only at h; omega
      have ho_inj : Function.Injective (fun m : ℤ => 2 * m + 1) := fun a b h => by dsimp only at h; omega
      exact Summable.tsum_sum (f := fun x : ℤ ⊕ ℤ => cexp (π * I * ((e x : ℤ) : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4)))
        (h4.comp_injective he_inj) (h4.comp_injective ho_inj)
    have heven : ∀ m : ℤ, cexp (π * I * ((2 * m : ℤ) : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4)) =
        cexp (π * I * (m : ℂ) ^ 2 * (2 * (z : ℂ) + 1)) := by
      intro m; congr 1; push_cast; ring
    have hodd : ∀ m : ℤ, cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4)) =
        cexp (π * I / 4) * cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2) := by
      intro m
      have harg : π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4) =
          π * I / 4 + π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2 +
          (((m * (m + 1) / 2 : ℤ) : ℂ)) * (2 * π * I) := by
        have h2 : (2 : ℤ) ∣ m * (m + 1) := Int.even_mul_succ_self m |>.two_dvd
        have hcast : ((m * (m + 1) / 2 : ℤ) : ℂ) * 2 = ((m * (m + 1) : ℤ) : ℂ) := by
          exact_mod_cast Int.ediv_mul_cancel h2
        push_cast at hcast ⊢
        linear_combination -(π * I) * hcast
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    unfold jacobiTheta
    rw [hsplit]
    simp only [heven, add_sub_cancel_left, hodd, tsum_mul_left]
    have hsum_odd : Summable (fun m : ℤ => cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2)) := by
      have ho_inj : Function.Injective (fun m : ℤ => 2 * m + 1) := fun a b h => by dsimp only at h; omega
      have h4o : Summable (fun m : ℤ => cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4))) :=
        h4.comp_injective ho_inj
      have hrew : (fun m : ℤ => cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2)) =
          fun m => (cexp (π * I / 4))⁻¹ * cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * ((2 * (z : ℂ) + 1) / 4)) := by
        ext m; rw [hodd, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
      rw [hrew]; exact h4o.mul_left _
    have hnat_sum : Summable (fun k : ℕ => cexp (π * I * (((2 * k + 1 : ℕ) : ℂ) ^ 2) * (z : ℂ) / 2)) := by
      have hinj : Function.Injective (fun k : ℕ => (k : ℤ)) := fun a b h => Int.ofNat.inj h
      have h1 : Summable (fun k : ℕ => cexp (π * I * ((2 * (k : ℤ) + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2)) :=
        hsum_odd.comp_injective hinj
      refine h1.congr fun k => ?_; congr 1
    have hint_eq : (∑' m : ℤ, cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2)) =
        2 * ∑' k : ℕ, cexp (π * I * (((2 * k + 1 : ℕ) : ℂ) ^ 2) * (z : ℂ) / 2) := by
      have hpos_s : Summable (fun k : ℕ => cexp (π * I * ((2 * (k : ℤ) + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2)) :=
        hnat_sum.congr fun k => by congr 1
      have hneg : ∀ k : ℕ, cexp (π * I * ((2 * (-((k : ℤ) + 1)) + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2) =
          cexp (π * I * (((2 * k + 1 : ℕ) : ℂ) ^ 2) * (z : ℂ) / 2) := by
        intro k; congr 1; push_cast; ring
      have hsum_neg : Summable (fun k : ℕ => cexp (π * I * ((2 * (-((k : ℤ) + 1)) + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2)) := by
        simp only [hneg]; exact hnat_sum
      have hts := tsum_of_nat_of_neg_add_one
        (f := fun m : ℤ => cexp (π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2))
        hpos_s hsum_neg
      rw [hts]
      simp only [hneg]
      have hcast_eq : (∑' k : ℕ, cexp (π * I * ((2 * (k : ℤ) + 1 : ℤ) : ℂ) ^ 2 * (z : ℂ) / 2)) =
          ∑' k : ℕ, cexp (π * I * (((2 * k + 1 : ℕ) : ℂ) ^ 2) * (z : ℂ) / 2) := by
        congr 1
      rw [hcast_eq]; ring
    rw [hint_eq, hnat_sum.tsum_eq_zero_add]
    have h0 : cexp (π * I * (((2 * 0 + 1 : ℕ) : ℂ) ^ 2) * (z : ℂ) / 2) = cexp (π * I * (z : ℂ) / 2) := by
      congr 1; push_cast; ring
    have hshift : ∀ k : ℕ, cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) * (z : ℂ) / 2) =
        cexp (π * I * (z : ℂ) / 2) *
          cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2) := by
      intro k; rw [← Complex.exp_add]; congr 1; ring
    simp only [h0, hshift, tsum_mul_left]
    ring
  have hnorm_fac : ‖(-I * (2 * (z : ℂ) + 1)) ^ (1 / 2 : ℂ)‖ = ‖2 * (z : ℂ) + 1‖ ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
    simp [norm_mul]
  have hnorm_eq : ‖2 * (z : ℂ) + 1‖ ^ (-(1 / 2 : ℝ)) * ‖thetaFun (matSigma • z)‖ =
      2 * Real.exp (-Real.pi * z.im / 2) *
        ‖1 + ∑' k : ℕ, cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2)‖ := by
    rw [thetaFun_sigma_identity, norm_mul, hnorm_fac, hdiff]
    have hpos : 0 < ‖2 * (z : ℂ) + 1‖ := norm_pos_iff.mpr (by
      simpa [slDenom, matSigma] using slDenom_ne_zero matSigma z)
    have hcancel : ‖2 * (z : ℂ) + 1‖ ^ (-(1 / 2 : ℝ)) * ‖2 * (z : ℂ) + 1‖ ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hpos]; simp
    have hpi4 : ‖cexp (π * I / 4)‖ = 1 := by
      have : π * I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hq4 : ‖cexp (π * I * (z : ℂ) / 2)‖ = Real.exp (-Real.pi * z.im / 2) := by
      rw [Complex.norm_exp]
      congr 1
      have : π * I * (z : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * I * (z : ℂ) := by push_cast; ring
      rw [this]; simp [mul_re, mul_im]; ring
    rw [← mul_assoc, hcancel, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hpi4, hq4]
    ring
  have htail_le : ‖∑' k : ℕ, cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2)‖ ≤ 1 / 2 := by
    have hterm : ∀ k : ℕ,
        ‖cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2)‖ ≤
          Real.exp (-4 * Real.pi) ^ (k + 1) := by
      intro k
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      set c : ℝ := ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 - 1
      have harg : π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2 =
          ((Real.pi * c / 2 : ℝ) : ℂ) * I * (z : ℂ) := by
        push_cast [c]; ring
      have hre : (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2).re =
          -Real.pi * c * z.im / 2 := by
        rw [harg]; simp [mul_re, mul_im]; ring
      rw [hre]
      have hge8 : (8 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ c := by
        dsimp [c]; push_cast; nlinarith
      have hpi0 : 0 < Real.pi := Real.pi_pos
      have hc0 : 0 ≤ c := by linarith [show (0 : ℝ) ≤ 8 * ((k + 1 : ℕ) : ℝ) by positivity]
      have hpic0 : 0 ≤ Real.pi * c := mul_nonneg (le_of_lt hpi0) hc0
      have hprod1 : Real.pi * (8 * ((k + 1 : ℕ) : ℝ)) ≤ Real.pi * c := by nlinarith
      have hprod2 : Real.pi * c * 1 ≤ Real.pi * c * z.im := mul_le_mul_of_nonneg_left hz hpic0
      linarith
    have hr1 : Real.exp (-4 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hr_le : Real.exp (-4 * Real.pi) ≤ 1 / 3 := by
      have h1 : Real.exp (-4 * Real.pi) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
      have h2 : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ)
        linarith
      have h3 : Real.exp (-2) ≤ 1 / 3 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have hgeom : Summable (fun k : ℕ => Real.exp (-4 * Real.pi) ^ (k + 1)) := by
      have : (fun k : ℕ => Real.exp (-4 * Real.pi) ^ (k + 1)) =
          fun k => Real.exp (-4 * Real.pi) * Real.exp (-4 * Real.pi) ^ k := by
        ext k; rw [pow_succ']
      rw [this]
      exact (summable_geometric_of_lt_one (Real.exp_nonneg _) hr1).mul_left _
    calc ‖∑' k : ℕ, cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2)‖
        ≤ ∑' k : ℕ, ‖cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2)‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom)
      _ ≤ ∑' k : ℕ, Real.exp (-4 * Real.pi) ^ (k + 1) :=
          Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom) hgeom
      _ = Real.exp (-4 * Real.pi) * (1 - Real.exp (-4 * Real.pi))⁻¹ := by
          have : (fun k : ℕ => Real.exp (-4 * Real.pi) ^ (k + 1)) =
              fun k => Real.exp (-4 * Real.pi) * Real.exp (-4 * Real.pi) ^ k := by
            ext k; rw [pow_succ']
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr1]
      _ ≤ (1 / 3) * (1 - 1 / 3)⁻¹ := by
          have hpos : 0 < 1 - (1 / 3 : ℝ) := by norm_num
          have hinv : (1 - Real.exp (-4 * Real.pi))⁻¹ ≤ (1 - 1 / 3)⁻¹ :=
            inv_anti₀ hpos (by linarith)
          exact mul_le_mul hr_le hinv (by positivity) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hlow : (1 / 2 : ℝ) ≤ ‖1 + ∑' k : ℕ, cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-(∑' k : ℕ, cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2)))
    simp only [sub_neg_eq_add, norm_neg, norm_one] at htri
    linarith
  have hhigh : ‖1 + ∑' k : ℕ, cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2)‖ ≤ 3 / 2 := by
    have htri := norm_add_le (1 : ℂ) (∑' k : ℕ, cexp (π * I * (((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 - 1) * (z : ℂ) / 2))
    rw [norm_one] at htri
    linarith
  rw [hnorm_eq]
  have hexp0 : 0 ≤ Real.exp (-Real.pi * z.im / 2) := Real.exp_nonneg _
  constructor <;> nlinarith

lemma norm_jacobiTheta_le_three {τ : ℂ} (hτ : 1 ≤ τ.im) :
    ‖jacobiTheta τ‖ ≤ 3 := by
  have hpos : 0 < τ.im := by linarith
  have h1 := norm_jacobiTheta_sub_one_le hpos
  have hexp_le : Real.exp (-Real.pi * τ.im) ≤ 1 / 3 := by
    have ha : Real.exp (-Real.pi * τ.im) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have hb : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hc : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hb
    linarith
  have hsub_pos : 0 < 1 - Real.exp (-Real.pi * τ.im) := by linarith
  have hfrac : 2 / (1 - Real.exp (-Real.pi * τ.im)) * Real.exp (-Real.pi * τ.im) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hsub_pos]
    linarith
  have htri : ‖jacobiTheta τ‖ ≤ ‖jacobiTheta τ - 1‖ + ‖(1 : ℂ)‖ := by
    calc ‖jacobiTheta τ‖ = ‖(jacobiTheta τ - 1) + 1‖ := by ring_nf
      _ ≤ ‖jacobiTheta τ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
  rw [norm_one] at htri
  linarith

lemma norm_thetaPowFun_eq (r : ℚ) (z : ℍ) :
    ‖thetaPowFun r z‖ = ‖thetaFun z‖ ^ (2 * (r : ℝ)) := by
  unfold thetaPowFun thetaPowDisk
  rw [Complex.norm_exp]
  have hre : (2 * (r : ℂ) * thetaLog (qMap z)).re = 2 * (r : ℝ) * (thetaLog (qMap z)).re := by
    have : (2 * (r : ℂ)) = ((2 * (r : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; simp [mul_re]
  rw [hre]
  have hth : ‖thetaFun z‖ = Real.exp (thetaLog (qMap z)).re := by
    rw [← thetaDisk_qMap, ← cexp_thetaLog_eq_thetaDisk (norm_qMap_lt_one z), Complex.norm_exp]
  rw [hth, ← Real.exp_mul, mul_comm]

lemma norm_slash_thetaPowFun_eq (r : ℚ) (α : SL(2, ℤ)) (z : ℍ) :
    ‖(automorphyFactor r α z)⁻¹ * thetaPowFun r (α • z)‖ =
      (‖slDenom α z‖ ^ (-(1 / 2 : ℝ)) * ‖thetaFun (α • z)‖) ^ (2 * (r : ℝ)) := by
  rw [norm_mul, norm_inv, norm_thetaPowFun_eq]
  have haut : ‖automorphyFactor r α z‖ = ‖slDenom α z‖ ^ (r : ℝ) := by
    unfold automorphyFactor slDenom
    have hcast : (r : ℂ) = ((r : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_cpow_real]
  rw [haut, ← Real.rpow_neg (norm_nonneg _)]
  have hdpos : 0 ≤ ‖slDenom α z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  have htpos : 0 ≤ ‖thetaFun (α • z)‖ := norm_nonneg _
  rw [Real.mul_rpow hdpos htpos, ← Real.rpow_mul (norm_nonneg _)]
  have hexp : -(1 / 2 : ℝ) * (2 * (r : ℝ)) = -(r : ℝ) := by ring
  rw [hexp]

lemma norm_slash_gamma_mul (r : ℚ) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4)
    (β : SL(2, ℤ)) (z : ℍ) :
    ‖(automorphyFactor r (γ * β) z)⁻¹ * thetaPowFun r ((γ * β) • z)‖ =
      ‖(automorphyFactor r β z)⁻¹ * thetaPowFun r (β • z)‖ := by
  rw [mul_smul, thetaPowFun_transform r ⟨γ, hγ⟩ (β • z)]
  have hv : ‖thetaMultiplier r ⟨γ, hγ⟩‖ = 1 := (isMultiplierSystem_thetaMultiplier r).1 ⟨γ, hγ⟩
  have haut : ∀ g : SL(2, ℤ), ∀ w : ℍ, ‖automorphyFactor r g w‖ = ‖slDenom g w‖ ^ (r : ℝ) := by
    intro g w
    unfold automorphyFactor slDenom
    rw [show (r : ℂ) = ((r : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  have hne : ‖slDenom γ (β • z)‖ ^ (r : ℝ) ≠ 0 := by
    exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr (slDenom_ne_zero γ (β • z))) _)
  simp only [norm_mul, norm_inv, hv, one_mul, haut, slDenom_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  field_simp [hne]

lemma isBoundedAtAllCusps_iff_nonneg (r : ℚ) :
    IsBoundedAtAllCusps r (thetaPowFun r) ↔ 0 ≤ r := by
  constructor
  · intro hbdd
    by_contra hneg
    push_neg at hneg
    have hr_neg : (r : ℝ) < 0 := by exact_mod_cast hneg
    have hsig := hbdd matSigma
    rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hsig
    rcases hsig with ⟨M, A, hMA⟩
    have h3pos : 0 < (3 : ℝ) ^ (2 * (r : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hpir : 0 < Real.pi * (-(r : ℝ)) := mul_pos Real.pi_pos (neg_pos.mpr hr_neg)
    let y : ℝ := max (max A 1) ((Real.log ((max M 1 + 1) / (3 : ℝ) ^ (2 * (r : ℝ))) + 1) / (Real.pi * (-(r : ℝ))))
    have hyA : A ≤ y := le_trans (le_max_left A 1) (le_max_left _ _)
    have hy1 : 1 ≤ y := le_trans (le_max_right A 1) (le_max_left _ _)
    have hy_pos : 0 < y := by linarith
    let z : ℍ := ⟨(y : ℂ) * I, by simp [hy_pos]⟩
    have hzim : z.im = y := by simp [z]
    have hleM := hMA z (by rw [hzim]; exact hyA)
    rw [norm_slash_thetaPowFun_eq] at hleM
    have hden_eq : slDenom matSigma z = 2 * (z : ℂ) + 1 := by
      simp [slDenom, matSigma]
    rw [hden_eq] at hleM
    have hbnd := norm_thetaFun_sigma_bounds (z := z) (by rw [hzim]; exact hy1)
    have hpos_val : 0 < ‖2 * (z : ℂ) + 1‖ ^ (-(1 / 2 : ℝ)) * ‖thetaFun (matSigma • z)‖ :=
      lt_of_lt_of_le (Real.exp_pos _) hbnd.1
    have hpow_ge : (3 * Real.exp (-Real.pi * z.im / 2)) ^ (2 * (r : ℝ)) ≤
        (‖2 * (z : ℂ) + 1‖ ^ (-(1 / 2 : ℝ)) * ‖thetaFun (matSigma • z)‖) ^ (2 * (r : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos_val hbnd.2 (by linarith)
    have hsimp : (3 * Real.exp (-Real.pi * z.im / 2)) ^ (2 * (r : ℝ)) =
        (3 : ℝ) ^ (2 * (r : ℝ)) * Real.exp (Real.pi * (-(r : ℝ)) * y) := by
      rw [Real.mul_rpow (by norm_num) (Real.exp_nonneg _), ← Real.exp_mul, hzim]
      congr 2; ring
    have hy_big : Real.log ((max M 1 + 1) / (3 : ℝ) ^ (2 * (r : ℝ))) + 1 ≤ Real.pi * (-(r : ℝ)) * y := by
      have h1 : (Real.log ((max M 1 + 1) / (3 : ℝ) ^ (2 * (r : ℝ))) + 1) / (Real.pi * (-(r : ℝ))) ≤ y :=
        le_max_right _ _
      exact (div_le_iff₀ hpir).mp h1 |>.trans_eq (mul_comm _ _)
    have hexp_big : (max M 1 + 1) / (3 : ℝ) ^ (2 * (r : ℝ)) < Real.exp (Real.pi * (-(r : ℝ)) * y) := by
      have hratio_pos : 0 < (max M 1 + 1) / (3 : ℝ) ^ (2 * (r : ℝ)) :=
        div_pos (by linarith [le_max_right M 1]) h3pos
      calc (max M 1 + 1) / (3 : ℝ) ^ (2 * (r : ℝ))
          = Real.exp (Real.log ((max M 1 + 1) / (3 : ℝ) ^ (2 * (r : ℝ)))) := (Real.exp_log hratio_pos).symm
        _ < Real.exp (Real.log ((max M 1 + 1) / (3 : ℝ) ^ (2 * (r : ℝ))) + 1) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ ≤ Real.exp (Real.pi * (-(r : ℝ)) * y) := Real.exp_le_exp.mpr hy_big
    have hgtM : M < (3 : ℝ) ^ (2 * (r : ℝ)) * Real.exp (Real.pi * (-(r : ℝ)) * y) := by
      have h1 : max M 1 + 1 < (3 : ℝ) ^ (2 * (r : ℝ)) * Real.exp (Real.pi * (-(r : ℝ)) * y) := by
        have := (div_lt_iff₀ h3pos).mp hexp_big
        linarith [mul_comm (Real.exp (Real.pi * (-(r : ℝ)) * y)) ((3 : ℝ) ^ (2 * (r : ℝ)))]
      linarith [le_max_left M 1]
    linarith
  · intro hr0 α
    have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨(3 : ℝ) ^ (2 * (r : ℝ)), 2, fun z hz => ?_⟩
    rcases exists_coset_rep α with ⟨γ, hγ, hα | ⟨k, hα⟩ | hα⟩
    · rw [hα, norm_slash_gamma_mul r hγ 1 z, norm_slash_thetaPowFun_eq]
      simp only [one_smul, slDenom_one, norm_one, Real.one_rpow, one_mul]
      have h3 : ‖thetaFun z‖ ≤ 3 := norm_jacobiTheta_le_three (by simp; linarith)
      exact Real.rpow_le_rpow (norm_nonneg _) h3 (by linarith)
    · rw [hα, norm_slash_gamma_mul r hγ (ModularGroup.S * ModularGroup.T ^ (k : ℤ)) z,
        norm_slash_thetaPowFun_eq]
      let w : ℍ := (ModularGroup.T ^ (k : ℤ)) • z
      have hw_coe : (w : ℂ) = (k : ℂ) + (z : ℂ) := by
        change (((ModularGroup.T ^ (k : ℤ)) • z : ℍ) : ℂ) = (k : ℂ) + (z : ℂ)
        rw [UpperHalfPlane.modular_T_zpow_smul]
        simp
      have hw_im : w.im = z.im := by
        have := congrArg Complex.im hw_coe
        simpa using this
      have hden : slDenom (ModularGroup.S * ModularGroup.T ^ (k : ℤ)) z = (w : ℂ) := by
        rw [slDenom_mul, hw_coe]
        have hS : slDenom ModularGroup.S w = (w : ℂ) := by simp [slDenom, ModularGroup.S]
        have hT : slDenom (ModularGroup.T ^ (k : ℤ)) z = 1 := by
          unfold slDenom
          have h10 : ((ModularGroup.T ^ (k : ℤ) : SL(2, ℤ)) 1 0 : ℤ) = 0 := by
            change ((ModularGroup.T ^ (k : ℤ) : SL(2, ℤ)).1 1 0) = 0
            rw [ModularGroup.coe_T_zpow]; simp
          have h11 : ((ModularGroup.T ^ (k : ℤ) : SL(2, ℤ)) 1 1 : ℤ) = 1 := by
            change ((ModularGroup.T ^ (k : ℤ) : SL(2, ℤ)).1 1 1) = 1
            rw [ModularGroup.coe_T_zpow]; simp
          rw [h10, h11]; simp
        rw [hS, hT, mul_one, hw_coe]
      have hsmul : (ModularGroup.S * ModularGroup.T ^ (k : ℤ)) • z = ModularGroup.S • w :=
        mul_smul _ _ _
      rw [hden, hsmul]
      let w2 : ℍ := ⟨(w : ℂ) / 2, by
        have : ((w : ℂ) / 2).im = w.im / 2 := by simp [div_ofNat_im]
        linarith [w.im_pos]⟩
      have hw2_coe : (w2 : ℂ) = (w : ℂ) / 2 := rfl
      have hSw : 2 * ((ModularGroup.S • w : ℍ) : ℂ) = (ModularGroup.S • w2 : ℍ) := by
        change 2 * ((ModularGroup.S • w : ℍ) : ℂ) = ((ModularGroup.S • w2 : ℍ) : ℂ)
        rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_S_smul]
        simp only [UpperHalfPlane.coe_mk, hw2_coe]
        have hw0 : (w : ℂ) ≠ 0 := w.ne_zero
        field_simp [hw0]
      have hthS : thetaFun (ModularGroup.S • w) =
          (-I * ((w : ℂ) / 2)) ^ (1 / 2 : ℂ) * jacobiTheta ((w : ℂ) / 2) := by
        rw [thetaFun, hSw, jacobiTheta_S_smul w2, hw2_coe]
      have hnormS : ‖(w : ℂ)‖ ^ (-(1 / 2 : ℝ)) * ‖thetaFun (ModularGroup.S • w)‖ ≤ 3 := by
        rw [hthS, norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_real]
        have hnorm_w2 : ‖-I * ((w : ℂ) / 2)‖ = (1 / 2 : ℝ) * ‖(w : ℂ)‖ := by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_ofNat]
          ring
        rw [hnorm_w2, Real.mul_rpow (by norm_num) (norm_nonneg _)]
        have hwpos : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.ne_zero
        have hcancel : ‖(w : ℂ)‖ ^ (-(1 / 2 : ℝ)) * ‖(w : ℂ)‖ ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hwpos]; simp
        have hhalf_le : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
        have hjt : ‖jacobiTheta ((w : ℂ) / 2)‖ ≤ 3 := by
          apply norm_jacobiTheta_le_three
          have : ((w : ℂ) / 2).im = z.im / 2 := by simp [div_ofNat_im, hw_im]
          linarith
        calc ‖(w : ℂ)‖ ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * ‖(w : ℂ)‖ ^ (1 / 2 : ℝ) *
              ‖jacobiTheta ((w : ℂ) / 2)‖)
            = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (‖(w : ℂ)‖ ^ (-(1 / 2 : ℝ)) * ‖(w : ℂ)‖ ^ (1 / 2 : ℝ)) *
              ‖jacobiTheta ((w : ℂ) / 2)‖ := by ring
          _ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * ‖jacobiTheta ((w : ℂ) / 2)‖ := by rw [hcancel, mul_one]
          _ ≤ 1 * 3 := mul_le_mul hhalf_le hjt (norm_nonneg _) (by norm_num)
          _ = 3 := one_mul 3
      exact Real.rpow_le_rpow (by positivity) hnormS (by linarith)
    · rw [hα, norm_slash_gamma_mul r hγ matSigma z, norm_slash_thetaPowFun_eq]
      have hden_eq : slDenom matSigma z = 2 * (z : ℂ) + 1 := by
        simp [slDenom, matSigma]
      rw [hden_eq]
      have hbnd := (norm_thetaFun_sigma_bounds (by linarith)).2
      have hexp_le1 : Real.exp (-Real.pi * z.im / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      have h3 : ‖2 * (z : ℂ) + 1‖ ^ (-(1 / 2 : ℝ)) * ‖thetaFun (matSigma • z)‖ ≤ 3 := by
        linarith
      exact Real.rpow_le_rpow (by positivity) h3 (by linarith)

lemma mdifferentiable_thetaPowFun (r : ℚ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaPowFun r) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hq_norm : ‖cexp (2 * π * I * z)‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * π * I * z).re = -2 * Real.pi * z.im := by
      simp [mul_re, mul_im]
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos, show (0 : ℝ) < z.im from hz]
  have hq_mem : cexp (2 * π * I * z) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; exact hq_norm
  have hF : DifferentiableAt ℂ (thetaPowDisk r) (cexp (2 * π * I * z)) :=
    (differentiableOn_thetaPowDisk r).differentiableAt (Metric.isOpen_ball.mem_nhds hq_mem)
  have hcexp : DifferentiableAt ℂ (fun w : ℂ => cexp (2 * π * I * w)) z :=
    ((differentiableAt_const (2 * π * I)).mul differentiableAt_id).cexp
  have hcomp : DifferentiableAt ℂ (thetaPowDisk r ∘ fun w : ℂ => cexp (2 * π * I * w)) z :=
    hF.comp z hcexp
  have heq : (thetaPowFun r ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z]
      (thetaPowDisk r ∘ fun w : ℂ => cexp (2 * π * I * w)) := by
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp [thetaPowFun, qMap, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact (hcomp.congr_of_eventuallyEq heq).differentiableWithinAt

end OMA.P_mo_429681_c3

theorem OMA.solution : type_of% @OMA.S_mo_429681_c3.main := by
  intro r
  refine ⟨OMA.P_mo_429681_c3.existsUnique_isFormalThetaPow r, fun B hB => ?_⟩
  refine ⟨OMA.P_mo_429681_c3.thetaPowFun r, OMA.P_mo_429681_c3.thetaMultiplier r,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hsum := OMA.P_mo_429681_c3.hasSum_thetaPowDisk r B hB
      (OMA.P_mo_429681_c3.qMap z) (OMA.P_mo_429681_c3.norm_qMap_lt_one z)
    refine hsum.congr_fun fun n => ?_
    unfold OMA.P_mo_429681_c3.qMap
    rw [← Complex.exp_nat_mul]
    congr 2; ring
  · exact OMA.P_mo_429681_c3.mdifferentiable_thetaPowFun r
  · intro z
    exact Complex.exp_ne_zero _
  · intro z
    have hrel := OMA.P_mo_429681_c3.thetaPowDisk_relation r (OMA.P_mo_429681_c3.norm_qMap_lt_one z)
    rw [OMA.P_mo_429681_c3.thetaDisk_qMap z] at hrel
    exact hrel
  · exact OMA.P_mo_429681_c3.isMultiplierSystem_thetaMultiplier r
  · intro γ z
    exact OMA.P_mo_429681_c3.thetaPowFun_transform r γ z
  · exact OMA.P_mo_429681_c3.isBoundedAtAllCusps_iff_nonneg r
