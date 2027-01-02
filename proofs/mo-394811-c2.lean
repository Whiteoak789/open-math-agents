import OMAStatements.S_mo_394811_c2
-- Problem: mo-394811-c2
-- Upstream: open-math-agents statements/mo-394811-c2.lean (declaration OMA.S_mo_394811_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! All-order Bernoulli difference equation for the Weber curve free energies F_g(x) via iterated derivatives of log and negative powers and the Bernoulli identity sum_{j<2n+2} j C(2n+2,j) B_j = 0. -/
namespace OMA.P1
open OMA.S_mo_394811_c2

private lemma hasDerivAt_zpow_pos {x : ℝ} (hx : 0 < x) (k : ℤ) :
    HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
  hasDerivAt_zpow k x (Or.inl (ne_of_gt hx))

private lemma iteratedDeriv_zpow_neg (m k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t : ℝ => t ^ (-(k : ℤ))) x =
      (-1 : ℝ) ^ m * (((k + m - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
        x ^ (-((k + m : ℕ) : ℤ)) := by
  induction m generalizing k with
  | zero =>
    have hfac : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [div_self hfac]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hEq : (deriv fun t : ℝ => t ^ (-(k : ℤ))) =ᶠ[nhds x]
        fun t : ℝ => (-(k : ℝ)) * t ^ (-((k + 1 : ℕ) : ℤ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      have hd := (hasDerivAt_zpow_pos ht (-(k : ℤ))).deriv
      rw [hd]
      have hexp : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hexp]
      push_cast
      ring
    rw [hEq.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (k + 1) (by omega)]
    have hfac1 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((k : ℕ).factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      push_cast
      have hsub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this.symm
      rw [hsub]
    have hidx1 : k + 1 + m - 1 = k + (m + 1) - 1 := by omega
    have hidx2 : k + 1 + m = k + (m + 1) := by omega
    rw [hidx1, hidx2, Nat.add_sub_cancel, hfac2, pow_succ]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hfac1, hkR]

private lemma iteratedDeriv_log_succ (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (m + 1) Real.log x =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ (-((m + 1 : ℕ) : ℤ)) := by
  rw [iteratedDeriv_succ']
  have hEq : deriv Real.log =ᶠ[nhds x] fun t : ℝ => t ^ (-((1 : ℕ) : ℤ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    rw [Real.deriv_log t]
    simp
  rw [hEq.iteratedDeriv_eq m, iteratedDeriv_zpow_neg m 1 le_rfl hx]
  have h1 : 1 + m - 1 = m := by omega
  have h2 : 1 + m = m + 1 := by omega
  rw [h1, h2]
  simp

private lemma iteratedDeriv_F0_two {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (F 0) x = Real.log x := by
  have hd1 : ∀ t : ℝ, 0 < t → deriv (F 0) t = t * Real.log t - t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht)
    have h3 : HasDerivAt (fun s : ℝ => 3 * s ^ 2 / 4) (3 * t / 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul 3).div_const 4
      exact this.congr_deriv (by ring)
    have h := (h1.fun_mul h2).fun_sub h3
    rw [show F 0 = fun s => s ^ 2 / 2 * Real.log s - 3 * s ^ 2 / 4 from rfl, h.deriv]
    field_simp [ne_of_gt ht]
    ring
  have hEq : deriv (F 0) =ᶠ[nhds x] fun t : ℝ => t * Real.log t - t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact hd1 t ht
  rw [iteratedDeriv_succ', iteratedDeriv_one, hEq.deriv_eq]
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t - t) (1 * Real.log x + x * x⁻¹ - 1) x :=
    ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_log (ne_of_gt hx))).fun_sub (hasDerivAt_id x)
  rw [h1.deriv]
  field_simp [ne_of_gt hx]
  ring

private lemma bernoulli_weighted_sum_zero (n : ℕ) (hn : 1 ≤ n) :
    ∑ g ∈ Finset.range (n + 1),
      ((2 * (g : ℚ) - 1) * ((2 * n + 2).choose (2 * g) : ℚ) * bernoulli (2 * g)) = 0 := by
  set M := 2 * n + 2
  have hM2 : 2 ≤ M := by omega
  have hM1 : 2 ≤ M - 1 := by omega
  have hsum1 : ∑ j ∈ Finset.range M, ((M.choose j : ℚ) * bernoulli j) = 0 := by
    have h := sum_bernoulli M
    rw [if_neg (by omega)] at h
    exact h
  have hsum2 : ∑ j ∈ Finset.range (M - 1), (((M - 1).choose j : ℚ) * bernoulli j) = 0 := by
    have h := sum_bernoulli (M - 1)
    rw [if_neg (by omega)] at h
    exact h
  have hodd_M1 : bernoulli (M - 1) = 0 :=
    bernoulli_eq_zero_of_odd ⟨n, by omega⟩ (by omega)
  have hsum_j : ∑ j ∈ Finset.range M, ((j : ℚ) * (M.choose j : ℚ) * bernoulli j) = 0 := by
    have hsub : ∑ j ∈ Finset.range M, (((M : ℚ) - (j : ℚ)) * (M.choose j : ℚ) * bernoulli j) = 0 := by
      have hterm : ∀ j ∈ Finset.range M,
          ((M : ℚ) - (j : ℚ)) * (M.choose j : ℚ) * bernoulli j =
            (M : ℚ) * (((M - 1).choose j : ℚ) * bernoulli j) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hch : (M - j) * M.choose j = M * (M - 1).choose j := by
          have h1 : (M - 1 + 1) * (M - 1).choose j = (M - j) * (M - 1 + 1).choose j := by
            have hsym := Nat.add_one_mul_choose_eq (M - 1) j
            -- Wait: (n+1) * n.choose k = (k+1) * (n+1).choose (k+1); use choose_symm!
            have hle : j ≤ M - 1 := by omega
            have hleM : j ≤ M := by omega
            have hM_eq : M - 1 + 1 = M := by omega
            rw [hM_eq]
            have h2 := Nat.add_one_mul_choose_eq (M - 1) (M - 1 - j)
            rw [hM_eq, Nat.choose_symm hle] at h2
            have hsub1 : M - 1 - j + 1 = M - j := by omega
            rw [hsub1, ← Nat.choose_symm (by omega : M - j ≤ M)] at h2
            have hsub2 : M - (M - j) = j := by omega
            rw [hsub2] at h2
            linarith
          have hM_eq : M - 1 + 1 = M := by omega
          rw [hM_eq] at h1
          exact h1.symm
        have hchQ : ((M : ℚ) - (j : ℚ)) * (M.choose j : ℚ) = (M : ℚ) * ((M - 1).choose j : ℚ) := by
          have hsub' : ((M - j : ℕ) : ℚ) = (M : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
          rw [← hsub']
          exact_mod_cast hch
        rw [← mul_assoc, hchQ, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hrange : Finset.range M = Finset.range ((M - 1) + 1) := rfl
      rw [hrange, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, hodd_M1,
        add_zero, hsum2, mul_zero]
    have hlin : ∑ j ∈ Finset.range M, (((M : ℚ) - (j : ℚ)) * (M.choose j : ℚ) * bernoulli j) =
        (M : ℚ) * (∑ j ∈ Finset.range M, ((M.choose j : ℚ) * bernoulli j)) -
        (∑ j ∈ Finset.range M, ((j : ℚ) * (M.choose j : ℚ) * bernoulli j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, hsum1, mul_zero, zero_sub, neg_eq_zero] at hsub
    exact hsub
  have hfull : ∑ j ∈ Finset.range M, (((j : ℚ) - 1) * (M.choose j : ℚ) * bernoulli j) = 0 := by
    have hlin : ∑ j ∈ Finset.range M, (((j : ℚ) - 1) * (M.choose j : ℚ) * bernoulli j) =
        (∑ j ∈ Finset.range M, ((j : ℚ) * (M.choose j : ℚ) * bernoulli j)) -
        (∑ j ∈ Finset.range M, ((M.choose j : ℚ) * bernoulli j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, hsum_j, hsum1, sub_self]
  -- Drop odd indices j (j = 1 has factor 0; odd j ≥ 3 has bernoulli j = 0)
  rw [← hfull]
  symm
  have hbij : ∑ j ∈ Finset.range M, (((j : ℚ) - 1) * (M.choose j : ℚ) * bernoulli j) =
      ∑ j ∈ (Finset.range (n + 1)).image (fun g : ℕ => 2 * g),
        (((j : ℚ) - 1) * (M.choose j : ℚ) * bernoulli j) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_image] at hj
      rcases hj with ⟨g, hg, rfl⟩
      rw [Finset.mem_range] at hg ⊢
      omega
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      by_cases hpar : j % 2 = 0
      · exfalso; apply hnot
        rw [Finset.mem_image]
        exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · have hodd : Odd j := ⟨j / 2, by omega⟩
          rw [bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]
  rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun g _ => by push_cast; ring

theorem sol_aux : ∀ x : ℝ, 0 < x →
    iteratedDeriv 2 (F 0) x = Real.log x ∧
    ∀ n : ℕ, 1 ≤ n →
      ∑ g ∈ Finset.range (n + 1),
        iteratedDeriv (2 * (n - g) + 2) (F g) x /
          ((2 * (n - g) + 2).factorial : ℝ) = 0 := by
  intro x hx
  refine ⟨iteratedDeriv_F0_two hx, fun n hn => ?_⟩
  have hterm : ∀ g ∈ Finset.range (n + 1),
      iteratedDeriv (2 * (n - g) + 2) (F g) x / ((2 * (n - g) + 2).factorial : ℝ) =
        ((((2 * n - 1).factorial : ℝ) / ((2 * n + 2).factorial : ℝ)) * x ^ (-((2 * n : ℕ) : ℤ))) *
          (((2 * (g : ℚ) - 1) * ((2 * n + 2).choose (2 * g) : ℚ) * bernoulli (2 * g) : ℚ) : ℝ) := by
    intro g hg
    rw [Finset.mem_range] at hg
    have hfac_n2 : ((2 * n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_ng : ((2 * (n - g) + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_eq : (((2 * n + 2).choose (2 * g) : ℕ) : ℝ) *
        (((2 * g).factorial : ℝ) * ((2 * (n - g) + 2).factorial : ℝ)) =
        ((2 * n + 2).factorial : ℝ) := by
      have h1 : 2 * n + 2 - 2 * g = 2 * (n - g) + 2 := by omega
      have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * g ≤ 2 * n + 2 by omega)
      rw [h1] at h2
      have h2R : (((2 * n + 2).choose (2 * g) : ℕ) : ℝ) *
          ((2 * g).factorial : ℝ) * ((2 * (n - g) + 2).factorial : ℝ) =
          ((2 * n + 2).factorial : ℝ) := by exact_mod_cast h2
      linarith
    match g with
    | 0 =>
      have hEq : iteratedDeriv 2 (F 0) =ᶠ[nhds x] Real.log := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
        exact iteratedDeriv_F0_two ht
      have hsplit : 2 * (n - 0) + 2 = (2 * n) + 2 := by omega
      rw [hsplit, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, hEq.iteratedDeriv_eq (2 * n)]
      have h2n : 2 * n = (2 * n - 1) + 1 := by omega
      conv_lhs => rw [h2n, iteratedDeriv_log_succ (2 * n - 1) hx, ← h2n]
      have hodd : (-1 : ℝ) ^ (2 * n - 1) = -1 := by
        have : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
        exact this.neg_one_pow
      rw [hodd]
      simp only [Nat.mul_zero, Nat.choose_zero_right, bernoulli_zero, Nat.cast_zero, mul_zero,
        zero_sub, Nat.cast_one, mul_one, Rat.cast_neg, Rat.cast_one]
      ring
    | 1 =>
      have hEq : F 1 = fun t => -(1 / 12 : ℝ) * Real.log t := rfl
      have hidx : 2 * (n - 1) + 2 = (2 * n - 1) + 1 := by omega
      rw [hidx, hEq, iteratedDeriv_const_mul_field, iteratedDeriv_log_succ (2 * n - 1) hx]
      have h2n : (2 * n - 1) + 1 = 2 * n := by omega
      rw [h2n]
      have hodd : (-1 : ℝ) ^ (2 * n - 1) = -1 := by
        have : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
        exact this.neg_one_pow
      rw [hodd]
      have hb2 : (bernoulli 2 : ℚ) = 6⁻¹ := bernoulli_two
      have hch2 : (((2 * n + 2).choose 2 : ℕ) : ℝ) * (2 * ((2 * n).factorial : ℝ)) =
          ((2 * n + 2).factorial : ℝ) := by
        have h1 : 2 * (n - 1) + 2 = 2 * n := by omega
        have h2 := hch_eq
        rw [h1] at h2
        simpa [Nat.factorial] using h2
      have h2nf_ne : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [Nat.mul_one, hb2, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one,
        Rat.cast_inv, Rat.cast_ofNat]
      field_simp [hfac_n2, h2nf_ne]
      have h1 : (2 * ((1 : ℕ) : ℝ) - 1) = 1 := by norm_num
      rw [h1]
      nlinarith [hch2]
    | g + 2 =>
      have hF_def : F (g + 2) = fun t =>
          ((bernoulli (2 * (g + 2)) : ℝ) / ((2 * (g + 2) : ℝ) * (2 * (g + 2) - 2 : ℝ))) *
            t ^ (-((2 * (g + 2) - 2 : ℕ) : ℤ)) := by
        ext t
        simp only [F]
        congr 2
      rw [hF_def, iteratedDeriv_const_mul_field,
        iteratedDeriv_zpow_neg (2 * (n - (g + 2)) + 2) (2 * (g + 2) - 2) (by omega) hx]
      have heven : (-1 : ℝ) ^ (2 * (n - (g + 2)) + 2) = 1 := by
        have : Even (2 * (n - (g + 2)) + 2) := ⟨n - (g + 2) + 1, by omega⟩
        exact this.neg_one_pow
      have hidx1 : 2 * (g + 2) - 2 + (2 * (n - (g + 2)) + 2) - 1 = 2 * n - 1 := by omega
      have hidx2 : 2 * (g + 2) - 2 + (2 * (n - (g + 2)) + 2) = 2 * n := by omega
      rw [heven, one_mul, hidx1, hidx2]
      have hfac_g : ((2 * (g + 2)).factorial : ℝ) =
          (2 * (g + 2) : ℝ) * (2 * (g + 2) - 1 : ℝ) * (2 * (g + 2) - 2 : ℝ) *
            ((2 * (g + 2) - 2 - 1).factorial : ℝ) := by
        have h1 : 2 * (g + 2) = (2 * g + 3) + 1 := by omega
        have h2 : 2 * g + 3 = (2 * g + 2) + 1 := by omega
        have h3 : 2 * g + 2 = (2 * g + 1) + 1 := by omega
        have h4 : 2 * (g + 2) - 2 - 1 = 2 * g + 1 := by omega
        rw [h4, h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ]
        push_cast
        ring
      have hne1 : (2 * ((g + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hne2 : (2 * ((g + 2 : ℕ) : ℝ) - 2) ≠ 0 := by
        have : (2 : ℝ) ≤ ((g + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ g + 2 by omega)
        linarith
      have hne3 : ((2 * (g + 2) - 2 - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne4 : ((2 * (g + 2)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne5 : (2 * ((g + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ ((g + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ g + 2 by omega)
        linarith
      have hch_g : (((2 * n + 2).choose (2 * (g + 2)) : ℕ) : ℝ) =
          ((2 * n + 2).factorial : ℝ) /
            (((2 * (g + 2)).factorial : ℝ) * ((2 * (n - (g + 2)) + 2).factorial : ℝ)) :=
        eq_div_of_mul_eq (mul_ne_zero hne4 hfac_ng) hch_eq
      push_cast at hne1 hne2 hne5 ⊢
      rw [hch_g, hfac_g]
      field_simp [hfac_n2, hfac_ng, hne1, hne2, hne3, hne5]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Rat.cast_sum,
    bernoulli_weighted_sum_zero n hn, Rat.cast_zero, mul_zero]


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_394811_c2.main := OMA.P1.sol_aux
