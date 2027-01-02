import OMAStatements.S_mo_483989_c3

/-!
Complete proof of `OMA.S_mo_483989_c3.main` (three parts):
1. Universal sup-norm instability of every consistent explicit finite-difference marching scheme
   of arbitrary stencil radius `p` and nonzero step ratio `lam`, via the derivative of the real
   part of the amplification symbol at frequency zero.
2. Pointwise convergence of the forward-Euler-in-y, centered-difference-in-x scheme (reusing the
   discretization of `mo-483989-c2`) on the full convergence cone `[x - |y|/2, x + |y|/2] ⊆ I`
   and every fitting mesh ratio `r > 0`, via the rectangle Cauchy integral formula, exponential
   Laplace representations of the Cauchy kernel on the four boundary edges, elementary sin/sinh
   amplification bounds, and dominated convergence.
3. Universal divergence on tall strips `I × (-ε, ε)` for every bounded-stencil consistent
   explicit scheme sequence, via Lagrange interpolation derivative bounds for real-mode
   amplification and the Banach-Steinhaus uniform boundedness principle on `lp 1` (adapting the
   `lp 1` Banach-Steinhaus framework from `mo-483989`).
-/

namespace OMA.P_mo_483989_c3

open Complex Filter Topology MeasureTheory Set OMA.S_mo_483989_c3

-- Part 1: Universal Lax instability

noncomputable def symbol (p : ℕ) (c : ℤ → ℂ) (ζ : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), c k * ζ ^ k

lemma fdmStep_zpow (p : ℕ) (c : ℤ → ℂ) (a ζ : ℂ) (hζ : ζ ≠ 0) :
    fdmStep p c (fun j : ℤ => a * ζ ^ j) = fun j : ℤ => a * symbol p c ζ * ζ ^ j := by
  funext j
  unfold fdmStep symbol
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [zpow_add₀ hζ]
  ring

lemma fdmStep_iterate_zpow (p : ℕ) (c : ℤ → ℂ) (a ζ : ℂ) (hζ : ζ ≠ 0) (m : ℕ) :
    ((fdmStep p c)^[m]) (fun j : ℤ => a * ζ ^ j) = fun j : ℤ => a * (symbol p c ζ) ^ m * ζ ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, fdmStep_zpow p c _ ζ hζ]
    funext j
    rw [pow_succ, mul_assoc a]

lemma exists_fourier_mode_gt_one (p : ℕ) (c : ℤ → ℂ) (lam : ℝ)
    (hlam : lam ≠ 0) (hcons : IsConsistent p c lam) :
    ∃ θ : ℝ, 1 < ‖symbol p c (exp ((θ : ℂ) * I))‖ := by
  let g : ℝ → ℂ := fun θ => ∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
    c k * exp (((k : ℂ) * I) * (θ : ℂ))
  have hg_eq : ∀ θ : ℝ, g θ = symbol p c (exp ((θ : ℂ) * I)) := by
    intro θ
    unfold g symbol
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  have hg0 : g 0 = 1 := by
    simp only [g, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact hcons.1
  have hderiv_g : HasDerivAt g (∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
      c k * ((k : ℂ) * I)) 0 := by
    have hterm : ∀ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
        HasDerivAt (fun θ : ℝ => c k * exp (((k : ℂ) * I) * (θ : ℂ)))
          (c k * ((k : ℂ) * I)) 0 := by
      intro k _
      have h1 : HasDerivAt (fun θ : ℝ => ((k : ℂ) * I) * (θ : ℂ)) ((k : ℂ) * I) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul ((k : ℂ) * I)
      have h2 := h1.cexp
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h2
      simpa [mul_comm] using h2.const_mul (c k)
    simpa [g] using HasDerivAt.fun_sum hterm
  have hsum_val : (∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), c k * ((k : ℂ) * I)) = -(lam : ℂ) := by
    have h1 : (∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), c k * ((k : ℂ) * I)) =
        I * ∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (k : ℂ) * c k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hcons.2]
    calc
      I * (I * (lam : ℂ)) = (I * I) * (lam : ℂ) := by ring
      _ = -(lam : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hsum_val] at hderiv_g
  have hderiv_re : HasDerivAt (fun θ : ℝ => (g θ).re) (-lam) 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hderiv_g
    simpa [Function.comp_def, Complex.reCLM_apply] using h
  have hre0 : (g 0).re = 1 := by rw [hg0]; simp
  have hlim := hderiv_re.tendsto_slope_zero
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · -- lam < 0, so -lam > 0; take small θ > 0
    have hslope : Tendsto (fun θ : ℝ => θ⁻¹ * ((g θ).re - 1)) (𝓝[>] 0) (𝓝 (-lam)) := by
      have h1 := hlim.mono_left
        (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun x hx => ne_of_gt hx))
      simpa [slope, hre0, smul_eq_mul, vsub_eq_sub, zero_add] using h1
    have hev : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ⁻¹ * ((g θ).re - 1) :=
      hslope.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨θ, hθval, hθpos⟩ := (hev.and self_mem_nhdsWithin).exists
    have hgt : 1 < (g θ).re := by
      have hmul := mul_pos hθpos hθval
      rw [← mul_assoc, mul_inv_cancel₀ hθpos.ne', one_mul] at hmul
      linarith
    refine ⟨θ, ?_⟩
    rw [← hg_eq θ]
    exact hgt.trans_le (Complex.re_le_norm (g θ))
  · -- lam > 0, so -lam < 0; take small θ < 0
    have hslope : Tendsto (fun θ : ℝ => θ⁻¹ * ((g θ).re - 1)) (𝓝[<] 0) (𝓝 (-lam)) := by
      have h1 := hlim.mono_left
        (nhdsWithin_mono 0 (show Set.Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun x hx => ne_of_lt hx))
      simpa [slope, hre0, smul_eq_mul, vsub_eq_sub, zero_add] using h1
    have hev : ∀ᶠ θ : ℝ in 𝓝[<] 0, θ⁻¹ * ((g θ).re - 1) < 0 :=
      hslope.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨θ, hθval, hθneg⟩ := (hev.and self_mem_nhdsWithin).exists
    have hgt : 1 < (g θ).re := by
      have hmul := mul_pos_of_neg_of_neg hθneg hθval
      rw [← mul_assoc, mul_inv_cancel₀ hθneg.ne, one_mul] at hmul
      linarith
    refine ⟨θ, ?_⟩
    rw [← hg_eq θ]
    exact hgt.trans_le (Complex.re_le_norm (g θ))

theorem part1 (p : ℕ) (c : ℤ → ℂ) (lam : ℝ) (hlam : lam ≠ 0) (hcons : IsConsistent p c lam) :
    ¬ ∃ C : ℝ, ∀ (n : ℕ) (u : ℤ → ℂ), (∀ j, ‖u j‖ ≤ 1) →
      ‖((fdmStep p c)^[n] u) 0‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨θ, hθ⟩ := exists_fourier_mode_gt_one p c lam hlam hcons
  let ζ : ℂ := exp ((θ : ℂ) * I)
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have hnorm_ζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let u : ℤ → ℂ := fun j => 1 * ζ ^ j
  have hu : ∀ j : ℤ, ‖u j‖ ≤ 1 := by
    intro j
    simp [u, norm_zpow, hnorm_ζ]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hθ
  have hstep := hC n u hu
  rw [fdmStep_iterate_zpow p c 1 ζ hζ n] at hstep
  simp only [one_mul, zpow_zero, mul_one, norm_pow] at hstep
  linarith

-- Part 3: Universal divergence on tall strips

lemma lagrange_deriv_bound (p : ℕ) (hp : 1 ≤ p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ Q : Polynomial ℝ, Q.natDegree ≤ 2 * p →
      ∃ u : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 ∧ |Q.derivative.eval 0| ≤ Cp * |Q.eval u| := by
  let s : Finset (Fin (2 * p + 1)) := Finset.univ
  let v : Fin (2 * p + 1) → ℝ := fun i => (i.val : ℝ) / (p : ℝ) - 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hv_inj : Set.InjOn v (s : Set (Fin (2 * p + 1))) := by
    intro i _ j _ hij
    have h1 : (i.val : ℝ) / (p : ℝ) = (j.val : ℝ) / (p : ℝ) := by linarith
    have h2 : (i.val : ℝ) = (j.val : ℝ) := (div_left_inj' hp_pos.ne').mp h1
    exact Fin.ext (Nat.cast_injective h2)
  have hv_mem : ∀ i : Fin (2 * p + 1), v i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    have hi : (i.val : ℝ) ≤ 2 * (p : ℝ) := by
      have : i.val ≤ 2 * p := Nat.lt_succ_iff.mp i.isLt
      exact_mod_cast this
    constructor
    · have : 0 ≤ (i.val : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
      linarith
    · have : (i.val : ℝ) / (p : ℝ) ≤ 2 := (div_le_iff₀ hp_pos).mpr (by linarith)
      linarith
  let Cp : ℝ := ∑ i ∈ s, |(Lagrange.basis s v i).derivative.eval 0|
  have hbound : ∀ Q : Polynomial ℝ, Q.natDegree ≤ 2 * p →
      ∃ u : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 ∧ |Q.derivative.eval 0| ≤ Cp * |Q.eval u| := by
    intro Q hdeg
    have hdeg_lt : Q.degree < s.card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hdeg)).trans_lt
        (by exact_mod_cast Nat.lt_succ_self (2 * p))
    have hinterp : Q = ∑ i ∈ s, Polynomial.C (Q.eval (v i)) * Lagrange.basis s v i := by
      have h1 := Lagrange.eq_interpolate hv_inj hdeg_lt
      rw [Lagrange.interpolate_apply] at h1
      exact h1
    have hderiv : Q.derivative.eval 0 =
        ∑ i ∈ s, Q.eval (v i) * (Lagrange.basis s v i).derivative.eval 0 := by
      conv_lhs => rw [hinterp]
      rw [Polynomial.derivative_sum, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image s (fun i => |Q.eval (v i)|) Finset.univ_nonempty
    refine ⟨v i₀, hv_mem i₀, ?_⟩
    rw [hderiv]
    calc
      |∑ i ∈ s, Q.eval (v i) * (Lagrange.basis s v i).derivative.eval 0|
          ≤ ∑ i ∈ s, |Q.eval (v i) * (Lagrange.basis s v i).derivative.eval 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, |Q.eval (v i)| * |(Lagrange.basis s v i).derivative.eval 0| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i ∈ s, |Q.eval (v i₀)| * |(Lagrange.basis s v i).derivative.eval 0| := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact mul_le_mul_of_nonneg_right (hi₀ i hi) (abs_nonneg _)
      _ = Cp * |Q.eval (v i₀)| := by
            rw [← Finset.mul_sum, mul_comm]
  have hCp_pos : 0 < Cp := by
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 2 * p := by
      rw [Polynomial.natDegree_X]; omega
    obtain ⟨u, _, hu⟩ := hbound Polynomial.X hX
    rw [Polynomial.derivative_X, Polynomial.eval_one, abs_one] at hu
    by_contra hle
    push_neg at hle
    have hCp0 : Cp = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [hCp0, zero_mul] at hu
    linarith
  exact ⟨Cp, hCp_pos, hbound⟩

lemma exists_real_mode_lower_bound (p : ℕ) (hp : 1 ≤ p) (Cp : ℝ) (hCp_pos : 0 < Cp)
    (hLag : ∀ Q : Polynomial ℝ, Q.natDegree ≤ 2 * p →
      ∃ u : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 ∧ |Q.derivative.eval 0| ≤ Cp * |Q.eval u|)
    (c : ℤ → ℂ) (lam R : ℝ) (hR_pos : 0 < R) (hR_le : R ≤ 1 / 2)
    (hcons : IsConsistent p c lam) :
    ∃ x : ℝ, x ∈ Set.Icc (1 - R) (1 + R) ∧
      R * |lam| / (Cp * (3 / 2 : ℝ) ^ p) ≤ ‖symbol p c (x : ℂ)‖ := by
  let Q : Polynomial ℝ := ∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
    Polynomial.C ((c k).im) * (Polynomial.C (1 : ℝ) + Polynomial.C R * Polynomial.X) ^ (k + p).toNat
  have hQ_deg : Q.natDegree ≤ 2 * p := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hk_le : (k + p).toNat ≤ 2 * p := by
      rw [Finset.mem_Icc] at hk
      omega
    have h1 : (Polynomial.C (1 : ℝ) + Polynomial.C R * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_C]
      exact max_le (Nat.zero_le 1)
        ((Polynomial.natDegree_C_mul_le R Polynomial.X).trans (by rw [Polynomial.natDegree_X]))
    calc
      (Polynomial.C ((c k).im) * (Polynomial.C (1 : ℝ) + Polynomial.C R * Polynomial.X) ^ (k + p).toNat).natDegree
          ≤ ((Polynomial.C (1 : ℝ) + Polynomial.C R * Polynomial.X) ^ (k + p).toNat).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
      _ ≤ (k + p).toNat * (Polynomial.C (1 : ℝ) + Polynomial.C R * Polynomial.X).natDegree :=
            Polynomial.natDegree_pow_le
      _ ≤ (k + p).toNat * 1 := Nat.mul_le_mul_left _ h1
      _ ≤ 2 * p := by omega
  have hQ_deriv : Q.derivative.eval 0 = R * lam := by
    have hterm : ∀ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ),
        ((Polynomial.C ((c k).im) *
          (Polynomial.C (1 : ℝ) + Polynomial.C R * Polynomial.X) ^ (k + p).toNat).derivative).eval 0 =
        R * ((c k).im * ((k : ℝ) + (p : ℝ))) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        mul_zero, add_zero, one_pow, mul_one]
      have hcast : ((k + p).toNat : ℝ) = (k : ℝ) + (p : ℝ) := by
        have hnn : 0 ≤ k + (p : ℤ) := by omega
        have : ((k + (p : ℤ)).toNat : ℤ) = k + (p : ℤ) := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [hcast]
      ring
    unfold Q
    rw [Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hsum1 : (∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (c k).im * (k : ℝ)) = lam := by
      have h := congrArg Complex.im hcons.2
      rw [Complex.im_sum] at h
      simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, one_mul, mul_zero,
        zero_add] at h
      simpa [mul_comm] using h
    have hsum2 : (∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (c k).im) = 0 := by
      have h := congrArg Complex.im hcons.1
      rw [Complex.im_sum] at h
      simpa using h
    calc
      ∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (c k).im * ((k : ℝ) + (p : ℝ))
          = (∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (c k).im * (k : ℝ)) +
            (p : ℝ) * (∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (c k).im) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
      _ = lam := by rw [hsum1, hsum2, mul_zero, add_zero]
  obtain ⟨u, hu_mem, hu_bound⟩ := hLag Q hQ_deg
  let x : ℝ := 1 + R * u
  have hx_mem : x ∈ Set.Icc (1 - R) (1 + R) := by
    constructor <;> nlinarith [hu_mem.1, hu_mem.2]
  have hx_pos : 0 < x := by linarith [hx_mem.1]
  have hx_le : x ≤ 3 / 2 := by linarith [hx_mem.2]
  have hQ_eval : Q.eval u = ((((x : ℂ) ^ p) * symbol p c (x : ℂ))).im := by
    unfold Q symbol
    rw [Polynomial.eval_finset_sum, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hpow : (x : ℂ) ^ p * (c k * (x : ℂ) ^ k) = c k * (((x ^ (k + p).toNat : ℝ) : ℂ)) := by
      have hnn : 0 ≤ k + (p : ℤ) := by omega
      have h1 : (x : ℂ) ^ p * (x : ℂ) ^ k = (x : ℂ) ^ (k + (p : ℤ)) := by
        rw [← zpow_natCast (x : ℂ) p, ← zpow_add₀ hx_ne, add_comm]
      have h2 : (x : ℂ) ^ (k + (p : ℤ)) = (x : ℂ) ^ (k + (p : ℤ)).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      rw [show (x : ℂ) ^ p * (c k * (x : ℂ) ^ k) = c k * ((x : ℂ) ^ p * (x : ℂ) ^ k) by ring,
        h1, h2, Complex.ofReal_pow]
    rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  refine ⟨x, hx_mem, ?_⟩
  rw [hQ_deriv, abs_mul, abs_of_pos hR_pos] at hu_bound
  have h1 : |Q.eval u| ≤ x ^ p * ‖symbol p c (x : ℂ)‖ := by
    rw [hQ_eval]
    calc
      |((x : ℂ) ^ p * symbol p c (x : ℂ)).im|
          ≤ ‖(x : ℂ) ^ p * symbol p c (x : ℂ)‖ := Complex.abs_im_le_norm _
      _ = ‖(x : ℂ) ^ p‖ * ‖symbol p c (x : ℂ)‖ := norm_mul _ _
      _ = x ^ p * ‖symbol p c (x : ℂ)‖ := by
            rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have h2 : x ^ p ≤ (3 / 2 : ℝ) ^ p := pow_le_pow_left₀ hx_pos.le hx_le p
  have h3 : R * |lam| ≤ Cp * (3 / 2 : ℝ) ^ p * ‖symbol p c (x : ℂ)‖ := by
    calc
      R * |lam| ≤ Cp * |Q.eval u| := hu_bound
      _ ≤ Cp * (x ^ p * ‖symbol p c (x : ℂ)‖) := mul_le_mul_of_nonneg_left h1 hCp_pos.le
      _ ≤ Cp * ((3 / 2 : ℝ) ^ p * ‖symbol p c (x : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) hCp_pos.le
      _ = Cp * (3 / 2 : ℝ) ^ p * ‖symbol p c (x : ℂ)‖ := by ring
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

lemma abs_log_le_two_mul_of_mem_Icc {x R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1 / 2)
    (hx : x ∈ Set.Icc (1 - R) (1 + R)) : |Real.log x| ≤ 2 * R := by
  have hx_pos : 0 < x := by linarith [hx.1]
  rw [abs_le]
  constructor
  · have h1 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at h1
    have h2 : x⁻¹ - 1 ≤ 2 * R := by
      have : 1 - x ≤ R := by linarith [hx.1]
      have : (1 / 2 : ℝ) ≤ x := by linarith [hx.1]
      have : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx_pos.ne']
      rw [this, div_le_iff₀ hx_pos]
      nlinarith
    linarith
  · have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    linarith [hx.2]

noncomputable abbrev Coeff := lp (fun _ : ℕ => ℂ) 1
noncomputable abbrev Functional := Coeff →L[ℂ] ℂ

noncomputable def coord (k : ℕ) : Functional := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 1 k
noncomputable def basisVector (k : ℕ) : Coeff := lp.single 1 k 1

lemma coord_bound (k : ℕ) : ‖coord k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  change ‖a k‖ ≤ 1 * ‖a‖
  simpa only [one_mul] using (lp.norm_apply_le_norm (p := 1) one_ne_zero a k)

noncomputable def evolveGen (p : ℕ) (c : ℤ → ℂ) (row : ℤ → Functional) : ℕ → ℤ → Functional
  | 0 => row
  | m + 1 => fun j => ∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), c k • evolveGen p c row m (j + k)

lemma evolveGen_apply (p : ℕ) (c : ℤ → ℂ) (row : ℤ → Functional) (a : Coeff) (m : ℕ) (j : ℤ) :
    evolveGen p c row m j a = ((fdmStep p c)^[m]) (fun l => row l a) j := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp only [evolveGen, fdmStep, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ih]

theorem part3 (p : ℕ) : ∃ H : ℝ, 0 < H ∧
    ∀ (x₀ a y ε : ℝ), 0 < a → H * a < |y| → |y| < ε →
    ∀ (m : ℕ → ℕ) (dx : ℕ → ℝ) (c : ℕ → ℤ → ℂ),
      Filter.Tendsto m Filter.atTop Filter.atTop →
      (∀ n, 0 < m n) →
      (∀ n, 0 < dx n) →
      (∀ n, (p : ℝ) * (m n : ℝ) * dx n < a) →
      (∀ n, IsConsistent p (c n) (y / ((m n : ℝ) * dx n))) →
      ∃ (f : ℝ → ℂ) (F : ℂ → ℂ),
        AnalyticOnNhd ℝ f (Set.Ioo (x₀ - a) (x₀ + a)) ∧
        DifferentiableOn ℂ F {z : ℂ | z.re ∈ Set.Ioo (x₀ - a) (x₀ + a) ∧ |z.im| < ε} ∧
        (∀ t ∈ Set.Ioo (x₀ - a) (x₀ + a), F (t : ℂ) = f t) ∧
        ¬ ∃ L : ℂ, Filter.Tendsto (fun n => fdmMarch p (c n) f x₀ (dx n) (m n))
          Filter.atTop (nhds L) := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, zero_lt_one, ?_⟩
    intro x₀ a y ε ha hy _ m dx c _ hm hdx _ hcons
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hy
      linarith
    have h0 := (hcons 0).2
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero,
      zero_mul] at h0
    have hlam_ne : (y / ((m 0 : ℝ) * dx 0)) ≠ 0 :=
      div_ne_zero hy_ne (mul_ne_zero (Nat.cast_ne_zero.mpr (hm 0).ne') (hdx 0).ne')
    have : Complex.I * ((y / ((m 0 : ℝ) * dx 0) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam_ne)
    exact False.elim (this h0.symm)
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    obtain ⟨Cp, hCp_pos, hLag⟩ := lagrange_deriv_bound p hp1
    let H : ℝ := 4 * Real.exp 1 * Cp * (3 / 2 : ℝ) ^ p
    have hH_pos : 0 < H := by positivity
    refine ⟨H, hH_pos, ?_⟩
    intro x₀ a y ε ha hy_gt hy_lt m dx c hm_top hm_pos hdx_pos hwin hcons
    -- Pick subsequence n_k with m (n_k) ≥ k + 1
    have hsub_exists : ∀ k : ℕ, ∃ n : ℕ, k + 1 ≤ m n := fun k =>
      ((hm_top.eventually (Filter.eventually_ge_atTop (k + 1))).exists)
    choose idx hidx using hsub_exists
    -- For each k, pick real mode x_k ∈ [1 - R_k, 1 + R_k]
    have hmode_exists : ∀ k : ℕ, ∃ x : ℝ,
        let n := idx k
        let R := (m n : ℝ) * dx n / (2 * a)
        x ∈ Set.Icc (1 - R) (1 + R) ∧
        R * |y / ((m n : ℝ) * dx n)| / (Cp * (3 / 2 : ℝ) ^ p) ≤ ‖symbol p (c n) (x : ℂ)‖ := by
      intro k
      set n := idx k
      have hmd_pos : 0 < (m n : ℝ) * dx n := mul_pos (Nat.cast_pos.mpr (hm_pos n)) (hdx_pos n)
      have hmd_lt : (m n : ℝ) * dx n < a := by
        have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        have := hwin n
        nlinarith
      have hR_pos : 0 < (m n : ℝ) * dx n / (2 * a) := by positivity
      have hR_le : (m n : ℝ) * dx n / (2 * a) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact exists_real_mode_lower_bound p hp1 Cp hCp_pos hLag (c n)
        (y / ((m n : ℝ) * dx n)) ((m n : ℝ) * dx n / (2 * a)) hR_pos hR_le (hcons n)
    choose xseq hxseq using hmode_exists
    -- Define modes ψ_k(z) = 2^(-m(idx k)) * exp(-m(idx k)) * exp(m(idx k) * ξ_k * (z - x₀))
    let ξ : ℕ → ℝ := fun k => Real.log (xseq k) / ((m (idx k) : ℝ) * dx (idx k))
    let ψ : ℕ → ℂ → ℂ := fun k z =>
      ((1 / 2 : ℝ) : ℂ) ^ (m (idx k)) *
      Complex.exp (-((m (idx k) : ℂ)) + (((m (idx k) : ℝ) * ξ k : ℝ) : ℂ) * (z - (x₀ : ℂ)))
    have hψ_bound : ∀ k : ℕ, ∀ z : ℂ, z.re ∈ Set.Ioo (x₀ - a) (x₀ + a) →
        ‖ψ k z‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro k z hz
      set n := idx k
      have hmd_pos : 0 < (m n : ℝ) * dx n := mul_pos (Nat.cast_pos.mpr (hm_pos n)) (hdx_pos n)
      have hmd_lt : (m n : ℝ) * dx n < a := by
        have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        have := hwin n
        nlinarith
      have hR_pos : 0 < (m n : ℝ) * dx n / (2 * a) := by positivity
      have hR_le : (m n : ℝ) * dx n / (2 * a) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hlog : |Real.log (xseq k)| ≤ 2 * ((m n : ℝ) * dx n / (2 * a)) :=
        abs_log_le_two_mul_of_mem_Icc hR_pos hR_le (hxseq k).1
      have hξ_a : |ξ k| * a ≤ 1 := by
        unfold ξ
        rw [abs_div, abs_of_pos hmd_pos]
        rw [div_mul_eq_mul_div, div_le_one hmd_pos]
        have : 2 * ((m n : ℝ) * dx n / (2 * a)) * a = (m n : ℝ) * dx n := by
          field_simp [ha.ne']
        nlinarith
      have hz_abs : |z.re - x₀| < a := by
        rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
      have hre_le : ((m n : ℝ) * ξ k) * (z.re - x₀) ≤ (m n : ℝ) := by
        have h1 : |ξ k * (z.re - x₀)| ≤ 1 := by
          rw [abs_mul]
          calc
            |ξ k| * |z.re - x₀| ≤ |ξ k| * a := mul_le_mul_of_nonneg_left hz_abs.le (abs_nonneg _)
            _ ≤ 1 := hξ_a
        have h2 : ξ k * (z.re - x₀) ≤ 1 := (le_abs_self _).trans h1
        have h3 : (m n : ℝ) * (ξ k * (z.re - x₀)) ≤ (m n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        linarith
      have hexp_le : ‖Complex.exp (-((m n : ℂ)) + (((m n : ℝ) * ξ k : ℝ) : ℂ) * (z - (x₀ : ℂ)))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : (-((m n : ℂ)) + (((m n : ℝ) * ξ k : ℝ) : ℂ) * (z - (x₀ : ℂ))).re =
            -(m n : ℝ) + ((m n : ℝ) * ξ k) * (z.re - x₀) := by
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hre]
        exact Real.exp_le_one_iff.mpr (by linarith)
      unfold ψ
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc
        (1 / 2 : ℝ) ^ (m n) * ‖Complex.exp _‖ ≤ (1 / 2 : ℝ) ^ (m n) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (1 / 2 : ℝ) ^ (m n) := mul_one _
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (hidx k)
    let kernel : ℂ → Functional := fun z => ∑' k : ℕ, ψ k z • coord k
    let field : Coeff → ℂ → ℂ := fun b z => kernel z b
    have hterm_bound : ∀ k : ℕ, ∀ z : ℂ, z.re ∈ Set.Ioo (x₀ - a) (x₀ + a) →
        ‖ψ k z • coord k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro k z hz
      rw [norm_smul]
      calc
        ‖ψ k z‖ * ‖coord k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * 1 :=
          mul_le_mul (hψ_bound k z hz) (coord_bound k) (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) := mul_one _
    have hsummable_geom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
      have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [pow_succ] using h.mul_right (1 / 2 : ℝ)
    have hstrip_open : IsOpen {z : ℂ | z.re ∈ Set.Ioo (x₀ - a) (x₀ + a)} :=
      isOpen_Ioo.preimage Complex.continuous_re
    have hkernel_holo : DifferentiableOn ℂ kernel {z : ℂ | z.re ∈ Set.Ioo (x₀ - a) (x₀ + a)} := by
      apply Complex.differentiableOn_tsum_of_summable_norm hsummable_geom
      · intro k
        have hψ_diff : Differentiable ℂ (ψ k) := by
          unfold ψ
          fun_prop
        exact (hψ_diff.differentiableOn).smul_const (coord k)
      · exact hstrip_open
      · exact hterm_bound
    have hfield_holo : ∀ b : Coeff,
        DifferentiableOn ℂ (field b) {z : ℂ | z.re ∈ Set.Ioo (x₀ - a) (x₀ + a)} :=
      fun b => hkernel_holo.clm_apply (differentiableOn_const b)
    have hfield_basis : ∀ (z : ℂ), z.re ∈ Set.Ioo (x₀ - a) (x₀ + a) → ∀ k : ℕ,
        field (basisVector k) z = ψ k z := by
      intro z hz k
      have hsum : Summable (fun j : ℕ => ψ j z • coord j) :=
        hsummable_geom.of_norm_bounded (fun j => hterm_bound j z hz)
      let ev := ContinuousLinearMap.apply ℂ ℂ (basisVector k)
      change ev (∑' j : ℕ, ψ j z • coord j) = ψ k z
      rw [ev.map_tsum hsum, tsum_eq_single k]
      · change ψ k z * (lp.single (E := fun _ : ℕ => ℂ) 1 k (1 : ℂ) k) = ψ k z
        rw [lp.single_apply_self, mul_one]
      · intro j hj
        change ψ j z * (lp.single (E := fun _ : ℕ => ℂ) 1 k (1 : ℂ) j) = 0
        rw [lp.single_apply_ne _ _ _ hj, mul_zero]
    -- Define marchOp_k : Functional for the k-th subsequence step
    let marchOp : ℕ → Functional := fun k =>
      evolveGen p (c (idx k)) (fun j => kernel (((x₀ + (j : ℝ) * dx (idx k) : ℝ) : ℂ)))
        (m (idx k)) 0
    have hmarchOp_apply : ∀ (k : ℕ) (b : Coeff),
        marchOp k b = fdmMarch p (c (idx k)) (fun t => field b (t : ℂ)) x₀ (dx (idx k)) (m (idx k)) := by
      intro k b
      unfold marchOp fdmMarch
      rw [evolveGen_apply]
    -- Evaluate marchOp k on basisVector k
    have hlocal : ∀ (q : ℕ) (cw : ℤ → ℂ) (u v : ℤ → ℂ) (steps : ℕ) (j : ℤ),
        (∀ l : ℤ, j - (q : ℤ) * (steps : ℤ) ≤ l → l ≤ j + (q : ℤ) * (steps : ℤ) → u l = v l) →
        ((fdmStep q cw)^[steps]) u j = ((fdmStep q cw)^[steps]) v j := by
      intro q cw u v steps
      induction steps with
      | zero =>
        intro j h
        simpa using h j (by simp) (by simp)
      | succ steps ih =>
        intro j h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fdmStep, fdmStep]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        congr 1
        apply ih (j + r)
        intro l hl hu
        apply h l
        · push_cast; nlinarith
        · push_cast; nlinarith
    have hdiag : ∀ k : ℕ,
        ‖marchOp k (basisVector k)‖ =
          ((1 / 2 : ℝ) * Real.exp (-1) * ‖symbol p (c (idx k)) (xseq k : ℂ)‖) ^ (m (idx k)) := by
      intro k
      set n := idx k
      have hmd_pos : 0 < (m n : ℝ) * dx n := mul_pos (Nat.cast_pos.mpr (hm_pos n)) (hdx_pos n)
      have hR_le : (m n : ℝ) * dx n / (2 * a) ≤ 1 / 2 := by
        have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        have := hwin n
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hx_pos : 0 < xseq k := by linarith [(hxseq k).1.1]
      have hx_ne : (xseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hval : marchOp k (basisVector k) =
          (((1 / 2 : ℝ) : ℂ) ^ (m n) * Complex.exp (-((m n : ℂ)))) *
          (symbol p (c n) (xseq k : ℂ)) ^ (m n) := by
        rw [hmarchOp_apply]
        unfold fdmMarch
        have heq_local : ((fdmStep p (c n))^[m n])
            (fun j : ℤ => field (basisVector k) ((x₀ + (j : ℝ) * dx n : ℝ) : ℂ)) 0 =
            ((fdmStep p (c n))^[m n])
            (fun j : ℤ => (((1 / 2 : ℝ) : ℂ) ^ (m n) * Complex.exp (-((m n : ℂ)))) *
              (xseq k : ℂ) ^ j) 0 := by
          apply hlocal
          intro j hl hu
          have hj_abs : |(j : ℝ)| ≤ (p : ℝ) * (m n : ℝ) := by
            rw [abs_le]
            constructor
            · have : -((p : ℤ) * (m n : ℤ)) ≤ j := by omega
              exact_mod_cast this
            · have : j ≤ (p : ℤ) * (m n : ℤ) := by omega
              exact_mod_cast this
          have hmem : (((x₀ + (j : ℝ) * dx n : ℝ) : ℂ)).re ∈ Set.Ioo (x₀ - a) (x₀ + a) := by
            rw [Complex.ofReal_re]
            have hstep_bound : |(j : ℝ) * dx n| < a := by
              rw [abs_mul, abs_of_pos (hdx_pos n)]
              calc
                |(j : ℝ)| * dx n ≤ ((p : ℝ) * (m n : ℝ)) * dx n :=
                  mul_le_mul_of_nonneg_right hj_abs (hdx_pos n).le
                _ = (p : ℝ) * (m n : ℝ) * dx n := by ring
                _ < a := hwin n
            rw [abs_lt] at hstep_bound
            constructor <;> linarith
          rw [hfield_basis _ hmem k]
          unfold ψ
          have hexp_split :
              Complex.exp (-((m n : ℂ)) + (((m n : ℝ) * ξ k : ℝ) : ℂ) *
                (((x₀ + (j : ℝ) * dx n : ℝ) : ℂ) - (x₀ : ℂ))) =
              Complex.exp (-((m n : ℂ))) * (xseq k : ℂ) ^ j := by
            rw [Complex.exp_add]
            congr 1
            have harg : (((m n : ℝ) * ξ k : ℝ) : ℂ) *
                (((x₀ + (j : ℝ) * dx n : ℝ) : ℂ) - (x₀ : ℂ)) =
                (j : ℂ) * (Real.log (xseq k) : ℂ) := by
              have hreal : ((m n : ℝ) * ξ k) * ((x₀ + (j : ℝ) * dx n) - x₀) =
                  (j : ℝ) * Real.log (xseq k) := by
                have hm_ne : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos n).ne'
                have hdx_ne : dx n ≠ 0 := (hdx_pos n).ne'
                change ((m n : ℝ) * (Real.log (xseq k) / ((m n : ℝ) * dx n))) *
                  ((x₀ + (j : ℝ) * dx n) - x₀) = (j : ℝ) * Real.log (xseq k)
                field_simp [hm_ne, hdx_ne]
                ring
              have := congrArg (fun t : ℝ => (t : ℂ)) hreal
              simpa [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub] using this
            rw [harg, Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hx_pos]
          rw [hexp_split]
          ring
        rw [heq_local, fdmStep_iterate_zpow p (c n) _ (xseq k : ℂ) hx_ne (m n)]
        simp only [zpow_zero, mul_one]
      rw [hval, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.norm_exp]
      have hre : (-((m n : ℂ))).re = -(m n : ℝ) := by simp
      rw [hre, show Real.exp (-(m n : ℝ)) = (Real.exp (-1)) ^ (m n) by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      rw [← mul_pow, ← mul_pow]
    -- Show the base ratio is > 1 (in fact ≥ |y| / (H * a) > 1)
    have hbase : 1 < |y| / (H * a) := (one_lt_div (by positivity)).mpr hy_gt
    have hlower : ∀ k : ℕ, |y| / (H * a) ≤
        (1 / 2 : ℝ) * Real.exp (-1) * ‖symbol p (c (idx k)) (xseq k : ℂ)‖ := by
      intro k
      set n := idx k
      have hmd_pos : 0 < (m n : ℝ) * dx n := mul_pos (Nat.cast_pos.mpr (hm_pos n)) (hdx_pos n)
      have hsym := (hxseq k).2
      have hsimp : (m n : ℝ) * dx n / (2 * a) * |y / ((m n : ℝ) * dx n)| = |y| / (2 * a) := by
        rw [abs_div, abs_of_pos hmd_pos]
        have h1 : (m n : ℝ) * dx n / (2 * a) * (|y| / ((m n : ℝ) * dx n)) =
            ((m n : ℝ) * dx n * |y|) / ((m n : ℝ) * dx n * (2 * a)) := by ring
        rw [h1, mul_div_mul_left _ _ hmd_pos.ne']
      rw [hsimp] at hsym
      have hcalc : |y| / (H * a) =
          (1 / 2 : ℝ) * Real.exp (-1) * (|y| / (2 * a) / (Cp * (3 / 2 : ℝ) ^ p)) := by
        have hpos_e : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        rw [Real.exp_neg]
        unfold H
        field_simp [ha.ne', hCp_pos.ne', hpos_e]
        ring
      rw [hcalc]
      exact mul_le_mul_of_nonneg_left hsym (by positivity)
    -- Apply Banach-Steinhaus to obtain b : Coeff with unbounded marchOp k b
    have hunb : ∃ b : Coeff, ¬ ∃ C : ℝ, ∀ k : ℕ, ‖marchOp k b‖ ≤ C := by
      by_contra h
      have hpt : ∀ b : Coeff, ∃ C : ℝ, ∀ k : ℕ, ‖marchOp k b‖ ≤ C := by
        intro b
        by_contra hb
        exact h ⟨b, hb⟩
      obtain ⟨C, hC⟩ := banach_steinhaus hpt
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hbase
      have hop := (marchOp k).le_opNorm (basisVector k)
      have hone : ‖basisVector k‖ = 1 := by
        rw [basisVector, lp.norm_single zero_lt_one, norm_one]
      rw [hdiag k, hone, mul_one] at hop
      have hpow1 : (|y| / (H * a)) ^ k ≤ (|y| / (H * a)) ^ (m (idx k)) :=
        pow_le_pow_right₀ hbase.le (le_trans (Nat.le_succ k) (hidx k))
      have hpow2 : (|y| / (H * a)) ^ (m (idx k)) ≤
          ((1 / 2 : ℝ) * Real.exp (-1) * ‖symbol p (c (idx k)) (xseq k : ℂ)‖) ^ (m (idx k)) :=
        pow_le_pow_left₀ (by positivity) (hlower k) (m (idx k))
      exact not_lt_of_ge (hpow1.trans (hpow2.trans (hop.trans (hC k)))) hk
    obtain ⟨b, hb⟩ := hunb
    refine ⟨fun t => field b (t : ℂ), field b, ?_, ?_, fun _ _ => rfl, ?_⟩
    · intro x hx
      have h := (hfield_holo b).analyticOnNhd hstrip_open (x : ℂ) (by simpa using hx)
      exact (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x)
    · exact (hfield_holo b).mono fun z hz => hz.1
    · rintro ⟨L, hL⟩
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hL)
      refine hb ⟨C, fun k => ?_⟩
      rw [hmarchOp_apply]
      exact hC _ ⟨idx k, rfl⟩


-- Rectangle Cauchy integral formula

noncomputable def rectIntegral (a δ : ℝ) (h : ℂ → ℂ) : ℂ :=
  (∫ u in (-a)..a, h ((u : ℂ) + (-δ : ℝ) * I)) -
  (∫ u in (-a)..a, h ((u : ℂ) + (δ : ℝ) * I)) +
  I * (∫ v in (-δ)..δ, h ((a : ℂ) + (v : ℝ) * I)) -
  I * (∫ v in (-δ)..δ, h ((-a : ℂ) + (v : ℝ) * I))


lemma mem_rect_horiz {a δ u b : ℝ} (hu : u ∈ Set.Icc (-a) a) (hb : b ∈ Set.Icc (-δ) δ) :
    ((u : ℂ) + (b : ℝ) * I) ∈ Set.Icc (-a) a ×ℂ Set.Icc (-δ) δ := by
  refine ⟨?_, ?_⟩ <;> simp [hu, hb]

lemma mem_rect_vert {a δ c v : ℝ} (hc : c ∈ Set.Icc (-a) a) (hv : v ∈ Set.Icc (-δ) δ) :
    ((c : ℂ) + (v : ℝ) * I) ∈ Set.Icc (-a) a ×ℂ Set.Icc (-δ) δ := by
  refine ⟨?_, ?_⟩ <;> simp [hc, hv]

lemma hasDerivAt_inv_antideriv (A B : ℝ) (hB : B ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ =>
        ((1 / 2 * Real.log ((s - A) ^ 2 + B ^ 2) : ℝ) : ℂ) -
        I * ((Real.arctan ((s - A) / B) : ℝ) : ℂ))
      (((t - A : ℝ) : ℂ) + (B : ℂ) * I)⁻¹ t := by
  have hden_pos : 0 < (t - A) ^ 2 + B ^ 2 := by positivity
  have hsub : HasDerivAt (fun s : ℝ => s - A) 1 t := (hasDerivAt_id t).sub_const A
  have hsq : HasDerivAt (fun s : ℝ => (s - A) ^ 2 + B ^ 2) (2 * (t - A)) t := by
    have h1 := hsub.pow 2
    simpa [mul_one, pow_one] using h1.add_const (B ^ 2)
  have hlog : HasDerivAt (fun s : ℝ => 1 / 2 * Real.log ((s - A) ^ 2 + B ^ 2))
      ((t - A) / ((t - A) ^ 2 + B ^ 2)) t := by
    have h1 := (hsq.log hden_pos.ne').const_mul (1 / 2 : ℝ)
    refine h1.congr_deriv ?_
    ring
  have harc : HasDerivAt (fun s : ℝ => Real.arctan ((s - A) / B))
      (B / ((t - A) ^ 2 + B ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s - A) / B) (1 / B) t := hsub.div_const B
    have h2 := h1.arctan
    refine h2.congr_deriv ?_
    field_simp [hB, hden_pos.ne']
    ring
  have hlogC : HasDerivAt
      (fun s : ℝ => ((1 / 2 * Real.log ((s - A) ^ 2 + B ^ 2) : ℝ) : ℂ))
      (((t - A) / ((t - A) ^ 2 + B ^ 2) : ℝ) : ℂ) t :=
    hlog.ofReal_comp
  have harcC : HasDerivAt
      (fun s : ℝ => I * ((Real.arctan ((s - A) / B) : ℝ) : ℂ))
      (I * ((B / ((t - A) ^ 2 + B ^ 2) : ℝ) : ℂ)) t :=
    harc.ofReal_comp.const_mul I
  refine (hlogC.sub harcC).congr_deriv ?_
  have hz_ne : ((t - A : ℝ) : ℂ) + (B : ℂ) * I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hB him
  have hdenC_ne : (((t - A) ^ 2 + B ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  rw [eq_comm]
  apply inv_eq_of_mul_eq_one_right
  push_cast at hdenC_ne ⊢
  field_simp [hdenC_ne]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

lemma integral_inv_real_add_mul_I (A B c d : ℝ) (hB : B ≠ 0) :
    (∫ t in c..d, (((t - A : ℝ) : ℂ) + (B : ℂ) * I)⁻¹) =
      (((1 / 2 * Real.log ((d - A) ^ 2 + B ^ 2) - 1 / 2 * Real.log ((c - A) ^ 2 + B ^ 2) : ℝ) : ℂ)) -
      I * (((Real.arctan ((d - A) / B) - Real.arctan ((c - A) / B) : ℝ) : ℂ)) := by
  have hcont : Continuous (fun t : ℝ => (((t - A : ℝ) : ℂ) + (B : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hB him
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_inv_antideriv A B hB t) (hcont.intervalIntegrable c d)
  rw [hFTC]
  push_cast
  ring

lemma rectIntegral_inv_sub (a δ : ℝ) (z₀ : ℂ)
    (hx1 : -a < z₀.re) (hx2 : z₀.re < a) (hy1 : -δ < z₀.im) (hy2 : z₀.im < δ) :
    rectIntegral a δ (fun ζ => (ζ - z₀)⁻¹) = 2 * Real.pi * I := by
  set x₀ := z₀.re
  set y₀ := z₀.im
  have hz₀ : z₀ = (x₀ : ℂ) + (y₀ : ℂ) * I := (Complex.re_add_im z₀).symm
  have ha1 : 0 < a + x₀ := by linarith
  have ha2 : 0 < a - x₀ := by linarith
  have hb1 : 0 < δ + y₀ := by linarith
  have hb2 : 0 < δ - y₀ := by linarith
  have hbot : (∫ u in (-a)..a, (((u : ℂ) + (-δ : ℝ) * I) - z₀)⁻¹) =
      (((1 / 2 * Real.log ((a - x₀) ^ 2 + (-δ - y₀) ^ 2) -
         1 / 2 * Real.log ((-a - x₀) ^ 2 + (-δ - y₀) ^ 2) : ℝ) : ℂ)) -
      I * (((Real.arctan ((a - x₀) / (-δ - y₀)) - Real.arctan ((-a - x₀) / (-δ - y₀)) : ℝ) : ℂ)) := by
    have heq : (fun u : ℝ => (((u : ℂ) + (-δ : ℝ) * I) - z₀)⁻¹) =
        (fun u : ℝ => (((u - x₀ : ℝ) : ℂ) + ((-δ - y₀ : ℝ) : ℂ) * I)⁻¹) := by
      funext u; rw [hz₀]; congr 1; push_cast; ring
    rw [heq]
    exact integral_inv_real_add_mul_I x₀ (-δ - y₀) (-a) a (by linarith)
  have htop : (∫ u in (-a)..a, (((u : ℂ) + (δ : ℝ) * I) - z₀)⁻¹) =
      (((1 / 2 * Real.log ((a - x₀) ^ 2 + (δ - y₀) ^ 2) -
         1 / 2 * Real.log ((-a - x₀) ^ 2 + (δ - y₀) ^ 2) : ℝ) : ℂ)) -
      I * (((Real.arctan ((a - x₀) / (δ - y₀)) - Real.arctan ((-a - x₀) / (δ - y₀)) : ℝ) : ℂ)) := by
    have heq : (fun u : ℝ => (((u : ℂ) + (δ : ℝ) * I) - z₀)⁻¹) =
        (fun u : ℝ => (((u - x₀ : ℝ) : ℂ) + ((δ - y₀ : ℝ) : ℂ) * I)⁻¹) := by
      funext u; rw [hz₀]; congr 1; push_cast; ring
    rw [heq]
    exact integral_inv_real_add_mul_I x₀ (δ - y₀) (-a) a (by linarith)
  have hright : I * (∫ v in (-δ)..δ, (((a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) =
      (((1 / 2 * Real.log ((δ - y₀) ^ 2 + (-(a - x₀)) ^ 2) -
         1 / 2 * Real.log ((-δ - y₀) ^ 2 + (-(a - x₀)) ^ 2) : ℝ) : ℂ)) -
      I * (((Real.arctan ((δ - y₀) / (-(a - x₀))) - Real.arctan ((-δ - y₀) / (-(a - x₀))) : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    have heq : (fun v : ℝ => I * (((a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) =
        (fun v : ℝ => (((v - y₀ : ℝ) : ℂ) + ((-(a - x₀) : ℝ) : ℂ) * I)⁻¹) := by
      funext v
      rw [hz₀]
      have h1 : (((a : ℂ) + (v : ℝ) * I) - ((x₀ : ℂ) + (y₀ : ℂ) * I)) =
          I * (((v - y₀ : ℝ) : ℂ) + ((-(a - x₀) : ℝ) : ℂ) * I) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
    rw [heq]
    exact integral_inv_real_add_mul_I y₀ (-(a - x₀)) (-δ) δ (by linarith)
  have hleft : I * (∫ v in (-δ)..δ, (((-a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) =
      (((1 / 2 * Real.log ((δ - y₀) ^ 2 + (a + x₀) ^ 2) -
         1 / 2 * Real.log ((-δ - y₀) ^ 2 + (a + x₀) ^ 2) : ℝ) : ℂ)) -
      I * (((Real.arctan ((δ - y₀) / (a + x₀)) - Real.arctan ((-δ - y₀) / (a + x₀)) : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    have heq : (fun v : ℝ => I * (((-a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) =
        (fun v : ℝ => (((v - y₀ : ℝ) : ℂ) + ((a + x₀ : ℝ) : ℂ) * I)⁻¹) := by
      funext v
      rw [hz₀]
      have h1 : (((-a : ℂ) + (v : ℝ) * I) - ((x₀ : ℂ) + (y₀ : ℂ) * I)) =
          I * (((v - y₀ : ℝ) : ℂ) + ((a + x₀ : ℝ) : ℂ) * I) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
    rw [heq]
    exact integral_inv_real_add_mul_I y₀ (a + x₀) (-δ) δ (by linarith)
  unfold rectIntegral
  rw [hbot, htop, hright, hleft]
  -- Simplify log squares and arctan arguments
  have hlog1 : (a - x₀) ^ 2 + (-δ - y₀) ^ 2 = (-δ - y₀) ^ 2 + (-(a - x₀)) ^ 2 := by ring
  have hlog2 : (-a - x₀) ^ 2 + (-δ - y₀) ^ 2 = (-δ - y₀) ^ 2 + (a + x₀) ^ 2 := by ring
  have hlog3 : (a - x₀) ^ 2 + (δ - y₀) ^ 2 = (δ - y₀) ^ 2 + (-(a - x₀)) ^ 2 := by ring
  have hlog4 : (-a - x₀) ^ 2 + (δ - y₀) ^ 2 = (δ - y₀) ^ 2 + (a + x₀) ^ 2 := by ring
  have ha_pair1 : Real.arctan ((a - x₀) / (δ + y₀)) + Real.arctan ((δ + y₀) / (a - x₀)) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos ha2 hb1)
    rw [inv_div] at h; linarith
  have ha_pair2 : Real.arctan ((a + x₀) / (δ + y₀)) + Real.arctan ((δ + y₀) / (a + x₀)) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos ha1 hb1)
    rw [inv_div] at h; linarith
  have ha_pair3 : Real.arctan ((a - x₀) / (δ - y₀)) + Real.arctan ((δ - y₀) / (a - x₀)) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos ha2 hb2)
    rw [inv_div] at h; linarith
  have ha_pair4 : Real.arctan ((a + x₀) / (δ - y₀)) + Real.arctan ((δ - y₀) / (a + x₀)) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos ha1 hb2)
    rw [inv_div] at h; linarith
  have hs1 : Real.arctan ((a - x₀) / (-δ - y₀)) = -Real.arctan ((a - x₀) / (δ + y₀)) := by
    rw [← Real.arctan_neg]; congr 1
    rw [show -δ - y₀ = -(δ + y₀) by ring, div_neg]
  have hs2 : Real.arctan ((-a - x₀) / (-δ - y₀)) = Real.arctan ((a + x₀) / (δ + y₀)) := by
    congr 1
    rw [show -a - x₀ = -(a + x₀) by ring, show -δ - y₀ = -(δ + y₀) by ring, neg_div_neg_eq]
  have hs3 : Real.arctan ((-a - x₀) / (δ - y₀)) = -Real.arctan ((a + x₀) / (δ - y₀)) := by
    rw [← Real.arctan_neg]; congr 1
    rw [show -a - x₀ = -(a + x₀) by ring, neg_div]
  have hs4 : Real.arctan ((δ - y₀) / (-(a - x₀))) = -Real.arctan ((δ - y₀) / (a - x₀)) := by
    rw [← Real.arctan_neg]; congr 1
    rw [div_neg]
  have hs5 : Real.arctan ((-δ - y₀) / (-(a - x₀))) = Real.arctan ((δ + y₀) / (a - x₀)) := by
    congr 1
    rw [show -δ - y₀ = -(δ + y₀) by ring, neg_div_neg_eq]
  have hs6 : Real.arctan ((-δ - y₀) / (a + x₀)) = -Real.arctan ((δ + y₀) / (a + x₀)) := by
    rw [← Real.arctan_neg]; congr 1
    rw [show -δ - y₀ = -(δ + y₀) by ring, neg_div]
  rw [hlog1, hlog2, hlog3, hlog4, hs1, hs2, hs3, hs4, hs5, hs6]
  have hsum :
      -(-Real.arctan ((a - x₀) / (δ + y₀)) - Real.arctan ((a + x₀) / (δ + y₀))) +
      (Real.arctan ((a - x₀) / (δ - y₀)) - -Real.arctan ((a + x₀) / (δ - y₀))) -
      (-Real.arctan ((δ - y₀) / (a - x₀)) - Real.arctan ((δ + y₀) / (a - x₀))) +
      (Real.arctan ((δ - y₀) / (a + x₀)) - -Real.arctan ((δ + y₀) / (a + x₀))) =
      2 * Real.pi := by linarith
  push_cast
  calc
    _ = I * (((-(-Real.arctan ((a - x₀) / (δ + y₀)) - Real.arctan ((a + x₀) / (δ + y₀))) +
        (Real.arctan ((a - x₀) / (δ - y₀)) - -Real.arctan ((a + x₀) / (δ - y₀))) -
        (-Real.arctan ((δ - y₀) / (a - x₀)) - Real.arctan ((δ + y₀) / (a - x₀))) +
        (Real.arctan ((δ - y₀) / (a + x₀)) - -Real.arctan ((δ + y₀) / (a + x₀))) : ℝ) : ℂ)) := by
          push_cast; ring
    _ = I * ((2 * Real.pi : ℝ) : ℂ) := by rw [hsum]
    _ = 2 * Real.pi * I := by push_cast; ring

lemma rectIntegral_cauchy_formula {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    (hrect : Set.Icc (-a) a ×ℂ Set.Icc (-δ) δ ⊆ U)
    {z₀ : ℂ} (hx1 : -a < z₀.re) (hx2 : z₀.re < a) (hy1 : -δ < z₀.im) (hy2 : z₀.im < δ) :
    rectIntegral a δ (fun ζ => G ζ * (ζ - z₀)⁻¹) = (2 * Real.pi * I) * G z₀ := by
  let z1 : ℂ := (-a : ℝ) + (-δ : ℝ) * I
  let z2 : ℂ := (a : ℝ) + (δ : ℝ) * I
  have hz1_re : z1.re = -a := by simp [z1]
  have hz1_im : z1.im = -δ := by simp [z1]
  have hz2_re : z2.re = a := by simp [z2]
  have hz2_im : z2.im = δ := by simp [z2]
  have hz₀_mem : z₀ ∈ Set.Icc (-a) a ×ℂ Set.Icc (-δ) δ :=
    ⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩
  have hG_z₀ : DifferentiableAt ℂ G z₀ := hG.differentiableAt (hU.mem_nhds (hrect hz₀_mem))
  let H : ℂ → ℂ := fun ζ => if ζ = z₀ then deriv G z₀ else (G ζ - G z₀) / (ζ - z₀)
  have hH_cont : ContinuousOn H (Set.uIcc z1.re z2.re ×ℂ Set.uIcc z1.im z2.im) := by
    rw [hz1_re, hz2_re, hz1_im, hz2_im, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    intro ζ hζ
    by_cases hEq : ζ = z₀
    · rw [hEq]
      have hlim : Tendsto H (𝓝 z₀) (𝓝 (deriv G z₀)) := by
        have h1 : Tendsto (fun w : ℂ => (G w - G z₀) / (w - z₀)) (𝓝[≠] z₀) (𝓝 (deriv G z₀)) := by
          have hs := hG_z₀.hasDerivAt.tendsto_slope
          have heq : slope G z₀ = fun w : ℂ => (G w - G z₀) / (w - z₀) := by
            funext w
            simp [slope, smul_eq_mul, vsub_eq_sub, div_eq_inv_mul]
          rwa [heq] at hs
        rw [Metric.tendsto_nhds] at h1 ⊢
        intro ε hε
        have h2 := h1 ε hε
        rw [eventually_nhdsWithin_iff] at h2
        filter_upwards [h2] with w hw
        by_cases hw0 : w = z₀
        · rw [hw0]; simp [H, hε]
        · have hw' : dist ((G w - G z₀) / (w - z₀)) (deriv G z₀) < ε := hw hw0
          simpa [H, hw0] using hw'
      have hH0 : H z₀ = deriv G z₀ := by simp [H]
      rw [ContinuousWithinAt, hH0]
      exact hlim.mono_left nhdsWithin_le_nhds
    · have hG_cont : ContinuousAt G ζ :=
        (hG.differentiableAt (hU.mem_nhds (hrect hζ))).continuousAt
      have hquot : ContinuousAt (fun w => (G w - G z₀) / (w - z₀)) ζ :=
        (hG_cont.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.mpr hEq)
      have hev : H =ᶠ[𝓝 ζ] fun w => (G w - G z₀) / (w - z₀) := by
        filter_upwards [isOpen_ne.mem_nhds hEq] with w hw
        simp [H, hw]
      exact (hquot.congr hev.symm).continuousWithinAt
  have hH_diff : ∀ ζ ∈ (Set.Ioo (min z1.re z2.re) (max z1.re z2.re) ×ℂ
      Set.Ioo (min z1.im z2.im) (max z1.im z2.im)) \ {z₀}, DifferentiableAt ℂ H ζ := by
    intro ζ hζ
    have hne : ζ ≠ z₀ := hζ.2
    have hmem : ζ ∈ Set.Icc (-a) a ×ℂ Set.Icc (-δ) δ := by
      have h1 := hζ.1
      rw [hz1_re, hz2_re, hz1_im, hz2_im, min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)] at h1
      exact ⟨⟨h1.1.1.le, h1.1.2.le⟩, ⟨h1.2.1.le, h1.2.2.le⟩⟩
    have hG_ζ : DifferentiableAt ℂ G ζ := hG.differentiableAt (hU.mem_nhds (hrect hmem))
    have hd : DifferentiableAt ℂ (fun w => (G w - G z₀) / (w - z₀)) ζ :=
      (hG_ζ.sub (differentiableAt_const _)).div (differentiableAt_id.sub (differentiableAt_const _))
        (sub_ne_zero.mpr hne)
    have hev : H =ᶠ[𝓝 ζ] fun w => (G w - G z₀) / (w - z₀) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      simp [H, hw]
    exact hd.congr_of_eventuallyEq hev
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    H z1 z2 {z₀} (Set.countable_singleton z₀) hH_cont hH_diff
  rw [hz1_re, hz1_im, hz2_re, hz2_im] at hzero
  have hH_rect : rectIntegral a δ H = 0 := by
    simpa [rectIntegral, smul_eq_mul, Complex.ofReal_neg] using hzero
  -- On each edge of the boundary, ζ ≠ z₀ so H ζ = G ζ * (ζ - z₀)⁻¹ - G z₀ * (ζ - z₀)⁻¹
  have hbot_eq : (∫ u in (-a)..a, H ((u : ℂ) + (-δ : ℝ) * I)) =
      (∫ u in (-a)..a, G ((u : ℂ) + (-δ : ℝ) * I) * (((u : ℂ) + (-δ : ℝ) * I) - z₀)⁻¹) -
      G z₀ * (∫ u in (-a)..a, (((u : ℂ) + (-δ : ℝ) * I) - z₀)⁻¹) := by
    have hne : ∀ u : ℝ, (u : ℂ) + (-δ : ℝ) * I ≠ z₀ := fun u h => by
      have := congrArg Complex.im h; simp at this; linarith
    have heq : (fun u : ℝ => H ((u : ℂ) + (-δ : ℝ) * I)) =
        (fun u : ℝ => G ((u : ℂ) + (-δ : ℝ) * I) * (((u : ℂ) + (-δ : ℝ) * I) - z₀)⁻¹ -
          G z₀ * (((u : ℂ) + (-δ : ℝ) * I) - z₀)⁻¹) := by
      funext u; dsimp only [H]; rw [if_neg (hne u), div_eq_mul_inv, sub_mul]
    rw [heq, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hG.continuousOn.comp (by fun_prop) fun u hu => hrect (mem_rect_horiz hu ⟨by linarith, by linarith⟩)).mul ?_
      exact ContinuousOn.inv₀ (by fun_prop) fun u _ => sub_ne_zero.mpr (hne u)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ => sub_ne_zero.mpr (hne u))
  have htop_eq : (∫ u in (-a)..a, H ((u : ℂ) + (δ : ℝ) * I)) =
      (∫ u in (-a)..a, G ((u : ℂ) + (δ : ℝ) * I) * (((u : ℂ) + (δ : ℝ) * I) - z₀)⁻¹) -
      G z₀ * (∫ u in (-a)..a, (((u : ℂ) + (δ : ℝ) * I) - z₀)⁻¹) := by
    have hne : ∀ u : ℝ, (u : ℂ) + (δ : ℝ) * I ≠ z₀ := fun u h => by
      have := congrArg Complex.im h; simp at this; linarith
    have heq : (fun u : ℝ => H ((u : ℂ) + (δ : ℝ) * I)) =
        (fun u : ℝ => G ((u : ℂ) + (δ : ℝ) * I) * (((u : ℂ) + (δ : ℝ) * I) - z₀)⁻¹ -
          G z₀ * (((u : ℂ) + (δ : ℝ) * I) - z₀)⁻¹) := by
      funext u; dsimp only [H]; rw [if_neg (hne u), div_eq_mul_inv, sub_mul]
    rw [heq, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hG.continuousOn.comp (by fun_prop) fun u hu => hrect (mem_rect_horiz hu ⟨by linarith, by linarith⟩)).mul ?_
      exact ContinuousOn.inv₀ (by fun_prop) fun u _ => sub_ne_zero.mpr (hne u)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u _ => sub_ne_zero.mpr (hne u))
  have hright_eq : (∫ v in (-δ)..δ, H ((a : ℂ) + (v : ℝ) * I)) =
      (∫ v in (-δ)..δ, G ((a : ℂ) + (v : ℝ) * I) * (((a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) -
      G z₀ * (∫ v in (-δ)..δ, (((a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) := by
    have hne : ∀ v : ℝ, (a : ℂ) + (v : ℝ) * I ≠ z₀ := fun v h => by
      have := congrArg Complex.re h; simp at this; linarith
    have heq : (fun v : ℝ => H ((a : ℂ) + (v : ℝ) * I)) =
        (fun v : ℝ => G ((a : ℂ) + (v : ℝ) * I) * (((a : ℂ) + (v : ℝ) * I) - z₀)⁻¹ -
          G z₀ * (((a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) := by
      funext v; dsimp only [H]; rw [if_neg (hne v), div_eq_mul_inv, sub_mul]
    rw [heq, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hG.continuousOn.comp (by fun_prop) fun v hv => hrect (by
          refine ⟨?_, ?_⟩ <;> simp [hv.1, hv.2, ha.le])).mul ?_
      exact ContinuousOn.inv₀ (by fun_prop) fun v _ => sub_ne_zero.mpr (hne v)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun v _ => sub_ne_zero.mpr (hne v))
  have hleft_eq : (∫ v in (-δ)..δ, H ((-a : ℂ) + (v : ℝ) * I)) =
      (∫ v in (-δ)..δ, G ((-a : ℂ) + (v : ℝ) * I) * (((-a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) -
      G z₀ * (∫ v in (-δ)..δ, (((-a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) := by
    have hne : ∀ v : ℝ, (-a : ℂ) + (v : ℝ) * I ≠ z₀ := fun v h => by
      have := congrArg Complex.re h; simp at this; linarith
    have heq : (fun v : ℝ => H ((-a : ℂ) + (v : ℝ) * I)) =
        (fun v : ℝ => G ((-a : ℂ) + (v : ℝ) * I) * (((-a : ℂ) + (v : ℝ) * I) - z₀)⁻¹ -
          G z₀ * (((-a : ℂ) + (v : ℝ) * I) - z₀)⁻¹) := by
      funext v; dsimp only [H]; rw [if_neg (hne v), div_eq_mul_inv, sub_mul]
    rw [heq, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hG.continuousOn.comp (by fun_prop) fun v hv => hrect (by
          refine ⟨?_, ?_⟩ <;> simp [hv.1, hv.2, ha.le])).mul ?_
      exact ContinuousOn.inv₀ (by fun_prop) fun v _ => sub_ne_zero.mpr (hne v)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun v _ => sub_ne_zero.mpr (hne v))
  have hsplit : rectIntegral a δ H =
      rectIntegral a δ (fun ζ => G ζ * (ζ - z₀)⁻¹) - G z₀ * rectIntegral a δ (fun ζ => (ζ - z₀)⁻¹) := by
    unfold rectIntegral
    rw [hbot_eq, htop_eq, hright_eq, hleft_eq]
    ring
  rw [hH_rect] at hsplit
  rw [rectIntegral_inv_sub a δ z₀ hx1 hx2 hy1 hy2] at hsplit
  linear_combination -hsplit

-- Commuting centeredStep with integrals and exponential modes

lemma centeredStep_iterate_intervalIntegral (r α β : ℝ) (h : ℤ → ℝ → ℂ) (M : ℕ)
    (hint : ∀ k : ℤ, k.natAbs ≤ M → IntervalIntegrable (h k) volume α β) :
    ∀ (m : ℕ) (j : ℤ), j.natAbs + m ≤ M →
      ((centeredStep r)^[m]) (fun k => ∫ s in α..β, h k s) j =
      ∫ s in α..β, ((centeredStep r)^[m]) (fun k => h k s) j := by
  intro m
  induction m with
  | zero => intro j _; rfl
  | succ m ih =>
    intro j hj
    have h0 : j.natAbs + m ≤ M := by omega
    have h1 : (j + 1).natAbs + m ≤ M := by omega
    have h2 : (j - 1).natAbs + m ≤ M := by omega
    have hint_m : ∀ (k : ℤ), k.natAbs + m ≤ M →
        IntervalIntegrable (fun s => ((centeredStep r)^[m]) (fun l => h l s) k) volume α β := by
      clear ih h0 h1 h2 hj j
      induction m with
      | zero => intro k hk; simpa using hint k hk
      | succ m ihm =>
        intro k hk
        have a0 := ihm k (by omega)
        have a1 := ihm (k + 1) (by omega)
        have a2 := ihm (k - 1) (by omega)
        simpa [Function.iterate_succ_apply', centeredStep] using
          a0.add ((a1.sub a2).const_mul _)
    rw [Function.iterate_succ_apply', centeredStep, ih j h0, ih (j + 1) h1, ih (j - 1) h2]
    rw [← intervalIntegral.integral_sub (hint_m (j + 1) h1) (hint_m (j - 1) h2),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint_m j h0)
        (((hint_m (j + 1) h1).sub (hint_m (j - 1) h2)).const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [Function.iterate_succ_apply']
    rfl

lemma centeredStep_iterate_integral (r : ℝ) (μ : Measure ℝ) (h : ℤ → ℝ → ℂ) (M : ℕ)
    (hint : ∀ k : ℤ, k.natAbs ≤ M → Integrable (h k) μ) :
    ∀ (m : ℕ) (j : ℤ), j.natAbs + m ≤ M →
      ((centeredStep r)^[m]) (fun k => ∫ ξ, h k ξ ∂μ) j =
      ∫ ξ, ((centeredStep r)^[m]) (fun k => h k ξ) j ∂μ := by
  intro m
  induction m with
  | zero => intro j _; rfl
  | succ m ih =>
    intro j hj
    have h0 : j.natAbs + m ≤ M := by omega
    have h1 : (j + 1).natAbs + m ≤ M := by omega
    have h2 : (j - 1).natAbs + m ≤ M := by omega
    have hint_m : ∀ (k : ℤ), k.natAbs + m ≤ M →
        Integrable (fun ξ => ((centeredStep r)^[m]) (fun l => h l ξ) k) μ := by
      clear ih h0 h1 h2 hj j
      induction m with
      | zero => intro k hk; simpa using hint k hk
      | succ m ihm =>
        intro k hk
        have a0 := ihm k (by omega)
        have a1 := ihm (k + 1) (by omega)
        have a2 := ihm (k - 1) (by omega)
        have hcomb : Integrable (fun ξ => ((centeredStep r)^[m]) (fun l => h l ξ) k +
            (I / (2 * (r : ℂ))) * (((centeredStep r)^[m]) (fun l => h l ξ) (k + 1) -
              ((centeredStep r)^[m]) (fun l => h l ξ) (k - 1))) μ :=
          a0.add ((a1.sub a2).const_mul (I / (2 * (r : ℂ))))
        simpa [Function.iterate_succ_apply', centeredStep] using hcomb
    have hsub : (∫ ξ, ((centeredStep r)^[m]) (fun k => h k ξ) (j + 1) ∂μ) -
        (∫ ξ, ((centeredStep r)^[m]) (fun k => h k ξ) (j - 1) ∂μ) =
        ∫ ξ, (((centeredStep r)^[m]) (fun k => h k ξ) (j + 1) -
          ((centeredStep r)^[m]) (fun k => h k ξ) (j - 1)) ∂μ :=
      (integral_sub (hint_m (j + 1) h1) (hint_m (j - 1) h2)).symm
    have hmul : (I / (2 * (r : ℂ))) *
        (∫ ξ, (((centeredStep r)^[m]) (fun k => h k ξ) (j + 1) -
          ((centeredStep r)^[m]) (fun k => h k ξ) (j - 1)) ∂μ) =
        ∫ ξ, (I / (2 * (r : ℂ))) * (((centeredStep r)^[m]) (fun k => h k ξ) (j + 1) -
          ((centeredStep r)^[m]) (fun k => h k ξ) (j - 1)) ∂μ :=
      (integral_const_mul _ _).symm
    have hadd : (∫ ξ, ((centeredStep r)^[m]) (fun k => h k ξ) j ∂μ) +
        (∫ ξ, (I / (2 * (r : ℂ))) * (((centeredStep r)^[m]) (fun k => h k ξ) (j + 1) -
          ((centeredStep r)^[m]) (fun k => h k ξ) (j - 1)) ∂μ) =
        ∫ ξ, (((centeredStep r)^[m]) (fun k => h k ξ) j +
          (I / (2 * (r : ℂ))) * (((centeredStep r)^[m]) (fun k => h k ξ) (j + 1) -
            ((centeredStep r)^[m]) (fun k => h k ξ) (j - 1))) ∂μ :=
      (integral_add (hint_m j h0) (((hint_m (j + 1) h1).sub (hint_m (j - 1) h2)).const_mul _)).symm
    rw [Function.iterate_succ_apply', centeredStep, ih j h0, ih (j + 1) h1, ih (j - 1) h2,
      hsub, hmul, hadd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Function.iterate_succ_apply']
    rfl

lemma centeredStep_iterate_const_mul (r : ℝ) (c : ℂ) (u : ℤ → ℂ) (m : ℕ) :
    ∀ j : ℤ, ((centeredStep r)^[m]) (fun k => c * u k) j = c * ((centeredStep r)^[m]) u j := by
  induction m with
  | zero => intro j; rfl
  | succ m ih =>
    intro j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', centeredStep, centeredStep,
      ih j, ih (j + 1), ih (j - 1)]
    ring

lemma centeredStep_iterate_add (r : ℝ) (u v : ℤ → ℂ) (m : ℕ) :
    ∀ j : ℤ, ((centeredStep r)^[m]) (fun k => u k + v k) j =
      ((centeredStep r)^[m]) u j + ((centeredStep r)^[m]) v j := by
  induction m with
  | zero => intro j; rfl
  | succ m ih =>
    intro j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      centeredStep, centeredStep, centeredStep, ih j, ih (j + 1), ih (j - 1)]
    ring

lemma centeredStep_iterate_sub (r : ℝ) (u v : ℤ → ℂ) (m : ℕ) :
    ∀ j : ℤ, ((centeredStep r)^[m]) (fun k => u k - v k) j =
      ((centeredStep r)^[m]) u j - ((centeredStep r)^[m]) v j := by
  induction m with
  | zero => intro j; rfl
  | succ m ih =>
    intro j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      centeredStep, centeredStep, centeredStep, ih j, ih (j + 1), ih (j - 1)]
    ring

lemma centeredStep_exp (r : ℝ) (α c : ℂ) :
    centeredStep r (fun j : ℤ => c * Complex.exp ((j : ℂ) * α)) =
    fun j : ℤ => c * (1 + (I / (2 * (r : ℂ))) * (Complex.exp α - Complex.exp (-α))) *
      Complex.exp ((j : ℂ) * α) := by
  funext j
  unfold centeredStep
  dsimp only
  have h1 : Complex.exp (((j + 1 : ℤ) : ℂ) * α) = Complex.exp ((j : ℂ) * α) * Complex.exp α := by
    push_cast; rw [add_mul, one_mul, Complex.exp_add]
  have h2 : Complex.exp (((j - 1 : ℤ) : ℂ) * α) = Complex.exp ((j : ℂ) * α) * Complex.exp (-α) := by
    push_cast; rw [sub_mul, one_mul, sub_eq_add_neg, Complex.exp_add]
  rw [h1, h2]
  ring

lemma centeredStep_iterate_exp (r : ℝ) (α c : ℂ) (m : ℕ) :
    ((centeredStep r)^[m]) (fun j : ℤ => c * Complex.exp ((j : ℂ) * α)) 0 =
    c * (1 + (I / (2 * (r : ℂ))) * (Complex.exp α - Complex.exp (-α))) ^ m := by
  suffices h : ((centeredStep r)^[m]) (fun j : ℤ => c * Complex.exp ((j : ℂ) * α)) =
      fun j : ℤ => c * (1 + (I / (2 * (r : ℂ))) * (Complex.exp α - Complex.exp (-α))) ^ m *
        Complex.exp ((j : ℂ) * α) by
    rw [h]; simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, centeredStep_exp]
    funext j
    rw [pow_succ, mul_assoc c]

-- Elementary growth bounds for sin and sinh amplification factors

lemma norm_sin_factor_le_exp {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (s : ℝ) (hs : |s| = 1) :
    ‖(1 : ℂ) + ((s / r * Real.sin θ : ℝ) : ℂ)‖ ≤ Real.exp (θ / r) := by
  have h1 : ‖(1 : ℂ) + ((s / r * Real.sin θ : ℝ) : ℂ)‖ = |1 + s / r * Real.sin θ| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  have hsin : |Real.sin θ| ≤ θ := by
    simpa [abs_of_nonneg hθ] using Real.abs_sin_le_abs (x := θ)
  have htri : |1 + s / r * Real.sin θ| ≤ 1 + θ / r := by
    calc
      |1 + s / r * Real.sin θ| ≤ |1| + |s / r * Real.sin θ| := abs_add_le _ _
      _ = 1 + |s| / r * |Real.sin θ| := by rw [abs_one, abs_mul, abs_div, abs_of_pos hr]
      _ = 1 + 1 / r * |Real.sin θ| := by rw [hs]
      _ ≤ 1 + 1 / r * θ := by gcongr
      _ = 1 + θ / r := by ring
  exact htri.trans (Real.add_one_le_exp (θ / r) |> fun h => by linarith)

lemma c_mul_sinh_le_sinh_mul {c θ : ℝ} (hc : 1 ≤ c) (hθ : 0 ≤ θ) :
    c * Real.sinh θ ≤ Real.sinh (c * θ) := by
  let φ : ℝ → ℝ := fun t => Real.sinh (c * t) - c * Real.sinh t
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul Real.continuous_sinh) |>.continuousOn
    · intro t _
      exact (((Real.hasDerivAt_sinh (c * t)).comp t
        ((hasDerivAt_id t).const_mul c)).sub
        ((Real.hasDerivAt_sinh t).const_mul c)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      have hd : HasDerivAt φ (c * Real.cosh (c * t) - c * Real.cosh t) t := by
        have h1 : HasDerivAt (fun s : ℝ => Real.sinh (c * s)) (Real.cosh (c * t) * c) t := by
          simpa [Function.comp_def, mul_one] using
            (Real.hasDerivAt_sinh (c * t)).comp t ((hasDerivAt_id t).const_mul c)
        have h2 : HasDerivAt (fun s : ℝ => c * Real.sinh s) (c * Real.cosh t) t :=
          (Real.hasDerivAt_sinh t).const_mul c
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      have hct : t ≤ c * t := by nlinarith
      have hcosh : Real.cosh t ≤ Real.cosh (c * t) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg ht0, abs_of_nonneg (by nlinarith)]
        exact hct
      nlinarith
  have h0 : φ 0 ≤ φ θ := hmono (le_refl (0 : ℝ)) hθ hθ
  simp only [φ, mul_zero, Real.sinh_zero, sub_self] at h0
  linarith

lemma norm_sinh_factor_le_exp {r c θ : ℝ} (hr : 0 < r) (hc : 1 ≤ c) (hcr : 1 ≤ 2 * c * r)
    (hθ : 0 ≤ θ) (s : ℝ) (hs : |s| = 1) :
    ‖(1 : ℂ) + (((s / r * Real.sinh θ : ℝ) : ℂ) * I)‖ ≤ Real.exp (c * θ) := by
  have hsq : ‖(1 : ℂ) + (((s / r * Real.sinh θ : ℝ) : ℂ) * I)‖ ^ 2 =
      1 + (Real.sinh θ / r) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    have hs2 : s ^ 2 = 1 := by
      have := sq_abs s; rw [hs, one_pow] at this; exact this.symm
    calc
      1 + s / r * Real.sinh θ * (s / r * Real.sinh θ)
          = 1 + s ^ 2 * (Real.sinh θ / r) ^ 2 := by ring
      _ = 1 + (Real.sinh θ / r) ^ 2 := by rw [hs2, one_mul]
  have hle_sq : 1 + (Real.sinh θ / r) ^ 2 ≤ (Real.exp (c * θ)) ^ 2 := by
    have h1 : 4 * (Real.sinh (c * θ)) ^ 2 ≤ Real.exp (2 * (c * θ)) - 1 := by
      rw [Real.sinh_eq]
      have hne : Real.exp (-(c * θ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have he1 : Real.exp (c * θ) * Real.exp (c * θ) = Real.exp (2 * (c * θ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (c * θ) * Real.exp (-(c * θ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he3 : Real.exp (-(c * θ)) * Real.exp (-(c * θ)) ≤ 1 := by
        nlinarith [Real.exp_pos (-(c * θ))]
      nlinarith
    have h2 : c * Real.sinh θ ≤ Real.sinh (c * θ) := c_mul_sinh_le_sinh_mul hc hθ
    have hsinh_nn : 0 ≤ Real.sinh θ := Real.sinh_nonneg_iff.mpr hθ
    have h3 : 4 * c ^ 2 * (Real.sinh θ) ^ 2 ≤ 4 * (Real.sinh (c * θ)) ^ 2 := by
      have : (c * Real.sinh θ) ^ 2 ≤ (Real.sinh (c * θ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      linarith
    have h4 : (Real.sinh θ / r) ^ 2 ≤ 4 * c ^ 2 * (Real.sinh θ) ^ 2 := by
      have h4cr : 1 ≤ 4 * c ^ 2 * r ^ 2 := by nlinarith
      rw [div_pow, div_le_iff₀ (pow_pos hr 2)]
      nlinarith [sq_nonneg (Real.sinh θ)]
    have hexp2 : (Real.exp (c * θ)) ^ 2 = Real.exp (2 * (c * θ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have hnorm_nn : 0 ≤ ‖(1 : ℂ) + (((s / r * Real.sinh θ : ℝ) : ℂ) * I)‖ := norm_nonneg _
  have hexp_nn : 0 ≤ Real.exp (c * θ) := (Real.exp_pos _).le
  nlinarith [hsq, hle_sq]

-- Pointwise convergence of the amplification factor powers

lemma tendsto_sin_pow_exp (r y ξ s : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((1 : ℂ) + ((s / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1))
      atTop (nhds (Complex.exp (((s * ξ * y : ℝ) : ℂ)))) := by
  let f : ℕ → ℂ := fun n =>
    if n = 0 then 1 else (1 : ℂ) + ((s / r * Real.sin (ξ * (r * (y / (n : ℕ)))) : ℝ) : ℂ)
  have hf_shift : (fun n : ℕ => ((1 : ℂ) + ((s / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1)) =
      fun n => (f (n + 1)) ^ (n + 1) := by
    funext n; simp [f]
  rw [hf_shift]
  refine (Complex.tendsto_pow_exp_of_isLittleO_sub_add_div (((s * ξ * y : ℝ) : ℂ)) ?_).comp
    (tendsto_add_atTop_nat 1)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hbound : ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      (|s| / r) * |ξ * r * y| ^ 3 / (n : ℝ) ^ 2 ≤ ε := by
    have hlim : Tendsto (fun n : ℕ => (|s| / r) * |ξ * r * y| ^ 3 / (n : ℝ) ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
      simpa [div_eq_mul_inv] using h1.const_mul ((|s| / r) * |ξ * r * y| ^ 3)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨max N 1, by omega, fun n hn => ?_⟩
    have := hN n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this.le
  obtain ⟨N, hN_pos, hN⟩ := hbound
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hn)
  have hn0 : n ≠ 0 := (lt_of_lt_of_le hN_pos hn).ne'
  simp only [f, hn0, ↓reduceIte]
  set θ : ℝ := ξ * (r * (y / (n : ℕ)))
  have hsub : (1 : ℂ) + ((s / r * Real.sin θ : ℝ) : ℂ) - (1 + ((s * ξ * y : ℝ) : ℂ) / (n : ℂ)) =
      ((s / r * (Real.sin θ - θ) : ℝ) : ℂ) := by
    have hθC : (θ : ℂ) = (ξ : ℂ) * ((r : ℂ) * ((y : ℂ) / (n : ℂ))) := by simp [θ]
    push_cast
    rw [hθC]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp [hrC, hnC]
    ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_one, Complex.norm_natCast]
  -- Elementary bound |sin θ - θ| ≤ |θ|^3
  have hsin_err : |Real.sin θ - θ| ≤ |θ| ^ 3 := by
    have h1 := Real.abs_sub_sin_le (x := θ)
    rw [abs_sub_comm] at h1
    linarith [pow_nonneg (abs_nonneg θ) 3]
  have hθ_eq : |θ| = |ξ * r * y| / (n : ℝ) := by
    show |ξ * (r * (y / (n : ℝ)))| = |ξ * r * y| / (n : ℝ)
    rw [show ξ * (r * (y / (n : ℝ))) = (ξ * r * y) / (n : ℝ) by ring, abs_div, abs_of_pos hn_pos]
  calc
    |s / r * (Real.sin θ - θ)| = (|s| / r) * |Real.sin θ - θ| := by
      rw [abs_mul, abs_div, abs_of_pos hr]
    _ ≤ (|s| / r) * |θ| ^ 3 := mul_le_mul_of_nonneg_left hsin_err (by positivity)
    _ = ((|s| / r) * |ξ * r * y| ^ 3 / (n : ℝ) ^ 2) * (1 / (n : ℝ)) := by
      rw [hθ_eq, div_pow]; field_simp [hn_pos.ne']
    _ ≤ ε * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right (hN n hn) (by positivity)

lemma abs_sinh_sub_le_pow_three (θ : ℝ) (hθ : |θ| ≤ 1) :
    |Real.sinh θ - θ| ≤ 2 * |θ| ^ 3 := by
  -- Use sinh(t) = (exp(t) - exp(-t))/2 and exp bound |exp x - (1 + x + x^2/2)| ≤ |x|^3 for |x| ≤ 1
  have hexp : ∀ x : ℝ, |x| ≤ 1 → |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
    intro x hx
    have h := Real.exp_bound hx (by norm_num : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    have hc : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ)) ≤ 1 := by
      norm_num [Nat.factorial]
    have h1 : |x| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ))) ≤ |x| ^ 3 := by
      nlinarith [pow_nonneg (abs_nonneg x) 3]
    calc
      |Real.exp x - (1 + x + x ^ 2 / 2)|
          = |Real.exp x - (1 + x + x ^ 2 / 2)| := rfl
      _ ≤ |x| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ))) := by
        simpa [add_assoc] using h
      _ ≤ |x| ^ 3 := h1
  have hp := hexp θ hθ
  have hm := hexp (-θ) (by simpa using hθ)
  rw [abs_neg] at hm
  have heq : Real.sinh θ - θ =
      ((Real.exp θ - (1 + θ + θ ^ 2 / 2)) - (Real.exp (-θ) - (1 + (-θ) + (-θ) ^ 2 / 2))) / 2 := by
    rw [Real.sinh_eq]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    |(Real.exp θ - (1 + θ + θ ^ 2 / 2)) - (Real.exp (-θ) - (1 + (-θ) + (-θ) ^ 2 / 2))| / 2
        ≤ (|Real.exp θ - (1 + θ + θ ^ 2 / 2)| + |Real.exp (-θ) - (1 + (-θ) + (-θ) ^ 2 / 2)|) / 2 := by
          gcongr; exact abs_sub _ _
    _ ≤ (|θ| ^ 3 + |θ| ^ 3) / 2 := by linarith
    _ ≤ 2 * |θ| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg θ) 3]

lemma tendsto_sinh_pow_exp (r y ξ s : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((1 : ℂ) + (((s / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1))
      atTop (nhds (Complex.exp ((((s * ξ * y : ℝ) : ℂ) * I)))) := by
  let f : ℕ → ℂ := fun n =>
    if n = 0 then 1 else (1 : ℂ) + (((s / r * Real.sinh (ξ * (r * (y / (n : ℕ)))) : ℝ) : ℂ) * I)
  have hf_shift : (fun n : ℕ => ((1 : ℂ) + (((s / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1)) =
      fun n => (f (n + 1)) ^ (n + 1) := by
    funext n; simp [f]
  rw [hf_shift]
  refine (Complex.tendsto_pow_exp_of_isLittleO_sub_add_div ((((s * ξ * y : ℝ) : ℂ) * I)) ?_).comp
    (tendsto_add_atTop_nat 1)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hbound : ∃ N : ℕ, 0 < N ∧ (∀ n : ℕ, N ≤ n → |ξ * r * y| / (n : ℝ) ≤ 1) ∧
      (∀ n : ℕ, N ≤ n → (2 * |s| / r) * |ξ * r * y| ^ 3 / (n : ℝ) ^ 2 ≤ ε) := by
    have hlim1 : Tendsto (fun n : ℕ => |ξ * r * y| / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).const_mul |ξ * r * y|
    have hlim2 : Tendsto (fun n : ℕ => (2 * |s| / r) * |ξ * r * y| ^ 3 / (n : ℝ) ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
      simpa [div_eq_mul_inv] using h1.const_mul ((2 * |s| / r) * |ξ * r * y| ^ 3)
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hlim1) 1 zero_lt_one
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hlim2) ε hε
    refine ⟨max (max N1 N2) 1, by omega, ?_, ?_⟩
    · intro n hn
      have := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le
    · intro n hn
      have := hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le
  obtain ⟨N, hN_pos, hN1, hN2⟩ := hbound
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hn)
  have hn0 : n ≠ 0 := (lt_of_lt_of_le hN_pos hn).ne'
  simp only [f, hn0, ↓reduceIte]
  set θ : ℝ := ξ * (r * (y / (n : ℕ)))
  have hsub : (1 : ℂ) + (((s / r * Real.sinh θ : ℝ) : ℂ) * I) -
      (1 + (((s * ξ * y : ℝ) : ℂ) * I) / (n : ℂ)) =
      (((s / r * (Real.sinh θ - θ) : ℝ) : ℂ) * I) := by
    have hθC : (θ : ℂ) = (ξ : ℂ) * ((r : ℂ) * ((y : ℂ) / (n : ℂ))) := by simp [θ]
    push_cast
    rw [hθC]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp [hrC, hnC]
    ring
  rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    norm_div, norm_one, Complex.norm_natCast]
  have hθ_eq : |θ| = |ξ * r * y| / (n : ℝ) := by
    show |ξ * (r * (y / (n : ℝ)))| = |ξ * r * y| / (n : ℝ)
    rw [show ξ * (r * (y / (n : ℝ))) = (ξ * r * y) / (n : ℝ) by ring, abs_div, abs_of_pos hn_pos]
  have hsinh_err : |Real.sinh θ - θ| ≤ 2 * |θ| ^ 3 :=
    abs_sinh_sub_le_pow_three θ (by rw [hθ_eq]; exact hN1 n hn)
  calc
    |s / r * (Real.sinh θ - θ)| = (|s| / r) * |Real.sinh θ - θ| := by
      rw [abs_mul, abs_div, abs_of_pos hr]
    _ ≤ (|s| / r) * (2 * |θ| ^ 3) := mul_le_mul_of_nonneg_left hsinh_err (by positivity)
    _ = ((2 * |s| / r) * |ξ * r * y| ^ 3 / (n : ℝ) ^ 2) * (1 / (n : ℝ)) := by
      rw [hθ_eq, div_pow]; field_simp [hn_pos.ne']
    _ ≤ ε * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right (hN2 n hn) (by positivity)

-- Kernel convergence on each of the four rectangle edges

noncomputable def K (y r : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  march (fun t => (w - (t : ℂ))⁻¹) 0 y r n

lemma K_bottom_eq {y r : ℝ} (hr : 0 < r) (w : ℂ) (hw : w.im < 0) (n : ℕ) :
    K y r n w = I * ∫ ξ in Set.Ioi (0 : ℝ),
      Complex.exp (-I * w * (ξ : ℂ)) *
      ((1 : ℂ) + (((-1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1) := by
  unfold K march
  set Δx : ℝ := r * (y / (n + 1 : ℕ))
  have hrepr : ∀ j : ℤ, (w - ((0 + (j : ℝ) * Δx : ℝ) : ℂ))⁻¹ =
      I * ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-I * w * (ξ : ℂ)) *
        Complex.exp ((j : ℂ) * (I * ((ξ * Δx : ℝ) : ℂ))) := by
    intro j
    have ha_re : (-I * (w - ((j : ℝ) * Δx : ℂ))).re < 0 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]
    have hint := integral_exp_mul_complex_Ioi ha_re 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint
    have hfun : (fun ξ : ℝ => Complex.exp (-I * w * (ξ : ℂ)) *
        Complex.exp ((j : ℂ) * (I * ((ξ * Δx : ℝ) : ℂ)))) =
        fun ξ : ℝ => Complex.exp ((-I * (w - ((j : ℝ) * Δx : ℂ))) * (ξ : ℂ)) := by
      funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun, hint]
    have hw_ne : w - ((j : ℝ) * Δx : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    simp only [zero_add]
    push_cast
    field_simp [hw_ne, Complex.I_ne_zero]
  simp only [hrepr]
  rw [centeredStep_iterate_const_mul]
  congr 1
  have hint_j : ∀ k : ℤ, k.natAbs ≤ n + 1 →
      Integrable (fun ξ : ℝ => Complex.exp (-I * w * (ξ : ℂ)) *
        Complex.exp ((k : ℂ) * (I * ((ξ * Δx : ℝ) : ℂ)))) (volume.restrict (Set.Ioi 0)) := by
    intro k _
    have ha_re : (-I * (w - ((k : ℝ) * Δx : ℂ))).re < 0 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]
    have hfun : (fun ξ : ℝ => Complex.exp (-I * w * (ξ : ℂ)) *
        Complex.exp ((k : ℂ) * (I * ((ξ * Δx : ℝ) : ℂ)))) =
        fun ξ : ℝ => Complex.exp ((-I * (w - ((k : ℝ) * Δx : ℂ))) * (ξ : ℂ)) := by
      funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun]
    exact integrableOn_exp_mul_complex_Ioi ha_re 0
  rw [centeredStep_iterate_integral r (volume.restrict (Set.Ioi 0)) _ (n + 1) hint_j (n + 1) 0 (by simp)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  rw [centeredStep_iterate_exp]
  congr 2
  have hsin : Complex.exp (I * ((ξ * Δx : ℝ) : ℂ)) - Complex.exp (-(I * ((ξ * Δx : ℝ) : ℂ))) =
      2 * I * ((Real.sin (ξ * Δx) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hr1 : ((ξ * Δx : ℝ) : ℂ) * I = I * ((ξ * Δx : ℝ) : ℂ) := by ring
    have hr2 : -((ξ * Δx : ℝ) : ℂ) * I = -(I * ((ξ * Δx : ℝ) : ℂ)) := by ring
    rw [hr1, hr2]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsin]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrC]
  rw [Complex.I_sq]
  ring

lemma K_top_eq {y r : ℝ} (hr : 0 < r) (w : ℂ) (hw : 0 < w.im) (n : ℕ) :
    K y r n w = -I * ∫ ξ in Set.Ioi (0 : ℝ),
      Complex.exp (I * w * (ξ : ℂ)) *
      ((1 : ℂ) + (((1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1) := by
  unfold K march
  set Δx : ℝ := r * (y / (n + 1 : ℕ))
  have hrepr : ∀ j : ℤ, (w - ((0 + (j : ℝ) * Δx : ℝ) : ℂ))⁻¹ =
      (-I) * ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (I * w * (ξ : ℂ)) *
        Complex.exp ((j : ℂ) * (-I * ((ξ * Δx : ℝ) : ℂ))) := by
    intro j
    have ha_re : (I * (w - ((j : ℝ) * Δx : ℂ))).re < 0 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]
    have hint := integral_exp_mul_complex_Ioi ha_re 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint
    have hfun : (fun ξ : ℝ => Complex.exp (I * w * (ξ : ℂ)) *
        Complex.exp ((j : ℂ) * (-I * ((ξ * Δx : ℝ) : ℂ)))) =
        fun ξ : ℝ => Complex.exp ((I * (w - ((j : ℝ) * Δx : ℂ))) * (ξ : ℂ)) := by
      funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun, hint]
    have hw_ne : w - ((j : ℝ) * Δx : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    simp only [zero_add]
    push_cast
    field_simp [hw_ne, Complex.I_ne_zero]
  simp only [hrepr]
  rw [centeredStep_iterate_const_mul]
  congr 1
  have hint_j : ∀ k : ℤ, k.natAbs ≤ n + 1 →
      Integrable (fun ξ : ℝ => Complex.exp (I * w * (ξ : ℂ)) *
        Complex.exp ((k : ℂ) * (-I * ((ξ * Δx : ℝ) : ℂ)))) (volume.restrict (Set.Ioi 0)) := by
    intro k _
    have ha_re : (I * (w - ((k : ℝ) * Δx : ℂ))).re < 0 := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]
    have hfun : (fun ξ : ℝ => Complex.exp (I * w * (ξ : ℂ)) *
        Complex.exp ((k : ℂ) * (-I * ((ξ * Δx : ℝ) : ℂ)))) =
        fun ξ : ℝ => Complex.exp ((I * (w - ((k : ℝ) * Δx : ℂ))) * (ξ : ℂ)) := by
      funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun]
    exact integrableOn_exp_mul_complex_Ioi ha_re 0
  rw [centeredStep_iterate_integral r (volume.restrict (Set.Ioi 0)) _ (n + 1) hint_j (n + 1) 0 (by simp)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  rw [centeredStep_iterate_exp]
  congr 2
  have hsin : Complex.exp (-I * ((ξ * Δx : ℝ) : ℂ)) - Complex.exp (-(-I * ((ξ * Δx : ℝ) : ℂ))) =
      -(2 * I * ((Real.sin (ξ * Δx) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hr1 : ((ξ * Δx : ℝ) : ℂ) * I = -(-I * ((ξ * Δx : ℝ) : ℂ)) := by ring
    have hr2 : -((ξ * Δx : ℝ) : ℂ) * I = -I * ((ξ * Δx : ℝ) : ℂ) := by ring
    rw [hr1, hr2]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsin]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrC]
  rw [Complex.I_sq]
  ring

lemma centeredStep_local (r : ℝ) (u v : ℤ → ℂ) :
    ∀ (m : ℕ) (j : ℤ), (∀ k : ℤ, j - (m : ℤ) ≤ k → k ≤ j + (m : ℤ) → u k = v k) →
      ((centeredStep r)^[m]) u j = ((centeredStep r)^[m]) v j := by
  intro m
  induction m with
  | zero => intro j h; simpa using h j (by simp) (by simp)
  | succ m ih =>
    intro j h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', centeredStep, centeredStep]
    have near : ∀ k : ℤ, j - 1 ≤ k → k ≤ j + 1 →
        ((centeredStep r)^[m]) u k = ((centeredStep r)^[m]) v k := fun k hl hu =>
      ih k fun l hl' hu' => h l (by omega) (by omega)
    rw [near j (by omega) (by omega), near (j + 1) (by omega) (by omega),
      near (j - 1) (by omega) (by omega)]

lemma K_right_eq {y r : ℝ} (hy : 0 < y) (hr : 0 < r) (w : ℂ) (hw : r * y < w.re) (n : ℕ) :
    K y r n w = ∫ ξ in Set.Ioi (0 : ℝ),
      Complex.exp (-w * (ξ : ℂ)) *
      ((1 : ℂ) + ((((1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1) := by
  unfold K march
  set Δx : ℝ := r * (y / (n + 1 : ℕ))
  have hrepr : ∀ j : ℤ, -(n + 1 : ℤ) ≤ j → j ≤ (n + 1 : ℤ) →
      (w - ((0 + (j : ℝ) * Δx : ℝ) : ℂ))⁻¹ =
      ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-w * (ξ : ℂ)) *
        Complex.exp ((j : ℂ) * ((ξ * Δx : ℝ) : ℂ)) := by
    intro j hl hu
    have hj_le : (j : ℝ) * Δx ≤ r * y := by
      have h1 : (j : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hu
      have hΔx : 0 < Δx := by positivity
      calc
        (j : ℝ) * Δx ≤ ((n + 1 : ℕ) : ℝ) * (r * (y / (n + 1 : ℕ))) := mul_le_mul_of_nonneg_right h1 hΔx.le
        _ = r * y := by field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
    have ha_re : (-(w - ((j : ℝ) * Δx : ℂ))).re < 0 := by
      simp only [Complex.neg_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      linarith
    have hint := integral_exp_mul_complex_Ioi ha_re 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint
    have hfun : (fun ξ : ℝ => Complex.exp (-w * (ξ : ℂ)) *
        Complex.exp ((j : ℂ) * ((ξ * Δx : ℝ) : ℂ))) =
        fun ξ : ℝ => Complex.exp ((-(w - ((j : ℝ) * Δx : ℂ))) * (ξ : ℂ)) := by
      funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun, hint]
    simp only [zero_add, neg_div_neg_eq, one_div]
    push_cast
    rfl
  have hloc : ((centeredStep r)^[n + 1]) (fun j : ℤ => (w - ((0 + (j : ℝ) * Δx : ℝ) : ℂ))⁻¹) 0 =
      ((centeredStep r)^[n + 1]) (fun j : ℤ => ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (-w * (ξ : ℂ)) * Complex.exp ((j : ℂ) * ((ξ * Δx : ℝ) : ℂ))) 0 := by
    apply centeredStep_local
    intro j hl hu
    exact hrepr j (by omega) (by omega)
  rw [hloc]
  have hint_j : ∀ k : ℤ, k.natAbs ≤ n + 1 →
      Integrable (fun ξ : ℝ => Complex.exp (-w * (ξ : ℂ)) *
        Complex.exp ((k : ℂ) * ((ξ * Δx : ℝ) : ℂ))) (volume.restrict (Set.Ioi 0)) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (n + 1 : ℕ) := by
      have : k ≤ (n + 1 : ℤ) := by omega
      exact_mod_cast this
    have hΔx : 0 < Δx := by positivity
    have hmul : (k : ℝ) * Δx ≤ r * y := by
      calc
        (k : ℝ) * Δx ≤ ((n + 1 : ℕ) : ℝ) * (r * (y / (n + 1 : ℕ))) := mul_le_mul_of_nonneg_right hk_le hΔx.le
        _ = r * y := by field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
    have ha_re : (-(w - ((k : ℝ) * Δx : ℂ))).re < 0 := by
      simp only [Complex.neg_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      linarith
    have hfun : (fun ξ : ℝ => Complex.exp (-w * (ξ : ℂ)) *
        Complex.exp ((k : ℂ) * ((ξ * Δx : ℝ) : ℂ))) =
        fun ξ : ℝ => Complex.exp ((-(w - ((k : ℝ) * Δx : ℂ))) * (ξ : ℂ)) := by
      funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun]
    exact integrableOn_exp_mul_complex_Ioi ha_re 0
  rw [centeredStep_iterate_integral r (volume.restrict (Set.Ioi 0)) _ (n + 1) hint_j (n + 1) 0 (by simp)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  rw [centeredStep_iterate_exp]
  congr 2
  have hsinh : Complex.exp ((ξ * Δx : ℝ) : ℂ) - Complex.exp (-((ξ * Δx : ℝ) : ℂ)) =
      2 * ((Real.sinh (ξ * Δx) : ℝ) : ℂ) := by
    rw [Real.sinh_eq]
    push_cast
    ring
  rw [hsinh]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrC]

lemma K_left_eq {y r : ℝ} (hy : 0 < y) (hr : 0 < r) (w : ℂ) (hw : w.re < -(r * y)) (n : ℕ) :
    K y r n w = -∫ ξ in Set.Ioi (0 : ℝ),
      Complex.exp (w * (ξ : ℂ)) *
      ((1 : ℂ) + ((((-1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1) := by
  unfold K march
  set Δx : ℝ := r * (y / (n + 1 : ℕ))
  have hrepr : ∀ j : ℤ, -(n + 1 : ℤ) ≤ j → j ≤ (n + 1 : ℤ) →
      (w - ((0 + (j : ℝ) * Δx : ℝ) : ℂ))⁻¹ =
      (-1 : ℂ) * ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (w * (ξ : ℂ)) *
        Complex.exp ((j : ℂ) * (-((ξ * Δx : ℝ) : ℂ))) := by
    intro j hl hu
    have hj_ge : -(r * y) ≤ (j : ℝ) * Δx := by
      have h1 : -((n + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hl
      have hΔx : 0 < Δx := by positivity
      calc
        -(r * y) = -((n + 1 : ℕ) : ℝ) * (r * (y / (n + 1 : ℕ))) := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
        _ ≤ (j : ℝ) * Δx := mul_le_mul_of_nonneg_right h1 hΔx.le
    have ha_re : (w - ((j : ℝ) * Δx : ℂ)).re < 0 := by
      simp only [Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      linarith
    have hint := integral_exp_mul_complex_Ioi ha_re 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint
    have hfun : (fun ξ : ℝ => Complex.exp (w * (ξ : ℂ)) *
        Complex.exp ((j : ℂ) * (-((ξ * Δx : ℝ) : ℂ)))) =
        fun ξ : ℝ => Complex.exp ((w - ((j : ℝ) * Δx : ℂ)) * (ξ : ℂ)) := by
      funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun, hint]
    simp only [zero_add, neg_one_mul, neg_div, neg_neg, one_div]
    push_cast
    rfl
  have hloc : ((centeredStep r)^[n + 1]) (fun j : ℤ => (w - ((0 + (j : ℝ) * Δx : ℝ) : ℂ))⁻¹) 0 =
      ((centeredStep r)^[n + 1]) (fun j : ℤ => (-1 : ℂ) * ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (w * (ξ : ℂ)) * Complex.exp ((j : ℂ) * (-((ξ * Δx : ℝ) : ℂ)))) 0 := by
    apply centeredStep_local
    intro j hl hu
    exact hrepr j (by omega) (by omega)
  rw [hloc, centeredStep_iterate_const_mul, neg_one_mul]
  congr 1
  have hint_j : ∀ k : ℤ, k.natAbs ≤ n + 1 →
      Integrable (fun ξ : ℝ => Complex.exp (w * (ξ : ℂ)) *
        Complex.exp ((k : ℂ) * (-((ξ * Δx : ℝ) : ℂ)))) (volume.restrict (Set.Ioi 0)) := by
    intro k hk
    have hk_ge : -((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      have : -(n + 1 : ℤ) ≤ k := by omega
      exact_mod_cast this
    have hΔx : 0 < Δx := by positivity
    have hmul : -(r * y) ≤ (k : ℝ) * Δx := by
      calc
        -(r * y) = -((n + 1 : ℕ) : ℝ) * (r * (y / (n + 1 : ℕ))) := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
        _ ≤ (k : ℝ) * Δx := mul_le_mul_of_nonneg_right hk_ge hΔx.le
    have ha_re : (w - ((k : ℝ) * Δx : ℂ)).re < 0 := by
      simp only [Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      linarith
    have hfun : (fun ξ : ℝ => Complex.exp (w * (ξ : ℂ)) *
        Complex.exp ((k : ℂ) * (-((ξ * Δx : ℝ) : ℂ)))) =
        fun ξ : ℝ => Complex.exp ((w - ((k : ℝ) * Δx : ℂ)) * (ξ : ℂ)) := by
      funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun]
    exact integrableOn_exp_mul_complex_Ioi ha_re 0
  rw [centeredStep_iterate_integral r (volume.restrict (Set.Ioi 0)) _ (n + 1) hint_j (n + 1) 0 (by simp)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  rw [centeredStep_iterate_exp]
  congr 2
  have hsinh : Complex.exp (-((ξ * Δx : ℝ) : ℂ)) - Complex.exp (-(-((ξ * Δx : ℝ) : ℂ))) =
      -(2 * ((Real.sinh (ξ * Δx) : ℝ) : ℂ)) := by
    rw [Real.sinh_eq]
    push_cast
    ring
  rw [hsinh]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrC]

lemma K_bottom_tendsto_and_bound {y r δ : ℝ} (hy : 0 < y) (hr : 0 < r) (hδ : y < δ)
    (w : ℂ) (hw : w.im = -δ) :
    Tendsto (fun n => K y r n w) atTop (nhds ((w - (y : ℂ) * I)⁻¹)) ∧
    ∀ n : ℕ, ‖K y r n w‖ ≤ (δ - y)⁻¹ := by
  have hδ_neg : w.im < 0 := by linarith
  have hdom : ∀ (n : ℕ) (ξ : ℝ), 0 < ξ →
      ‖Complex.exp (-I * w * (ξ : ℂ)) *
        ((1 : ℂ) + (((-1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1)‖ ≤
      Real.exp (-(δ - y) * ξ) := by
    intro n ξ hξ
    rw [norm_mul, Complex.norm_exp, norm_pow]
    have hre : (-I * w * (ξ : ℂ)).re = -δ * ξ := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]
    rw [hre]
    have hθ_nn : 0 ≤ ξ * (r * (y / (n + 1 : ℕ))) := by positivity
    have hfac := norm_sin_factor_le_exp hr hθ_nn (-1) (by norm_num)
    have hpow : ‖(1 : ℂ) + (((-1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)‖ ^ (n + 1) ≤
        Real.exp (y * ξ) := by
      calc
        _ ≤ (Real.exp (ξ * (r * (y / (n + 1 : ℕ))) / r)) ^ (n + 1) :=
              pow_le_pow_left₀ (norm_nonneg _) hfac (n + 1)
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (ξ * (r * (y / (n + 1 : ℕ))) / r)) :=
              (Real.exp_nat_mul _ _).symm
        _ = Real.exp (y * ξ) := by
              congr 1; field_simp [hr.ne', Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
    calc
      Real.exp (-δ * ξ) * ‖_‖ ^ (n + 1) ≤ Real.exp (-δ * ξ) * Real.exp (y * ξ) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-(δ - y) * ξ) := by rw [← Real.exp_add]; congr 1; ring
  have hint_dom : Integrable (fun ξ : ℝ => Real.exp (-(δ - y) * ξ)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  constructor
  · have hlim_int : Tendsto (fun n : ℕ => ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (-I * w * (ξ : ℂ)) *
        ((1 : ℂ) + (((-1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1))
        atTop (nhds (∫ ξ in Set.Ioi (0 : ℝ),
          Complex.exp (-I * w * (ξ : ℂ)) * Complex.exp ((((-1 : ℝ) * ξ * y : ℝ) : ℂ)))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ξ => Real.exp (-(δ - y) * ξ)) ?_ hint_dom ?_ ?_
      · intro n; exact (Continuous.aestronglyMeasurable (by fun_prop))
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
        exact hdom n ξ hξ
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
        exact (tendsto_sin_pow_exp r y ξ (-1) hr).const_mul _
    have hval : I * ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (-I * w * (ξ : ℂ)) * Complex.exp ((((-1 : ℝ) * ξ * y : ℝ) : ℂ)) =
        (w - (y : ℂ) * I)⁻¹ := by
      have ha_re : (-I * (w - (y : ℂ) * I)).re < 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]; linarith
      have hfun : (fun ξ : ℝ => Complex.exp (-I * w * (ξ : ℂ)) *
          Complex.exp ((((-1 : ℝ) * ξ * y : ℝ) : ℂ))) =
          fun ξ : ℝ => Complex.exp ((-I * (w - (y : ℂ) * I)) * (ξ : ℂ)) := by
        funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hfun, integral_exp_mul_complex_Ioi ha_re 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have hw_ne : w - (y : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp [hw] at this; linarith
      field_simp [hw_ne, Complex.I_ne_zero]
    have heq : (fun n => K y r n w) = fun n => I * ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (-I * w * (ξ : ℂ)) *
        ((1 : ℂ) + (((-1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1) := by
      funext n; exact K_bottom_eq hr w hδ_neg n
    rw [heq, ← hval]
    exact hlim_int.const_mul I
  · intro n
    rw [K_bottom_eq hr w hδ_neg n, norm_mul, Complex.norm_I, one_mul]
    calc
      ‖∫ ξ in Set.Ioi (0 : ℝ), _‖ ≤ ∫ ξ in Set.Ioi (0 : ℝ), ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-(δ - y) * ξ) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun ξ hξ => hdom n ξ hξ
        exact hint_dom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ; simpa [norm_norm] using hdom n ξ hξ)
      _ = (δ - y)⁻¹ := by
        rw [integral_exp_mul_Ioi (by linarith : -(δ - y) < 0) 0]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

lemma K_top_tendsto_and_bound {y r δ : ℝ} (hy : 0 < y) (hr : 0 < r) (hδ : y < δ)
    (w : ℂ) (hw : w.im = δ) :
    Tendsto (fun n => K y r n w) atTop (nhds ((w - (y : ℂ) * I)⁻¹)) ∧
    ∀ n : ℕ, ‖K y r n w‖ ≤ (δ - y)⁻¹ := by
  have hδ_pos : 0 < w.im := by linarith
  have hdom : ∀ (n : ℕ) (ξ : ℝ), 0 < ξ →
      ‖Complex.exp (I * w * (ξ : ℂ)) *
        ((1 : ℂ) + (((1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1)‖ ≤
      Real.exp (-(δ - y) * ξ) := by
    intro n ξ hξ
    rw [norm_mul, Complex.norm_exp, norm_pow]
    have hre : (I * w * (ξ : ℂ)).re = -δ * ξ := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]
    rw [hre]
    have hθ_nn : 0 ≤ ξ * (r * (y / (n + 1 : ℕ))) := by positivity
    have hfac := norm_sin_factor_le_exp hr hθ_nn 1 (by norm_num)
    have hpow : ‖(1 : ℂ) + (((1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)‖ ^ (n + 1) ≤
        Real.exp (y * ξ) := by
      calc
        _ ≤ (Real.exp (ξ * (r * (y / (n + 1 : ℕ))) / r)) ^ (n + 1) :=
              pow_le_pow_left₀ (norm_nonneg _) hfac (n + 1)
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (ξ * (r * (y / (n + 1 : ℕ))) / r)) :=
              (Real.exp_nat_mul _ _).symm
        _ = Real.exp (y * ξ) := by
              congr 1; field_simp [hr.ne', Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
    calc
      Real.exp (-δ * ξ) * ‖_‖ ^ (n + 1) ≤ Real.exp (-δ * ξ) * Real.exp (y * ξ) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-(δ - y) * ξ) := by rw [← Real.exp_add]; congr 1; ring
  have hint_dom : Integrable (fun ξ : ℝ => Real.exp (-(δ - y) * ξ)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  constructor
  · have hlim_int : Tendsto (fun n : ℕ => ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (I * w * (ξ : ℂ)) *
        ((1 : ℂ) + (((1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1))
        atTop (nhds (∫ ξ in Set.Ioi (0 : ℝ),
          Complex.exp (I * w * (ξ : ℂ)) * Complex.exp ((((1 : ℝ) * ξ * y : ℝ) : ℂ)))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ξ => Real.exp (-(δ - y) * ξ)) ?_ hint_dom ?_ ?_
      · intro n; exact (Continuous.aestronglyMeasurable (by fun_prop))
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
        exact hdom n ξ hξ
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
        exact (tendsto_sin_pow_exp r y ξ 1 hr).const_mul _
    have hval : -I * ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (I * w * (ξ : ℂ)) * Complex.exp ((((1 : ℝ) * ξ * y : ℝ) : ℂ)) =
        (w - (y : ℂ) * I)⁻¹ := by
      have ha_re : (I * (w - (y : ℂ) * I)).re < 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]; linarith
      have hfun : (fun ξ : ℝ => Complex.exp (I * w * (ξ : ℂ)) *
          Complex.exp ((((1 : ℝ) * ξ * y : ℝ) : ℂ))) =
          fun ξ : ℝ => Complex.exp ((I * (w - (y : ℂ) * I)) * (ξ : ℂ)) := by
        funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hfun, integral_exp_mul_complex_Ioi ha_re 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have hw_ne : w - (y : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp [hw] at this; linarith
      field_simp [hw_ne, Complex.I_ne_zero]
    have heq : (fun n => K y r n w) = fun n => -I * ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (I * w * (ξ : ℂ)) *
        ((1 : ℂ) + (((1 : ℝ) / r * Real.sin (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ)) ^ (n + 1) := by
      funext n; exact K_top_eq hr w hδ_pos n
    rw [heq, ← hval]
    exact hlim_int.const_mul (-I)
  · intro n
    rw [K_top_eq hr w hδ_pos n, norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc
      ‖∫ ξ in Set.Ioi (0 : ℝ), _‖ ≤ ∫ ξ in Set.Ioi (0 : ℝ), ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-(δ - y) * ξ) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun ξ hξ => hdom n ξ hξ
        exact hint_dom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ; simpa [norm_norm] using hdom n ξ hξ)
      _ = (δ - y)⁻¹ := by
        rw [integral_exp_mul_Ioi (by linarith : -(δ - y) < 0) 0]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

lemma K_right_tendsto_and_bound {y r a η : ℝ} (hy : 0 < y) (hr : 0 < r) (hη : 0 < η)
    (ha1 : r * y ≤ a - η) (ha2 : y / 2 ≤ a - η) (w : ℂ) (hw : w.re = a) :
    Tendsto (fun n => K y r n w) atTop (nhds ((w - (y : ℂ) * I)⁻¹)) ∧
    ∀ n : ℕ, ‖K y r n w‖ ≤ η⁻¹ := by
  have hw_gt : r * y < w.re := by linarith
  set c : ℝ := (a - η) / (r * y)
  have hc : 1 ≤ c := (one_le_div (by positivity)).mpr ha1
  have hcr : 1 ≤ 2 * c * r := by
    have : 2 * c * r = 2 * (a - η) / y := by unfold c; field_simp [hr.ne', hy.ne']
    rw [this, one_le_div hy]; linarith
  have hdom : ∀ (n : ℕ) (ξ : ℝ), 0 < ξ →
      ‖Complex.exp (-w * (ξ : ℂ)) *
        ((1 : ℂ) + ((((1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1)‖ ≤
      Real.exp (-η * ξ) := by
    intro n ξ hξ
    rw [norm_mul, Complex.norm_exp, norm_pow]
    have hre : (-w * (ξ : ℂ)).re = -a * ξ := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]
    rw [hre]
    have hθ_nn : 0 ≤ ξ * (r * (y / (n + 1 : ℕ))) := by positivity
    have hfac := norm_sinh_factor_le_exp hr hc hcr hθ_nn 1 (by norm_num)
    have hpow : ‖(1 : ℂ) + ((((1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)‖ ^ (n + 1) ≤
        Real.exp ((a - η) * ξ) := by
      calc
        _ ≤ (Real.exp (c * (ξ * (r * (y / (n + 1 : ℕ)))))) ^ (n + 1) :=
              pow_le_pow_left₀ (norm_nonneg _) hfac (n + 1)
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (c * (ξ * (r * (y / (n + 1 : ℕ)))))) :=
              (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((a - η) * ξ) := by
              congr 1; unfold c; field_simp [hr.ne', hy.ne', Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
    calc
      Real.exp (-a * ξ) * ‖_‖ ^ (n + 1) ≤ Real.exp (-a * ξ) * Real.exp ((a - η) * ξ) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-η * ξ) := by rw [← Real.exp_add]; congr 1; ring
  have hint_dom : Integrable (fun ξ : ℝ => Real.exp (-η * ξ)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  constructor
  · have hlim_int : Tendsto (fun n : ℕ => ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (-w * (ξ : ℂ)) *
        ((1 : ℂ) + ((((1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1))
        atTop (nhds (∫ ξ in Set.Ioi (0 : ℝ),
          Complex.exp (-w * (ξ : ℂ)) * Complex.exp ((((1 : ℝ) * ξ * y : ℝ) : ℂ) * I))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ξ => Real.exp (-η * ξ)) ?_ hint_dom ?_ ?_
      · intro n; exact (Continuous.aestronglyMeasurable (by fun_prop))
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
        exact hdom n ξ hξ
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
        exact (tendsto_sinh_pow_exp r y ξ 1 hr).const_mul _
    have hval : ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (-w * (ξ : ℂ)) * Complex.exp ((((1 : ℝ) * ξ * y : ℝ) : ℂ) * I) =
        (w - (y : ℂ) * I)⁻¹ := by
      have ha_re : (-(w - (y : ℂ) * I)).re < 0 := by
        simp [hw]; linarith [mul_pos hr hy]
      have hfun : (fun ξ : ℝ => Complex.exp (-w * (ξ : ℂ)) *
          Complex.exp ((((1 : ℝ) * ξ * y : ℝ) : ℂ) * I)) =
          fun ξ : ℝ => Complex.exp ((-(w - (y : ℂ) * I)) * (ξ : ℂ)) := by
        funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfun, integral_exp_mul_complex_Ioi ha_re 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
    have heq : (fun n => K y r n w) = fun n => ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (-w * (ξ : ℂ)) *
        ((1 : ℂ) + ((((1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1) := by
      funext n; exact K_right_eq hy hr w hw_gt n
    rw [heq, ← hval]
    exact hlim_int
  · intro n
    rw [K_right_eq hy hr w hw_gt n]
    calc
      ‖∫ ξ in Set.Ioi (0 : ℝ), _‖ ≤ ∫ ξ in Set.Ioi (0 : ℝ), ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-η * ξ) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun ξ hξ => hdom n ξ hξ
        exact hint_dom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ; simpa [norm_norm] using hdom n ξ hξ)
      _ = η⁻¹ := by
        rw [integral_exp_mul_Ioi (by linarith : -η < 0) 0]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

lemma K_left_tendsto_and_bound {y r a η : ℝ} (hy : 0 < y) (hr : 0 < r) (hη : 0 < η)
    (ha1 : r * y ≤ a - η) (ha2 : y / 2 ≤ a - η) (w : ℂ) (hw : w.re = -a) :
    Tendsto (fun n => K y r n w) atTop (nhds ((w - (y : ℂ) * I)⁻¹)) ∧
    ∀ n : ℕ, ‖K y r n w‖ ≤ η⁻¹ := by
  have hw_lt : w.re < -(r * y) := by linarith
  set c : ℝ := (a - η) / (r * y)
  have hc : 1 ≤ c := (one_le_div (by positivity)).mpr ha1
  have hcr : 1 ≤ 2 * c * r := by
    have : 2 * c * r = 2 * (a - η) / y := by unfold c; field_simp [hr.ne', hy.ne']
    rw [this, one_le_div hy]; linarith
  have hdom : ∀ (n : ℕ) (ξ : ℝ), 0 < ξ →
      ‖Complex.exp (w * (ξ : ℂ)) *
        ((1 : ℂ) + ((((-1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1)‖ ≤
      Real.exp (-η * ξ) := by
    intro n ξ hξ
    rw [norm_mul, Complex.norm_exp, norm_pow]
    have hre : (w * (ξ : ℂ)).re = -a * ξ := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw]
    rw [hre]
    have hθ_nn : 0 ≤ ξ * (r * (y / (n + 1 : ℕ))) := by positivity
    have hfac := norm_sinh_factor_le_exp hr hc hcr hθ_nn (-1) (by norm_num)
    have hpow : ‖(1 : ℂ) + ((((-1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)‖ ^ (n + 1) ≤
        Real.exp ((a - η) * ξ) := by
      calc
        _ ≤ (Real.exp (c * (ξ * (r * (y / (n + 1 : ℕ)))))) ^ (n + 1) :=
              pow_le_pow_left₀ (norm_nonneg _) hfac (n + 1)
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (c * (ξ * (r * (y / (n + 1 : ℕ)))))) :=
              (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((a - η) * ξ) := by
              congr 1; unfold c; field_simp [hr.ne', hy.ne', Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
    calc
      Real.exp (-a * ξ) * ‖_‖ ^ (n + 1) ≤ Real.exp (-a * ξ) * Real.exp ((a - η) * ξ) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-η * ξ) := by rw [← Real.exp_add]; congr 1; ring
  have hint_dom : Integrable (fun ξ : ℝ => Real.exp (-η * ξ)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  constructor
  · have hlim_int : Tendsto (fun n : ℕ => ∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (w * (ξ : ℂ)) *
        ((1 : ℂ) + ((((-1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1))
        atTop (nhds (∫ ξ in Set.Ioi (0 : ℝ),
          Complex.exp (w * (ξ : ℂ)) * Complex.exp ((((-1 : ℝ) * ξ * y : ℝ) : ℂ) * I))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ξ => Real.exp (-η * ξ)) ?_ hint_dom ?_ ?_
      · intro n; exact (Continuous.aestronglyMeasurable (by fun_prop))
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
        exact hdom n ξ hξ
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
        exact (tendsto_sinh_pow_exp r y ξ (-1) hr).const_mul _
    have hval : -∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (w * (ξ : ℂ)) * Complex.exp ((((-1 : ℝ) * ξ * y : ℝ) : ℂ) * I) =
        (w - (y : ℂ) * I)⁻¹ := by
      have ha_re : (w - (y : ℂ) * I).re < 0 := by
        simp [hw]; linarith [mul_pos hr hy]
      have hfun : (fun ξ : ℝ => Complex.exp (w * (ξ : ℂ)) *
          Complex.exp ((((-1 : ℝ) * ξ * y : ℝ) : ℂ) * I)) =
          fun ξ : ℝ => Complex.exp ((w - (y : ℂ) * I) * (ξ : ℂ)) := by
        funext ξ; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfun, integral_exp_mul_complex_Ioi ha_re 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, neg_neg, one_div]
    have heq : (fun n => K y r n w) = fun n => -∫ ξ in Set.Ioi (0 : ℝ),
        Complex.exp (w * (ξ : ℂ)) *
        ((1 : ℂ) + ((((-1 : ℝ) / r * Real.sinh (ξ * (r * (y / (n + 1 : ℕ)))) : ℝ) : ℂ) * I)) ^ (n + 1) := by
      funext n; exact K_left_eq hy hr w hw_lt n
    rw [heq, ← hval]
    exact hlim_int.neg
  · intro n
    rw [K_left_eq hy hr w hw_lt n, norm_neg]
    calc
      ‖∫ ξ in Set.Ioi (0 : ℝ), _‖ ≤ ∫ ξ in Set.Ioi (0 : ℝ), ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-η * ξ) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun ξ hξ => hdom n ξ hξ
        exact hint_dom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ; simpa [norm_norm] using hdom n ξ hξ)
      _ = η⁻¹ := by
        rw [integral_exp_mul_Ioi (by linarith : -η < 0) 0]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

-- Putting Part 2 together

lemma K_continuousOn_edge (y r : ℝ) (n : ℕ) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hne : ∀ (s : ℝ) (k : ℤ), k.natAbs ≤ n + 1 →
      γ s - ((0 + (k : ℝ) * (r * (y / (n + 1 : ℕ))) : ℝ) : ℂ) ≠ 0) :
    Continuous (fun s : ℝ => K y r n (γ s)) := by
  unfold K march
  suffices h : ∀ (m : ℕ) (j : ℤ), j.natAbs + m ≤ n + 1 →
      Continuous (fun s : ℝ => ((centeredStep r)^[m])
        (fun k => (γ s - ((0 + (k : ℝ) * (r * (y / (n + 1 : ℕ))) : ℝ) : ℂ))⁻¹) j) by
    exact h (n + 1) 0 (by simp)
  intro m
  induction m with
  | zero =>
    intro j hj
    exact Continuous.inv₀ (hγ.sub continuous_const) fun s => hne s j (by omega)
  | succ m ih =>
    intro j hj
    simp only [Function.iterate_succ_apply', centeredStep]
    exact (ih j (by omega)).add (continuous_const.mul ((ih (j + 1) (by omega)).sub (ih (j - 1) (by omega))))

lemma march_pos_conv_edges {a δ y r η : ℝ} (ha_pos : 0 < a) (_hδ_pos : 0 < δ)
    (hy_pos : 0 < y) (hr : 0 < r) (hδ_gt : y < δ) (hη_pos : 0 < η)
    (ha1 : r * y ≤ a - η) (ha2 : y / 2 ≤ a - η)
    {G : ℂ → ℂ} (hG_cont_rect : ContinuousOn G (Set.Icc (-a) a ×ℂ Set.Icc (-δ) δ)) :
    Tendsto (fun n => rectIntegral a δ (fun w => G w * K y r n w))
      atTop (nhds (rectIntegral a δ (fun w => G w * (w - (y : ℂ) * I)⁻¹))) := by
  have hlim_bot : Tendsto (fun n => ∫ u in (-a)..a, G ((u : ℂ) + (-δ : ℝ) * I) * K y r n ((u : ℂ) + (-δ : ℝ) * I))
      atTop (nhds (∫ u in (-a)..a, G ((u : ℂ) + (-δ : ℝ) * I) * (((u : ℂ) + (-δ : ℝ) * I) - (y : ℂ) * I)⁻¹)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun u => ‖G ((u : ℂ) + (-δ : ℝ) * I)‖ * (δ - y)⁻¹) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun n => ?_
      have hK_cont : Continuous (fun u : ℝ => K y r n ((u : ℂ) + (-δ : ℝ) * I)) :=
        K_continuousOn_edge y r n _ (by fun_prop) fun u k _ h => by
          have him := congrArg Complex.im h
          simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
            add_zero, sub_zero, Complex.zero_im] at him
          linarith
      have hG_c : ContinuousOn (fun u : ℝ => G ((u : ℂ) + (-δ : ℝ) * I)) (Set.uIcc (-a) a) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact hG_cont_rect.comp (by fun_prop) fun u hu => mem_rect_horiz hu ⟨by linarith, by linarith⟩
      exact ((hG_c.mul hK_cont.continuousOn).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun u _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((K_bottom_tendsto_and_bound hy_pos hr hδ_gt _ (by simp)).2 n) (norm_nonneg _)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      exact ((hG_cont_rect.comp (by fun_prop) fun u hu => mem_rect_horiz hu ⟨by linarith, by linarith⟩).norm).mul continuousOn_const
    · refine Filter.Eventually.of_forall fun u _ => ?_
      exact ((K_bottom_tendsto_and_bound hy_pos hr hδ_gt _ (by simp)).1).const_mul _
  have hlim_top : Tendsto (fun n => ∫ u in (-a)..a, G ((u : ℂ) + (δ : ℝ) * I) * K y r n ((u : ℂ) + (δ : ℝ) * I))
      atTop (nhds (∫ u in (-a)..a, G ((u : ℂ) + (δ : ℝ) * I) * (((u : ℂ) + (δ : ℝ) * I) - (y : ℂ) * I)⁻¹)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun u => ‖G ((u : ℂ) + (δ : ℝ) * I)‖ * (δ - y)⁻¹) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun n => ?_
      have hK_cont : Continuous (fun u : ℝ => K y r n ((u : ℂ) + (δ : ℝ) * I)) :=
        K_continuousOn_edge y r n _ (by fun_prop) fun u k _ h => by
          have him := congrArg Complex.im h
          simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
            add_zero, sub_zero, Complex.zero_im] at him
          linarith
      have hG_c : ContinuousOn (fun u : ℝ => G ((u : ℂ) + (δ : ℝ) * I)) (Set.uIcc (-a) a) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact hG_cont_rect.comp (by fun_prop) fun u hu => mem_rect_horiz hu ⟨by linarith, by linarith⟩
      exact ((hG_c.mul hK_cont.continuousOn).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun u _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((K_top_tendsto_and_bound hy_pos hr hδ_gt _ (by simp)).2 n) (norm_nonneg _)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      exact ((hG_cont_rect.comp (by fun_prop) fun u hu => mem_rect_horiz hu ⟨by linarith, by linarith⟩).norm).mul continuousOn_const
    · refine Filter.Eventually.of_forall fun u _ => ?_
      exact ((K_top_tendsto_and_bound hy_pos hr hδ_gt _ (by simp)).1).const_mul _
  have hlim_right : Tendsto (fun n => ∫ v in (-δ)..δ, G ((a : ℂ) + (v : ℝ) * I) * K y r n ((a : ℂ) + (v : ℝ) * I))
      atTop (nhds (∫ v in (-δ)..δ, G ((a : ℂ) + (v : ℝ) * I) * (((a : ℂ) + (v : ℝ) * I) - (y : ℂ) * I)⁻¹)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun v => ‖G ((a : ℂ) + (v : ℝ) * I)‖ * η⁻¹) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun n => ?_
      have hK_cont : Continuous (fun v : ℝ => K y r n ((a : ℂ) + (v : ℝ) * I)) :=
        K_continuousOn_edge y r n _ (by fun_prop) fun v k hk h => by
          have hre := congrArg Complex.re h
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
            zero_add, Complex.zero_re] at hre
          have hΔx : 0 < r * (y / (n + 1 : ℕ)) := by positivity
          have hk' : (k : ℝ) * (r * (y / (n + 1 : ℕ))) ≤ r * y := by
            have h1 : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
              have : k ≤ ((n + 1 : ℕ) : ℤ) := by omega
              exact_mod_cast this
            calc (k : ℝ) * (r * (y / (n + 1 : ℕ))) ≤ ((n + 1 : ℕ) : ℝ) * (r * (y / (n + 1 : ℕ))) :=
                  mul_le_mul_of_nonneg_right h1 hΔx.le
              _ = r * y := by field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
          linarith
      have hG_c : ContinuousOn (fun v : ℝ => G ((a : ℂ) + (v : ℝ) * I)) (Set.uIcc (-δ) δ) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact hG_cont_rect.comp (by fun_prop) fun v hv => mem_rect_vert ⟨by linarith, by linarith⟩ hv
      exact ((hG_c.mul hK_cont.continuousOn).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun v _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((K_right_tendsto_and_bound hy_pos hr hη_pos ha1 ha2 _ (by simp)).2 n) (norm_nonneg _)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      exact ((hG_cont_rect.comp (by fun_prop) fun v hv => mem_rect_vert ⟨by linarith, by linarith⟩ hv).norm).mul continuousOn_const
    · refine Filter.Eventually.of_forall fun v _ => ?_
      exact ((K_right_tendsto_and_bound hy_pos hr hη_pos ha1 ha2 _ (by simp)).1).const_mul _
  have hlim_left : Tendsto (fun n => ∫ v in (-δ)..δ, G ((-a : ℂ) + (v : ℝ) * I) * K y r n ((-a : ℂ) + (v : ℝ) * I))
      atTop (nhds (∫ v in (-δ)..δ, G ((-a : ℂ) + (v : ℝ) * I) * (((-a : ℂ) + (v : ℝ) * I) - (y : ℂ) * I)⁻¹)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun v => ‖G ((-a : ℂ) + (v : ℝ) * I)‖ * η⁻¹) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun n => ?_
      have hK_cont : Continuous (fun v : ℝ => K y r n ((-a : ℂ) + (v : ℝ) * I)) :=
        K_continuousOn_edge y r n _ (by fun_prop) fun v k hk h => by
          have hre := congrArg Complex.re h
          simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
            zero_add, Complex.zero_re] at hre
          have hΔx : 0 < r * (y / (n + 1 : ℕ)) := by positivity
          have hk' : -(r * y) ≤ (k : ℝ) * (r * (y / (n + 1 : ℕ))) := by
            have h1 : -((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
              have : -((n + 1 : ℕ) : ℤ) ≤ k := by omega
              exact_mod_cast this
            calc -(r * y) = -((n + 1 : ℕ) : ℝ) * (r * (y / (n + 1 : ℕ))) := by
                  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
              _ ≤ (k : ℝ) * (r * (y / (n + 1 : ℕ))) := mul_le_mul_of_nonneg_right h1 hΔx.le
          linarith
      have hG_c : ContinuousOn (fun v : ℝ => G ((-a : ℂ) + (v : ℝ) * I)) (Set.uIcc (-δ) δ) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact hG_cont_rect.comp (by fun_prop) fun v hv => by
          refine ⟨?_, ?_⟩ <;> simp [hv.1, hv.2, ha_pos.le]
      exact ((hG_c.mul hK_cont.continuousOn).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun v _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((K_left_tendsto_and_bound hy_pos hr hη_pos ha1 ha2 _ (by simp)).2 n) (norm_nonneg _)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      exact ((hG_cont_rect.comp (by fun_prop) fun v hv => by
          refine ⟨?_, ?_⟩ <;> simp [hv.1, hv.2, ha_pos.le]).norm).mul continuousOn_const
    · refine Filter.Eventually.of_forall fun v _ => ?_
      exact ((K_left_tendsto_and_bound hy_pos hr hη_pos ha1 ha2 _ (by simp)).1).const_mul _
  unfold rectIntegral
  exact (((hlim_bot.sub hlim_top).add (hlim_right.const_mul I)).sub (hlim_left.const_mul I))

lemma march_pos_conv {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected)
    {ε : ℝ} (_hε : 0 < ε) {f : ℝ → ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | z.re ∈ J ∧ |z.im| < ε})
    (hFf : ∀ t ∈ J, F (t : ℂ) = f t)
    {x y : ℝ} (_hx : x ∈ J) (hy_pos : 0 < y) (hy_lt : y < ε)
    (hcone : Set.Icc (x - y / 2) (x + y / 2) ⊆ J)
    {r : ℝ} (hr : 0 < r) (hwin : Set.Icc (x - r * y) (x + r * y) ⊆ J) :
    Tendsto (march f x y r) atTop (nhds (F ((x : ℂ) + (y : ℂ) * I))) := by
  set M : ℝ := max (r * y) (y / 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hM_sub : Set.Icc (x - M) (x + M) ⊆ J := by
    rcases le_total (r * y) (y / 2) with hle | hle
    · rw [show M = y / 2 from max_eq_right hle]; exact hcone
    · rw [show M = r * y from max_eq_left hle]; exact hwin
  have hleft_mem : x - M ∈ J := hM_sub ⟨le_rfl, by linarith⟩
  have hright_mem : x + M ∈ J := hM_sub ⟨by linarith, le_rfl⟩
  obtain ⟨η1, hη1_pos, hη1⟩ := Metric.isOpen_iff.mp hJ_open (x - M) hleft_mem
  obtain ⟨η2, hη2_pos, hη2⟩ := Metric.isOpen_iff.mp hJ_open (x + M) hright_mem
  set η : ℝ := min η1 η2 / 2
  have hη_pos : 0 < η := by positivity
  set a : ℝ := M + η
  have ha_pos : 0 < a := by linarith
  have ha_sub : Set.Icc (x - a) (x + a) ⊆ J := by
    have hmin_pos : 0 < min η1 η2 := lt_min hη1_pos hη2_pos
    have hl : x - a ∈ J := hη1 (by rw [Metric.mem_ball, Real.dist_eq]; simp only [a, η]; rw [abs_lt]; constructor <;> linarith [min_le_left η1 η2])
    have hr' : x + a ∈ J := hη2 (by rw [Metric.mem_ball, Real.dist_eq]; simp only [a, η]; rw [abs_lt]; constructor <;> linarith [min_le_right η1 η2])
    exact hJ_ord.out hl hr'
  set δ : ℝ := (y + ε) / 2
  have hδ_gt : y < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < ε := by dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := by linarith
  -- Shift by x: G(z) = F(x + z)
  let G : ℂ → ℂ := fun z => F ((x : ℂ) + z)
  let U : Set ℂ := {z : ℂ | x + z.re ∈ J ∧ |z.im| < ε}
  have hU_open : IsOpen U :=
    (hJ_open.preimage (continuous_const.add Complex.continuous_re)).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hG_diff : DifferentiableOn ℂ G U := by
    refine hF.comp (differentiableOn_const _ |>.add differentiableOn_id) ?_
    intro z hz
    simpa [U] using hz
  have hrect_sub : Set.Icc (-a) a ×ℂ Set.Icc (-δ) δ ⊆ U := by
    intro z hz
    refine ⟨ha_sub ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_⟩
    rw [abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  -- Express march f x y r n as (2*pi*I)⁻¹ * rectIntegral a δ (G w * K y r n w)
  have hmarch_eq : ∀ n : ℕ, march f x y r n =
      (2 * Real.pi * I)⁻¹ * rectIntegral a δ (fun w => G w * K y r n w) := by
    intro n
    set Δx : ℝ := r * (y / (n + 1 : ℕ))
    have hΔx_pos : 0 < Δx := by positivity
    have hrow : ∀ j : ℤ, -(n + 1 : ℤ) ≤ j → j ≤ (n + 1 : ℤ) →
        f (x + (j : ℝ) * Δx) =
        (2 * Real.pi * I)⁻¹ * rectIntegral a δ (fun w => G w * (w - ((0 + (j : ℝ) * Δx : ℝ) : ℂ))⁻¹) := by
      intro j hl hu
      have hj_abs : |(j : ℝ) * Δx| ≤ r * y := by
        rw [abs_mul, abs_of_pos hΔx_pos]
        have hj' : |(j : ℝ)| ≤ (n + 1 : ℕ) := by
          rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
        calc
          |(j : ℝ)| * Δx ≤ ((n + 1 : ℕ) : ℝ) * (r * (y / (n + 1 : ℕ))) :=
            mul_le_mul_of_nonneg_right hj' hΔx_pos.le
          _ = r * y := by field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
      have hmemI : x + (j : ℝ) * Δx ∈ J := by
        rw [abs_le] at hj_abs
        exact hwin ⟨by linarith, by linarith⟩
      rw [← hFf _ hmemI]
      have hG_eq : F ((x + (j : ℝ) * Δx : ℝ) : ℂ) = G (((j : ℝ) * Δx : ℝ) : ℂ) := by
        unfold G; congr 1; push_cast; ring
      rw [hG_eq]
      have hre1 : -a < (((j : ℝ) * Δx : ℝ) : ℂ).re := by
        rw [Complex.ofReal_re]; rw [abs_le] at hj_abs; linarith [le_max_left (r * y) (y / 2)]
      have hre2 : (((j : ℝ) * Δx : ℝ) : ℂ).re < a := by
        rw [Complex.ofReal_re]; rw [abs_le] at hj_abs; linarith [le_max_left (r * y) (y / 2)]
      have him1 : -δ < (((j : ℝ) * Δx : ℝ) : ℂ).im := by rw [Complex.ofReal_im]; linarith
      have him2 : (((j : ℝ) * Δx : ℝ) : ℂ).im < δ := by rw [Complex.ofReal_im]; linarith
      have hC := rectIntegral_cauchy_formula ha_pos hδ_pos hU_open hG_diff hrect_sub hre1 hre2 him1 him2
      simp only [zero_add]
      rw [hC, inv_mul_cancel_left₀ h2pi_ne]
    unfold march
    have hloc : ((centeredStep r)^[n + 1]) (fun j : ℤ => f (x + (j : ℝ) * Δx)) 0 =
        ((centeredStep r)^[n + 1]) (fun j : ℤ =>
          (2 * Real.pi * I)⁻¹ * rectIntegral a δ (fun w => G w * (w - ((0 + (j : ℝ) * Δx : ℝ) : ℂ))⁻¹)) 0 := by
      apply centeredStep_local
      intro j hl hu
      exact hrow j (by omega) (by omega)
    rw [hloc, centeredStep_iterate_const_mul]
    congr 1
    -- Split rectIntegral into 4 edges and commute centeredStep inside each
    have hG_cont_rect : ContinuousOn G (Set.Icc (-a) a ×ℂ Set.Icc (-δ) δ) :=
      hG_diff.continuousOn.mono hrect_sub
    have hne_bot : ∀ (u : ℝ) (k : ℤ), k.natAbs ≤ n + 1 →
        ((u : ℂ) + (-δ : ℝ) * I) - ((0 + (k : ℝ) * Δx : ℝ) : ℂ) ≠ 0 := fun u k _ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hne_top : ∀ (u : ℝ) (k : ℤ), k.natAbs ≤ n + 1 →
        ((u : ℂ) + (δ : ℝ) * I) - ((0 + (k : ℝ) * Δx : ℝ) : ℂ) ≠ 0 := fun u k _ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hne_right : ∀ (v : ℝ) (k : ℤ), k.natAbs ≤ n + 1 →
        ((a : ℂ) + (v : ℝ) * I) - ((0 + (k : ℝ) * Δx : ℝ) : ℂ) ≠ 0 := fun v k hk h => by
      have hre := congrArg Complex.re h
      simp at hre
      have hk' : (k : ℝ) * Δx ≤ r * y := by
        have h1 : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          have : k ≤ ((n + 1 : ℕ) : ℤ) := by omega
          exact_mod_cast this
        calc (k : ℝ) * Δx ≤ ((n + 1 : ℕ) : ℝ) * (r * (y / (n + 1 : ℕ))) :=
              mul_le_mul_of_nonneg_right h1 hΔx_pos.le
          _ = r * y := by field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
      linarith [le_max_left (r * y) (y / 2)]
    have hne_left : ∀ (v : ℝ) (k : ℤ), k.natAbs ≤ n + 1 →
        ((-a : ℂ) + (v : ℝ) * I) - ((0 + (k : ℝ) * Δx : ℝ) : ℂ) ≠ 0 := fun v k hk h => by
      have hre := congrArg Complex.re h
      simp at hre
      have hk' : -(r * y) ≤ (k : ℝ) * Δx := by
        have h1 : -((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          have : -((n + 1 : ℕ) : ℤ) ≤ k := by omega
          exact_mod_cast this
        calc -(r * y) = -((n + 1 : ℕ) : ℝ) * (r * (y / (n + 1 : ℕ))) := by
              field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
          _ ≤ (k : ℝ) * Δx := mul_le_mul_of_nonneg_right h1 hΔx_pos.le
      linarith [le_max_left (r * y) (y / 2)]
    unfold rectIntegral
    rw [centeredStep_iterate_sub, centeredStep_iterate_add, centeredStep_iterate_sub,
      centeredStep_iterate_const_mul, centeredStep_iterate_const_mul]
    rw [centeredStep_iterate_intervalIntegral r (-a) a _ (n + 1) (fun k hk => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact (hG_cont_rect.comp (by fun_prop) fun u hu => mem_rect_horiz hu ⟨by linarith, by linarith⟩).mul
          (ContinuousOn.inv₀ (by fun_prop) fun u _ => hne_bot u k hk)) (n + 1) 0 (by simp)]
    rw [centeredStep_iterate_intervalIntegral r (-a) a _ (n + 1) (fun k hk => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact (hG_cont_rect.comp (by fun_prop) fun u hu => mem_rect_horiz hu ⟨by linarith, by linarith⟩).mul
          (ContinuousOn.inv₀ (by fun_prop) fun u _ => hne_top u k hk)) (n + 1) 0 (by simp)]
    rw [centeredStep_iterate_intervalIntegral r (-δ) δ _ (n + 1) (fun k hk => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact (hG_cont_rect.comp (by fun_prop) fun v hv => mem_rect_vert ⟨by linarith, by linarith⟩ hv).mul
          (ContinuousOn.inv₀ (by fun_prop) fun v _ => hne_right v k hk)) (n + 1) 0 (by simp)]
    rw [centeredStep_iterate_intervalIntegral r (-δ) δ _ (n + 1) (fun k hk => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact (hG_cont_rect.comp (by fun_prop) fun v hv => by
            refine ⟨?_, ?_⟩ <;> simp [hv.1, hv.2, ha_pos.le]).mul
          (ContinuousOn.inv₀ (by fun_prop) fun v _ => hne_left v k hk)) (n + 1) 0 (by simp)]
    simp only [centeredStep_iterate_const_mul, K, march]
    rfl
  -- Now take n → ∞ using dominated convergence on each of the 4 edges!
  have hG_cont_rect : ContinuousOn G (Set.Icc (-a) a ×ℂ Set.Icc (-δ) δ) :=
    hG_diff.continuousOn.mono hrect_sub
  have ha1 : r * y ≤ a - η := by simp only [a, M]; linarith [le_max_left (r * y) (y / 2)]
  have ha2 : y / 2 ≤ a - η := by simp only [a, M]; linarith [le_max_right (r * y) (y / 2)]
  have hlim_rect : Tendsto (fun n => rectIntegral a δ (fun w => G w * K y r n w))
      atTop (nhds (rectIntegral a δ (fun w => G w * (w - (y : ℂ) * I)⁻¹))) :=
    march_pos_conv_edges ha_pos hδ_pos hy_pos hr hδ_gt hη_pos ha1 ha2 hG_cont_rect
  have hcauchy_y := rectIntegral_cauchy_formula ha_pos hδ_pos hU_open hG_diff hrect_sub
    (z₀ := (y : ℂ) * I) (by simp [ha_pos]) (by simp [ha_pos]) (by simp; linarith) (by simp [hδ_gt])
  have hfun_eq : march f x y r = fun n => (2 * Real.pi * I)⁻¹ * rectIntegral a δ (fun w => G w * K y r n w) :=
    funext hmarch_eq
  rw [hfun_eq]
  have hres := hlim_rect.const_mul (2 * Real.pi * I)⁻¹
  rw [hcauchy_y, inv_mul_cancel_left₀ h2pi_ne] at hres
  exact hres

theorem part2 (J : Set ℝ) (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected)
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℂ) (_hf : AnalyticOnNhd ℝ f J)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {z : ℂ | z.re ∈ J ∧ |z.im| < ε})
    (hFf : ∀ t ∈ J, F (t : ℂ) = f t)
    (x y : ℝ) (hx : x ∈ J) (hy : |y| < ε)
    (hcone : Set.Icc (x - |y| / 2) (x + |y| / 2) ⊆ J)
    (ratio : ℝ) (hr : 0 < ratio) (hwin : Set.Icc (x - ratio * |y|) (x + ratio * |y|) ⊆ J) :
    Tendsto (march f x y ratio) atTop (nhds (F ((x : ℂ) + (y : ℂ) * I))) := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · -- y < 0: reflect z ↦ 2 * x - z
    let J' : Set ℝ := (fun t : ℝ => 2 * x - t) ⁻¹' J
    have hJ'_open : IsOpen J' := hJ_open.preimage (continuous_const.sub continuous_id)
    have hJ'_ord : J'.OrdConnected := by
      refine ⟨fun a ha b hb c hc => ?_⟩
      have h1 : 2 * x - b ≤ 2 * x - c := by linarith [hc.2]
      have h2 : 2 * x - c ≤ 2 * x - a := by linarith [hc.1]
      exact hJ_ord.out hb ha ⟨h1, h2⟩
    let f' : ℝ → ℂ := fun t => f (2 * x - t)
    let F' : ℂ → ℂ := fun z => F ((2 * x : ℝ) - z)
    have hF' : DifferentiableOn ℂ F' {z : ℂ | z.re ∈ J' ∧ |z.im| < ε} := by
      refine hF.comp (differentiableOn_const _ |>.sub differentiableOn_id) ?_
      intro z hz
      refine ⟨?_, ?_⟩
      · simpa [J'] using hz.1
      · simpa using hz.2
    have hFf' : ∀ t ∈ J', F' (t : ℂ) = f' t := by
      intro t ht
      have h1 : ((2 * x : ℝ) : ℂ) - (t : ℂ) = ((2 * x - t : ℝ) : ℂ) := by push_cast; ring
      simpa [F', f', h1] using hFf (2 * x - t) ht
    have hx' : x ∈ J' := by show 2 * x - x ∈ J; convert hx using 1; ring
    have hy'_pos : 0 < -y := by linarith
    have hy'_lt : -y < ε := by rw [abs_of_neg hy_neg] at hy; exact hy
    have hcone' : Set.Icc (x - (-y) / 2) (x + (-y) / 2) ⊆ J' := by
      intro t ht
      rw [abs_of_neg hy_neg] at hcone
      exact hcone ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hwin' : Set.Icc (x - ratio * (-y)) (x + ratio * (-y)) ⊆ J' := by
      intro t ht
      rw [abs_of_neg hy_neg] at hwin
      exact hwin ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hconv := march_pos_conv hJ'_open hJ'_ord hε hF' hFf' hx' hy'_pos hy'_lt hcone' hr hwin'
    have hmarch_eq : march f' x (-y) ratio = march f x y ratio := by
      funext n
      unfold march f'
      have harg : (fun j : ℤ => f (2 * x - (x + (j : ℝ) * (ratio * (-y / (n + 1 : ℕ)))))) =
          fun j : ℤ => f (x + (j : ℝ) * (ratio * (y / (n + 1 : ℕ)))) := by
        funext j; congr 1; ring
      rw [harg]
    have hF_eq : F' ((x : ℂ) + ((-y : ℝ) : ℂ) * I) = F ((x : ℂ) + (y : ℂ) * I) := by
      unfold F'
      congr 1
      push_cast
      ring
    rw [hmarch_eq, hF_eq] at hconv
    exact hconv
  · -- y = 0: march is identically f x = F x
    have hconst : march f x 0 ratio = fun _ => F ((x : ℂ) + (0 : ℂ) * I) := by
      funext n
      unfold march
      have hstep : ∀ (m : ℕ) (c : ℂ), ((centeredStep ratio)^[m]) (fun _ => c) = fun _ => c := by
        intro m c
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih]
          funext j; simp [centeredStep]
      simp only [zero_div, mul_zero, add_zero, zero_mul, hstep]
      exact (hFf x hx).symm
    rw [hconst]
    exact tendsto_const_nhds
  · -- y > 0
    rw [abs_of_pos hy_pos] at hy hcone hwin
    exact march_pos_conv hJ_open hJ_ord hε hF hFf hx hy_pos hy hcone hr hwin


end OMA.P_mo_483989_c3

theorem OMA.solution : type_of% @OMA.S_mo_483989_c3.main :=
  ⟨OMA.P_mo_483989_c3.part1, OMA.P_mo_483989_c3.part2, OMA.P_mo_483989_c3.part3⟩
