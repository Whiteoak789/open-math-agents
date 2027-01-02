import OMAStatements.S_mo_370503_c3

namespace OMA.P_mo_370503_c3
open OMA.S_mo_370503_c3 Complex Set Filter Topology

noncomputable section

def ser (a b d : Op) (p : State) (z : ℂ) : State := ∑' m : ℕ, z ^ m • coeff a b d p (m + 2)

lemma coeff_succ (a b d : Op) (p : State) (m : ℕ) :
    coeff a b d p (m + 3) = ((m : ℂ) + 1)⁻¹ • (a (coeff a b d p (m + 2)) +
      b (coeff a b d p (m + 1)) + d (coeff a b d p m)) := by
  rw [coeff]

lemma c0 (a b d : Op) (p : State) : coeff a b d p 0 = 0 := by rw [coeff]
lemma c1 (a b d : Op) (p : State) : coeff a b d p 1 = 0 := by rw [coeff]
lemma c2 (a b d : Op) (p : State) : coeff a b d p 2 = p := by rw [coeff]

lemma norm3 (x y w : State) : ‖x + y + w‖ ≤ ‖x‖ + ‖y‖ + ‖w‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

lemma coeff_bound (a b d : Op) (p : State) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖coeff a b d p m‖ * R ^ m ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_ge (‖a‖ * R + ‖b‖ * R ^ 2 + ‖d‖ * R ^ 3)
  set C := ∑ j ∈ Finset.range (N + 3), ‖coeff a b d p j‖ * R ^ j with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun j _ => by positivity)
  refine ⟨C, hC0, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < N + 3
    · exact Finset.single_le_sum (f := fun j => ‖coeff a b d p j‖ * R ^ j)
        (fun j _ => by positivity) (Finset.mem_range.mpr hm)
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + 3 := ⟨m - 3, by omega⟩
      have h2 := ih (q + 2) (by omega)
      have h1 := ih (q + 1) (by omega)
      have h0 := ih q (by omega)
      rw [coeff_succ, norm_smul]
      have hq : ‖a‖ * R + ‖b‖ * R ^ 2 + ‖d‖ * R ^ 3 ≤ (q : ℝ) + 1 := by
        have : (N : ℝ) ≤ q := by exact_mod_cast (by omega : N ≤ q)
        linarith
      have hq0 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hn : ‖((q : ℂ) + 1)⁻¹‖ = ((q : ℝ) + 1)⁻¹ := by
        rw [norm_inv]
        have : ((q : ℂ) + 1) = ((q + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      rw [hn]
      have e1 : ‖a (coeff a b d p (q + 2)) + b (coeff a b d p (q + 1)) + d (coeff a b d p q)‖ ≤
          ‖a‖ * ‖coeff a b d p (q + 2)‖ + ‖b‖ * ‖coeff a b d p (q + 1)‖ +
            ‖d‖ * ‖coeff a b d p q‖ :=
        (norm3 _ _ _).trans (add_le_add (add_le_add (a.le_opNorm _) (b.le_opNorm _))
          (d.le_opNorm _))
      have e2 : (‖a‖ * ‖coeff a b d p (q + 2)‖ + ‖b‖ * ‖coeff a b d p (q + 1)‖ +
            ‖d‖ * ‖coeff a b d p q‖) * R ^ (q + 3) ≤
            (‖a‖ * R + ‖b‖ * R ^ 2 + ‖d‖ * R ^ 3) * C := by
        have e : (‖a‖ * ‖coeff a b d p (q + 2)‖ + ‖b‖ * ‖coeff a b d p (q + 1)‖ +
            ‖d‖ * ‖coeff a b d p q‖) * R ^ (q + 3) =
            ‖a‖ * R * (‖coeff a b d p (q + 2)‖ * R ^ (q + 2)) +
            ‖b‖ * R ^ 2 * (‖coeff a b d p (q + 1)‖ * R ^ (q + 1)) +
            ‖d‖ * R ^ 3 * (‖coeff a b d p q‖ * R ^ q) := by ring
        rw [e]
        have t2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ‖a‖ * R)
        have t1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖b‖ * R ^ 2)
        have t0 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ ‖d‖ * R ^ 3)
        linarith
      calc ((q : ℝ) + 1)⁻¹ * ‖a (coeff a b d p (q + 2)) + b (coeff a b d p (q + 1)) +
              d (coeff a b d p q)‖ * R ^ (q + 3)
          ≤ ((q : ℝ) + 1)⁻¹ * ((‖a‖ * R + ‖b‖ * R ^ 2 + ‖d‖ * R ^ 3) * C) := by
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (mul_le_mul_of_nonneg_right e1 (by positivity)).trans e2
        _ ≤ ((q : ℝ) + 1)⁻¹ * (((q : ℝ) + 1) * C) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hq hC0
        _ = C := by field_simp

lemma term_bound (a b d : Op) (p : State) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ρ ^ m * ‖coeff a b d p (m + 2)‖ ≤ C * (1 / 2 : ℝ) ^ m ∧
      (m : ℝ) * ρ ^ (m - 1) * ‖coeff a b d p (m + 2)‖ ≤ C * ((m : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m) := by
  obtain ⟨C, hC0, hC⟩ := coeff_bound a b d p (2 * ρ) (by linarith)
  refine ⟨C, hC0, fun m => ?_⟩
  have h := hC (m + 2)
  have hc : 0 ≤ ‖coeff a b d p (m + 2)‖ := norm_nonneg _
  have hρ0 : 0 ≤ ρ := by linarith
  have key : ρ ^ (m + 2) * ‖coeff a b d p (m + 2)‖ ≤ C * (1 / 2 : ℝ) ^ (m + 2) := by
    have e : ‖coeff a b d p (m + 2)‖ * (2 * ρ) ^ (m + 2) =
        (ρ ^ (m + 2) * ‖coeff a b d p (m + 2)‖) * 2 ^ (m + 2) := by rw [mul_pow]; ring
    rw [e] at h
    have h2 : (0 : ℝ) < 2 ^ (m + 2) := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2]; exact h
  have hhalf : C * (1 / 2 : ℝ) ^ (m + 2) ≤ C * (1 / 2 : ℝ) ^ m := by
    apply mul_le_mul_of_nonneg_left _ hC0
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hp1 : ρ ^ m ≤ ρ ^ (m + 2) := pow_le_pow_right₀ hρ (by omega)
  have hp2 : ρ ^ (m - 1) ≤ ρ ^ (m + 2) := pow_le_pow_right₀ hρ (by omega)
  constructor
  · calc ρ ^ m * ‖coeff a b d p (m + 2)‖ ≤ ρ ^ (m + 2) * ‖coeff a b d p (m + 2)‖ :=
          mul_le_mul_of_nonneg_right hp1 hc
      _ ≤ _ := key.trans hhalf
  · calc (m : ℝ) * ρ ^ (m - 1) * ‖coeff a b d p (m + 2)‖
          ≤ (m : ℝ) * (ρ ^ (m + 2) * ‖coeff a b d p (m + 2)‖) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp2 hc) (Nat.cast_nonneg m)
      _ ≤ (m : ℝ) * (C * (1 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (key.trans hhalf) (Nat.cast_nonneg m)
      _ = _ := by ring

lemma ser_summable (a b d : Op) (p : State) (z : ℂ) :
    Summable fun m : ℕ => z ^ m • coeff a b d p (m + 2) := by
  obtain ⟨C, hC0, hC⟩ := term_bound a b d p (‖z‖ + 1) (by linarith [norm_nonneg z])
  refine Summable.of_norm_bounded (g := fun m => C * (1 / 2 : ℝ) ^ m)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) (fun m => ?_)
  rw [norm_smul, norm_pow]
  refine le_trans ?_ (hC m).1
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg z) (by linarith) m

lemma ser_hasDerivAt (a b d : Op) (p : State) (z : ℂ) :
    HasDerivAt (ser a b d p)
      (a (ser a b d p z) + z • b (ser a b d p z) + z ^ 2 • d (ser a b d p z)) z := by
  obtain ⟨C, hC0, hC⟩ := term_bound a b d p (‖z‖ + 1) (by linarith [norm_nonneg z])
  have hu : Summable fun m : ℕ => C * ((m : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2)
      (by norm_num)).mul_left C
  have hb : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) →
      ‖((m : ℂ) * w ^ (m - 1)) • coeff a b d p (m + 2)‖ ≤
        C * ((m : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m) := by
    intro m w hw
    rw [norm_smul, norm_mul, norm_pow, Complex.norm_natCast]
    refine le_trans ?_ (hC m).2
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have := Metric.mem_ball.mp hw
      rw [dist_zero_right] at this
      exact this.le
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw' _) (Nat.cast_nonneg m)
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    rw [Metric.mem_ball, dist_self]; linarith [norm_nonneg z]
  have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ)
    (g := fun (m : ℕ) (w : ℂ) => w ^ m • coeff a b d p (m + 2))
    (g' := fun (m : ℕ) (w : ℂ) => ((m : ℂ) * w ^ (m - 1)) • coeff a b d p (m + 2))
    (t := Metric.ball 0 (‖z‖ + 1)) (y₀ := 0) (y := z) hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) (‖z‖ + 1)).isPreconnected
    (fun m w _ => (hasDerivAt_pow m w).smul_const (coeff a b d p (m + 2)))
    hb h0 (ser_summable a b d p 0) hz
  have hS : HasSum (fun m : ℕ => z ^ m • coeff a b d p (m + 2)) (ser a b d p z) :=
    (ser_summable a b d p z).hasSum
  have hA : HasSum (fun m : ℕ => z ^ m • a (coeff a b d p (m + 2))) (a (ser a b d p z)) := by
    have e : (fun m : ℕ => z ^ m • a (coeff a b d p (m + 2))) =
        fun m : ℕ => a (z ^ m • coeff a b d p (m + 2)) := by
      funext m; rw [map_smul]
    rw [e]; exact a.hasSum hS
  have hB : HasSum (fun m : ℕ => z ^ m • b (coeff a b d p (m + 1)))
      (z • b (ser a b d p z)) := by
    have hB0 : HasSum (fun m : ℕ => z ^ (m + 1) • b (coeff a b d p (m + 1 + 1)))
        (z • b (ser a b d p z)) := by
      have e : (fun m : ℕ => z ^ (m + 1) • b (coeff a b d p (m + 1 + 1))) =
          fun m : ℕ => z • b (z ^ m • coeff a b d p (m + 2)) := by
        funext m; rw [map_smul, smul_smul, pow_succ']
      rw [e]; exact (b.hasSum hS).const_smul z
    have h3 := (hasSum_nat_add_iff (f := fun m : ℕ => z ^ m • b (coeff a b d p (m + 1))) 1).mp hB0
    simpa [c1] using h3
  have hD : HasSum (fun m : ℕ => z ^ m • d (coeff a b d p m))
      (z ^ 2 • d (ser a b d p z)) := by
    have hD0 : HasSum (fun m : ℕ => z ^ (m + 2) • d (coeff a b d p (m + 2)))
        (z ^ 2 • d (ser a b d p z)) := by
      have e : (fun m : ℕ => z ^ (m + 2) • d (coeff a b d p (m + 2))) =
          fun m : ℕ => z ^ 2 • d (z ^ m • coeff a b d p (m + 2)) := by
        funext m; rw [map_smul, smul_smul, pow_add, mul_comm]
      rw [e]; exact (d.hasSum hS).const_smul (z ^ 2)
    have h3 := (hasSum_nat_add_iff (f := fun m : ℕ => z ^ m • d (coeff a b d p m)) 2).mp hD0
    simpa [c0, c1, Finset.sum_range_succ] using h3
  have hshift : HasSum (fun m : ℕ => (((m + 1 : ℕ) : ℂ) * z ^ (m + 1 - 1)) •
      coeff a b d p (m + 1 + 2))
      (a (ser a b d p z) + z • b (ser a b d p z) + z ^ 2 • d (ser a b d p z)) := by
    have e : (fun m : ℕ => (((m + 1 : ℕ) : ℂ) * z ^ (m + 1 - 1)) •
        coeff a b d p (m + 1 + 2)) =
        fun m : ℕ => z ^ m • a (coeff a b d p (m + 2)) + z ^ m • b (coeff a b d p (m + 1)) +
          z ^ m • d (coeff a b d p m) := by
      funext m
      have h1 := Nat.cast_add_one_ne_zero (R := ℂ) m
      have e2 : (((m + 1 : ℕ) : ℂ)) * z ^ m * ((m : ℂ) + 1)⁻¹ = z ^ m := by
        push_cast; field_simp
      rw [show m + 1 + 2 = m + 3 from rfl, coeff_succ, Nat.add_sub_cancel, smul_smul, e2,
        smul_add, smul_add]
    rw [e]; exact (hA.add hB).add hD
  have h3 := (hasSum_nat_add_iff
    (f := fun m : ℕ => ((m : ℂ) * z ^ (m - 1)) • coeff a b d p (m + 2)) 1).mp hshift
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_smul,
    add_zero] at h3
  have hd2 : HasDerivAt (ser a b d p)
      (∑' m : ℕ, ((m : ℂ) * z ^ (m - 1)) • coeff a b d p (m + 2)) z := hd
  rw [h3.tsum_eq] at hd2
  exact hd2

lemma hIh (h : ℝ) (hh : h ≠ 0) : (I * (h : ℂ))⁻¹ = -I / h := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  apply inv_eq_of_mul_eq_one_right
  have e : I * (h : ℂ) * (-I / h) = -(I * I) := by field_simp
  rw [e, I_mul_I]; norm_num

lemma A_fst (n : ℕ) (h k : ℝ) (u : State) :
    (A n h k u).1 = (I * h)⁻¹ * (n * u.2 - k * u.1) := by simp [A]
lemma A_snd (n : ℕ) (h k : ℝ) (u : State) : (A n h k u).2 = 0 := by simp [A]
lemma B_fst (u : State) : (B u).1 = 0 := by simp [B]
lemma B_snd (u : State) : (B u).2 = u.1 := by simp [B]
lemma D_fst (h : ℝ) (u : State) : (D h u).1 = -(I * h)⁻¹ * u.1 := by simp [D]
lemma D_snd (h : ℝ) (u : State) : (D h u).2 = 0 := by simp [D]

lemma series_eq (n : ℕ) (h k : ℝ) (p : State) : series n h k p = ser (A n h k) B (D h) p := rfl

lemma series_deriv_fst (n : ℕ) (h k : ℝ) (p : State) (z : ℂ) :
    HasDerivAt (fun w => (series n h k p w).1)
      ((I * h)⁻¹ * (n * (series n h k p z).2 - k * (series n h k p z).1) -
        (I * h)⁻¹ * z ^ 2 * (series n h k p z).1) z := by
  have h1 := ser_hasDerivAt (A n h k) B (D h) p z
  have h2 : HasDerivAt (fun w => (series n h k p w).1) _ z :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z h1
  refine h2.congr_deriv ?_
  simp only [series_eq, ContinuousLinearMap.coe_fst', Prod.fst_add, Prod.smul_fst, A_fst, B_fst,
    D_fst, smul_eq_mul]
  ring

lemma series_deriv_snd (n : ℕ) (h k : ℝ) (p : State) (z : ℂ) :
    HasDerivAt (fun w => (series n h k p w).2) (z * (series n h k p z).1) z := by
  have h1 := ser_hasDerivAt (A n h k) B (D h) p z
  have h2 : HasDerivAt (fun w => (series n h k p w).2) _ z :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z h1
  refine h2.congr_deriv ?_
  simp only [series_eq, ContinuousLinearMap.coe_snd', Prod.snd_add, Prod.smul_snd, A_snd, B_snd,
    D_snd, smul_eq_mul]
  ring

lemma series_zero (n : ℕ) (h k : ℝ) (p : State) : series n h k p 0 = p := by
  unfold series
  rw [tsum_eq_single 0]
  · simp [c2]
  · intro m hm; simp [hm]

lemma solves (n : ℕ) (h k : ℝ) (hh : h ≠ 0) (p : State) (x : ℝ) :
    SolvesAt n h k (fun t => series n h k p t) x := by
  have h1 := (series_deriv_fst n h k p x).comp_ofReal
  have h2 := (series_deriv_snd n h k p x).comp_ofReal
  refine ⟨h1.differentiableAt, h2, ?_⟩
  rw [h1.deriv]
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hI := I_ne_zero
  field_simp
  ring

lemma uniq (n : ℕ) (h k : ℝ) (hh : h ≠ 0) (p : State) (u : ℝ → State) (hu0 : u 0 = p)
    (hu : ∀ x, SolvesAt n h k u x) (x : ℝ) : u x = series n h k p x := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hne : I * (h : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hc
  have hsol : ∀ (f : ℝ → State), (∀ t, SolvesAt n h k f t) → ∀ t,
      HasDerivAt f (A n h k (f t) + (t : ℂ) • B (f t) + (t : ℂ) ^ 2 • D h (f t)) t := by
    intro f hf t
    obtain ⟨h1, h2, h3⟩ := hf t
    have key : HasDerivAt f (deriv (fun t => (f t).1) t, (t : ℂ) * (f t).1) t :=
      h1.hasDerivAt.prodMk h2
    refine key.congr_deriv ?_
    have hd : deriv (fun t => (f t).1) t =
        (I * h)⁻¹ * (n * (f t).2 - ((t : ℂ) ^ 2 + k) * (f t).1) := by
      rw [eq_inv_mul_iff_mul_eq₀ hne]; linear_combination h3
    rw [hd]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, A_fst, B_fst, D_fst, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, A_snd, B_snd, D_snd, smul_eq_mul]
      ring
  have hf := hsol u hu
  have hg := hsol (fun t : ℝ => series n h k p t) (solves n h k hh p)
  have hR0 : 0 < |x| + 1 := by linarith [abs_nonneg x]
  have hK0 : 0 ≤ ‖A n h k‖ + (|x| + 1) * ‖B‖ + (|x| + 1) ^ 2 * ‖D h‖ := by positivity
  have hE := ODE_solution_unique_of_mem_Ioo
    (v := fun (t : ℝ) (w : State) => A n h k w + (t : ℂ) • B w + (t : ℂ) ^ 2 • D h w)
    (s := fun _ => univ)
    (K := Real.toNNReal (‖A n h k‖ + (|x| + 1) * ‖B‖ + (|x| + 1) ^ 2 * ‖D h‖))
    (a := -(|x| + 1)) (b := |x| + 1) (t₀ := 0) (f := u)
    (g := fun t : ℝ => series n h k p t)
    (by
      intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro w1 w2
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]
      have e : (A n h k w1 + (t : ℂ) • B w1 + (t : ℂ) ^ 2 • D h w1) -
          (A n h k w2 + (t : ℂ) • B w2 + (t : ℂ) ^ 2 • D h w2) =
          A n h k (w1 - w2) + (t : ℂ) • B (w1 - w2) + (t : ℂ) ^ 2 • D h (w1 - w2) := by
        simp only [map_sub, smul_sub]; abel
      rw [e]
      have ht' : |t| ≤ |x| + 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      have ht2 : |t| ^ 2 ≤ (|x| + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht' 2
      have n1 := (A n h k).le_opNorm (w1 - w2)
      have n2 := B.le_opNorm (w1 - w2)
      have n3 := (D h).le_opNorm (w1 - w2)
      have m2 : |t| * ‖B (w1 - w2)‖ ≤ (|x| + 1) * (‖B‖ * ‖w1 - w2‖) :=
        mul_le_mul ht' n2 (norm_nonneg _) hR0.le
      have m3 : |t| ^ 2 * ‖D h (w1 - w2)‖ ≤ (|x| + 1) ^ 2 * (‖D h‖ * ‖w1 - w2‖) :=
        mul_le_mul ht2 n3 (norm_nonneg _) (by positivity)
      calc ‖A n h k (w1 - w2) + (t : ℂ) • B (w1 - w2) + (t : ℂ) ^ 2 • D h (w1 - w2)‖
          ≤ ‖A n h k (w1 - w2)‖ + ‖(t : ℂ) • B (w1 - w2)‖ +
            ‖(t : ℂ) ^ 2 • D h (w1 - w2)‖ := norm3 _ _ _
        _ = ‖A n h k (w1 - w2)‖ + |t| * ‖B (w1 - w2)‖ + |t| ^ 2 * ‖D h (w1 - w2)‖ := by
            rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ _ := by linarith)
    ⟨by linarith, hR0⟩ (fun t _ => ⟨hf t, mem_univ _⟩) (fun t _ => ⟨hg t, mem_univ _⟩)
    (by simp [hu0, series_zero])
  exact hE ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

lemma part1 (n : ℕ) (h k : ℝ) (hh : h ≠ 0) (p : State) :
      (∀ z : ℂ, Summable fun m : ℕ => z ^ m • coeff (A n h k) B (D h) p (m + 2)) ∧
      AnalyticOnNhd ℂ (series n h k p) univ ∧
      series n h k p 0 = p ∧
      (∀ x : ℝ, SolvesAt n h k (fun t => series n h k p t) x) ∧
      ∀ u : ℝ → State, u 0 = p → (∀ x, SolvesAt n h k u x) →
        ∀ x : ℝ, u x = series n h k p x := by
  refine ⟨fun z => ser_summable _ _ _ _ z, ?_, series_zero n h k p, solves n h k hh p,
    fun u hu0 hu x => uniq n h k hh p u hu0 hu x⟩
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  intro z _
  exact (ser_hasDerivAt (A n h k) B (D h) p z).differentiableAt.differentiableWithinAt

/-! ### exponential solutions -/

def E (h k : ℝ) (z : ℂ) : ℂ := I * (z ^ 3 / 3 + k * z) / h

lemma E_zero (h k : ℝ) : E h k 0 = 0 := by simp [E]

lemma E_deriv (h k : ℝ) (z : ℂ) : HasDerivAt (E h k) (I * (z ^ 2 + k) / h) z := by
  have h0 : HasDerivAt (fun z : ℂ => z ^ 3) (3 * z ^ 2) z := by
    simpa using hasDerivAt_pow 3 z
  have h1 : HasDerivAt (fun z : ℂ => z ^ 3 / 3 + (k : ℂ) * z) (3 * z ^ 2 / 3 + k * 1) z :=
    (h0.div_const 3).add ((hasDerivAt_id z).const_mul (k : ℂ))
  have h2 : HasDerivAt (E h k) _ z := (h1.const_mul I).div_const (h : ℂ)
  refine h2.congr_deriv ?_
  ring

lemma sq_deriv (k : ℝ) (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 + k) (2 * x) x := by
  have h0 : HasDerivAt (fun z : ℂ => z ^ 2 + (k : ℂ)) (2 * (x : ℂ)) (x : ℂ) := by
    simpa using (hasDerivAt_pow 2 (x : ℂ)).add_const (k : ℂ)
  exact h0.comp_ofReal

lemma exp_cancel (w : ℂ) : cexp (-w) * cexp w = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

lemma expC (h k : ℝ) (y : ℂ → ℂ)
    (hy : ∀ z, HasDerivAt y (I * (z ^ 2 + k) / h * y z) z) (z : ℂ) :
    y z = y 0 * cexp (E h k z) := by
  have hg : ∀ w, HasDerivAt (fun w => y w * cexp (-E h k w)) 0 w := by
    intro w
    have h1 : HasDerivAt (fun w => cexp (-E h k w))
        (cexp (-E h k w) * -(I * (w ^ 2 + k) / h)) w := (E_deriv h k w).neg.cexp
    have h2 : HasDerivAt (fun w => y w * cexp (-E h k w)) _ w := (hy w).mul h1
    exact h2.congr_deriv (by ring)
  have hc : y z * cexp (-E h k z) = y 0 * cexp (-E h k 0) :=
    is_const_of_deriv_eq_zero (fun w => (hg w).differentiableAt) (fun w => (hg w).deriv) z 0
  have e : y z = (y z * cexp (-E h k z)) * cexp (E h k z) := by
    rw [mul_assoc, exp_cancel, mul_one]
  rw [e, hc, E_zero, neg_zero, Complex.exp_zero, mul_one]

lemma expR (h k : ℝ) (y : ℝ → ℂ)
    (hy : ∀ x : ℝ, HasDerivAt y (I * ((x : ℂ) ^ 2 + k) / h * y x) x) (x : ℝ) :
    y x = y 0 * cexp (E h k x) := by
  have hg : ∀ w : ℝ, HasDerivAt (fun w : ℝ => y w * cexp (-E h k w)) 0 w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => cexp (-E h k w))
        (cexp (-E h k w) * -(I * ((w : ℂ) ^ 2 + k) / h)) w :=
      (E_deriv h k w).comp_ofReal.neg.cexp
    have h2 : HasDerivAt (fun w : ℝ => y w * cexp (-E h k w)) _ w := (hy w).mul h1
    exact h2.congr_deriv (by ring)
  have hc : y x * cexp (-E h k x) = y 0 * cexp (-E h k (0 : ℝ)) :=
    is_const_of_deriv_eq_zero (fun w => (hg w).differentiableAt) (fun w => (hg w).deriv) x 0
  have e : y x = (y x * cexp (-E h k x)) * cexp (E h k x) := by
    rw [mul_assoc, exp_cancel, mul_one]
  rw [e, hc, ofReal_zero, E_zero, neg_zero, Complex.exp_zero, mul_one]

lemma Ih_mul (h : ℝ) (hh : h ≠ 0) (S : ℂ) : I * h * (I * S / h) = -S := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  calc I * h * (I * S / h) = (I * I) * S * ((h : ℂ) / h) := by ring
    _ = -S := by rw [I_mul_I, div_self hc]; ring

lemma part2a (h k : ℝ) (hh : h ≠ 0) :
    (∀ p : State, ∀ z : ℂ,
          (series 0 h k p z).1 = p.1 * Complex.exp (I * (z ^ 3 / 3 + k * z) / h)) ∧
        (∀ y : ℝ → ℂ,
          (∀ x : ℝ, DifferentiableAt ℝ y x ∧
            I * h * deriv y x + ((x : ℂ) ^ 2 + k) * y x = 0) ↔
          ∀ x : ℝ, y x = y 0 * Complex.exp (I * ((x : ℂ) ^ 3 / 3 + k * x) / h)) := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  refine ⟨fun p z => ?_, fun y => ⟨fun H x => ?_, fun H x => ?_⟩⟩
  · have hy : ∀ z, HasDerivAt (fun z => (series 0 h k p z).1)
        (I * (z ^ 2 + k) / h * (series 0 h k p z).1) z := by
      intro z
      refine (series_deriv_fst 0 h k p z).congr_deriv ?_
      rw [hIh h hh]; push_cast; ring
    have e : (series 0 h k p z).1 = (series 0 h k p 0).1 * cexp (E h k z) :=
      expC h k _ hy z
    rw [series_zero] at e
    exact e
  · have hy : ∀ x : ℝ, HasDerivAt y (I * ((x : ℂ) ^ 2 + k) / h * y x) x := by
      intro x
      refine (H x).1.hasDerivAt.congr_deriv ?_
      have e := (H x).2
      have e2 : deriv y x * h = I * ((x : ℂ) ^ 2 + k) * y x := by
        linear_combination (-I) * e + ((h : ℂ) * deriv y x) * I_sq
      rw [div_mul_eq_mul_div, eq_div_iff hc]; exact e2
    exact expR h k y hy x
  · have hd : HasDerivAt (fun t : ℝ => y 0 * cexp (E h k t))
        (y 0 * (cexp (E h k x) * (I * ((x : ℂ) ^ 2 + k) / h))) x :=
      ((E_deriv h k x).comp_ofReal.cexp).const_mul (y 0)
    have hd' : HasDerivAt y (y 0 * (cexp (E h k x) * (I * ((x : ℂ) ^ 2 + k) / h))) x :=
      hd.congr_of_eventuallyEq (Eventually.of_forall H)
    refine ⟨hd'.differentiableAt, ?_⟩
    have hx : y x = y 0 * cexp (E h k x) := H x
    rw [hd'.deriv, hx]
    linear_combination (y 0 * cexp (E h k x)) * Ih_mul h hh ((x : ℂ) ^ 2 + k)

/-! ### `h = 0`, `n = 0` -/

lemma zero_char (k : ℝ) (s : Set ℝ) (hs : IsOpen s) (y : ℝ → ℂ) :
    (∀ x ∈ s, DifferentiableAt ℝ y x ∧ ((x : ℂ) ^ 2 + k) * y x = 0) ↔ ∀ x ∈ s, y x = 0 := by
  constructor
  · intro H x hx
    by_contra hne
    have hcont := (H x hx).1.continuousAt
    have h1 : ∀ᶠ t in 𝓝 x, y t ≠ 0 := hcont.eventually_ne hne
    have h2 : ∀ᶠ t in 𝓝 x, t ∈ s := hs.mem_nhds hx
    have hx0 : x ^ 2 + k = 0 := by
      rcases mul_eq_zero.mp (H x hx).2 with h | h
      · exact_mod_cast h
      · exact absurd h hne
    have h5 : ∀ᶠ t in 𝓝 x, t = x ∨ t ≠ -x := by
      by_cases hx' : x = -x
      · refine Eventually.of_forall (fun t => ?_)
        by_cases ht : t = x
        · exact Or.inl ht
        · right; rw [← hx']; exact ht
      · exact Filter.mem_of_superset (isOpen_ne.mem_nhds hx') (fun t ht => Or.inr ht)
    have h3 : ∀ᶠ t in 𝓝[≠] x, False := by
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h5,
        self_mem_nhdsWithin] with t ht1 ht2 ht5 ht4
      have ht0 : t ^ 2 + k = 0 := by
        rcases mul_eq_zero.mp (H t ht2).2 with h | h
        · exact_mod_cast h
        · exact absurd h ht1
      have hprod : (t - x) * (t + x) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with h | h
      · exact ht4 (show t = x by linarith)
      · rcases ht5 with h' | h'
        · exact ht4 h'
        · exact h' (by linarith)
    obtain ⟨_, hF⟩ := h3.exists
    exact hF
  · intro H x hx
    have hev : y =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset (hs.mem_nhds hx) (fun t ht => H t ht)
    refine ⟨((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev).differentiableAt, ?_⟩
    rw [H x hx, mul_zero]

lemma part2b (k : ℝ) : ∀ s : Set ℝ, IsOpen s →
        (∀ y : ℝ → ℂ,
          (∀ x ∈ s, DifferentiableAt ℝ y x ∧ ((x : ℂ) ^ 2 + k) * y x = 0) ↔
          ∀ x ∈ s, y x = 0) ∧
        (∀ u : ℝ → State,
          (∀ x ∈ s, SolvesAt 0 0 k u x) ↔
          (∀ x ∈ s, (u x).1 = 0) ∧
          ∀ r : Set ℝ, IsOpen r → IsPreconnected r → r ⊆ s →
            ∃ c : ℂ, ∀ x ∈ r, (u x).2 = c) := by
  intro s hs
  refine ⟨fun y => zero_char k s hs y, fun u => ⟨fun H => ?_, fun H x hx => ?_⟩⟩
  · have Hy : ∀ x ∈ s, (u x).1 = 0 := by
      refine (zero_char k s hs (fun t => (u t).1)).mp (fun x hx => ?_)
      obtain ⟨h1, h2, h3⟩ := H x hx
      refine ⟨h1, ?_⟩
      have h3' := h3
      simp only [Nat.cast_zero, neg_zero, ofReal_zero, mul_zero, zero_mul, zero_add] at h3'
      exact h3'
    refine ⟨Hy, fun r hr hrc hrs => ?_⟩
    have hd : ∀ x ∈ r, HasDerivAt (fun t => (u t).2) 0 x := by
      intro x hx
      have := (H x (hrs hx)).2.1
      rw [Hy x (hrs hx), mul_zero] at this
      exact this
    exact hr.exists_is_const_of_deriv_eq_zero hrc
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv)
  · obtain ⟨Hy, Hc⟩ := H
    have hy := (zero_char k s hs (fun t => (u t).1)).mpr Hy x hx
    obtain ⟨ε, εpos, hball⟩ := Metric.isOpen_iff.mp hs x hx
    obtain ⟨c, hc⟩ := Hc (Metric.ball x ε) Metric.isOpen_ball
      (convex_ball x ε).isPreconnected hball
    have hev : (fun t => (u t).2) =ᶠ[𝓝 x] fun _ => c :=
      Filter.mem_of_superset (Metric.ball_mem_nhds x εpos) (fun t ht => hc t ht)
    have hF : HasDerivAt (fun t => (u t).2) ((x : ℂ) * (u x).1) x := by
      rw [Hy x hx, mul_zero]
      exact (hasDerivAt_const x c).congr_of_eventuallyEq hev
    refine ⟨hy.1, hF, ?_⟩
    rw [Hy x hx]
    simp

/-! ### `h = 0`, `n ≥ 1` -/

lemma ib_deriv (n : ℕ) (k t : ℝ) (ht : t ^ 2 + k ≠ 0) :
    HasDerivAt (fun t : ℝ => ((Real.exp (-((((n : ℝ) - 2) / 2) * Real.log (t ^ 2 + k))) : ℝ) : ℂ))
      ((Real.exp (-((((n : ℝ) - 2) / 2) * Real.log (t ^ 2 + k))) *
        -((((n : ℝ) - 2) / 2) * (2 * t / (t ^ 2 + k))) : ℝ) : ℂ) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + k) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const k
  exact (((h1.log ht).const_mul (((n : ℝ) - 2) / 2)).neg.exp).ofReal_comp

lemma branch_deriv (n : ℕ) (k t : ℝ) (ht : t ^ 2 + k ≠ 0) :
    HasDerivAt (branch n k)
      ((Real.exp ((((n : ℝ) - 2) / 2) * Real.log (t ^ 2 + k)) *
        ((((n : ℝ) - 2) / 2) * (2 * t / (t ^ 2 + k))) : ℝ) : ℂ) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + k) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const k
  exact (((h1.log ht).const_mul (((n : ℝ) - 2) / 2)).exp).ofReal_comp

lemma prod_deriv (n : ℕ) (k : ℝ) (y : ℝ → ℂ) (x : ℝ) (hy : DifferentiableAt ℝ y x) :
    HasDerivAt (fun t : ℝ => ((t : ℂ) ^ 2 + k) * y t / n)
      ((2 * x * y x + ((x : ℂ) ^ 2 + k) * deriv y x) / n) x :=
  ((sq_deriv k x).mul hy.hasDerivAt).div_const (n : ℂ)

lemma part3 (n : ℕ) (k : ℝ) (hn1 : 1 ≤ n) (s : Set ℝ) (hs : IsOpen s) (u : ℝ → State) :
      (∀ x ∈ s, SolvesAt n 0 k u x) ↔
      (∀ x ∈ s, DifferentiableAt ℝ (fun t => (u t).1) x ∧
        (u x).2 = ((x : ℂ) ^ 2 + k) * (u x).1 / n ∧
        (x ^ 2 + k = 0 → ((n : ℂ) - 2) * x * (u x).1 = 0)) ∧
      ∀ r : Set ℝ, IsOpen r → IsPreconnected r → r ⊆ s →
        (∀ x ∈ r, x ^ 2 + k ≠ 0) → ∃ c : ℂ, ∀ x ∈ r, (u x).1 = c * branch n k x := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  constructor
  · intro H
    have HF : ∀ x ∈ s, (u x).2 = ((x : ℂ) ^ 2 + k) * (u x).1 / n := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := H x hx
      have h3' := h3
      simp only [ofReal_zero, mul_zero, zero_mul, add_zero] at h3'
      rw [eq_div_iff hn]; linear_combination -h3'
    have rel : ∀ x ∈ s, ((x : ℂ) ^ 2 + k) * deriv (fun t => (u t).1) x =
        ((n : ℂ) - 2) * x * (u x).1 := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := H x hx
      have hev : (fun t => (u t).2) =ᶠ[𝓝 x] fun t : ℝ => ((t : ℂ) ^ 2 + k) * (u t).1 / n :=
        Filter.mem_of_superset (hs.mem_nhds hx) (fun t ht => HF t ht)
      have e := h2.unique ((prod_deriv n k (fun t => (u t).1) x h1).congr_of_eventuallyEq hev)
      rw [eq_div_iff hn] at e
      linear_combination -e
    refine ⟨fun x hx => ⟨(H x hx).1, HF x hx, fun hx0 => ?_⟩, fun r hr hrc hrs hr0 => ?_⟩
    · have hS : ((x : ℂ) ^ 2 + k) = 0 := by exact_mod_cast hx0
      have := rel x hx
      rw [hS, zero_mul] at this
      exact this.symm
    · have hg : ∀ t ∈ r, HasDerivAt (fun t : ℝ => (u t).1 *
          ((Real.exp (-((((n : ℝ) - 2) / 2) * Real.log (t ^ 2 + k))) : ℝ) : ℂ)) 0 t := by
        intro t ht
        have hS : ((t : ℂ) ^ 2 + k) ≠ 0 := by exact_mod_cast hr0 t ht
        have h1 := (H t (hrs ht)).1
        have h2 := h1.hasDerivAt.mul (ib_deriv n k t (hr0 t ht))
        refine h2.congr_deriv ?_
        have hy' : deriv (fun t => (u t).1) t =
            ((n : ℂ) - 2) * t * (u t).1 / ((t : ℂ) ^ 2 + k) := by
          rw [eq_div_iff hS]; linear_combination rel t (hrs ht)
        rw [hy']
        push_cast
        field_simp
        ring
      obtain ⟨a, ha⟩ := hr.exists_is_const_of_deriv_eq_zero hrc
        (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hg x hx).deriv)
      refine ⟨a, fun x hx => ?_⟩
      have hax : (u x).1 *
          ((Real.exp (-((((n : ℝ) - 2) / 2) * Real.log (x ^ 2 + k))) : ℝ) : ℂ) = a := ha x hx
      have hone : ((Real.exp (-((((n : ℝ) - 2) / 2) * Real.log (x ^ 2 + k))) : ℝ) : ℂ) *
          ((Real.exp ((((n : ℝ) - 2) / 2) * Real.log (x ^ 2 + k)) : ℝ) : ℂ) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
      show (u x).1 = a * ((Real.exp ((((n : ℝ) - 2) / 2) * Real.log (x ^ 2 + k)) : ℝ) : ℂ)
      rw [← hax, mul_assoc, hone, mul_one]
  · rintro ⟨G1, G2⟩ x hx
    obtain ⟨h1, hF, hz⟩ := G1 x hx
    have hev : (fun t => (u t).2) =ᶠ[𝓝 x] fun t : ℝ => ((t : ℂ) ^ 2 + k) * (u t).1 / n :=
      Filter.mem_of_superset (hs.mem_nhds hx) (fun t ht => (G1 t ht).2.1)
    have hd := (prod_deriv n k (fun t => (u t).1) x h1).congr_of_eventuallyEq hev
    have rel : ((x : ℂ) ^ 2 + k) * deriv (fun t => (u t).1) x = ((n : ℂ) - 2) * x * (u x).1 := by
      by_cases hx0 : x ^ 2 + k = 0
      · have hS : ((x : ℂ) ^ 2 + k) = 0 := by exact_mod_cast hx0
        rw [hS, zero_mul, hz hx0]
      · have hS : ((x : ℂ) ^ 2 + k) ≠ 0 := by exact_mod_cast hx0
        have hopen : IsOpen (s ∩ {t : ℝ | t ^ 2 + k ≠ 0}) :=
          hs.inter (isOpen_ne_fun (by fun_prop) continuous_const)
        obtain ⟨ε, εpos, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hx, hx0⟩
        obtain ⟨c, hc⟩ := G2 (Metric.ball x ε) Metric.isOpen_ball
          (convex_ball x ε).isPreconnected (fun t ht => (hball ht).1) (fun t ht => (hball ht).2)
        have hev2 : (fun t => (u t).1) =ᶠ[𝓝 x] fun t : ℝ => c * branch n k t :=
          Filter.mem_of_superset (Metric.ball_mem_nhds x εpos) (fun t ht => hc t ht)
        have hb := ((branch_deriv n k x hx0).const_mul c).congr_of_eventuallyEq hev2
        have hcx : (u x).1 =
            c * ((Real.exp ((((n : ℝ) - 2) / 2) * Real.log (x ^ 2 + k)) : ℝ) : ℂ) :=
          hc x (Metric.mem_ball_self εpos)
        rw [hb.deriv, hcx]
        push_cast
        field_simp
    have hF' : HasDerivAt (fun t => (u t).2) ((x : ℂ) * (u x).1) x := by
      refine hd.congr_deriv ?_
      rw [div_eq_iff hn]
      linear_combination rel
    refine ⟨h1, hF', ?_⟩
    have e : (n : ℂ) * (((x : ℂ) ^ 2 + k) * (u x).1 / n) = ((x : ℂ) ^ 2 + k) * (u x).1 := by
      field_simp
    rw [hF]
    simp only [ofReal_zero]
    linear_combination (-1 : ℂ) * e

/-! ### `n = 2` -/

lemma part4 (h k : ℝ) (hh : h ≠ 0) (p : State) (x : ℝ) :
      (series 2 h k p x).1 = p.1 + (I * h)⁻¹ * (2 * p.2 - k * p.1) *
        ∫ t in (0 : ℝ)..x, Complex.exp (I * ((t : ℂ) ^ 3 / 3 + k * t) / h) := by
  have hy : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (series 2 h k p t).1)
      ((I * h)⁻¹ * (2 * (series 2 h k p t).2 - ((t : ℂ) ^ 2 + k) * (series 2 h k p t).1)) t := by
    intro t
    refine (series_deriv_fst 2 h k p t).comp_ofReal.congr_deriv ?_
    push_cast; ring
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (series 2 h k p t).2)
      ((t : ℂ) * (series 2 h k p t).1) t :=
    fun t => (series_deriv_snd 2 h k p t).comp_ofReal
  have hw : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => 2 * (series 2 h k p t).2 - ((t : ℂ) ^ 2 + k) * (series 2 h k p t).1)
      (I * ((t : ℂ) ^ 2 + k) / h *
        (2 * (series 2 h k p t).2 - ((t : ℂ) ^ 2 + k) * (series 2 h k p t).1)) t := by
    intro t
    have h2 := ((hF t).const_mul (2 : ℂ)).sub ((sq_deriv k t).mul (hy t))
    refine h2.congr_deriv ?_
    rw [hIh h hh]; ring
  have hwx := expR h k _ hw
  have hw0 : ∀ t : ℝ, 2 * (series 2 h k p t).2 - ((t : ℂ) ^ 2 + k) * (series 2 h k p t).1 =
      (2 * p.2 - k * p.1) * cexp (E h k t) := by
    intro t
    have := hwx t
    simp only [ofReal_zero, series_zero] at this
    rw [this]; ring
  have hy' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (series 2 h k p t).1)
      (((I * h)⁻¹ * (2 * p.2 - k * p.1)) * cexp (E h k t)) t := by
    intro t
    refine (hy t).congr_deriv ?_
    rw [hw0 t]; ring
  have hEc : Continuous (fun t : ℝ => E h k t) :=
    continuous_iff_continuousAt.mpr fun t => (E_deriv h k t).comp_ofReal.continuousAt
  have hcont : Continuous (fun t : ℝ => ((I * h)⁻¹ * (2 * p.2 - k * p.1)) * cexp (E h k t)) :=
    continuous_const.mul hEc.cexp
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => (series 2 h k p t).1)
    (f' := fun t : ℝ => ((I * h)⁻¹ * (2 * p.2 - k * p.1)) * cexp (E h k t)) (a := 0) (b := x)
    (fun t _ => hy' t) (hcont.intervalIntegrable 0 x)
  rw [intervalIntegral.integral_const_mul] at hft
  have hft' : ((I * h)⁻¹ * (2 * p.2 - k * p.1)) *
      (∫ t in (0 : ℝ)..x, Complex.exp (I * ((t : ℂ) ^ 3 / 3 + k * t) / h)) =
      (series 2 h k p x).1 - (series 2 h k p (0 : ℝ)).1 := hft
  rw [ofReal_zero, series_zero] at hft'
  linear_combination (-1 : ℂ) * hft'

/-! ### `k = 0`: confluent hypergeometric form -/

lemma hT (a b w : ℂ) (j : ℕ) :
    hyp1F1Term a b w (j + 1) = hyp1F1Term a b w j * ((a + j) / ((b + j) * (j + 1))) * w := by
  rw [hyp1F1Term]

lemma hT0 (a b w : ℂ) : hyp1F1Term a b w 0 = 1 := by
  rw [hyp1F1Term]

lemma hyp_summable (a w : ℂ) (b : ℝ) (hb : 0 < b) : Summable (hyp1F1Term a (b : ℂ) w) := by
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖a‖ / b + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  filter_upwards [eventually_ge_atTop (⌈2 * M * ‖w‖⌉₊)] with j hj
  have hj' : 2 * M * ‖w‖ ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  rw [hT, norm_mul, norm_mul, norm_div, norm_mul]
  have hbj0 : 0 < b + (j : ℝ) := by positivity
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hbj : ‖(b : ℂ) + j‖ = b + j := by
    have : ((b : ℂ) + j) = ((b + j : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg hbj0.le]
  have hj1 : ‖(j : ℂ) + 1‖ = j + 1 := by
    have : ((j : ℂ) + 1) = ((j + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg hj0.le]
  rw [hbj, hj1]
  have haj : ‖a + j‖ ≤ M * (b + j) := by
    have e0 : ‖a + j‖ ≤ ‖a‖ + j := by
      have := norm_add_le a (j : ℂ)
      rwa [Complex.norm_natCast] at this
    have e1 : ‖a‖ / b * b = ‖a‖ := div_mul_cancel₀ _ hb.ne'
    have e2 : 0 ≤ ‖a‖ / b * j := by positivity
    rw [hM]
    nlinarith
  have hfrac : ‖a + j‖ / ((b + j) * (j + 1)) * ‖w‖ ≤ 1 / 2 := by
    have h1 : ‖a + j‖ / ((b + j) * (j + 1)) ≤ M / (j + 1) := by
      rw [div_le_div_iff₀ (by positivity) hj0]
      have := mul_le_mul_of_nonneg_right haj hj0.le
      linarith
    have h2 : M / ((j : ℝ) + 1) * ‖w‖ ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hj0]
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h2
  calc ‖hyp1F1Term a b w j‖ * (‖a + j‖ / ((b + j) * (j + 1))) * ‖w‖
      = ‖hyp1F1Term a b w j‖ * (‖a + j‖ / ((b + j) * (j + 1)) * ‖w‖) := by ring
    _ ≤ ‖hyp1F1Term a b w j‖ * (1 / 2) := mul_le_mul_of_nonneg_left hfrac (norm_nonneg _)
    _ = 1 / 2 * ‖hyp1F1Term a b w j‖ := by ring

lemma recF (n : ℕ) (h : ℝ) (p : State) (m : ℕ) :
    (coeff (A n h 0) B (D h) p (m + 3)).2 =
      (coeff (A n h 0) B (D h) p (m + 1)).1 / ((m : ℂ) + 1) := by
  rw [coeff_succ]
  simp only [Prod.smul_snd, Prod.snd_add, A_snd, B_snd, D_snd, smul_eq_mul]
  ring

lemma recY (n : ℕ) (h : ℝ) (p : State) (m : ℕ) :
    (coeff (A n h 0) B (D h) p (m + 3)).1 =
      ((m : ℂ) + 1)⁻¹ * ((I * h)⁻¹ * (n * (coeff (A n h 0) B (D h) p (m + 2)).2) -
        (I * h)⁻¹ * (coeff (A n h 0) B (D h) p m).1) := by
  rw [coeff_succ]
  simp only [Prod.smul_fst, Prod.fst_add, A_fst, B_fst, D_fst, smul_eq_mul, ofReal_zero]
  ring

lemma rec4 (n : ℕ) (h : ℝ) (p : State) (q : ℕ) :
    (coeff (A n h 0) B (D h) p (q + 4)).1 =
      (I * h)⁻¹ * (coeff (A n h 0) B (D h) p (q + 1)).1 *
        ((n : ℂ) / ((q : ℂ) + 1) - 1) / ((q : ℂ) + 2) := by
  have h1 := Nat.cast_add_one_ne_zero (R := ℂ) q
  have h2 : (q : ℂ) + 2 ≠ 0 := by
    have : (q : ℂ) + 2 = ((q + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  have e := recY n h p (q + 1)
  have e' : (coeff (A n h 0) B (D h) p (q + 4)).1 =
      (((q + 1 : ℕ) : ℂ) + 1)⁻¹ * ((I * h)⁻¹ * (n * (coeff (A n h 0) B (D h) p (q + 3)).2) -
        (I * h)⁻¹ * (coeff (A n h 0) B (D h) p (q + 1)).1) := e
  rw [e', recF]
  have h3 : (((q + 1 : ℕ) : ℂ) + 1) = (q : ℂ) + 2 := by push_cast; ring
  rw [h3]
  field_simp

lemma natc (m : ℕ) (hm : m ≠ 0) : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm

lemma scal1 (n j : ℕ) (h : ℝ) (hh : h ≠ 0) (z : ℂ) :
    z ^ 3 * ((I * h)⁻¹ * ((n : ℂ) / (((3 * j + 1 : ℕ) : ℂ) + 1) - 1) /
      (((3 * j + 1 : ℕ) : ℂ) + 2)) =
    (((2 - (n : ℂ)) / 3 + j) / ((2 / 3 + j) * (j + 1))) * (I * z ^ 3 / (3 * h)) := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have a1 : (((3 * j + 1 : ℕ) : ℂ) + 1) = 3 * (j : ℂ) + 2 := by push_cast; ring
  have a2 : (((3 * j + 1 : ℕ) : ℂ) + 2) = 3 * ((j : ℂ) + 1) := by push_cast; ring
  have a3 : (2 / 3 + (j : ℂ)) = (3 * (j : ℂ) + 2) / 3 := by ring
  have a4 : ((2 - (n : ℂ)) / 3 + j) = (3 * (j : ℂ) + 2 - n) / 3 := by ring
  have n1 : (3 * (j : ℂ) + 2) ≠ 0 := by
    have := natc (3 * j + 2) (by omega); push_cast at this; exact this
  have n2 : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
  rw [a1, a2, a3, a4, hIh h hh]
  field_simp
  ring

lemma scal2 (n j : ℕ) (h : ℝ) (hh : h ≠ 0) (z : ℂ) :
    z ^ 3 * ((I * h)⁻¹ * ((n : ℂ) / (((3 * j + 2 : ℕ) : ℂ) + 1) - 1) /
      (((3 * j + 2 : ℕ) : ℂ) + 2)) =
    (((1 - (n : ℂ) / 3) + j) / ((4 / 3 + j) * (j + 1))) * (I * z ^ 3 / (3 * h)) := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have a1 : (((3 * j + 2 : ℕ) : ℂ) + 1) = 3 * ((j : ℂ) + 1) := by push_cast; ring
  have a2 : (((3 * j + 2 : ℕ) : ℂ) + 2) = 3 * (j : ℂ) + 4 := by push_cast; ring
  have a3 : (4 / 3 + (j : ℂ)) = (3 * (j : ℂ) + 4) / 3 := by ring
  have a4 : ((1 - (n : ℂ) / 3) + j) = (3 * ((j : ℂ) + 1) - n) / 3 := by ring
  have n1 : (3 * (j : ℂ) + 4) ≠ 0 := by
    have := natc (3 * j + 4) (by omega); push_cast at this; exact this
  have n2 : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
  rw [a1, a2, a3, a4, hIh h hh]
  field_simp
  ring

lemma Yeven (n : ℕ) (h : ℝ) (hh : h ≠ 0) (p : State) (z : ℂ) (j : ℕ) :
    z ^ (3 * j) * (coeff (A n h 0) B (D h) p (3 * j + 2)).1 =
      p.1 * hyp1F1Term ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h)) j := by
  induction j with
  | zero => simp only [mul_zero, pow_zero, zero_add, c2, hT0, one_mul, mul_one]
  | succ j ih =>
    have e : 3 * (j + 1) + 2 = (3 * j + 1) + 4 := by ring
    have hrec := rec4 n h p (3 * j + 1)
    rw [e]
    calc z ^ (3 * (j + 1)) * (coeff (A n h 0) B (D h) p (3 * j + 1 + 4)).1
        = (z ^ 3 * ((I * h)⁻¹ * ((n : ℂ) / (((3 * j + 1 : ℕ) : ℂ) + 1) - 1) /
            (((3 * j + 1 : ℕ) : ℂ) + 2))) *
            (z ^ (3 * j) * (coeff (A n h 0) B (D h) p (3 * j + 2)).1) := by
          rw [hrec]; ring
      _ = _ := by rw [ih, scal1 n j h hh z, hT]; ring

lemma Yodd (n : ℕ) (h : ℝ) (hh : h ≠ 0) (p : State) (z : ℂ) (j : ℕ) :
    z ^ (3 * j + 1) * (coeff (A n h 0) B (D h) p (3 * j + 3)).1 =
      (I * h)⁻¹ * (n : ℂ) * p.2 * z *
        hyp1F1Term (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h)) j := by
  induction j with
  | zero =>
    have e := recY n h p 0
    have e' : (coeff (A n h 0) B (D h) p (3 * 0 + 3)).1 = (I * h)⁻¹ * (n * p.2) := by
      have e2 : (coeff (A n h 0) B (D h) p (3 * 0 + 3)).1 = _ := e
      rw [e2]
      simp only [c2, c0, Nat.cast_zero, zero_add, inv_one, one_mul, Prod.fst_zero, mul_zero,
        sub_zero]
    rw [e', hT0]; ring
  | succ j ih =>
    have e : 3 * (j + 1) + 3 = (3 * j + 2) + 4 := by ring
    have hrec := rec4 n h p (3 * j + 2)
    rw [e]
    calc z ^ (3 * (j + 1) + 1) * (coeff (A n h 0) B (D h) p (3 * j + 2 + 4)).1
        = (z ^ 3 * ((I * h)⁻¹ * ((n : ℂ) / (((3 * j + 2 : ℕ) : ℂ) + 1) - 1) /
            (((3 * j + 2 : ℕ) : ℂ) + 2))) *
            (z ^ (3 * j + 1) * (coeff (A n h 0) B (D h) p (3 * j + 3)).1) := by
          rw [hrec]; ring
      _ = _ := by rw [ih, scal2 n j h hh z, hT]; ring

lemma Ytwo (n : ℕ) (h : ℝ) (p : State) (j : ℕ) :
    (coeff (A n h 0) B (D h) p (3 * j + 4)).1 = 0 := by
  induction j with
  | zero =>
    have e := rec4 n h p 0
    have e2 : (coeff (A n h 0) B (D h) p (3 * 0 + 4)).1 = _ := e
    rw [e2]
    simp only [zero_add, c1, Prod.fst_zero, mul_zero, zero_mul, zero_div]
  | succ j ih =>
    have e : 3 * (j + 1) + 4 = (3 * j + 3) + 4 := by ring
    rw [e, rec4]
    have e3 : (coeff (A n h 0) B (D h) p (3 * j + 3 + 1)).1 = 0 := ih
    rw [e3]
    simp only [mul_zero, zero_mul, zero_div]

lemma hasSum_mod3 (f : ℕ → ℂ) (s1 s2 : ℂ) (h0 : HasSum (fun j => f (3 * j)) s1)
    (h1 : HasSum (fun j => f (3 * j + 1)) s2) (h2 : ∀ j, f (3 * j + 2) = 0) :
    HasSum f (s1 + s2) := by
  have i0 : Function.Injective (fun j : ℕ => 3 * j) := fun a b hab => by
    have : 3 * a = 3 * b := hab
    omega
  have i1 : Function.Injective (fun j : ℕ => 3 * j + 1) := fun a b hab => by
    have : 3 * a + 1 = 3 * b + 1 := hab
    omega
  have g0 : HasSum (fun m => if m % 3 = 0 then f m else 0) s1 := by
    refine (i0.hasSum_iff ?_).mp ?_
    · intro m hm
      rw [if_neg]
      intro hmod
      exact hm ⟨m / 3, by show 3 * (m / 3) = m; omega⟩
    · have e : ((fun m => if m % 3 = 0 then f m else 0) ∘ fun j : ℕ => 3 * j) =
          fun j => f (3 * j) := by
        funext j
        have : (3 * j) % 3 = 0 := by omega
        simp [this]
      rw [e]; exact h0
  have g1 : HasSum (fun m => if m % 3 = 1 then f m else 0) s2 := by
    refine (i1.hasSum_iff ?_).mp ?_
    · intro m hm
      rw [if_neg]
      intro hmod
      exact hm ⟨m / 3, by show 3 * (m / 3) + 1 = m; omega⟩
    · have e : ((fun m => if m % 3 = 1 then f m else 0) ∘ fun j : ℕ => 3 * j + 1) =
          fun j => f (3 * j + 1) := by
        funext j
        have : (3 * j + 1) % 3 = 1 := by omega
        simp [this]
      rw [e]; exact h1
  have e : f = fun m => (if m % 3 = 0 then f m else 0) + (if m % 3 = 1 then f m else 0) := by
    funext m
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · simp [h]
    · simp [h]
    · have hm := h2 (m / 3)
      rw [show 3 * (m / 3) + 2 = m by omega] at hm
      simp [h, hm]
  rw [e]; exact g0.add g1

lemma part5 (n : ℕ) (h : ℝ) (hh : h ≠ 0) (p : State) (z : ℂ) :
      Summable (hyp1F1Term ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h))) ∧
      Summable (hyp1F1Term (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h))) ∧
      (series n h 0 p z).1 =
        p.1 * hyp1F1 ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h)) +
        (I * h)⁻¹ * (n : ℂ) * p.2 * z *
          hyp1F1 (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h)) := by
  have b1 : (((2 / 3 : ℝ)) : ℂ) = 2 / 3 := by push_cast; ring
  have b2 : (((4 / 3 : ℝ)) : ℂ) = 4 / 3 := by push_cast; ring
  have S1 : Summable (hyp1F1Term ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h))) := by
    have := hyp_summable ((2 - (n : ℂ)) / 3) (I * z ^ 3 / (3 * h)) (2 / 3) (by norm_num)
    rwa [b1] at this
  have S2 : Summable (hyp1F1Term (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h))) := by
    have := hyp_summable (1 - (n : ℂ) / 3) (I * z ^ 3 / (3 * h)) (4 / 3) (by norm_num)
    rwa [b2] at this
  refine ⟨S1, S2, ?_⟩
  have hS : HasSum (fun m : ℕ => z ^ m • coeff (A n h 0) B (D h) p (m + 2))
      (series n h 0 p z) := (ser_summable (A n h 0) B (D h) p z).hasSum
  have hf : HasSum (fun m : ℕ => z ^ m * (coeff (A n h 0) B (D h) p (m + 2)).1)
      (series n h 0 p z).1 := by
    have := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasSum hS
    simpa only [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul] using this
  have s1 : HasSum (fun j : ℕ => (fun m : ℕ => z ^ m * (coeff (A n h 0) B (D h) p (m + 2)).1)
      (3 * j)) (p.1 * hyp1F1 ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h))) := by
    have e : (fun j : ℕ => (fun m : ℕ => z ^ m * (coeff (A n h 0) B (D h) p (m + 2)).1)
        (3 * j)) = fun j => p.1 *
          hyp1F1Term ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h)) j :=
      funext (fun j => Yeven n h hh p z j)
    rw [e]; exact S1.hasSum.mul_left p.1
  have s2 : HasSum (fun j : ℕ => (fun m : ℕ => z ^ m * (coeff (A n h 0) B (D h) p (m + 2)).1)
      (3 * j + 1)) ((I * h)⁻¹ * (n : ℂ) * p.2 * z *
          hyp1F1 (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h))) := by
    have e : (fun j : ℕ => (fun m : ℕ => z ^ m * (coeff (A n h 0) B (D h) p (m + 2)).1)
        (3 * j + 1)) = fun j => (I * h)⁻¹ * (n : ℂ) * p.2 * z *
          hyp1F1Term (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h)) j :=
      funext (fun j => Yodd n h hh p z j)
    rw [e]; exact S2.hasSum.mul_left _
  have s3 : ∀ j : ℕ, (fun m : ℕ => z ^ m * (coeff (A n h 0) B (D h) p (m + 2)).1)
      (3 * j + 2) = 0 := by
    intro j
    have := Ytwo n h p j
    show z ^ (3 * j + 2) * (coeff (A n h 0) B (D h) p (3 * j + 4)).1 = 0
    rw [this, mul_zero]
  exact hf.unique (hasSum_mod3 _ _ _ s1 s2 s3)

end

end OMA.P_mo_370503_c3

/-- Entire power-series solution via a geometric coefficient bound and termwise differentiation,
Gronwall uniqueness, integrating factors for the exponential forms, and coefficient matching. -/
theorem OMA.solution : type_of% @OMA.S_mo_370503_c3.main := by
  intro n h k
  refine ⟨fun hh p => OMA.P_mo_370503_c3.part1 n h k hh p, ?_, ?_, ?_, ?_⟩
  · intro hn
    subst hn
    exact ⟨fun hh => OMA.P_mo_370503_c3.part2a h k hh,
      fun hh => by subst hh; exact OMA.P_mo_370503_c3.part2b k⟩
  · intro hn hh s hs u
    subst hh
    exact OMA.P_mo_370503_c3.part3 n k hn s hs u
  · intro hn hh p x
    subst hn
    exact OMA.P_mo_370503_c3.part4 h k hh p x
  · intro hk hh p z
    subst hk
    exact OMA.P_mo_370503_c3.part5 n h hh p z
