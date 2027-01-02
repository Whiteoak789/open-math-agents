import OMAStatements.S_mo_370503_c3

/-!
Proof of `OMA.S_mo_370503_c3.main`.

The recursive power-series existence, analyticity, uniqueness (`h ≠ 0`), and the `h = 0`
classification for `n ≥ 1` adapt the lemmas of `mo-370503-c2`, extending the `h ≠ 0`
power-series theory from `n ≥ 1` to all `n : ℕ` and all `k : ℝ`.

New proofs added here:
- `n = 0`, `h ≠ 0`: exponential closed form of `(series 0 h k p z).1` on `ℂ` and the
  direct characterization of differentiable solutions of `I * h * y' + (x^2 + k) * y = 0`.
- `n = 0`, `h = 0`: vanishing of differentiable solutions on open sets and local constancy
  of any primitive `F` of `x * y`.
- `n = 2`, `h ≠ 0`: integral closed form via the fundamental theorem of calculus and
  uniqueness of the first-order system.
- `k = 0`, `h ≠ 0`: convergence of the confluent hypergeometric series `hyp1F1` and
  term-by-term identification of the mod-3 subseries of `(series n h 0 p z).1`.
-/

namespace OMA.P_mo_370503_c3

open OMA.S_mo_370503_c3 Set Complex Filter Topology
noncomputable section

section PowerSolution

variable (a b d : Op) (p : State)

private lemma recurrence (m : ℕ) :
    ((m : ℂ) + 1) • coeff a b d p (m + 3) =
      a (coeff a b d p (m + 2)) + b (coeff a b d p (m + 1)) + d (coeff a b d p m) := by
  rw [coeff, smul_inv_smul₀]
  exact_mod_cast (show m + 1 ≠ 0 by omega)

private lemma bounded (R : ℝ) (hr : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, ‖coeff a b d p i‖ * R ^ i ≤ C := by
  have hR : 0 < R := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (‖a‖ * R + ‖b‖ * R ^ 2 + ‖d‖ * R ^ 3)
  let C := ∑ j ∈ Finset.range (N + 3), ‖coeff a b d p j‖ * R ^ j
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < N + 3
    · exact Finset.single_le_sum (f := fun j => ‖coeff a b d p j‖ * R ^ j)
        (fun j _ => by positivity) (Finset.mem_range.mpr hi)
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
    have bound (T : Op) (j l : ℕ) (hj : j < m + 3) (he : m + 3 = j + l) :
        ‖T (coeff a b d p j)‖ * R ^ (m + 3) ≤ ‖T‖ * R ^ l * C := by
      calc
        _ ≤ ‖T‖ * ‖coeff a b d p j‖ * R ^ (m + 3) := by gcongr; exact T.le_opNorm _
        _ = ‖T‖ * R ^ l * (‖coeff a b d p j‖ * R ^ j) := by rw [he, pow_add]; ring
        _ ≤ _ := by gcongr; exact ih j hj
    have hm : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) + 1 by positivity)
    calc
      _ = ‖((m : ℂ) + 1) • coeff a b d p (m + 3)‖ * R ^ (m + 3) := by
        rw [norm_smul, ← Nat.cast_add_one (R := ℂ), Complex.norm_natCast, Nat.cast_add_one,
          mul_assoc]
      _ ≤ (‖a (coeff a b d p (m + 2))‖ + ‖b (coeff a b d p (m + 1))‖ +
          ‖d (coeff a b d p m)‖) * R ^ (m + 3) := by
        rw [recurrence]
        exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) (by positivity)
      _ ≤ (‖a‖ * R + ‖b‖ * R ^ 2 + ‖d‖ * R ^ 3) * C := by
        simp only [add_mul]
        exact add_le_add (add_le_add (by simpa using bound a (m + 2) 1 (by omega) rfl)
          (bound b (m + 1) 2 (by omega) rfl)) (bound d m 3 (by omega) rfl)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hC

private lemma converges (z : ℂ) :
    Summable fun m : ℕ => z ^ m • coeff a b d p (m + 2) := by
  let R := 2 * ‖z‖ + 1
  have hr : 1 ≤ R := by unfold R; linarith [norm_nonneg z]
  obtain ⟨C, hC, H⟩ := bounded a b d p R hr
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left C)
  intro m
  rw [norm_smul, norm_pow]
  calc
    _ ≤ (R * (1 / 2)) ^ m * ‖coeff a b d p (m + 2)‖ := by gcongr; unfold R; linarith
    _ = (‖coeff a b d p (m + 2)‖ * R ^ m) * (1 / 2) ^ m := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ (H (m + 2))
      gcongr
      · omega

private def Y (z : ℂ) := ∑' m : ℕ, z ^ m • coeff a b d p (m + 2)
private def V (a b d : Op) (z : ℂ) : Op := a + z • b + z ^ 2 • d
private def term (m : ℕ) (z : ℂ) := ((m : ℂ) * z ^ (m - 1)) • coeff a b d p (m + 2)

private lemma shifted (z : ℂ) :
    HasSum (fun m : ℕ => z ^ m • coeff a b d p (m + 1)) (z • Y a b d p z) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [coeff, pow_succ', mul_smul, Y] using
    ((converges a b d p z).hasSum.const_smul z)

private lemma shifted₂ (z : ℂ) :
    HasSum (fun m : ℕ => z ^ m • coeff a b d p m) (z ^ 2 • Y a b d p z) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [coeff, pow_succ', pow_two, mul_smul] using
    ((shifted a b d p z).const_smul z)

private lemma dsum (z : ℂ) :
    HasSum (fun m => term a b d p m z) (V a b d z (Y a b d p z)) := by
  have H := ((a.hasSum (converges a b d p z).hasSum).add
    (b.hasSum (shifted a b d p z))).add (d.hasSum (shifted₂ a b d p z))
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [term, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    zero_mul, zero_smul, Finset.sum_range_one, sub_zero, V, add_apply,
    smul_apply, map_smul, Y, mul_comm ((↑_ : ℂ) + 1), mul_smul,
    recurrence, smul_add] using H

private lemma solution (z : ℂ) :
    HasDerivAt (Y a b d p) (V a b d z (Y a b d p z)) z := by
  let R := ‖z‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, R]
  rw [← (dsum a b d p z).tsum_eq]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun m w => w ^ m • coeff a b d p (m + 2)) (g' := term a b d p)
    (dsum a b d p (R : ℂ)).summable.norm Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected ?_ ?_ hz (converges a b d p z) hz
  · intro m w _
    simpa [term] using ((hasDerivAt_id' w).pow m).smul_const (coeff a b d p (m + 2))
  · intro m w hw
    simp only [term, norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    have hw' : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
    gcongr

private lemma unique (f g : ℝ → State)
    (hf : ∀ t : ℝ, HasDerivAt f (V a b d t (f t)) t)
    (hg : ∀ t : ℝ, HasDerivAt g (V a b d t (g t)) t)
    (he : f 0 = g 0) (x : ℝ) : f x = g x := by
  let l := min x 0 - 1
  let r := max x 0 + 1
  have h0 : (0 : ℝ) ∈ Ioo l r := by unfold l r; constructor <;> grind
  have hx : x ∈ Ioo l r := by unfold l r; constructor <;> grind
  have hc : Continuous (fun t : ℝ => V a b d t) := by unfold V; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hc.continuousOn
  apply ODE_solution_unique_of_mem_Ioo (v := fun t : ℝ => ⇑(V a b d t))
    (s := fun _ => univ) (K := M.toNNReal) _ h0
    (fun t _ => ⟨hf t, mem_univ _⟩) (fun t _ => ⟨hg t, mem_univ _⟩) he hx
  intro t ht
  apply LipschitzWith.lipschitzOnWith
  apply (V a b d t).lipschitz.weaken
  exact NNReal.coe_le_coe.mp ((hM t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal _))

variable (n : ℕ) (h k : ℝ)

private lemma ode_iff (hh : h ≠ 0) (u : ℝ → State) (x : ℝ) :
    SolvesAt n h k u x ↔ HasDerivAt u (V (A n h k) B (D h) x (u x)) x := by
  have hi : I * (h : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hh)
  let w := V (A n h k) B (D h) x (u x)
  have hw : w.2 = (x : ℂ) * (u x).1 := by
    simp [w, V, A, B, D]
  have hw' : -(n : ℂ) * (u x).2 + I * h * w.1 + ((x : ℂ) ^ 2 + k) * (u x).1 = 0 := by
    simp [w, V, A, B, D]
    have hh₁ : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
    field_simp
    ring_nf
    simp [I_sq]
  constructor
  · rintro ⟨hy, hF, he⟩
    have he' : deriv (fun t => (u t).1) x = w.1 := by
      apply mul_left_cancel₀ hi
      linear_combination he - hw'
    rw [← hw] at hF
    have hy' := hy.hasDerivAt
    rw [he'] at hy'
    exact hy'.prodMk hF
  · intro H
    have hy : HasDerivAt (fun t => (u t).1) w.1 x := by
      simpa using (hasDerivAt_const x (ContinuousLinearMap.fst ℝ ℂ ℂ)).clm_apply H
    have hF : HasDerivAt (fun t => (u t).2) w.2 x := by
      simpa using (hasDerivAt_const x (ContinuousLinearMap.snd ℝ ℂ ℂ)).clm_apply H
    rw [hw] at hF
    exact ⟨hy.differentiableAt, hF, by rw [hy.deriv]; exact hw'⟩

private lemma initial : series n h k p 0 = p := by
  unfold series
  rw [tsum_eq_single 0]
  · simp [coeff]
  · intro m hm
    simp [zero_pow hm]

private lemma along (x : ℝ) :
    HasDerivAt (fun t : ℝ => series n h k p t)
      (V (A n h k) B (D h) x (series n h k p x)) x := by
  simpa only [ofRealCLM_apply, ofReal_one, one_smul] using!
    (solution (A n h k) B (D h) p x).scomp x ofRealCLM.hasDerivAt

private lemma quad (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 + k) (2 * (x : ℂ)) x := by
  simpa using (((hasDerivAt_id' x).pow 2).add_const k).ofReal_comp

private lemma primitive (hn : 1 ≤ n) (s : Set ℝ) (hs : IsOpen s)
    (u : ℝ → State)
    (hu : ∀ x ∈ s, (u x).2 = ((x : ℂ) ^ 2 + k) * (u x).1 / n)
    (x : ℝ) (hx : x ∈ s) (hy : DifferentiableAt ℝ (fun t => (u t).1) x) :
    HasDerivAt (fun t => (u t).2) ((x : ℂ) * (u x).1) x ↔
      ((x : ℂ) ^ 2 + k) * deriv (fun t => (u t).1) x = ((n : ℂ) - 2) * x * (u x).1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have H := (((quad k x).mul hy.hasDerivAt).div_const (n : ℂ)).congr_of_eventuallyEq
    (f₁ := fun t => (u t).2) (eventually_of_mem (hs.mem_nhds hx) hu)
  constructor
  · intro hF
    have e := (div_eq_iff hn').mp (H.unique hF)
    linear_combination e
  · intro he
    convert! H using 1
    symm
    apply (div_eq_iff hn').mpr
    linear_combination he

private lemma bne (x : ℝ) : branch n k x ≠ 0 :=
  ofReal_ne_zero.mpr (Real.exp_pos _).ne'

private lemma db (x : ℝ) (hx : x ^ 2 + k ≠ 0) :
    HasDerivAt (branch n k)
      (branch n k x * (((n : ℂ) - 2) * x / ((x : ℂ) ^ 2 + k))) x := by
  have H := (((((hasDerivAt_id' x).pow 2).add_const k).log hx).const_mul
    (((n : ℝ) - 2) / 2)).exp.ofReal_comp
  convert! H using 1
  simp [branch]
  ring

private lemma rat (y : ℝ → ℂ) (x : ℝ) (hx : x ^ 2 + k ≠ 0)
    (hy : DifferentiableAt ℝ y x) :
    HasDerivAt (fun t => y t / branch n k t) 0 x ↔
      ((x : ℂ) ^ 2 + k) * deriv y x = ((n : ℂ) - 2) * x * y x := by
  have hq : (x : ℂ) ^ 2 + k ≠ 0 := by exact_mod_cast hx
  have hb := bne n k x
  have H := hy.hasDerivAt.div (db n k x hx) hb
  constructor
  · intro hz
    have e := H.unique hz
    field_simp at e
    linear_combination e
  · intro he
    convert! H using 1
    field_simp
    linear_combination -he

private lemma regular (s : Set ℝ) (hs : IsOpen s) (y : ℝ → ℂ)
    (hy : ∀ x ∈ s, DifferentiableAt ℝ y x) :
    (∀ x ∈ s, ((x : ℂ) ^ 2 + k) * deriv y x = ((n : ℂ) - 2) * x * y x) ↔
    (∀ x ∈ s, x ^ 2 + k = 0 → ((n : ℂ) - 2) * x * y x = 0) ∧
    ∀ r : Set ℝ, IsOpen r → IsPreconnected r → r ⊆ s →
      (∀ x ∈ r, x ^ 2 + k ≠ 0) → ∃ C : ℂ, ∀ x ∈ r, y x = C * branch n k x := by
  constructor
  · intro he
    constructor
    · intro x hx hq
      rw [← he x hx, show (x : ℂ) ^ 2 + k = 0 by exact_mod_cast hq, zero_mul]
    intro r hr hrc hrs hq
    have hd : ∀ x ∈ r, HasDerivAt (fun t => y t / branch n k t) 0 x :=
      fun x hx => (rat n k y x (hq x hx) (hy x (hrs hx))).mpr (he x (hrs hx))
    obtain ⟨C, hC⟩ := hr.exists_is_const_of_deriv_eq_zero hrc
      (f := fun t => y t / branch n k t)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv)
    exact ⟨C, fun x hx => (div_eq_iff (bne n k x)).mp (hC x hx)⟩
  · rintro ⟨h0, hr⟩ x hx
    by_cases hq : x ^ 2 + k = 0
    · rw [h0 x hx hq, show (x : ℂ) ^ 2 + k = 0 by exact_mod_cast hq, zero_mul]
    have he : ∀ᶠ t in 𝓝 x, t ∈ s ∧ t ^ 2 + k ≠ 0 :=
      (eventually_mem_set.mpr (hs.mem_nhds hx)).and
        ((show ContinuousAt (fun t : ℝ => t ^ 2 + k) x by fun_prop).eventually_ne hq)
    obtain ⟨ε, hε, hr'⟩ := Metric.eventually_nhds_iff.mp he
    obtain ⟨C, hC⟩ := hr (Metric.ball x ε) Metric.isOpen_ball
      (convex_ball x ε).isPreconnected (fun t ht => (hr' ht).1) (fun t ht => (hr' ht).2)
    apply (rat n k y x hq (hy x hx)).mp
    apply (hasDerivAt_const x C).congr_of_eventuallyEq
    exact eventually_of_mem (Metric.ball_mem_nhds x hε)
      (fun t ht => (div_eq_iff (bne n k t)).mpr (hC t ht))

end PowerSolution

section CaseNZeroAndNTwo

private lemma hasDerivAt_phase_complex (h k : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => I * (w ^ 3 / 3 + (k : ℂ) * w) / (h : ℂ))
      (I * (z ^ 2 + (k : ℂ)) / (h : ℂ)) z := by
  have h1 : HasDerivAt (fun w : ℂ => w ^ 3 / 3) (z ^ 2) z := by
    exact (((hasDerivAt_id' z).pow 3).div_const (3 : ℂ)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun w : ℂ => (k : ℂ) * w) (k : ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul (k : ℂ)
  exact ((h1.add h2).const_mul I).div_const (h : ℂ)

private lemma hasDerivAt_exp_phase_complex (h k : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (I * (w ^ 3 / 3 + (k : ℂ) * w) / (h : ℂ)))
      (Complex.exp (I * (z ^ 3 / 3 + (k : ℂ) * z) / (h : ℂ)) *
        (I * (z ^ 2 + (k : ℂ)) / (h : ℂ))) z :=
  (hasDerivAt_phase_complex h k z).cexp

private lemma hasDerivAt_exp_neg_phase_complex (h k : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (-(I * (w ^ 3 / 3 + (k : ℂ) * w) / (h : ℂ))))
      (Complex.exp (-(I * (z ^ 3 / 3 + (k : ℂ) * z) / (h : ℂ))) *
        (-(I * (z ^ 2 + (k : ℂ)) / (h : ℂ)))) z :=
  (hasDerivAt_phase_complex h k z).neg.cexp

private lemma hasDerivAt_exp_phase_real (h k : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (I * ((t : ℂ) ^ 3 / 3 + (k : ℂ) * t) / (h : ℂ)))
      (Complex.exp (I * ((x : ℂ) ^ 3 / 3 + (k : ℂ) * x) / (h : ℂ)) *
        (I * ((x : ℂ) ^ 2 + (k : ℂ)) / (h : ℂ))) x := by
  simpa only [Function.comp_def, ofRealCLM_apply, ofReal_one, one_smul] using!
    (hasDerivAt_exp_phase_complex h k (x : ℂ)).scomp x ofRealCLM.hasDerivAt

private lemma hasDerivAt_exp_neg_phase_real (h k : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-(I * ((t : ℂ) ^ 3 / 3 + (k : ℂ) * t) / (h : ℂ))))
      (Complex.exp (-(I * ((x : ℂ) ^ 3 / 3 + (k : ℂ) * x) / (h : ℂ))) *
        (-(I * ((x : ℂ) ^ 2 + (k : ℂ)) / (h : ℂ)))) x := by
  simpa only [Function.comp_def, ofRealCLM_apply, ofReal_one, one_smul] using!
    (hasDerivAt_exp_neg_phase_complex h k (x : ℂ)).scomp x ofRealCLM.hasDerivAt

private lemma complex_const_of_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, HasDerivAt g 0 w) (z : ℂ) : g z = g 0 := by
  let φ : ℝ → ℂ := fun t => g ((t : ℂ) * z)
  have hφ : ∀ t : ℝ, HasDerivAt φ 0 t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using ofRealCLM.hasDerivAt.mul_const z
    simpa [φ, Function.comp_def] using! (hg ((t : ℂ) * z)).scomp t hmul
  have hconst := is_const_of_deriv_eq_zero (fun t => (hφ t).differentiableAt)
    (fun t => (hφ t).deriv) 1 0
  simpa [φ] using hconst

private lemma series_n0_closed (h k : ℝ) (hh : h ≠ 0) (p : State) (z : ℂ) :
    (series 0 h k p z).1 = p.1 * Complex.exp (I * (z ^ 3 / 3 + k * z) / h) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  let g : ℂ → ℂ := fun w =>
    (series 0 h k p w).1 * Complex.exp (-(I * (w ^ 3 / 3 + (k : ℂ) * w) / (h : ℂ)))
  have hg : ∀ w : ℂ, HasDerivAt g 0 w := by
    intro w
    have hsol := solution (A 0 h k) B (D h) p w
    have hy : HasDerivAt (fun u => (series 0 h k p u).1)
        ((V (A 0 h k) B (D h) w (series 0 h k p w)).1) w := by
      simpa [series, Y] using
        (hasDerivAt_const w (ContinuousLinearMap.fst ℂ ℂ ℂ)).clm_apply hsol
    have hval : (V (A 0 h k) B (D h) w (series 0 h k p w)).1 =
        (I * (w ^ 2 + (k : ℂ)) / (h : ℂ)) * (series 0 h k p w).1 := by
      simp [V, A, B, D]
      field_simp
      ring_nf
    rw [hval] at hy
    exact (hy.mul (hasDerivAt_exp_neg_phase_complex h k w)).congr_deriv (by ring)
  have h0 := complex_const_of_hasDerivAt_zero g hg z
  have hg0 : g 0 = p.1 := by
    simp [g, initial]
  rw [hg0] at h0
  calc
    (series 0 h k p z).1
      = g z * Complex.exp (I * (z ^ 3 / 3 + (k : ℂ) * z) / (h : ℂ)) := by
        simp only [g, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = p.1 * Complex.exp (I * (z ^ 3 / 3 + (k : ℂ) * z) / (h : ℂ)) := by rw [h0]

private lemma n0_ode_iff (h k : ℝ) (hh : h ≠ 0) (y : ℝ → ℂ) :
    (∀ x : ℝ, DifferentiableAt ℝ y x ∧
      I * h * deriv y x + ((x : ℂ) ^ 2 + k) * y x = 0) ↔
    ∀ x : ℝ, y x = y 0 * Complex.exp (I * ((x : ℂ) ^ 3 / 3 + k * x) / h) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hi : I * (h : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hh'
  constructor
  · intro H x
    let g : ℝ → ℂ := fun t =>
      y t * Complex.exp (-(I * ((t : ℂ) ^ 3 / 3 + (k : ℂ) * t) / (h : ℂ)))
    have hg : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hdy : deriv y t = (I * ((t : ℂ) ^ 2 + (k : ℂ)) / (h : ℂ)) * y t := by
        apply mul_left_cancel₀ hi
        have he := (H t).2
        have halg : I * (h : ℂ) * ((I * ((t : ℂ) ^ 2 + (k : ℂ)) / (h : ℂ)) * y t) =
            -(((t : ℂ) ^ 2 + (k : ℂ)) * y t) := by
          field_simp
          ring_nf
          simp [I_sq]
          ring
        linear_combination he - halg
      have hy : HasDerivAt y ((I * ((t : ℂ) ^ 2 + (k : ℂ)) / (h : ℂ)) * y t) t := by
        rw [← hdy]
        exact (H t).1.hasDerivAt
      exact (hy.mul (hasDerivAt_exp_neg_phase_real h k t)).congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv) x 0
    have hg0 : g 0 = y 0 := by simp [g]
    rw [hg0] at hconst
    calc
      y x = g x * Complex.exp (I * ((x : ℂ) ^ 3 / 3 + (k : ℂ) * x) / (h : ℂ)) := by
        simp only [g, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = y 0 * Complex.exp (I * ((x : ℂ) ^ 3 / 3 + (k : ℂ) * x) / (h : ℂ)) := by rw [hconst]
  · intro hy x
    have hfun : y = fun t : ℝ =>
        y 0 * Complex.exp (I * ((t : ℂ) ^ 3 / 3 + (k : ℂ) * t) / (h : ℂ)) := funext hy
    have hd : HasDerivAt y
        (y 0 * (Complex.exp (I * ((x : ℂ) ^ 3 / 3 + (k : ℂ) * x) / (h : ℂ)) *
          (I * ((x : ℂ) ^ 2 + (k : ℂ)) / (h : ℂ)))) x := by
      have h0 := (hasDerivAt_exp_phase_real h k x).const_mul (y 0)
      rwa [← hfun] at h0
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, hy x]
    field_simp
    ring_nf
    simp [I_sq]

private lemma quad_eventually_ne (k x : ℝ) : ∀ᶠ t in 𝓝[≠] x, t ^ 2 + k ≠ 0 := by
  by_cases hx : x ^ 2 + k = 0
  · let ε : ℝ := if x = 0 then 1 else |x|
    have hε : 0 < ε := by
      dsimp only [ε]
      split_ifs with h0
      · positivity
      · exact abs_pos.mpr h0
    have hmem : Metric.ball x ε \ {x} ∈ 𝓝[≠] x :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hε)) self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem ?_
    rintro t ⟨htb, htn⟩ hq
    have htn' : t ≠ x := htn
    have hsq : (t - x) * (t + x) = 0 := by nlinarith
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact htn' (sub_eq_zero.mp h1)
    · have htneg : t = -x := by linarith
      have hdist : dist t x < ε := Metric.mem_ball.mp htb
      rw [Real.dist_eq, htneg] at hdist
      by_cases h0 : x = 0
      · exact htn' (by simp [htneg, h0])
      · simp only [ε, h0, ↓reduceIte] at hdist
        have habs : |-x - x| = 2 * |x| := by
          rw [show -x - x = -(2 * x) by ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [habs] at hdist
        linarith [abs_pos.mpr h0]
  · exact nhdsWithin_le_nhds
      ((show ContinuousAt (fun t : ℝ => t ^ 2 + k) x by fun_prop).eventually_ne hx)

private lemma n0_h0_y_iff (k : ℝ) (s : Set ℝ) (hs : IsOpen s) (y : ℝ → ℂ) :
    (∀ x ∈ s, DifferentiableAt ℝ y x ∧ ((x : ℂ) ^ 2 + k) * y x = 0) ↔
    ∀ x ∈ s, y x = 0 := by
  constructor
  · intro H x hx
    have hs_ev : ∀ᶠ t in 𝓝[≠] x, t ∈ s := nhdsWithin_le_nhds (hs.mem_nhds hx)
    have hq_ev : ∀ᶠ t in 𝓝[≠] x, t ^ 2 + k ≠ 0 := quad_eventually_ne k x
    have hy0 : ∀ᶠ t in 𝓝[≠] x, y t = 0 := by
      filter_upwards [hs_ev, hq_ev] with t hts htq
      have htq' : (t : ℂ) ^ 2 + (k : ℂ) ≠ 0 := by exact_mod_cast htq
      exact (mul_eq_zero.mp (H t hts).2).resolve_left htq'
    have hlim1 : Tendsto y (𝓝[≠] x) (𝓝 (y x)) := (H x hx).1.continuousAt.continuousWithinAt
    have hlim2 : Tendsto y (𝓝[≠] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (hy0.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hlim1 hlim2
  · intro hy x hx
    have hev : y =ᶠ[𝓝 x] fun _ => 0 := eventually_of_mem (hs.mem_nhds hx) hy
    refine ⟨((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev).differentiableAt, ?_⟩
    rw [hy x hx, mul_zero]

private lemma n0_h0_state_iff (k : ℝ) (s : Set ℝ) (hs : IsOpen s) (u : ℝ → State) :
    (∀ x ∈ s, SolvesAt 0 0 k u x) ↔
    (∀ x ∈ s, (u x).1 = 0) ∧
    ∀ r : Set ℝ, IsOpen r → IsPreconnected r → r ⊆ s →
      ∃ c : ℂ, ∀ x ∈ r, (u x).2 = c := by
  constructor
  · intro H
    have h1 : ∀ x ∈ s, (u x).1 = 0 := by
      refine (n0_h0_y_iff k s hs (fun t => (u t).1)).mp ?_
      intro x hx
      refine ⟨(H x hx).1, ?_⟩
      have he := (H x hx).2.2
      simpa only [Nat.cast_zero, neg_zero, zero_mul, ofReal_zero, mul_zero, add_zero, zero_add] using he
    refine ⟨h1, ?_⟩
    intro r hr hrc hrs
    have hd : ∀ x ∈ r, HasDerivAt (fun t => (u t).2) 0 x := by
      intro x hx
      have hF := (H x (hrs hx)).2.1
      rwa [h1 x (hrs hx), mul_zero] at hF
    exact hr.exists_is_const_of_deriv_eq_zero hrc
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv)
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x hx
    obtain ⟨c, hc⟩ := h2 (Metric.ball x ε) Metric.isOpen_ball
      (convex_ball x ε).isPreconnected hball
    have h1ev : (fun t => (u t).1) =ᶠ[𝓝 x] fun _ => 0 :=
      eventually_of_mem (hs.mem_nhds hx) h1
    have h2ev : (fun t => (u t).2) =ᶠ[𝓝 x] fun _ => c :=
      eventually_of_mem (Metric.ball_mem_nhds x hε) hc
    refine ⟨((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h1ev).differentiableAt, ?_, ?_⟩
    · rw [h1 x hx, mul_zero]
      exact (hasDerivAt_const x c).congr_of_eventuallyEq h2ev
    · simp [h1 x hx]

private lemma series_n2_closed (h k : ℝ) (hh : h ≠ 0) (p : State) (x : ℝ) :
    (series 2 h k p x).1 = p.1 + (I * h)⁻¹ * (2 * p.2 - k * p.1) *
      ∫ t in (0 : ℝ)..x, Complex.exp (I * ((t : ℂ) ^ 3 / 3 + k * t) / h) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  let c : ℂ := (I * (h : ℂ))⁻¹ * (2 * p.2 - (k : ℂ) * p.1)
  let E : ℝ → ℂ := fun t => Complex.exp (I * ((t : ℂ) ^ 3 / 3 + (k : ℂ) * t) / (h : ℂ))
  let g : ℝ → ℂ := fun t => p.1 + c * ∫ s in (0 : ℝ)..t, E s
  let G : ℝ → ℂ := fun t => (I * (h : ℂ) * (c * E t) + ((t : ℂ) ^ 2 + k) * g t) / 2
  let u : ℝ → State := fun t => (g t, G t)
  have hE_cont : Continuous E := by unfold E; fun_prop
  have hu0 : u 0 = p := by
    apply Prod.ext
    · simp [u, g]
    · simp only [u, G, g, E, intervalIntegral.integral_same, mul_zero, add_zero, ofReal_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
        Complex.exp_zero, mul_one, c]
      field_simp
      ring
  have hsol : ∀ t : ℝ, SolvesAt 2 h k u t := by
    intro t
    have hint : HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r, E s) (E t) t :=
      intervalIntegral.integral_hasDerivAt_right (hE_cont.intervalIntegrable 0 t)
        (hE_cont.stronglyMeasurableAtFilter _ _) hE_cont.continuousAt
    have hg : HasDerivAt g (c * E t) t :=
      (hint.const_mul c).const_add p.1
    have hE : HasDerivAt E (E t * (I * ((t : ℂ) ^ 2 + (k : ℂ)) / (h : ℂ))) t :=
      hasDerivAt_exp_phase_real h k t
    have hG : HasDerivAt G ((t : ℂ) * g t) t := by
      have H := (((hE.const_mul c).const_mul (I * (h : ℂ))).add ((quad k t).mul hg)).div_const 2
      refine H.congr_deriv ?_
      field_simp [hh', I_ne_zero]
      ring_nf
      simp [I_sq]
    refine ⟨hg.differentiableAt, hG, ?_⟩
    rw [hg.deriv]
    simp only [u, G, Nat.cast_ofNat]
    ring
  have heq : u x = series 2 h k p x := by
    apply unique (A 2 h k) B (D h) u (fun t : ℝ => series 2 h k p t)
      (fun t => (ode_iff 2 h k hh u t).mp (hsol t)) (along p 2 h k) _ x
    simpa using hu0.trans (initial p 2 h k).symm
  exact (congrArg Prod.fst heq).symm

end CaseNZeroAndNTwo

section CaseKZero

private lemma hyp1F1Term_summable (a b w : ℂ) : Summable (hyp1F1Term a b w) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖a‖ + 2 * ‖b‖ + 6 * ‖w‖ + 1)
  have hstep : ∀ j : ℕ, N ≤ j →
      ‖hyp1F1Term a b w (j + 1)‖ ≤ (1 / 2 : ℝ) * ‖hyp1F1Term a b w j‖ := by
    intro j hj
    have hjR : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hN_bound : 2 * ‖a‖ + 2 * ‖b‖ + 6 * ‖w‖ + 1 < (j : ℝ) := lt_of_lt_of_le hN hjR
    have ha_norm : ‖a + (j : ℂ)‖ ≤ (3 / 2 : ℝ) * (j : ℝ) := by
      have h1 : ‖a + (j : ℂ)‖ ≤ ‖a‖ + ‖(j : ℂ)‖ := norm_add_le a (j : ℂ)
      rw [Complex.norm_natCast] at h1
      linarith [norm_nonneg a, norm_nonneg b, norm_nonneg w]
    have hb_norm : (1 / 2 : ℝ) * (j : ℝ) ≤ ‖b + (j : ℂ)‖ := by
      have h1 : ‖(j : ℂ)‖ ≤ ‖b + (j : ℂ)‖ + ‖b‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (b + (j : ℂ)) b
      rw [Complex.norm_natCast] at h1
      linarith [norm_nonneg a, norm_nonneg b, norm_nonneg w]
    have hj1_norm : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      rw [← Nat.cast_add_one (R := ℂ), Complex.norm_natCast, Nat.cast_add_one]
    have hb_pos : 0 < ‖b + (j : ℂ)‖ := by linarith [norm_nonneg a, norm_nonneg b, norm_nonneg w]
    have hj1_pos : 0 < (j : ℝ) + 1 := by positivity
    have hratio : ‖((a + (j : ℂ)) / ((b + (j : ℂ)) * ((j : ℂ) + 1))) * w‖ ≤ (1 / 2 : ℝ) := by
      rw [norm_mul, norm_div, norm_mul, hj1_norm, div_mul_eq_mul_div,
        div_le_iff₀ (mul_pos hb_pos hj1_pos)]
      have hprod1 : ‖a + (j : ℂ)‖ * ‖w‖ ≤ ((3 / 2 : ℝ) * (j : ℝ)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right ha_norm (norm_nonneg w)
      have hprod2 : ((1 / 2 : ℝ) * (j : ℝ)) * (6 * ‖w‖) ≤ ‖b + (j : ℂ)‖ * ((j : ℝ) + 1) := by
        apply mul_le_mul hb_norm _ (by positivity) (le_of_lt hb_pos)
        linarith [norm_nonneg a, norm_nonneg b, norm_nonneg w]
      linarith
    rw [hyp1F1Term, mul_assoc, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  have htail : ∀ m : ℕ, ‖hyp1F1Term a b w (N + m)‖ ≤ ‖hyp1F1Term a b w N‖ * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, pow_succ]
      calc
        ‖hyp1F1Term a b w (N + m + 1)‖
          ≤ (1 / 2 : ℝ) * ‖hyp1F1Term a b w (N + m)‖ := hstep (N + m) (by omega)
        _ ≤ (1 / 2 : ℝ) * (‖hyp1F1Term a b w N‖ * (1 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ‖hyp1F1Term a b w N‖ * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) := by ring
  apply (summable_nat_add_iff N).mp
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      ‖hyp1F1Term a b w N‖) ?_
  intro m
  simpa [add_comm] using htail m

private lemma coeff_k0_snd (n : ℕ) (h : ℝ) (p : State) (m : ℕ) :
    (coeff (A n h 0) B (D h) p (m + 4)).2 =
      ((m : ℂ) + 2)⁻¹ * (coeff (A n h 0) B (D h) p (m + 2)).1 := by
  have hA : ∀ q : State, (A n h 0 q).2 = 0 := fun q => by simp [A]
  have hB : ∀ q : State, (B q).2 = q.1 := fun q => by simp [B]
  have hD : ∀ q : State, (D h q).2 = 0 := fun q => by simp [D]
  change (coeff (A n h 0) B (D h) p ((m + 1) + 3)).2 = _
  rw [coeff]
  simp only [Prod.smul_snd, Prod.snd_add, hA, hB, hD, zero_add, add_zero, smul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

private lemma coeff_k0_step3 (n : ℕ) (h : ℝ) (hh : h ≠ 0) (p : State) (m : ℕ) :
    (coeff (A n h 0) B (D h) p (m + 5)).1 =
      (I / (h : ℂ)) * (((m : ℂ) + 2 - (n : ℂ)) / (((m : ℂ) + 3) * ((m : ℂ) + 2))) *
        (coeff (A n h 0) B (D h) p (m + 2)).1 := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
  have hm3 : (m : ℂ) + 3 ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
  have hsnd := coeff_k0_snd n h p m
  have hA : ∀ q : State, (A n h 0 q).1 = (I * (h : ℂ))⁻¹ * ((n : ℂ) * q.2) := fun q => by
    simp [A]
  have hB : ∀ q : State, (B q).1 = 0 := fun q => by simp [B]
  have hD : ∀ q : State, (D h q).1 = -(I * (h : ℂ))⁻¹ * q.1 := fun q => by simp [D]
  change (coeff (A n h 0) B (D h) p ((m + 2) + 3)).1 = _
  rw [coeff]
  simp only [Prod.smul_fst, Prod.fst_add, hA, hB, hD, add_zero, smul_eq_mul,
    Nat.cast_add, Nat.cast_ofNat]
  rw [show m + 2 + 2 = m + 4 by omega, hsnd, show (m : ℂ) + 2 + 1 = (m : ℂ) + 3 by ring]
  field_simp [hh', hm2, hm3, I_ne_zero]
  ring_nf
  simp [I_sq]
  ring

private lemma coeff_k0_mod0 (n : ℕ) (h : ℝ) (hh : h ≠ 0) (p : State) (z : ℂ) (j : ℕ) :
    z ^ (3 * j) * (coeff (A n h 0) B (D h) p (3 * j + 2)).1 =
      p.1 * hyp1F1Term ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * (h : ℂ))) j := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  induction j with
  | zero => simp [coeff, hyp1F1Term]
  | succ j ih =>
    have hstep := coeff_k0_step3 n h hh p (3 * j)
    rw [show 3 * (j + 1) + 2 = 3 * j + 5 by omega, hstep, hyp1F1Term,
      show 3 * (j + 1) = 3 * j + 3 by omega, pow_add]
    have h3j2 : 3 * (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (show 3 * j + 2 ≠ 0 by omega)
    have hj1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (show j + 1 ≠ 0 by omega)
    have hratio :
        (I / (h : ℂ)) * (((3 * j : ℕ) + 2 - (n : ℂ)) /
            (((3 * j : ℕ) + 3) * ((3 * j : ℕ) + 2))) =
          (((2 - (n : ℂ)) / 3 + (j : ℂ)) / (((2 / 3 : ℂ) + (j : ℂ)) * ((j : ℂ) + 1))) *
            (I / (3 * (h : ℂ))) := by
      push_cast
      rw [show (2 / 3 : ℂ) + (j : ℂ) = (3 * (j : ℂ) + 2) / 3 by ring,
        show (2 - (n : ℂ)) / 3 + (j : ℂ) = (3 * (j : ℂ) + 2 - (n : ℂ)) / 3 by ring,
        show 3 * (j : ℂ) + 3 = 3 * ((j : ℂ) + 1) by ring]
      field_simp [hh', h3j2, hj1]
    calc
      z ^ (3 * j) * z ^ 3 * ((I / (h : ℂ)) * (((3 * j : ℕ) + 2 - (n : ℂ)) /
          (((3 * j : ℕ) + 3) * ((3 * j : ℕ) + 2))) *
          (coeff (A n h 0) B (D h) p (3 * j + 2)).1)
        = (z ^ (3 * j) * (coeff (A n h 0) B (D h) p (3 * j + 2)).1) *
            (((2 - (n : ℂ)) / 3 + (j : ℂ)) / (((2 / 3 : ℂ) + (j : ℂ)) * ((j : ℂ) + 1))) *
            (I * z ^ 3 / (3 * (h : ℂ))) := by
          rw [hratio]
          ring
      _ = p.1 * (hyp1F1Term ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * (h : ℂ))) j *
            (((2 - (n : ℂ)) / 3 + (j : ℂ)) / (((2 / 3 : ℂ) + (j : ℂ)) * ((j : ℂ) + 1))) *
            (I * z ^ 3 / (3 * (h : ℂ)))) := by
          rw [ih]
          ring

private lemma coeff_k0_mod1 (n : ℕ) (h : ℝ) (hh : h ≠ 0) (p : State) (z : ℂ) (j : ℕ) :
    z ^ (3 * j + 1) * (coeff (A n h 0) B (D h) p (3 * j + 3)).1 =
      (I * (h : ℂ))⁻¹ * (n : ℂ) * p.2 * z *
        hyp1F1Term (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * (h : ℂ))) j := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  induction j with
  | zero =>
    simp [coeff, hyp1F1Term, A, B, D]
    ring
  | succ j ih =>
    have hstep := coeff_k0_step3 n h hh p (3 * j + 1)
    rw [show 3 * (j + 1) + 3 = (3 * j + 1) + 5 by omega, hstep, hyp1F1Term,
      show 3 * (j + 1) + 1 = (3 * j + 1) + 3 by omega, pow_add]
    have h3j4 : 3 * (j : ℂ) + 4 ≠ 0 := by exact_mod_cast (show 3 * j + 4 ≠ 0 by omega)
    have hj1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (show j + 1 ≠ 0 by omega)
    have hratio :
        (I / (h : ℂ)) * (((3 * j + 1 : ℕ) + 2 - (n : ℂ)) /
            (((3 * j + 1 : ℕ) + 3) * ((3 * j + 1 : ℕ) + 2))) =
          ((1 - (n : ℂ) / 3 + (j : ℂ)) / (((4 / 3 : ℂ) + (j : ℂ)) * ((j : ℂ) + 1))) *
            (I / (3 * (h : ℂ))) := by
      push_cast
      rw [show (4 / 3 : ℂ) + (j : ℂ) = (3 * (j : ℂ) + 4) / 3 by ring,
        show 1 - (n : ℂ) / 3 + (j : ℂ) = (3 * (j : ℂ) + 3 - (n : ℂ)) / 3 by ring,
        show 3 * (j : ℂ) + 1 + 2 = 3 * ((j : ℂ) + 1) by ring,
        show 3 * (j : ℂ) + 1 + 3 = 3 * (j : ℂ) + 4 by ring]
      field_simp [hh', h3j4, hj1]
    calc
      z ^ (3 * j + 1) * z ^ 3 * ((I / (h : ℂ)) * (((3 * j + 1 : ℕ) + 2 - (n : ℂ)) /
          (((3 * j + 1 : ℕ) + 3) * ((3 * j + 1 : ℕ) + 2))) *
          (coeff (A n h 0) B (D h) p (3 * j + 1 + 2)).1)
        = (z ^ (3 * j + 1) * (coeff (A n h 0) B (D h) p (3 * j + 3)).1) *
            ((1 - (n : ℂ) / 3 + (j : ℂ)) / (((4 / 3 : ℂ) + (j : ℂ)) * ((j : ℂ) + 1))) *
            (I * z ^ 3 / (3 * (h : ℂ))) := by
          rw [hratio, show 3 * j + 1 + 2 = 3 * j + 3 by omega]
          ring
      _ = (I * (h : ℂ))⁻¹ * (n : ℂ) * p.2 * z *
            (hyp1F1Term (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * (h : ℂ))) j *
              ((1 - (n : ℂ) / 3 + (j : ℂ)) / (((4 / 3 : ℂ) + (j : ℂ)) * ((j : ℂ) + 1))) *
              (I * z ^ 3 / (3 * (h : ℂ)))) := by
          rw [ih]
          ring

private lemma coeff_k0_mod2 (n : ℕ) (h : ℝ) (hh : h ≠ 0) (p : State) (j : ℕ) :
    (coeff (A n h 0) B (D h) p (3 * j + 4)).1 = 0 := by
  induction j with
  | zero =>
    simp [coeff, A, B, D]
  | succ j ih =>
    have hstep := coeff_k0_step3 n h hh p (3 * j + 2)
    rw [show 3 * (j + 1) + 4 = (3 * j + 2) + 5 by omega, hstep,
      show 3 * j + 2 + 2 = 3 * j + 4 by omega, ih, mul_zero]

private lemma tsum_split_mod3 (g : ℕ → ℂ) (hg : Summable g) :
    ∑' m : ℕ, g m =
      (∑' j : ℕ, g (3 * j)) + (∑' j : ℕ, g (3 * j + 1)) + (∑' j : ℕ, g (3 * j + 2)) := by
  let e : Fin 3 × ℕ ≃ ℕ :=
    { toFun := fun ⟨r, j⟩ => 3 * j + r.val
      invFun := fun m => ⟨⟨m % 3, Nat.mod_lt m (by omega)⟩, m / 3⟩
      left_inv := fun ⟨⟨r, hr⟩, j⟩ => by ext <;> dsimp <;> omega
      right_inv := fun m => by dsimp; omega }
  have he_sum : Summable (fun x : Fin 3 × ℕ => g (e x)) := e.summable_iff.mpr hg
  rw [← e.tsum_eq g, he_sum.tsum_prod' (fun r => he_sum.comp_injective (Prod.mk_right_injective r))]
  rw [tsum_fintype, Fin.sum_univ_three]
  simp [e]

private lemma series_k0_closed (n : ℕ) (h : ℝ) (hh : h ≠ 0) (p : State) (z : ℂ) :
    (series n h 0 p z).1 =
      p.1 * hyp1F1 ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h)) +
      (I * h)⁻¹ * (n : ℂ) * p.2 * z *
        hyp1F1 (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h)) := by
  have hsum_state := converges (A n h 0) B (D h) p z
  have hfst : (series n h 0 p z).1 =
      ∑' m : ℕ, z ^ m * (coeff (A n h 0) B (D h) p (m + 2)).1 := by
    have hmap := (ContinuousLinearMap.fst ℂ ℂ ℂ).map_tsum hsum_state
    simpa [series, smul_eq_mul] using hmap
  have hsum : Summable fun m : ℕ => z ^ m * (coeff (A n h 0) B (D h) p (m + 2)).1 := by
    simpa [smul_eq_mul] using ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasSum hsum_state.hasSum).summable
  rw [hfst, tsum_split_mod3 _ hsum]
  have h0 : (∑' j : ℕ, z ^ (3 * j) * (coeff (A n h 0) B (D h) p (3 * j + 2)).1) =
      p.1 * hyp1F1 ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h)) := by
    simp_rw [coeff_k0_mod0 n h hh p z]
    rw [tsum_mul_left, hyp1F1]
  have h1 : (∑' j : ℕ, z ^ (3 * j + 1) * (coeff (A n h 0) B (D h) p (3 * j + 1 + 2)).1) =
      (I * h)⁻¹ * (n : ℂ) * p.2 * z *
        hyp1F1 (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h)) := by
    simp_rw [show ∀ j : ℕ, 3 * j + 1 + 2 = 3 * j + 3 by omega, coeff_k0_mod1 n h hh p z]
    rw [tsum_mul_left, hyp1F1]
  have h2 : (∑' j : ℕ, z ^ (3 * j + 2) * (coeff (A n h 0) B (D h) p (3 * j + 2 + 2)).1) = 0 := by
    simp_rw [show ∀ j : ℕ, 3 * j + 2 + 2 = 3 * j + 4 by omega, coeff_k0_mod2 n h hh p,
      mul_zero, tsum_zero]
  rw [h0, h1, h2, add_zero]

end CaseKZero

end
end OMA.P_mo_370503_c3

theorem OMA.solution : type_of% @OMA.S_mo_370503_c3.main := by
  intro n h k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hh p
    have hd : Differentiable ℂ (OMA.S_mo_370503_c3.series n h k p) :=
      fun z => (OMA.P_mo_370503_c3.solution (OMA.S_mo_370503_c3.A n h k)
        OMA.S_mo_370503_c3.B (OMA.S_mo_370503_c3.D h) p z).differentiableAt
    refine ⟨OMA.P_mo_370503_c3.converges (OMA.S_mo_370503_c3.A n h k)
        OMA.S_mo_370503_c3.B (OMA.S_mo_370503_c3.D h) p,
      fun z _ => hd.analyticAt z,
      OMA.P_mo_370503_c3.initial p n h k,
      fun x => (OMA.P_mo_370503_c3.ode_iff n h k hh _ x).mpr
        (OMA.P_mo_370503_c3.along p n h k x), ?_⟩
    intro u hu H x
    apply OMA.P_mo_370503_c3.unique (OMA.S_mo_370503_c3.A n h k)
      OMA.S_mo_370503_c3.B (OMA.S_mo_370503_c3.D h) u
      (fun t : ℝ => OMA.S_mo_370503_c3.series n h k p t)
      (fun t => (OMA.P_mo_370503_c3.ode_iff n h k hh u t).mp (H t))
      (OMA.P_mo_370503_c3.along p n h k) _ x
    simpa using hu.trans (OMA.P_mo_370503_c3.initial p n h k).symm
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro hh
      exact ⟨fun p z => OMA.P_mo_370503_c3.series_n0_closed h k hh p z,
        fun y => OMA.P_mo_370503_c3.n0_ode_iff h k hh y⟩
    · rintro rfl s hs
      exact ⟨fun y => OMA.P_mo_370503_c3.n0_h0_y_iff k s hs y,
        fun u => OMA.P_mo_370503_c3.n0_h0_state_iff k s hs u⟩
  · intro hn hh s hs u
    subst h
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    constructor
    · intro H
      have hy := fun x hx => (H x hx).1
      have hu : ∀ x ∈ s, (u x).2 = ((x : ℂ) ^ 2 + k) * (u x).1 / n := by
        intro x hx
        apply (eq_div_iff hn').mpr
        have e := (H x hx).2.2
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at e
        linear_combination -e
      obtain ⟨h0, hr⟩ := (OMA.P_mo_370503_c3.regular n k s hs (fun t => (u t).1) hy).mp
        (fun x hx => (OMA.P_mo_370503_c3.primitive n k hn s hs u hu x hx (hy x hx)).mp
          (H x hx).2.1)
      exact ⟨fun x hx => ⟨hy x hx, hu x hx, h0 x hx⟩, hr⟩
    · rintro ⟨H, hr⟩ x hx
      have hy := fun t ht => (H t ht).1
      have hu := fun t ht => (H t ht).2.1
      have he := (OMA.P_mo_370503_c3.regular n k s hs (fun t => (u t).1) hy).mpr
        ⟨fun t ht => (H t ht).2.2, hr⟩
      refine ⟨hy x hx,
        (OMA.P_mo_370503_c3.primitive n k hn s hs u hu x hx (hy x hx)).mpr (he x hx), ?_⟩
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
      linear_combination -((eq_div_iff hn').mp (hu x hx))
  · rintro rfl hh p x
    exact OMA.P_mo_370503_c3.series_n2_closed h k hh p x
  · rintro rfl hh p z
    exact ⟨OMA.P_mo_370503_c3.hyp1F1Term_summable _ _ _,
      OMA.P_mo_370503_c3.hyp1F1Term_summable _ _ _,
      OMA.P_mo_370503_c3.series_k0_closed n h hh p z⟩
