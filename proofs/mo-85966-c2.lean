import OMAStatements.S_mo_85966_c2
-- Problem: mo-85966-c2
-- Upstream: open-math-agents statements/mo-85966-c2.lean (declaration OMA.S_mo_85966_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Quadratic convergence of Newton's method in Z_p to the unique Hensel root via polynomial Taylor expansion, ultrametric unit persistence, and completeness of PadicInt p. -/
namespace OMA.P1
open OMA.S_mo_85966_c2

private lemma poly_taylor {R : Type*} [CommRing R] (f : Polynomial R) (x h : R) :
    ∃ q : R, f.eval (x + h) = f.eval x + f.derivative.eval x * h + q * h ^ 2 := by
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rcases ihf with ⟨qf, hqf⟩
    rcases ihg with ⟨qg, hqg⟩
    refine ⟨qf + qg, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hqf, hqg]
    ring
  | monomial n a =>
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ n ih =>
      rcases ih with ⟨q, hq⟩
      have hmul : Polynomial.monomial (n + 1) a = Polynomial.monomial n a * Polynomial.X := by
        rw [Polynomial.monomial_mul_X]
      refine ⟨q * (x + h) + (Polynomial.monomial n a).derivative.eval x, ?_⟩
      rw [hmul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_X, hq]
      ring

private lemma padicInt_isUnit_of_dvd_sub {p : ℕ} [Fact p.Prime] {u v : PadicInt p}
    (hu : IsUnit u) (h : (p : PadicInt p) ∣ v - u) : IsUnit v := by
  rw [PadicInt.isUnit_iff] at hu ⊢
  rcases h with ⟨w, hw⟩
  have hdiff : ‖v - u‖ < 1 := by
    rw [hw, norm_mul]
    have hp : ‖(p : PadicInt p)‖ < 1 := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ hp1
    calc ‖(p : PadicInt p)‖ * ‖w‖ ≤ ‖(p : PadicInt p)‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (norm_nonneg _)
      _ = ‖(p : PadicInt p)‖ := mul_one _
      _ < 1 := hp
  have hv : v = u + (v - u) := by ring
  rw [hv, PadicInt.norm_add_eq_max_of_ne (by rw [hu]; exact ne_of_gt hdiff), hu,
    max_eq_left (le_of_lt hdiff)]

private lemma padicInt_norm_le_of_pow_dvd {p : ℕ} [Fact p.Prime] {m : ℕ} {z : PadicInt p}
    (h : (p : PadicInt p) ^ m ∣ z) : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  rcases h with ⟨w, rfl⟩
  rw [norm_mul, norm_pow, PadicInt.norm_p]
  calc ((p : ℝ)⁻¹) ^ m * ‖w‖ ≤ ((p : ℝ)⁻¹) ^ m * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (by positivity)
    _ = ((p : ℝ)⁻¹) ^ m := mul_one _

private lemma padicInt_pow_dvd_of_norm_le {p : ℕ} [Fact p.Prime] {m : ℕ} {z : PadicInt p}
    (h : ‖z‖ ≤ ((p : ℝ)⁻¹) ^ m) : (p : PadicInt p) ^ m ∣ z := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simpa [zpow_neg, zpow_natCast, inv_pow] using h

private lemma newton_quad_ind {p : ℕ} [Fact p.Prime]
    (f : Polynomial (PadicInt p)) (x₀ : PadicInt p) (n : ℕ)
    (hn : 1 ≤ n) (hu : IsUnit (f.derivative.eval x₀))
    (hdvd : (p : PadicInt p) ^ n ∣ f.eval x₀) :
    ∀ k : ℕ, IsUnit (f.derivative.eval (newtonSeq p f x₀ k)) ∧
      (p : PadicInt p) ^ (2 ^ k * n) ∣ f.eval (newtonSeq p f x₀ k) := by
  intro k
  induction k with
  | zero =>
    simpa [newtonSeq] using ⟨hu, hdvd⟩
  | succ k ih =>
    rcases ih with ⟨huk, hfk⟩
    let x := newtonSeq p f x₀ k
    let h := -(f.eval x * Ring.inverse (f.derivative.eval x))
    have hx_next : newtonSeq p f x₀ (k + 1) = x + h := by
      simp [newtonSeq, x, h, sub_eq_add_neg]
    have hh_dvd : (p : PadicInt p) ^ (2 ^ k * n) ∣ h := by
      rcases hfk with ⟨w, hw⟩
      exact ⟨-(w * Ring.inverse (f.derivative.eval x)), by simp only [h, x]; rw [hw]; ring⟩
    have hp_dvd_h : (p : PadicInt p) ∣ h := by
      have hpos : 1 ≤ 2 ^ k * n := Nat.mul_pos (Nat.two_pow_pos k) hn
      exact dvd_trans (dvd_pow_self (p : PadicInt p) (by omega)) hh_dvd
    have hunit_next : IsUnit (f.derivative.eval (x + h)) := by
      apply padicInt_isUnit_of_dvd_sub huk
      have hsub := Polynomial.sub_dvd_eval_sub (x + h) x f.derivative
      rw [add_sub_cancel_left] at hsub
      exact dvd_trans hp_dvd_h hsub
    have hf_next : (p : PadicInt p) ^ (2 ^ (k + 1) * n) ∣ f.eval (x + h) := by
      obtain ⟨q, hq⟩ := poly_taylor f x h
      have hlin : f.eval x + f.derivative.eval x * h = 0 := by
        have hinv : f.derivative.eval x * Ring.inverse (f.derivative.eval x) = 1 :=
          Ring.mul_inverse_cancel _ huk
        calc f.eval x + f.derivative.eval x * (-(f.eval x * Ring.inverse (f.derivative.eval x)))
            = f.eval x - f.eval x * (f.derivative.eval x * Ring.inverse (f.derivative.eval x)) := by ring
          _ = f.eval x - f.eval x * 1 := by rw [hinv]
          _ = 0 := by ring
      rw [hq, hlin, zero_add]
      have hsq : ((p : PadicInt p) ^ (2 ^ k * n)) ^ 2 ∣ h ^ 2 := pow_dvd_pow_of_dvd hh_dvd 2
      have hexp : ((p : PadicInt p) ^ (2 ^ k * n)) ^ 2 = (p : PadicInt p) ^ (2 ^ (k + 1) * n) := by
        rw [← pow_mul]
        congr 1; ring
      rw [hexp] at hsq
      exact dvd_mul_of_dvd_right hsq q
    rw [hx_next]
    exact ⟨hunit_next, hf_next⟩

theorem sol_aux :
    ∀ (p : ℕ) [Fact p.Prime]
      (f : Polynomial (PadicInt p)) (x₀ : PadicInt p) (n : ℕ),
      1 ≤ n →
      IsUnit (f.derivative.eval x₀) →
      (p : PadicInt p) ^ n ∣ f.eval x₀ →
      (∀ k : ℕ, IsUnit (f.derivative.eval (newtonSeq p f x₀ k))) ∧
      (∀ k : ℕ, (p : PadicInt p) ^ (2 ^ k * n) ∣ f.eval (newtonSeq p f x₀ k)) ∧
      (∀ k : ℕ, (p : PadicInt p) ^ (2 ^ k * n) ∣
        (newtonSeq p f x₀ (k + 1) - newtonSeq p f x₀ k)) ∧
      ∃! r : PadicInt p,
        f.eval r = 0 ∧ (p : PadicInt p) ^ n ∣ (r - x₀) ∧
        Filter.Tendsto (newtonSeq p f x₀) Filter.atTop (nhds r) ∧
        ∀ k : ℕ, (p : PadicInt p) ^ (2 ^ k * n) ∣ (r - newtonSeq p f x₀ k) := by
  intro p _ f x₀ n hn hu hdvd
  have hind := newton_quad_ind f x₀ n hn hu hdvd
  have hstep : ∀ k : ℕ, (p : PadicInt p) ^ (2 ^ k * n) ∣
      (newtonSeq p f x₀ (k + 1) - newtonSeq p f x₀ k) := by
    intro k
    have hdiff : newtonSeq p f x₀ (k + 1) - newtonSeq p f x₀ k =
        -(f.eval (newtonSeq p f x₀ k) * Ring.inverse (f.derivative.eval (newtonSeq p f x₀ k))) := by
      simp [newtonSeq]
    rw [hdiff]
    rcases (hind k).2 with ⟨w, hw⟩
    exact ⟨-(w * Ring.inverse (f.derivative.eval (newtonSeq p f x₀ k))), by rw [hw]; ring⟩
  refine ⟨fun k => (hind k).1, fun k => (hind k).2, hstep, ?_⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpinv_nn : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hcauchy : CauchySeq (newtonSeq p f x₀) := by
    refine cauchySeq_of_le_geometric (p : ℝ)⁻¹ 1 hpinv_lt fun k => ?_
    rw [one_mul, dist_eq_norm, norm_sub_rev]
    have h1 := padicInt_norm_le_of_pow_dvd (hstep k)
    have hle : k ≤ 2 ^ k * n := by
      calc k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self)
        _ = 2 ^ k * 1 := (mul_one _).symm
        _ ≤ 2 ^ k * n := Nat.mul_le_mul_left _ hn
    exact h1.trans (pow_le_pow_of_le_one hpinv_nn (le_of_lt hpinv_lt) hle)
  obtain ⟨r, hr_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htail_dvd : ∀ k m : ℕ, k ≤ m →
      (p : PadicInt p) ^ (2 ^ k * n) ∣ (newtonSeq p f x₀ m - newtonSeq p f x₀ k) := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      have hsplit : newtonSeq p f x₀ (m + 1) - newtonSeq p f x₀ k =
          (newtonSeq p f x₀ (m + 1) - newtonSeq p f x₀ m) +
          (newtonSeq p f x₀ m - newtonSeq p f x₀ k) := by ring
      rw [hsplit]
      have hpow_le : 2 ^ k * n ≤ 2 ^ m * n :=
        Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by norm_num) hkm)
      exact dvd_add (dvd_trans (pow_dvd_pow _ hpow_le) (hstep m)) ih
  have hr_dvd : ∀ k : ℕ, (p : PadicInt p) ^ (2 ^ k * n) ∣ (r - newtonSeq p f x₀ k) := by
    intro k
    apply padicInt_pow_dvd_of_norm_le
    have hlim : Filter.Tendsto (fun m => ‖newtonSeq p f x₀ m - newtonSeq p f x₀ k‖)
        Filter.atTop (nhds ‖r - newtonSeq p f x₀ k‖) :=
      (hr_tend.sub_const (newtonSeq p f x₀ k)).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop k] with m hm
    exact padicInt_norm_le_of_pow_dvd (htail_dvd k m hm)
  have hr_root : f.eval r = 0 := by
    have hcont : Continuous (fun z : PadicInt p => f.eval z) := f.continuous_aeval
    have hf_lim : Filter.Tendsto (fun k => ‖f.eval (newtonSeq p f x₀ k)‖)
        Filter.atTop (nhds ‖f.eval r‖) := (hcont.tendsto r |>.comp hr_tend).norm
    have hzero_lim : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hpinv_nn hpinv_lt
    have hle0 : ‖f.eval r‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto hf_lim hzero_lim ?_
      filter_upwards with k
      have h1 := padicInt_norm_le_of_pow_dvd (hind k).2
      have hle : k ≤ 2 ^ k * n := by
        calc k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self)
          _ = 2 ^ k * 1 := (mul_one _).symm
          _ ≤ 2 ^ k * n := Nat.mul_le_mul_left _ hn
      exact h1.trans (pow_le_pow_of_le_one hpinv_nn (le_of_lt hpinv_lt) hle)
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  have hr0 : (p : PadicInt p) ^ n ∣ (r - x₀) := by
    simpa [newtonSeq] using hr_dvd 0
  refine ⟨r, ⟨hr_root, hr0, hr_tend, hr_dvd⟩, ?_⟩
  rintro r' ⟨hr'_root, hr'0, -, -⟩
  have hrr' : (p : PadicInt p) ^ n ∣ (r' - r) := by
    have : r' - r = (r' - x₀) - (r - x₀) := by ring
    rw [this]
    exact dvd_sub hr'0 hr0
  have hp_rr' : (p : PadicInt p) ∣ (r' - r) :=
    dvd_trans (dvd_pow_self (p : PadicInt p) (by omega)) hrr'
  obtain ⟨q, hq⟩ := poly_taylor f r (r' - r)
  have hadd : r + (r' - r) = r' := by ring
  rw [hadd, hr'_root, hr_root, zero_add] at hq
  have hfact : (r' - r) * (f.derivative.eval r + q * (r' - r)) = 0 := by
    linear_combination -hq
  have hu_r : IsUnit (f.derivative.eval r) := by
    apply padicInt_isUnit_of_dvd_sub hu
    have hsub := Polynomial.sub_dvd_eval_sub r x₀ f.derivative
    exact dvd_trans (dvd_trans (dvd_pow_self (p : PadicInt p) (by omega)) hr0) hsub
  have hu_fac : IsUnit (f.derivative.eval r + q * (r' - r)) := by
    apply padicInt_isUnit_of_dvd_sub hu_r
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right hp_rr' q
  have hdiff0 : r' - r = 0 := by
    have h0 := congrArg (· * Ring.inverse (f.derivative.eval r + q * (r' - r))) hfact
    simp only [mul_assoc, Ring.mul_inverse_cancel _ hu_fac, mul_one, zero_mul] at h0
    exact h0
  exact sub_eq_zero.mp hdiff0


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_85966_c2.main := OMA.P1.sol_aux
