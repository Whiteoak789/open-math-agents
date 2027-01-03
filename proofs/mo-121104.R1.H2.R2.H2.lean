import OMAReductions.R_mo_121104_R1_H2_R2

-- Step mo-121104.R1.H2.R2.H2: hypothesis H2 of reduction mo-121104.R1.H2.R2
-- Credit: @Cube-Oakley
-- H2 := ∀ (L : ℕ) (B : ℕ → ℕ), 0 < L →     (∀ k : ℕ, 0 < k → ∀ᶠ h : ℕ in atTop, B h ^ (2*k) ≤ h ^ (k+1)) →     ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∃ K : ℕ,       (((((Finset.Icc 1 h).filter fun d => ∃ u : ℕ, K < u ∧ u ≤ B h ∧ u ∣ L*d).card +         (B h+1) * ((Finset.Icc 1 (B h)).filter fun b =>           ∃ u t : ℕ, u ≤ K ∧ b = u*t^2).card : ℕ) : ℝ) / (h : ℝ)) < ε
-- Classical background: P. Erdős, and K. Ford, The distribution of integers with a divisor
-- in a given interval, Annals of Mathematics 168 (2008), https://arxiv.org/abs/math/0401223
-- The elementary estimate for balanced factorizations below (up to the lemma largeSquare_card)
-- is reused from an accepted proof, with the namespace renamed.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-121104.R2.H3.lean#L730-L1439 (via LTS Wiki)
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)

/- Prime sums by Abel summation from Chebyshev’s estimates -/
namespace CubeOakleyMo121104
open Real Filter Finset Topology MeasureTheory
noncomputable section

/-- Primes whose logarithms lie in the half-open interval (A,B]. -/
def psIn (A B : ℝ) : Finset ℕ :=
  (Ioc ⌊exp A⌋₊ ⌊exp B⌋₊).filter Nat.Prime

theorem mem_psIn {A B : ℝ} {p : ℕ} :
    p ∈ psIn A B ↔ p.Prime ∧ A < log p ∧ log p ≤ B := by
  unfold psIn
  rw [mem_filter, mem_Ioc, Nat.floor_lt (exp_pos _).le, Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨⟨h, k⟩, hp⟩
    have ht : (0:ℝ) < p := by exact_mod_cast hp.pos
    exact ⟨hp, (Real.lt_log_iff_exp_lt ht).mpr h, (Real.log_le_iff_le_exp ht).mpr k⟩
  · rintro ⟨hp, h, k⟩
    have ht : (0:ℝ) < p := by exact_mod_cast hp.pos
    exact ⟨⟨(Real.lt_log_iff_exp_lt ht).mp h, (Real.log_le_iff_le_exp ht).mp k⟩, hp⟩

theorem log_four_lt : log 4 < 139 / 100 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  linarith [log_two_lt_d9]

private lemma abel (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F G : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg : ContinuousOn G (Set.Icc a b))
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (G x) x)
    (hle : ∀ x ∈ Set.Icc a b, (∑ n ∈ Icc 0 ⌊x⌋₊, w n) ≤ x ^ 2 * G x) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℝ)⁻¹ * w n) ≤
      b⁻¹ * (∑ n ∈ Icc 0 ⌊b⌋₊, w n) + (F b - F a) := by
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t := by
    intro t ht
    exact (hasDerivAt_inv (ha.trans_le ht.1).ne').differentiableAt
  have hint : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc a b) volume := by
    rw [show deriv (fun x : ℝ => x⁻¹) = fun x => -(x ^ 2)⁻¹ from funext fun _ => deriv_inv]
    exact ContinuousOn.integrableOn_Icc (by
      intro t ht
      have ht0 : 0 < t := ha.trans_le ht.1
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity)))
  rw [sum_mul_eq_sub_sub_integral_mul w ha.le hab hdiff hint,
    ← intervalIntegral.integral_of_le hab, sub_eq_add_neg _ (∫ _ in _.._, _),
    ← intervalIntegral.integral_neg]
  refine add_le_add (sub_le_self _ (mul_nonneg (by positivity) (sum_nonneg fun i _ => hw i))) ?_
  have gi : IntervalIntegrable G volume a b := hg.intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := G) (a := a) (b := b) (by rw [Set.uIcc_of_le hab]; exact hF) gi]
  refine intervalIntegral.integral_mono_on hab ?_ gi ?_
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact (integrableOn_mul_sum_Icc w (m := 0) ha.le hint).neg
  · intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    rw [deriv_inv, neg_mul, neg_neg, inv_mul_le_iff₀ (by positivity : 0 < t ^ 2)]
    exact hle t ht

theorem sum_log_div_prime (A B : ℝ) (hAB : A ≤ B) :
    (∑ p ∈ psIn A B, log (p : ℝ) / p) ≤ 2 * (1 + B - A) := by
  let w (n : ℕ) := if n.Prime then log (n : ℝ) else 0
  have hn : ∀ n, 0 ≤ w n := by
    intro n
    simp only [w]
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_rfl
  have hw (x : ℝ) (hx : 0 ≤ x) : (∑ n ∈ Icc 0 ⌊x⌋₊, w n) ≤ 2 * x := by
    simp only [w, ← sum_filter, ← Chebyshev.theta_eq_sum_Icc]
    exact (Chebyshev.theta_le_log4_mul_x hx).trans
      (mul_le_mul_of_nonneg_right (by linarith [log_four_lt]) hx)
  have hab := Real.exp_le_exp.mpr hAB
  have h := abel w hn (fun x => 2 * log x) (fun x => 2 * x⁻¹)
    (Real.exp_pos A) hab (by
      intro t ht
      have ht0 := (exp_pos A).trans_le ht.1
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))) (by
      intro t ht
      exact (Real.hasDerivAt_log ((exp_pos A).trans_le ht.1).ne').const_mul 2)
    (by
      intro t ht
      have ht0 := (exp_pos A).trans_le ht.1
      exact (hw t ht0.le).trans_eq (by field_simp))
  have hb : (exp B)⁻¹ * (∑ n ∈ Icc 0 ⌊exp B⌋₊, w n) ≤ 2 := by
    rw [inv_mul_le_iff₀ (exp_pos B), mul_comm]
    exact hw _ (exp_pos B).le
  have he : (∑ p ∈ psIn A B, log (p : ℝ) / p) =
      ∑ n ∈ Ioc ⌊exp A⌋₊ ⌊exp B⌋₊, (n : ℝ)⁻¹ * w n := by
    unfold psIn
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [w, div_eq_mul_inv]
    split_ifs <;> ring
  rw [he]
  simp only [log_exp] at h
  linarith

theorem reciprocal_primes :
    ∃ L : ℝ, 0 < L ∧ ∀ A B : ℝ, L ≤ A → A ≤ B →
      (∑ p ∈ psIn A B, (1 : ℝ) / p) ≤ (139 / 100) * (B⁻¹ + (log B - log A)) := by
  let c : ℝ := 139 / 100
  obtain ⟨x₀, hπ⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (sub_pos.mpr log_four_lt))
  let L := max x₀ 1
  have hL : 0 < L := one_pos.trans_le (le_max_right _ _)
  refine ⟨L, hL, ?_⟩
  intro A B hLA hAB
  have hA := hL.trans_le hLA
  have hab := Real.exp_le_exp.mpr hAB
  let w (n : ℕ) : ℝ := if n.Prime then 1 else 0
  have hn : ∀ n, 0 ≤ w n := by intro n; unfold w; split <;> norm_num
  have hw (x : ℝ) (hx : exp A ≤ x) : (∑ n ∈ Icc 0 ⌊x⌋₊, w n) ≤ c * x / log x := by
    have he := hπ x (calc
      x₀ ≤ L := le_max_left _ _
      _ ≤ A := hLA
      _ ≤ exp A := by linarith [Real.add_one_le_exp A]
      _ ≤ x := hx)
    rw [add_sub_cancel] at he
    simp only [w, ← sum_filter, ← Nat.primesLE_eq_filter_Icc_zero, sum_const, nsmul_eq_mul,
      mul_one, Nat.primesLE_card_eq_primeCounting]
    exact he
  have hlog (t : ℝ) (ht : exp A ≤ t) : 0 < log t :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr hA).trans_le ht)
  have h := abel w hn (fun x => c * log (log x)) (fun x => c * (x⁻¹ / log x))
    (Real.exp_pos A) hab (by
      intro t ht
      have ht0 := (exp_pos A).trans_le ht.1
      have hl := hlog t ht.1
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))) (by
      intro t ht
      exact ((Real.hasDerivAt_log ((exp_pos A).trans_le ht.1).ne').log
        (hlog t ht.1).ne').const_mul c)
    (by
      intro t ht
      have ht0 := (exp_pos A).trans_le ht.1
      have hl := hlog t ht.1
      exact (hw t ht.1).trans_eq (by field_simp))
  have hb : (exp B)⁻¹ * (∑ n ∈ Icc 0 ⌊exp B⌋₊, w n) ≤ c * B⁻¹ := by
    rw [inv_mul_le_iff₀ (exp_pos B)]
    refine (hw _ hab).trans_eq ?_
    rw [log_exp]
    ring
  have he : (∑ p ∈ psIn A B, (1:ℝ) / p) =
      ∑ n ∈ Ioc ⌊exp A⌋₊ ⌊exp B⌋₊, (n : ℝ)⁻¹ * w n := by
    unfold psIn
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [w, div_eq_mul_inv]
    split_ifs <;> ring
  rw [he]
  simp only [log_exp] at h
  change _ ≤ c * _
  linarith

end
end CubeOakleyMo121104

/- A finite second moment for the count of prime factors -/
namespace CubeOakleyMo121104
open Real Filter Finset Topology
noncomputable section

def hits (P : Finset ℕ) (d : ℕ) := P.filter (· ∣ d)

def mass (P : Finset ℕ) := ∑ p ∈ P, (1 : ℝ) / p

theorem hit_mono {P : Finset ℕ} {a b : ℕ} (h : a ∣ b) : hits P a ⊆ hits P b := by
  intro p hp
  obtain ⟨hP, hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hP, hp.trans h⟩

theorem multiples_card (h n : ℕ) :
    ((Icc 1 h).filter (n ∣ ·)).card = h / n := by
  rw [← Nat.card_multiples']
  congr 1
  ext d
  simp [mem_filter, mem_Icc, mem_range]
  omega

private lemma sum_hits (h : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 h, ∑ p ∈ hits P d, w p) =
      ∑ p ∈ P, ((h / p : ℕ) : ℝ) * w p := by
  simp only [hits, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_card]

private lemma sum_hits_lo (h : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    h * mass P - P.card ≤ ∑ d ∈ Icc 1 h, ((hits P d).card : ℝ) := by
  have hw : (P.card : ℝ) = ∑ _p ∈ P, (1:ℝ) := by simp
  rw [hw, mass, mul_sum, ← sum_sub_distrib]
  have hw' (d : ℕ) : ((hits P d).card : ℝ) = ∑ _p ∈ hits P d, (1:ℝ) := by simp
  simp_rw [hw']
  rw [sum_hits]
  refine sum_le_sum fun p hp => ?_
  have hp0 := (hP p hp).pos
  rw [mul_one, sub_le_iff_le_add, mul_one_div, div_le_iff₀ (by positivity : (0:ℝ) < p)]
  have ht := (Nat.div_lt_iff_lt_mul hp0).mp (Nat.lt_succ_self (h / p))
  exact_mod_cast ht.le

private lemma pair_sum (h p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ d ∈ Icc 1 h, (if p ∣ d then (1:ℝ) else 0) * (if q ∣ d then 1 else 0)) ≤
      h * ((1:ℝ) / p) * (1 / q) + (if p = q then h * (1 / (p:ℝ)) else 0) := by
  by_cases he : p = q
  · subst q
    rw [if_pos rfl]
    have he (d : ℕ) :
        (if p ∣ d then (1:ℝ) else 0) * (if p ∣ d then 1 else 0) =
        (if p ∣ d then (1:ℝ) else 0) := by split_ifs <;> norm_num
    simp_rw [he]
    rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_card, mul_one,
      mul_one_div (h:ℝ) p]
    exact Nat.cast_div_le.trans (le_add_of_nonneg_left (by positivity))
  · have he' (d : ℕ) :
        (if p ∣ d then (1:ℝ) else 0) * (if q ∣ d then 1 else 0) =
        (if p * q ∣ d then (1:ℝ) else 0) := by
      have hh : p * q ∣ d ↔ p ∣ d ∧ q ∣ d :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => ((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [hh]
      by_cases hp : p ∣ d <;> by_cases hq : q ∣ d <;> simp [hp, hq]
    simp_rw [he']
    rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_card, mul_one, if_neg he, add_zero]
    exact Nat.cast_div_le.trans_eq (by push_cast; ring)

private lemma sum_hits_sq (h : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ d ∈ Icc 1 h, ((hits P d).card : ℝ) ^ 2) ≤ h * mass P ^ 2 + h * mass P := by
  have he (d : ℕ) :
      ((hits P d).card : ℝ) = ∑ p ∈ P, (if p ∣ d then (1:ℝ) else 0) := by
    rw [← sum_filter]
    simp [hits]
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ d ∈ Icc 1 h,
        (if p ∣ d then (1:ℝ) else 0) * (if q ∣ d then 1 else 0) := by
      simp_rw [he, pow_two, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((h:ℝ) * (1 / p) * (1 / q) + if p = q then h * (1 / (p:ℝ)) else 0) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => pair_sum h p q (hP p hp) (hP q hq)
    _ = _ := by
      simp_rw [sum_add_distrib, ← mul_sum, sum_ite_eq]
      rw [← sum_mul, ← mul_sum]
      have he : (∑ p ∈ P, if p ∈ P then (h:ℝ) * (1 / p) else 0) = h * mass P := by
        unfold mass
        rw [mul_sum]
        exact sum_congr rfl fun _ hp => if_pos hp
      rw [he]
      unfold mass
      ring

/-- A finite second moment estimate, using one unit of error per prime for the first moment. -/
theorem variance {h : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hc : P.card ≤ h) :
    (∑ d ∈ Icc 1 h, (((hits P d).card : ℝ) - mass P)^2) ≤ 3 * h * mass P := by
  have hm : 0 ≤ mass P := by unfold mass; positivity
  have hlo := sum_hits_lo h P hP
  have hu := sum_hits_sq h P hP
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hh : (P.card : ℝ) ≤ h := by exact_mod_cast hc
  nlinarith [mul_le_mul_of_nonneg_right hh hm, mul_le_mul_of_nonneg_right hlo hm]

theorem small_mass_sum (h : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    (∑ d ∈ Icc 1 h, ∑ p ∈ hits (psIn 0 A) d, log (p:ℝ)) ≤ (h:ℝ) * (2 * (1 + A)) := by
  rw [sum_hits]
  have he := sum_log_div_prime 0 A hA
  rw [sub_zero] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg h))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp0 := (mem_psIn.mp hp).2.1
  exact (mul_le_mul_of_nonneg_right Nat.cast_div_le hp0.le).trans_eq (by ring)

end
end CubeOakleyMo121104

/- Counting choices for a prime in a short logarithmic interval and a second large prime -/
namespace CubeOakleyMo121104
open Real Filter Finset Topology
noncomputable section

lemma union_bound {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {u : α → ℝ} (H : ∀ i ∈ s, ((t i).card : ℝ) ≤ u i) :
    ((s.biUnion t).card : ℝ) ≤ ∑ i ∈ s, u i :=
  le_trans (by exact_mod_cast (card_biUnion_le (s := s) (t := t))) (sum_le_sum H)

lemma uniform_bound {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {v : ℝ} (H : ∀ i ∈ s, ((t i).card : ℝ) ≤ v) :
    ((s.biUnion t).card : ℝ) ≤ s.card * v := by
  simpa using union_bound (u := fun _ => v) H

def pWindow (L A η : ℝ) (r : ℕ) : Finset ℕ :=
  (psIn A (A + 4 * η * L)).filter fun p => L / (4*r) < log p

def qWindow (L : ℝ) (r h m p : ℕ) : Finset ℕ :=
  (h / (m*p)).primesLE.filter fun q => L / (4*r) < log q

def pairs (L A η : ℝ) (r h m : ℕ) : Finset ℕ :=
  (pWindow L A η r).biUnion fun p =>
    (qWindow L r h m p).image fun q => m * p * q

theorem pWindow_sum {L A η : ℝ} {r : ℕ} (hL : 0 < L) (hr : 0 < r)
    (het : 0 < η) (hη : 1 ≤ η * L) :
    (∑ p ∈ pWindow L A η r, (1:ℝ) / p) ≤ 40 * r * η := by
  have h1 : 0 < L / (4*r) := by positivity
  apply le_of_mul_le_mul_left _ h1
  let s := psIn A (A + 4 * η * L)
  calc
    _ ≤ ∑ p ∈ pWindow L A η r, log (p:ℝ) / p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (mem_filter.mp hp).2.le (by positivity)
    _ ≤ ∑ p ∈ s, log (p : ℝ) / p := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (mem_psIn.mp hp).1.one_lt.le
      exact div_nonneg (log_nonneg hp1) (by positivity)
    _ ≤ 2 * (1 + (A + 4*η*L) - A) := sum_log_div_prime _ _ (le_add_of_nonneg_right (by positivity))
    _ ≤ 10 * η * L := by linarith
    _ = _ := by field_simp; ring

theorem qWindow_card {L : ℝ} {r h m p : ℕ} (hL : 0 < L) (hr : 0 < r)
    (hm : 0 < m) (hp : 0 < p) :
    ((qWindow L r h m p).card : ℝ) ≤ (8 * r * h / (m * L)) * (1 / p) := by
  let n := h / (m * p)
  have h1 : 0 < L / (4*r) := by positivity
  apply le_of_mul_le_mul_left _ h1
  calc
    _ = (∑ _ ∈ qWindow L r h m p, L / (4*r)) := by simp [mul_comm]
    _ ≤ ∑ q ∈ qWindow L r h m p, log q :=
      sum_le_sum fun _ hq => (mem_filter.mp hq).2.le
    _ ≤ ∑ q ∈ n.primesLE, log q := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro q hq _
      exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le)
    _ ≤ 2 * n := by
      rw [← Chebyshev.theta_eq_sum_primesLE_log]
      exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith [log_four_lt]) (by positivity))
    _ ≤ 2 * (h / ((m * p : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
    _ = _ := by push_cast; field_simp; ring

theorem pairs_card {L A η : ℝ} {r h m : ℕ} (hL : 0 < L) (hr : 0 < r)
    (het : 0 < η) (hη : 1 ≤ η * L) (hm : 0 < m) :
    ((pairs L A η r h m).card : ℝ) ≤
      (320 * (r:ℝ)^2 * η * h / L) * (1 / m) := by
  unfold pairs
  refine le_trans (union_bound (u := fun (p : ℕ) => (8 * r * h / (m * L)) * (1 / (p:ℝ))) ?_) ?_
  · intro p hp
    have hp0 := (mem_psIn.mp (mem_filter.mp hp).1).1.pos
    exact le_trans (Nat.cast_le.mpr card_image_le) (qWindow_card hL hr hm hp0)
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (pWindow_sum (A := A) hL hr het hη)
      (by positivity : 0 ≤ (8 * r * h / (m * L)))).trans_eq (by ring)

end
end CubeOakleyMo121104

/- Summing over the remaining factor and its subsets of large primes -/
namespace CubeOakleyMo121104
open Real Filter Finset Topology
noncomputable section

def lowerEnd (L η : ℝ) (T : Finset ℕ) : ℝ :=
  (1 / 2 - 3 * η) * L - ∑ p ∈ T, log (p:ℝ)

def choices (L η : ℝ) (r h m : ℕ) (P : Finset ℕ) :=
  (hits P m).powerset.biUnion fun T => pairs L (lowerEnd L η T) η r h m

def gathered (L η : ℝ) (r h : ℕ) (P : Finset ℕ) :=
  ((Icc 1 h).filter fun m => (hits P m).card ≤ r).biUnion fun m => choices L η r h m P

theorem choices_card {L η : ℝ} {r h m : ℕ} {P : Finset ℕ} (hL : 0 < L) (hr : 0 < r)
    (het : 0 < η) (hη : 1 ≤ η * L) (hm : 0 < m) (hc : (hits P m).card ≤ r) :
    ((choices L η r h m P).card : ℝ) ≤
      (320 * (r:ℝ)^2 * 2^r * η * h / L) * (1 / m) := by
  let a := (320 * (r:ℝ)^2 * η * h / L) * (1 / m)
  unfold choices
  refine le_trans (uniform_bound (v := a) (fun _ _ => pairs_card hL hr het hη hm)) ?_
  have hp : (((hits P m).powerset.card) : ℝ) ≤ 2^r := by
    rw [card_powerset]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hc
  exact (mul_le_mul_of_nonneg_right hp (by unfold a; positivity : 0 ≤ a)).trans_eq
    (by unfold a; ring)

theorem gathered_card {L η : ℝ} {r h : ℕ} {P : Finset ℕ} (hL : 1 ≤ L) (hlog : log h ≤ L)
    (hr : 0 < r) (het : 0 < η) (hη : 1 ≤ η * L) :
    ((gathered L η r h P).card : ℝ) ≤ 640 * (r:ℝ)^2 * 2^r * η * h := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  let W := (320 * (r:ℝ)^2 * 2^r * η * h / L)
  have hW : 0 ≤ W := by unfold W; positivity
  unfold gathered
  refine le_trans (union_bound (u := fun (m:ℕ) => W * (1 / m)) ?_) ?_
  · intro m hm
    obtain ⟨ht, hc⟩ := mem_filter.mp hm
    exact choices_card hL0 hr het hη (mem_Icc.mp ht).1 hc
  · rw [← mul_sum]
    have harmonic_bound : (∑ m ∈ Icc 1 h, (1:ℝ) / m) ≤ 2 * L := by
      have hh := harmonic_le_one_add_log h
      rw [harmonic_eq_sum_Icc] at hh
      push_cast at hh
      simp only [one_div]
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ harmonic_bound) hW) ?_
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    · unfold W
      apply le_of_eq
      field_simp
      ring

end
end CubeOakleyMo121104

/- Selecting two large prime factors of a balanced product -/
namespace CubeOakleyMo121104
open Real Filter Finset Topology
noncomputable section

def Bal (L η : ℝ) (d : ℕ) : Prop :=
  ∃ u v : ℕ, d = u * v ∧
    (1 / 2 - η) * L ≤ log u ∧ (1 / 2 - η) * L ≤ log v

def logMass (P : Finset ℕ) (d : ℕ) : ℝ := ∑ p ∈ hits P d, log (p:ℝ)

theorem logMass_mono {a b : ℕ} {A B : ℝ} (hab : a ∣ b) :
    logMass (psIn A B) a ≤ logMass (psIn A B) b := by
  apply sum_le_sum_of_subset_of_nonneg (hit_mono hab)
  intro p hp _
  exact log_nonneg (by exact_mod_cast (mem_psIn.mp (mem_filter.mp hp).1).1.one_lt.le)

theorem logMass_split {A L : ℝ}
    {u : ℕ} (hu : Squarefree u) (huL : log u ≤ L) :
    logMass (psIn 0 A) u + logMass (psIn A L) u = log u := by
  have hu0 := hu.ne_zero
  have he : hits (psIn 0 A) u ∪ hits (psIn A L) u = u.primeFactors := by
    ext p
    simp only [hits, mem_union, mem_filter, mem_psIn, Nat.mem_primeFactors]
    constructor
    · rintro (⟨⟨hp, _⟩, hd⟩ | ⟨⟨hp, _⟩, hd⟩) <;> exact ⟨hp, hd, hu0⟩
    · rintro ⟨hp, hd, _⟩
      have hp0 := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
      by_cases hh : log p ≤ A
      · exact Or.inl ⟨⟨hp, hp0, hh⟩, hd⟩
      · have hpu := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p)
          (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hd : (p:ℝ) ≤ u)
        exact Or.inr ⟨⟨hp, lt_of_not_ge hh, hpu.trans huL⟩, hd⟩
  have hd : Disjoint (hits (psIn 0 A) u) (hits (psIn A L) u) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (mem_psIn.mp (mem_filter.mp hq).1).2.1.not_ge (mem_psIn.mp (mem_filter.mp hp).1).2.2
  unfold logMass
  rw [← sum_union hd, he, ← Real.log_prod (f := fun p : ℕ => (p:ℝ)) (by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hu]

theorem large_factor {A L η : ℝ} {r d u : ℕ}
    (hL : 0 < L) (heta : 0 < η) (hη : η ≤ 1 / 20) (hr : 0 < r)
    (hu : Squarefree u) (hdu : u ∣ d)
    (hu1 : (1 / 2 - η) * L ≤ log u) (hu2 : log u ≤ (1 / 2 + η) * L)
    (hsmall : logMass (psIn 0 A) d ≤ η * L)
    (hcount : (hits (psIn A L) d).card ≤ r) :
    ∃ p ∈ hits (psIn A L) u, L / (4 * r) < log p ∧
      p ∈ pWindow L (lowerEnd L η ((hits (psIn A L) u).erase p)) η r := by
  let P := psIn A L
  have huL := hu2.trans (mul_le_of_le_one_left hL.le (by linarith))
  have hs := (logMass_mono hdu).trans hsmall
  have he := logMass_split (A := A) hu huL
  have hlo : (1 / 2 - 2 * η) * L ≤ logMass P u := by unfold P; linarith
  have hex : ∃ p ∈ hits P u, L / (4 * r) < log p := by
    by_contra! hb
    have hb' := sum_le_card_nsmul (hits P u) (fun p => log (p:ℝ)) _ hb
    rw [nsmul_eq_mul] at hb'
    have hc := (card_le_card (hit_mono hdu)).trans hcount
    have hc' : ((hits P u).card : ℝ) ≤ r := by exact_mod_cast hc
    have hsum : logMass P u ≤ L / 4 := by
      exact (hb'.trans (mul_le_mul_of_nonneg_right hc' (by positivity))).trans_eq (by field_simp)
    nlinarith
  obtain ⟨p, hp, hbig⟩ := hex
  refine ⟨p, hp, hbig, mem_filter.mpr ⟨mem_psIn.mpr ⟨(mem_psIn.mp (mem_filter.mp hp).1).1,
    ?_, ?_⟩, hbig⟩⟩
  · have hsum := sum_erase_add (hits P u) (fun p => log (p:ℝ)) hp
    change (1/2 - 3*η) * L - (∑ q ∈ (hits P u).erase p, log (q:ℝ)) < _
    unfold logMass at hlo
    linarith [mul_pos heta hL]
  · have hsum := sum_erase_add (hits P u) (fun p => log (p:ℝ)) hp
    have hl : 0 ≤ logMass (psIn 0 A) u :=
      sum_nonneg fun q hq => (mem_psIn.mp (mem_filter.mp hq).1).2.1.le
    change _ ≤ (1/2 - 3*η) * L - (∑ q ∈ (hits P u).erase p, log (q:ℝ)) + _
    change _ + logMass P u = _ at he
    unfold logMass at he hl
    linarith

theorem in_gathered {A L η : ℝ} {r h d : ℕ} (hL : 0 < L) (hhL : log h ≤ L)
    (heta : 0 < η) (hη : η ≤ 1 / 20) (hr : 0 < r) (hd : d ≤ h)
    (hsq : Squarefree d) (hbal : Bal L η d)
    (hsmall : logMass (psIn 0 A) d ≤ η * L)
    (hcount : (hits (psIn A L) d).card ≤ r) :
    d ∈ gathered L η r h (psIn A L) := by
  let P := psIn A L
  obtain ⟨u, v, huv, hu, hv⟩ := hbal
  have hdu : u ∣ d := huv.symm ▸ dvd_mul_right _ _
  have hdv : v ∣ d := huv.symm ▸ dvd_mul_left _ _
  have hu' := hsq.squarefree_of_dvd hdu
  have hv' := hsq.squarefree_of_dvd hdv
  have hu0 : 0 < (u:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu'.ne_zero
  have hv0 : 0 < (v:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hv'.ne_zero
  have huvL : log u + log v ≤ L := by
    rw [← Real.log_mul hu0.ne' hv0.ne', ← Nat.cast_mul, ← huv]
    exact (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero)
      (by exact_mod_cast hd)).trans hhL
  obtain ⟨p, hp, _, hpW⟩ := large_factor hL heta hη hr hu' hdu hu (by linarith) hsmall hcount
  obtain ⟨q, hq, hqW, _⟩ := large_factor hL heta hη hr hv' hdv hv (by linarith) hsmall hcount
  obtain ⟨hpP, hpu⟩ := mem_filter.mp hp
  obtain ⟨hqP, hqv⟩ := mem_filter.mp hq
  have pp := (mem_psIn.mp hpP).1
  have pq := (mem_psIn.mp hqP).1
  let m := u / p * (v / q)
  have he : m * p * q = d := by
    calc
      _ = (u / p * p) * (v / q * q) := by unfold m; ring
      _ = _ := by rw [Nat.div_mul_cancel hpu, Nat.div_mul_cancel hqv, huv]
  have hm : m ∣ d := he ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero hsq.ne_zero)
  have hm1 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hm).trans hd
  have hT : (hits P u).erase p ⊆ hits P m := by
    intro t ht
    obtain ⟨htp, ht⟩ := mem_erase.mp ht
    obtain ⟨htP, htu⟩ := mem_filter.mp ht
    have ht' := (Nat.coprime_primes (mem_psIn.mp htP).1 pp).mpr htp
    have ht'' : t ∣ u / p :=
      ht'.dvd_mul_right.mp (by rw [Nat.div_mul_cancel hpu]; exact htu)
    exact mem_filter.mpr ⟨htP, dvd_mul_of_dvd_left ht'' _⟩
  refine mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm0, hm1⟩,
    (card_le_card (hit_mono hm)).trans hcount⟩, ?_⟩
  refine mem_biUnion.mpr ⟨(hits P u).erase p, mem_powerset.mpr hT, ?_⟩
  refine mem_biUnion.mpr ⟨p, hpW, mem_image.mpr ⟨q, mem_filter.mpr ⟨?_, hqW⟩, he⟩⟩
  refine Nat.mem_primesLE.mpr ⟨?_, pq⟩
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos hm0 pp.pos)).mpr (by
    rw [mul_comm, he]
    exact hd)

end
end CubeOakleyMo121104

/- The two exceptional sets in the divisor estimate -/
namespace CubeOakleyMo121104
open Real Filter Finset Topology
noncomputable section

theorem markov_count {h : ℕ} (S : Finset ℕ) (w : ℕ → ℝ) (c : ℝ)
    (hs : S ⊆ Icc 1 h) (hw : ∀ d, 0 ≤ w d) (hc : ∀ d ∈ S, c ≤ w d) :
    S.card * c ≤ ∑ d ∈ Icc 1 h, w d := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum hc).trans (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => hw d))

theorem small_exceptional {h : ℕ} {L η θ : ℝ} (hL : 0 < L)
    (het : 0 < η) (hθ : 0 < θ) (hA : 1 ≤ θ*L) :
    (((Icc 1 h).filter fun d => η*L < logMass (psIn 0 (θ*L)) d).card : ℝ) ≤
      4 * (θ / η) * h := by
  let w := logMass (psIn 0 (θ*L))
  have hw (d : ℕ) : 0 ≤ w d := by
    apply sum_nonneg
    exact fun p hp => (mem_psIn.mp (mem_filter.mp hp).1).2.1.le
  apply le_of_mul_le_mul_right _ (mul_pos het hL)
  refine le_trans (markov_count _ w _ (filter_subset _ _) hw
    (fun _ hd => (mem_filter.mp hd).2.le)) ?_
  refine le_trans (small_mass_sum h _ (mul_pos hθ hL).le) ?_
  calc
    _ ≤ (h:ℝ) * (4 * (θ * L)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

theorem many_exceptional {h r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hPh : P.card ≤ h)
    (hm : mass P ≤ 99/100 * r) (hr : 0 < r) :
    (((Icc 1 h).filter fun d => r < (hits P d).card).card : ℝ) ≤
      30000 / r * h := by
  let w (d : ℕ) := (((hits P d).card : ℝ) - mass P)^2
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (r / 100:ℝ)^2)
  refine le_trans (markov_count _ w _ (filter_subset _ _) (fun d => sq_nonneg _) ?_) ?_
  · intro d hd
    have hrd : (r:ℝ) < (hits P d).card := by exact_mod_cast (mem_filter.mp hd).2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · refine le_trans (variance hP hPh) ?_
    have hm' : mass P ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) r]
    exact (mul_le_mul_of_nonneg_left hm' (by positivity : (0:ℝ) ≤ 3*h)).trans_eq
      (by field_simp; ring)

theorem psIn_mass {r h : ℕ} (hr : 0 < r)
    (hL : 200 ≤ log h)
    (hb : (∑ p ∈ psIn ((100/202)^r * log h) (log h), (1:ℝ) / p) ≤
      (139 / 100) * ((log h)⁻¹ + (log (log h) - log ((100/202)^r * log h)))) :
    mass (psIn ((100/202)^r * log h) (log h)) ≤ 99 / 100 * r := by
  refine hb.trans ?_
  have h0 : 0 < log h := by linarith
  rw [log_mul (by positivity) h0.ne', log_pow, log_div (by norm_num) (by norm_num)]
  have he : log 202 = log 2 + log (101/100) + log 100 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h1 : log 202 - log 100 ≤ 704 / 1000 := by
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : 0 < (101:ℝ)/100)]
  have hi : (log h)⁻¹ ≤ 1/200 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hL
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)]

theorem psIn_card_le {h : ℕ} (hh : 0 < h) (A : ℝ) :
    (psIn A (log h)).card ≤ h := by
  have hs : psIn A (log h) ⊆ Icc 1 h := by
    intro p hp
    obtain ⟨hp, _, hle⟩ := mem_psIn.mp hp
    refine mem_Icc.mpr ⟨hp.pos, ?_⟩
    have he := (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mp hle
    rw [Real.exp_log (by exact_mod_cast hh : 0 < (h:ℝ))] at he
    exact_mod_cast he
  simpa [Nat.card_Icc] using card_le_card hs

end
end CubeOakleyMo121104

/- Sparsity of squarefree integers with nearly equal complementary divisors -/
namespace CubeOakleyMo121104
open Real Filter Finset Topology
noncomputable section

theorem triple_cover {α : Type*} [DecidableEq α] {S E F G : Finset α}
    (hc : ∀ d ∈ S, d ∈ E ∨ d ∈ F ∨ d ∈ G) :
    (S.card : ℝ) ≤ E.card + (F.card + (G.card:ℝ)) := by
  have hs : S ⊆ E ∪ (F ∪ G) :=
    fun d hd => by simpa only [mem_union] using hc d hd
  exact_mod_cast (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le F G) _))

private lemma choose_r {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ((100:ℝ)/201)^r ≤ 1/20 ∧
      4 * (((100:ℝ)/202)^r / ((100:ℝ)/201)^r) ≤ ε/3 ∧
      (30000:ℝ) / r ≤ ε/3 ∧
      640 * (r:ℝ)^2 * 2^r * ((100:ℝ)/201)^r ≤ ε/3 := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 100/201) (by norm_num)
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (100/202)/(100/201)) (by norm_num)
  have h2 := tendsto_const_div_atTop_nhds_zero_nat (30000:ℝ)
  have h3 := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 2 * (100/201)) (by norm_num)
  have he : ∀ᶠ r : ℕ in atTop, 0 < r ∧ ((100:ℝ)/201)^r ≤ 1/20 ∧
      4 * (((100:ℝ)/202)^r / ((100:ℝ)/201)^r) ≤ ε/3 ∧
      (30000:ℝ) / r ≤ ε/3 ∧
      640 * (r:ℝ)^2 * 2^r * ((100:ℝ)/201)^r ≤ ε/3 := by
    filter_upwards [eventually_gt_atTop 0, h0.eventually_le_const (by norm_num : (0:ℝ) < 1/20),
      h1.eventually_le_const (by positivity : 0 < ε/12),
      h2.eventually_le_const (by positivity : 0 < ε/3),
      h3.eventually_le_const (by positivity : 0 < ε / (640*3))] with r hr h0 h1 h2 h3
    rw [div_pow] at h1
    rw [mul_pow] at h3
    exact ⟨hr, h0, by linarith, h2, by linarith⟩
  exact he.exists

/-- Squarefree integers possessing a divisor and complementary divisor of almost equal
logarithmic size form a set of arbitrarily small upper density as the tolerance shrinks. -/
theorem balanced_sparse {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/20 ∧
      ∀ᶠ h : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 h →
        (∀ d ∈ S, Squarefree d ∧ Bal (log h) η d) → (S.card : ℝ) ≤ ε * h := by
  obtain ⟨r, hr, hη, h1, h2, h3⟩ := choose_r hε
  let η := ((100:ℝ)/201)^r
  let θ := ((100:ℝ)/202)^r
  have heta : 0 < η := by unfold η; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ1 : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨η, heta, hη, ?_⟩
  obtain ⟨L₀, _, hp⟩ := reciprocal_primes
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_ge_atTop 200),
    (hlog.const_mul_atTop heta).eventually (eventually_ge_atTop 1),
    (hlog.const_mul_atTop hθ).eventually (eventually_ge_atTop 1),
    (hlog.const_mul_atTop hθ).eventually (eventually_ge_atTop L₀)]
    with h hh hL hηL hθL hA
  intro S hS hcond
  let L := log h
  let P := psIn (θ*L) L
  have hL0 : 0 < L := by unfold L; linarith
  have hL1 : 1 ≤ L := by unfold L; linarith
  have hm : mass P ≤ 99 / 100 * r :=
    psIn_mass hr hL (hp _ _ hA (mul_le_of_le_one_left hL0.le hθ1))
  have hsmall := small_exceptional (h := h) hL0 heta hθ hθL
  have hmany := many_exceptional (P := P) (fun _ hp => (mem_psIn.mp hp).1)
    (psIn_card_le hh _) hm hr
  have hgood := gathered_card (P := P) hL1 (le_refl (log h)) hr heta hηL
  refine le_trans (triple_cover ?_) (le_trans (add_le_add hsmall (add_le_add hmany hgood)) ?_)
  · intro d hd
    have ⟨hsq, hbal⟩ := hcond d hd
    by_cases hsm : logMass (psIn 0 (θ*L)) d ≤ η * L
    · by_cases hma : (hits P d).card ≤ r
      · exact Or.inr (Or.inr (in_gathered hL0 le_rfl heta hη hr
          (mem_Icc.mp (hS hd)).2 hsq hbal hsm hma))
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨hS hd, lt_of_not_ge hma⟩))
    · exact Or.inl (mem_filter.mpr ⟨hS hd, lt_of_not_ge hsm⟩)
  · rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold θ η
    linarith

end
end CubeOakleyMo121104

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-121104.R2.H3.lean#L1644-L1750 (via LTS Wiki)
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
/- Squarefree decomposition and the tail of large square divisors -/
namespace CubeOakleyMo121104
open Finset
open scoped Classical
noncomputable section

-- The next two lemmas are from @malexbrunken's reduction to squarefree twists.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-121104.R1.lean#L21-L54 (via LTS Wiki)
-- Credit: @malexbrunken
lemma exists_squarefree_mul_sq :
    ∀ m : ℕ, 0 < m → ∃ d k : ℕ, 0 < d ∧ 0 < k ∧ Squarefree d ∧ m = d * k ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hsf : Squarefree m
    · exact ⟨m, 1, hm, by decide, hsf, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨r, hr, hnu⟩ := hsf
      have hr_ne0 : r ≠ 0 := by
        intro h0
        subst h0
        simp only [mul_zero, zero_dvd_iff] at hr
        omega
      have hr_gt1 : 1 < r := by
        have hne1 : r ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
        omega
      obtain ⟨q, hq⟩ := hr
      have hq_pos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        simp at hq
        omega
      have hq_lt : q < m := by
        have hr2 : 2 ≤ r * r := by nlinarith
        nlinarith
      obtain ⟨d, k, hd, hk, hdsf, hqeq⟩ := ih q hq_lt hq_pos
      refine ⟨d, r * k, hd, Nat.mul_pos (by omega) hk, hdsf, ?_⟩
      rw [hq, hqeq]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-121104.R1.lean#L55-L93 (via LTS Wiki)
-- Credit: @malexbrunken
private lemma telescoping_inv_sq_le (K h : ℕ) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc (K + 1) h, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 / (K : ℝ) := by
  by_cases hle : h < K + 1
  · have hemp : Finset.Icc (K + 1) h = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hstep : ∀ k ∈ Finset.Icc (K + 1) h,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      rw [div_sub_div _ _ hkm.ne' hkr.ne']
      rw [show (1 : ℝ) * (k : ℝ) - ((k : ℝ) - 1) * 1 = 1 by ring]
      rw [div_le_div_iff₀ (sq_pos_of_pos hkr) (mul_pos hkm hkr)]
      nlinarith
    calc
      (∑ k ∈ Finset.Icc (K + 1) h, (1 : ℝ) / ((k : ℝ) ^ 2))
        ≤ ∑ k ∈ Finset.Icc (K + 1) h, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / (K : ℝ) - 1 / (h : ℝ) := by
          have hKh : K + 1 ≤ h := by omega
          clear hle hstep
          induction h, hKh using Nat.le_induction with
          | base =>
            simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_add, Nat.cast_one,
              add_sub_cancel_right]
          | succ n hn ih =>
            rw [Finset.sum_Icc_succ_top (by omega : K + 1 ≤ n + 1), ih]
            simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
            ring
      _ ≤ 1 / (K : ℝ) := by
          have hh : (0 : ℝ) ≤ 1 / (h : ℝ) := by positivity
          linarith

def largeSquare (h K : ℕ) : Finset ℕ :=
  (Icc 1 h).filter fun m => ∃ k : ℕ, K < k ∧ k ^ 2 ∣ m

lemma largeSquare_card (h K : ℕ) (hK : 1 ≤ K) :
    ((largeSquare h K).card : ℝ) ≤ (h:ℝ) / K := by
  let A (k : ℕ) := (Icc 1 h).filter (k^2 ∣ ·)
  have hs : largeSquare h K ⊆ (Icc (K+1) h).biUnion A := by
    intro m hm
    obtain ⟨hm, k, hk, hd⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmh⟩ := mem_Icc.mp hm
    have hkh := (Nat.le_of_dvd hm1 hd).trans hmh
    have hkle : k ≤ h := by nlinarith
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk, hkle⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmh⟩, hd⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum, div_eq_mul_one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (telescoping_inv_sq_le K h hK) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [show (A k).card = h / k^2 from multiples_card _ _, mul_one_div]
  exact Nat.cast_div_le.trans_eq (by push_cast; rfl)

end
end CubeOakleyMo121104

/- The divisor window and the small-kernel count -/
namespace CubeOakleyMo121104
open Real Filter Finset Topology
open scoped Classical
noncomputable section

lemma log_nat_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : log a ≤ log b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

lemma log_nat_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    log ((a * b : ℕ) : ℝ) = log a + log b := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma log_nat_sq (a : ℕ) : log ((a ^ 2 : ℕ) : ℝ) = 2 * log a := by
  rw [Nat.cast_pow, Real.log_pow]; norm_num

/-- The growth hypothesis on `B` in logarithmic form. -/
lemma log_bound (B : ℕ → ℕ)
    (hB : ∀ k : ℕ, 0 < k → ∀ᶠ h : ℕ in atTop, B h ^ (2*k) ≤ h ^ (k+1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℕ in atTop, log (B h) ≤ (1/2 + δ) * log h := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk0 : (0:ℝ) < k := (by positivity : (0:ℝ) < 1 / δ).trans hk
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hkδ : 1 < k * δ := (div_lt_iff₀ hδ).mp hk
  filter_upwards [hB k hk1, eventually_ge_atTop 1] with h hh hh1
  have hh1' : (1:ℝ) ≤ h := by exact_mod_cast hh1
  have hX : 0 ≤ log h := Real.log_nonneg hh1'
  rcases Nat.eq_zero_or_pos (B h) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  have hr : ((B h : ℕ) : ℝ) ^ (2*k) ≤ (h:ℝ) ^ (k+1) := by exact_mod_cast hh
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2 * k)
  nlinarith [mul_le_mul_of_nonneg_right hkδ.le hX, mul_nonneg (mul_nonneg hk0.le hδ.le) hX]

/-- A divisor of `L * (s * k^2)` near the square root forces a balanced factorization of `s`. -/
lemma bal_of_dvd {L Q s k u : ℕ} {X η : ℝ} (hL : 0 < L) (hs : 0 < s) (hk : 0 < k)
    (hkQ : k ≤ Q) (hdvd : u ∣ L * (s * k ^ 2))
    (hη : 0 ≤ η * X)
    (hC : log ((L * Q ^ 2 : ℕ) : ℝ) ≤ η / 20 * X)
    (hlo : (1/2 - 8 * (η / 20)) * X ≤ log u)
    (hhi : log u ≤ (1/2 + η / 20) * X)
    (hd : X - η / 20 * X ≤ log ((s * k ^ 2 : ℕ) : ℝ)) :
    Bal X η s := by
  have hC0 : 0 < L * k ^ 2 := by positivity
  have hdvd' : u ∣ s * (L * k ^ 2) := by
    rwa [show s * (L * k ^ 2) = L * (s * k ^ 2) by ring]
  obtain ⟨a, w, ha, hw, haw⟩ := Nat.dvd_mul.mp hdvd'
  obtain ⟨v, hv⟩ := ha
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at haw; omega)
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at haw; omega)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv; omega)
  have h1 : log u = log a + log w := by rw [← haw, log_nat_mul ha0 hw0]
  have h2 : log s = log a + log v := by rw [hv, log_nat_mul ha0 hv0]
  have h3 : log w ≤ log ((L * Q ^ 2 : ℕ) : ℝ) :=
    log_nat_le hw0 ((Nat.le_of_dvd hC0 hw).trans (by gcongr))
  have h4 : log ((k ^ 2 : ℕ) : ℝ) ≤ log ((L * Q ^ 2 : ℕ) : ℝ) :=
    log_nat_le (by positivity) ((Nat.le_mul_of_pos_left _ hL).trans (by gcongr))
  have h5 : 0 ≤ log w := Real.log_natCast_nonneg w
  rw [log_nat_mul hs (by positivity)] at hd
  exact ⟨a, v, hv, by linarith, by linarith⟩

def balSet (h : ℕ) (η : ℝ) : Finset ℕ :=
  (Icc 1 h).filter fun s => Squarefree s ∧ Bal (log h) η s

def balCover (h Q : ℕ) (η : ℝ) : Finset ℕ :=
  (Icc 1 Q ×ˢ balSet h η).image fun ks => ks.2 * ks.1 ^ 2

lemma balCover_card (h Q : ℕ) (η : ℝ) :
    ((balCover h Q η).card : ℝ) ≤ Q * ((balSet h η).card : ℝ) := by
  have := card_image_le (s := Icc 1 Q ×ˢ balSet h η) (f := fun ks => ks.2 * ks.1 ^ 2)
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at this
  exact_mod_cast this

/-- Integers up to `B` of the form `u * t^2` with `u ≤ K`. -/
lemma kernel_card (B K M : ℕ) (hM : 1 ≤ M) (S : Finset ℕ)
    (hS : ∀ b ∈ S, b ∈ Icc 1 B ∧ ∃ u t : ℕ, u ≤ K ∧ b = u * t ^ 2) :
    (S.card : ℝ) ≤ K * M + (B : ℝ) / M := by
  let P := (Icc 1 K ×ˢ Icc 1 M).image fun ut => ut.1 * ut.2 ^ 2
  have hP : (P.card : ℝ) ≤ K * M := by
    have := card_image_le (s := Icc 1 K ×ˢ Icc 1 M) (f := fun ut => ut.1 * ut.2 ^ 2)
    rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel,
      Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hsub : S ⊆ P ∪ largeSquare B M := by
    intro b hb
    obtain ⟨hbI, u, t, hu, rfl⟩ := hS b hb
    have hb0 : 0 < u * t ^ 2 := (mem_Icc.mp hbI).1
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hb0)
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hb0)
    by_cases ht : t ≤ M
    · exact mem_union_left _ (mem_image.mpr
        ⟨(u, t), mem_product.mpr ⟨mem_Icc.mpr ⟨hu0, hu⟩, mem_Icc.mpr ⟨ht0, ht⟩⟩, rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hbI, t, lt_of_not_ge ht, dvd_mul_left _ _⟩)
  refine le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  exact add_le_add hP (largeSquare_card B M hM)

/-- Real arithmetic for the small-kernel term. -/
lemma kernel_arith {R T B K M N : ℝ} (hR : 1 ≤ R) (hT : 2 ≤ T) (hB0 : 0 ≤ B)
    (hB : B ≤ R * T) (hK : K ≤ R / T ^ 8) (hM1 : T ^ 3 ≤ M) (hM2 : M ≤ T ^ 4)
    (hN : N ≤ K * M + B / M) : (B + 1) * N ≤ 4 * (R * R) / T := by
  have hT0 : 0 < T := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM1
  have e1 : K * M ≤ R / T ^ 2 := by
    calc K * M ≤ R / T ^ 8 * M := mul_le_mul_of_nonneg_right hK hM0.le
      _ ≤ R / T ^ 8 * T ^ 4 := mul_le_mul_of_nonneg_left hM2 (by positivity)
      _ ≤ R / T ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : T ^ 4 * T ^ 2 ≤ T ^ 8 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
        calc R * T ^ 4 * T ^ 2 = R * (T ^ 4 * T ^ 2) := by ring
          _ ≤ R * T ^ 8 := mul_le_mul_of_nonneg_left this (by linarith)
  have e2 : B / M ≤ R / T ^ 2 := by
    calc B / M ≤ R * T / T ^ 3 := div_le_div₀ (by positivity) hB (by positivity) hM1
      _ = R / T ^ 2 := by field_simp
  have e3 : B + 1 ≤ 2 * (R * T) := by nlinarith
  calc (B + 1) * N ≤ (B + 1) * (2 * (R / T ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ 2 * (R * T) * (2 * (R / T ^ 2)) := mul_le_mul_of_nonneg_right e3 (by positivity)
    _ = 4 * (R * R) / T := by field_simp; ring

/-- The estimate at a fixed large `h`. -/
lemma window_at (L Q B h : ℕ) {η ε : ℝ} (hL : 0 < L) (hQ : 1 ≤ Q) (hh : 1 ≤ h)
    (hη : 0 < η) (hη' : η ≤ 1/20) (hε : 0 < ε) (hQε : 8 ≤ Q * ε)
    (hT : 2 ≤ exp (η / 20 * log h)) (hTε : 32 ≤ exp (η / 20 * log h) * ε)
    (hC : log ((L * Q ^ 2 : ℕ) : ℝ) ≤ η / 20 * log h)
    (hB : log B ≤ (1/2 + η / 20) * log h)
    (hbal : ∀ S : Finset ℕ, S ⊆ Icc 1 h →
      (∀ d ∈ S, Squarefree d ∧ Bal (log h) η d) → (S.card : ℝ) ≤ ε / (4 * Q) * h)
    (S₁ S₂ : ℕ → Finset ℕ)
    (h₁ : ∀ K d, d ∈ S₁ K → d ∈ Icc 1 h ∧ ∃ u : ℕ, K < u ∧ u ≤ B ∧ u ∣ L * d)
    (h₂ : ∀ K b, b ∈ S₂ K → b ∈ Icc 1 B ∧ ∃ u t : ℕ, u ≤ K ∧ b = u * t ^ 2) :
    ∃ K : ℕ, ((((S₁ K).card + (B + 1) * (S₂ K).card : ℕ) : ℝ) / (h : ℝ)) < ε := by
  set X := log h with hXdef
  set c := η / 20 with hcdef
  set T := exp (c * X) with hTdef
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0:ℝ) < h := by linarith
  have hX : 0 ≤ X := Real.log_nonneg hh1
  have hc : 0 < c := by positivity
  have hcX : 0 ≤ c * X := by positivity
  have hT0 : 0 < T := exp_pos _
  have hlogT : log T = c * X := log_exp _
  set R := exp (X / 2) with hRdef
  have hRR : R * R = h := by
    rw [hRdef, ← exp_add, add_halves, hXdef, exp_log hh0]
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
  set Y := exp ((1/2 - 8 * c) * X) with hYdef
  have hY0 : 0 < Y := exp_pos _
  have hY : Y = R / T ^ 8 := by
    rw [hYdef, hRdef, hTdef, ← exp_nat_mul, ← exp_sub]; congr 1; push_cast; ring
  set K := ⌊Y⌋₊ with hKdef
  refine ⟨K, ?_⟩
  rw [div_lt_iff₀ hh0]
  -- small-kernel term
  have hBR : (B : ℝ) ≤ R * T := by
    have e : R * T = exp ((1/2 + c) * X) := by
      rw [hRdef, hTdef, ← exp_add]; congr 1; ring
    rw [e]
    rcases Nat.eq_zero_or_pos B with h0 | hpos
    · rw [h0, Nat.cast_zero]; positivity
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp hB
  set M := ⌈T ^ 3⌉₊ with hMdef
  have hM1 : T ^ 3 ≤ M := Nat.le_ceil _
  have hT3 : (1:ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
  have hM : 1 ≤ M := by exact_mod_cast hT3.trans hM1
  have hM2 : (M : ℝ) ≤ T ^ 4 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ T ^ 3 by positivity)
    rw [← hMdef] at this
    nlinarith
  have hK : (K : ℝ) ≤ R / T ^ 8 := hY ▸ Nat.floor_le hY0.le
  have hsecond : ((B : ℝ) + 1) * (S₂ K).card ≤ 4 * h / T := by
    rw [← hRR]
    exact kernel_arith hR hT (by positivity) hBR hK hM1 hM2 (kernel_card B K M hM _ (h₂ K))
  -- divisor window term
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hE : ((Icc 1 ⌊(h : ℝ) / T⌋₊).card : ℝ) ≤ h / T := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hF := largeSquare_card h Q hQ
  have hS : ((balSet h η).card : ℝ) ≤ ε / (4 * Q) * h :=
    hbal _ (filter_subset _ _) (fun _ hd => (mem_filter.mp hd).2)
  have hG : ((balCover h Q η).card : ℝ) ≤ ε * h / 4 :=
    (balCover_card h Q η).trans ((mul_le_mul_of_nonneg_left hS hQ0.le).trans_eq
      (by field_simp))
  have hfirst : ((S₁ K).card : ℝ) ≤ h / T + (h / Q + ε * h / 4) := by
    refine le_trans (triple_cover ?_) (add_le_add hE (add_le_add hF hG))
    intro d hd
    obtain ⟨hdI, u, huK, huB, hud⟩ := h₁ K d hd
    obtain ⟨hd0, hdh⟩ := mem_Icc.mp hdI
    by_cases hsmall : (d : ℝ) ≤ h / T
    · exact Or.inl (mem_Icc.mpr ⟨hd0, (Nat.le_floor_iff (by positivity)).mpr hsmall⟩)
    obtain ⟨s, k, hs, hk, hsf, rfl⟩ := exists_squarefree_mul_sq d hd0
    by_cases hkQ : k ≤ Q
    swap
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hdI, k, lt_of_not_ge hkQ, dvd_mul_left _ _⟩))
    refine Or.inr (Or.inr (mem_image.mpr ⟨(k, s), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hk, hkQ⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨hs, ?_⟩, hsf, ?_⟩⟩, rfl⟩))
    · exact (Nat.le_of_dvd hd0 (dvd_mul_right _ _)).trans hdh
    have hu0 : 0 < u := lt_of_le_of_lt (Nat.zero_le _) huK
    have hlo : (1/2 - 8 * c) * X ≤ log u := by
      rw [← log_exp ((1/2 - 8 * c) * X)]
      exact Real.log_le_log hY0 ((Nat.floor_lt hY0.le).mp huK).le
    have hhi : log u ≤ (1/2 + c) * X := (log_nat_le hu0 huB).trans hB
    have hdl : X - c * X ≤ log ((s * k ^ 2 : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity : (0:ℝ) < h / T) (lt_of_not_ge hsmall).le
      rwa [log_div hh0.ne' hT0.ne', hlogT] at this
    exact bal_of_dvd hL hs hk hkQ hud (by positivity) hC hlo hhi hdl
  have a1 : (h : ℝ) / T ≤ ε * h / 32 := by
    rw [div_le_div_iff₀ hT0 (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hTε hh0.le]
  have a2 : (h : ℝ) / Q ≤ ε * h / 8 := by
    rw [div_le_div_iff₀ hQ0 (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hQε hh0.le]
  rw [mul_div_assoc] at hsecond
  have a3 : 0 < ε * h := by positivity
  push_cast
  linarith

theorem window_sparse (L : ℕ) (B : ℕ → ℕ) (hL : 0 < L)
    (hB : ∀ k : ℕ, 0 < k → ∀ᶠ h : ℕ in atTop, B h ^ (2*k) ≤ h ^ (k+1))
    (ε : ℝ) (hε : 0 < ε) (S₁ S₂ : ℕ → ℕ → Finset ℕ)
    (h₁ : ∀ h K d, d ∈ S₁ h K → d ∈ Icc 1 h ∧ ∃ u : ℕ, K < u ∧ u ≤ B h ∧ u ∣ L * d)
    (h₂ : ∀ h K b, b ∈ S₂ h K → b ∈ Icc 1 (B h) ∧ ∃ u t : ℕ, u ≤ K ∧ b = u * t ^ 2) :
    ∀ᶠ h : ℕ in atTop, ∃ K : ℕ,
      ((((S₁ h K).card + (B h + 1) * (S₂ h K).card : ℕ) : ℝ) / (h : ℝ)) < ε := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (8 / ε)
  have hQ0 : (0:ℝ) < Q := (by positivity : (0:ℝ) < 8 / ε).trans hQ
  have hQ1 : 1 ≤ Q := Nat.cast_pos.mp hQ0
  have hQε : 8 ≤ Q * ε := ((div_lt_iff₀ hε).mp hQ).le
  obtain ⟨η, hη, hη', hbal⟩ := balanced_sparse (by positivity : 0 < ε / (4 * Q))
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL' := hlog.const_mul_atTop (by positivity : 0 < η / 20)
  have hT := Real.tendsto_exp_atTop.comp hL'
  filter_upwards [eventually_ge_atTop 1,
    hL'.eventually (eventually_ge_atTop (log ((L * Q ^ 2 : ℕ) : ℝ))),
    hT.eventually (eventually_ge_atTop 2), hT.eventually (eventually_ge_atTop (32 / ε)),
    log_bound B hB (by positivity : 0 < η / 20), hbal] with h hh hC ht ht' hb hs
  exact window_at L Q (B h) h hL hQ1 hh hη hη' hε hQε ht ((div_le_iff₀ hε).mp ht')
    hC hb hs (S₁ h) (S₂ h) (h₁ h) (h₂ h)

end
end CubeOakleyMo121104

open scoped Classical in
theorem OMA.solution : OMA.R_mo_121104_R1_H2_R2.H2 := by
  intro L B hL hB ε hε
  exact CubeOakleyMo121104.window_sparse L B hL hB ε hε _ _
    (fun _ _ _ hd => Finset.mem_filter.mp hd) (fun _ _ _ hb => Finset.mem_filter.mp hb)
