import OMAStatements.S_oeis_a360425_c3

/-!
Disproof of the conjectured asymptotic law for OEIS A360425 (the indices of strict records of
Pillai's arithmetical function `P(m) = ∑_{k=1..m} gcd(k, m)`):
`n ~ 6 * (log (sqrt (a(n)))) ^ (7 / 4) + 1` as `n → ∞`.

Method (elementary and unconditional, using Chebyshev's bounds for primes in `(x, 4 * x]`):
1. Using multiplicativity of `P(m) / m = ∏_{p^e ‖ m} (1 + e * (1 - 1 / p))`, define the marginal
   logarithmic slopes `Delta p e` and superior Pillai numbers `N_sup ε` maximizing
   `log P(m) - (1 + ε) * log m`.
2. On the interval `J = [phi (4 * x), phi x]` where `phi t = log (2 - 1 / t) / log t`, the number
   of higher-exponent slopes `Delta p e` (`e ≥ 1`) in `J` is `O(x ^ (3 / 5))`.
3. Partition `J` into `M = ⌊50000 * (log (4 * x)) ^ 2 * (4 * x) ^ (3 / 5)⌋` equal bins and discard
   bins within `K + 2` bins of the boundary or any higher-exponent slope (`K = ⌈40 * log (4 * x)⌉`).
   By Chebyshev's prime bound, at least `x / (2 * log (4 * x))` primes in `(x, 4 * x]` lie in good
   bins.
4. For every good bin containing `k` primes and each split `j ∈ {1, ..., k - 1}`, choosing the
   midpoint slope `ε` between the `j`-th and `(j + 1)`-th primes produces `j * (k - j)` strict
   records in `(N_sup ε, N_sup ε * exp U]` via single-prime swaps `N_sup ε * q / p`, with pairwise
   disjoint intervals all contained in `[1, exp (8 * x)]`.
5. Summing `j * (k - j)` gives `k * (k ^ 2 - 1) / 6` per good bin; Jensen's inequality for cubes
   yields at least `10 ^ (-14) * x ^ (9 / 5) / (log (4 * x)) ^ 7 - x` strict records up to
   `exp (8 * x)` for all large `x`. Since `9 / 5 > 7 / 4`, this contradicts the conjectured
   asymptotic `n ~ 6 * (log (sqrt (a(n)))) ^ (7 / 4) + 1`.
-/

namespace OMA.P_oeis_a360425_c3
open OMA.S_oeis_a360425_c3 Finset Real

/-! Part 1: Pillai multiplicativity and logarithmic factorization -/

lemma pillai_range (n : ℕ) : pillai n = ∑ k ∈ range n, Nat.gcd n k := by
  have h1 : ∑ k ∈ range (n + 1), Nat.gcd n k = ∑ k ∈ range n, Nat.gcd n k + n := by
    rw [sum_range_succ, Nat.gcd_self]
  have h2 : ∑ k ∈ range (n + 1), Nat.gcd n k = pillai n + n := by
    rw [sum_range_succ', Nat.gcd_zero_right, pillai, add_left_inj]
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun i _ => ?_
    rw [Nat.gcd_comm]; ring_nf
  omega

lemma pillai_div (n : ℕ) : pillai n = ∑ d ∈ n.divisors, d * Nat.totient (n / d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pillai]
  rw [pillai_range, ← sum_fiberwise_of_maps_to (g := fun k => Nat.gcd n k) (t := n.divisors)]
  · refine sum_congr rfl fun d hd => ?_
    rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
    rw [sum_congr rfl (g := fun _ => d) (fun x hx => (mem_filter.1 hx).2), sum_const, smul_eq_mul,
      mul_comm]
  · intro k _
    exact Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left _ _, hn.ne'⟩

def T : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩

lemma T_mult : T.IsMultiplicative :=
  ⟨rfl, fun h => Nat.totient_mul h⟩

lemma pillai_eq (n : ℕ) : pillai n = (ArithmeticFunction.id * T) n := by
  rw [pillai_div, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => ArithmeticFunction.id x * T y)]
  rfl

lemma pillai_mul {m n : ℕ} (h : Nat.Coprime m n) : pillai (m * n) = pillai m * pillai n := by
  simp only [pillai_eq]
  exact (ArithmeticFunction.isMultiplicative_id.mul T_mult).map_mul_of_coprime h

lemma pillai_pow_aux {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pillai (p ^ k) = ∑ i ∈ range (k + 1), p ^ (k - i) * Nat.totient (p ^ i) := by
  rw [pillai_eq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun x y => ArithmeticFunction.id x * T y),
    Nat.divisors_prime_pow hp, sum_map]
  refine sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk, ArithmeticFunction.id_apply]
  rw [Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]
  rfl

lemma pillai_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pillai (p ^ (k + 1)) = p * pillai (p ^ k) + p ^ k * (p - 1) := by
  rw [pillai_pow_aux hp, pillai_pow_aux hp, sum_range_succ, Nat.sub_self, pow_zero, one_mul,
    Nat.totient_prime_pow_succ hp, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring

lemma pillai_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p * pillai (p ^ k) + k * p ^ k = (k + 1) * p ^ (k + 1) := by
  induction k with
  | zero => simp [pillai]
  | succ k ih =>
    rw [pillai_pow_succ hp]
    have h1 : 1 ≤ p := hp.one_lt.le
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    rw [pow_succ] at ih ⊢
    rw [pow_succ]
    zify at ih ⊢
    linear_combination ((q : ℤ) + 1) * ih

lemma pillai_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p * pillai (p ^ e) = p ^ e * (e * (p - 1) + p) := by
  have h := pillai_pow hp e
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ] at h
  zify at h ⊢
  linear_combination h

lemma pillai_ge (n : ℕ) : n ≤ pillai n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [pillai_range]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ']
  simp

lemma pillai_pos {n : ℕ} (hn : 0 < n) : 0 < pillai n :=
  lt_of_lt_of_le hn (pillai_ge n)

lemma first_above (B : ℕ) : ∃ m, IsRecord m ∧ (∀ j < m, pillai j ≤ B) ∧ B < pillai m := by
  have h : ∃ m, B < pillai m := ⟨B + 1, lt_of_lt_of_le (Nat.lt_succ_self B) (pillai_ge _)⟩
  classical
  refine ⟨Nat.find h, ⟨?_, fun j _ hj => ?_⟩, fun j hj => ?_, Nat.find_spec h⟩
  · by_contra h0
    have : Nat.find h = 0 := by omega
    have h1 := Nat.find_spec h
    rw [this] at h1
    simp [pillai] at h1
  · exact lt_of_le_of_lt (Nat.le_of_not_lt (Nat.find_min h hj)) (Nat.find_spec h)
  · exact Nat.le_of_not_lt (Nat.find_min h hj)

lemma rec_infinite : (Set.ofPred IsRecord).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨m, hm, _, hlt⟩ := first_above (∑ j ∈ range (N + 1), pillai j)
  refine ⟨m, hm, ?_⟩
  by_contra hc
  have : pillai m ≤ ∑ j ∈ range (N + 1), pillai j :=
    single_le_sum (f := pillai) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  omega

/-- Local Pillai ratio factor `P(p^e) / p^e = 1 + e * (1 - 1/p)`. -/
noncomputable def gPrime (p e : ℕ) : ℝ :=
  1 + (e : ℝ) * (1 - 1 / (p : ℝ))

lemma gPrime_zero (p : ℕ) : gPrime p 0 = 1 := by simp [gPrime]

lemma gPrime_one {p : ℕ} : gPrime p 1 = 2 - 1 / (p : ℝ) := by
  simp [gPrime]; ring

lemma gPrime_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < gPrime p e := by
  unfold gPrime
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have h1 : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hp1
  positivity

lemma pillai_prime_pow_div {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (pillai (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ) = gPrime p e := by
  have hnat := pillai_prime_pow hp e
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpepos : (0 : ℝ) < (p : ℝ) ^ e := by positivity
  have hreal : (p : ℝ) * (pillai (p ^ e) : ℝ) =
      (p : ℝ) ^ e * ((e : ℝ) * ((p : ℝ) - 1) + (p : ℝ)) := by
    have h1 : 1 ≤ p := hp.one_lt.le
    have hnat' : ((p * pillai (p ^ e) : ℕ) : ℝ) = ((p ^ e * (e * (p - 1) + p) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub h1] at hnat'
    exact hnat'
  unfold gPrime
  push_cast
  field_simp
  nlinarith

lemma pillai_prod_prime_pow {S : Finset ℕ} {f : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    pillai (∏ p ∈ S, p ^ f p) = ∏ p ∈ S, pillai (p ^ f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pillai]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have haP : a.Prime := hS a (mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact ((Nat.coprime_primes haP (hsP p hp)).2 hne).pow _ _
    rw [pillai_mul hcop, ih hsP]

lemma pillai_div_eq_prod {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ}
    (hSm : m.primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    (pillai m : ℝ) / (m : ℝ) = ∏ p ∈ S, gPrime p (m.factorization p) := by
  have hm_eq : m = ∏ p ∈ S, p ^ m.factorization p := by
    have h1 := (Nat.prod_factorization_pow_eq_self hm).symm
    rw [Finsupp.prod] at h1
    conv_lhs => rw [h1]
    refine Finset.prod_subset (f := fun p => p ^ m.factorization p)
      (by simpa [Nat.support_factorization] using hSm) ?_
    intro p _ hp
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.1 hp
    simp [h0]
  conv_lhs => rw [hm_eq]
  rw [pillai_prod_prime_pow hSp]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have := pillai_prime_pow_div (hSp p hp) (m.factorization p)
  simpa using this

lemma log_pillai_sub_log_eq_sum {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ}
    (hSm : m.primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    Real.log (pillai m : ℝ) - Real.log (m : ℝ) =
      ∑ p ∈ S, Real.log (gPrime p (m.factorization p)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hppos : (0 : ℝ) < (pillai m : ℝ) := by exact_mod_cast pillai_pos (Nat.pos_of_ne_zero hm)
  rw [← Real.log_div hppos.ne' hmpos.ne', pillai_div_eq_prod hm hSm hSp]
  rw [Real.log_prod]
  intro p hp
  exact (gPrime_pos (hSp p hp).two_le _).ne'

lemma log_nat_eq_sum {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ}
    (hSm : m.primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    Real.log (m : ℝ) = ∑ p ∈ S, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hm_eq : m = ∏ p ∈ S, p ^ m.factorization p := by
    have h1 := (Nat.prod_factorization_pow_eq_self hm).symm
    rw [Finsupp.prod] at h1
    conv_lhs => rw [h1]
    refine Finset.prod_subset (f := fun p => p ^ m.factorization p)
      (by simpa [Nat.support_factorization] using hSm) ?_
    intro p _ hp
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.1 hp
    simp [h0]
  conv_lhs => rw [hm_eq]
  have hpe : ∀ p ∈ S, ((p ^ m.factorization p : ℕ) : ℝ) = (p : ℝ) ^ m.factorization p := by
    intro p _; push_cast; rfl
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [hpe p hp, Real.log_pow]
  · intro p hp
    rw [hpe p hp]
    exact pow_ne_zero _ (by exact_mod_cast (hSp p hp).ne_zero)

/-! Part 2: Marginal slopes `Delta`, `phi`, and superior Pillai numbers `N_sup` -/

noncomputable def Delta (p e : ℕ) : ℝ :=
  Real.log (gPrime p (e + 1) / gPrime p e) / Real.log (p : ℝ)

noncomputable def phi (y : ℝ) : ℝ :=
  Real.log (2 - 1 / y) / Real.log y

lemma Delta_zero_eq_phi {p : ℕ} : Delta p 0 = phi (p : ℝ) := by
  simp [Delta, phi, gPrime_zero, gPrime_one]

lemma gPrime_ratio_eq {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    gPrime p (e + 1) / gPrime p e = 1 + (1 - 1 / (p : ℝ)) / gPrime p e := by
  have hpos := gPrime_pos hp e
  have hadd : gPrime p (e + 1) = gPrime p e + (1 - 1 / (p : ℝ)) := by
    unfold gPrime; push_cast; ring
  rw [hadd, add_div, div_self hpos.ne']

lemma gPrime_lt_succ {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : gPrime p e < gPrime p (e + 1) := by
  unfold gPrime
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : 0 < 1 - 1 / (p : ℝ) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  push_cast; linarith

lemma Delta_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < Delta p e := by
  unfold Delta
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hrat : 1 < gPrime p (e + 1) / gPrime p e := by
    rw [one_lt_div (gPrime_pos hp e)]
    exact gPrime_lt_succ hp e
  exact div_pos (Real.log_pos hrat) hlp

lemma Delta_strictAnti {p : ℕ} (hp : 2 ≤ p) : StrictAnti (Delta p) := by
  refine strictAnti_nat_of_succ_lt fun e => ?_
  unfold Delta
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  apply div_lt_div_of_pos_right _ hlp
  apply Real.log_lt_log
  · exact div_pos (gPrime_pos hp _) (gPrime_pos hp _)
  · rw [gPrime_ratio_eq hp (e + 1), gPrime_ratio_eq hp e]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hlt : gPrime p e < gPrime p (e + 1) := gPrime_lt_succ hp e
    linarith [div_lt_div_of_pos_left h1 (gPrime_pos hp e) hlt]

lemma gPrime_ratio_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    gPrime p (e + 1) / gPrime p e < ((e : ℝ) + 2) / ((e : ℝ) + 1) := by
  have hpos := gPrime_pos hp e
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlt1 : 1 - 1 / (p : ℝ) < 1 := by
    have : 0 < 1 / (p : ℝ) := by positivity
    linarith
  rw [div_lt_div_iff₀ hpos (by positivity)]
  unfold gPrime
  push_cast
  nlinarith

lemma Delta_lt_div {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    Delta p e < 1 / (((e : ℝ) + 1) * Real.log (p : ℝ)) := by
  unfold Delta
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have h1 : gPrime p (e + 1) / gPrime p e < 1 + 1 / ((e : ℝ) + 1) := by
    calc gPrime p (e + 1) / gPrime p e < ((e : ℝ) + 2) / ((e : ℝ) + 1) := gPrime_ratio_lt hp e
      _ = 1 + 1 / ((e : ℝ) + 1) := by field_simp; ring
  have h2 : Real.log (gPrime p (e + 1) / gPrime p e) < Real.log (1 + 1 / ((e : ℝ) + 1)) :=
    Real.log_lt_log (div_pos (gPrime_pos hp _) (gPrime_pos hp _)) h1
  have h3 : Real.log (1 + 1 / ((e : ℝ) + 1)) ≤ 1 / ((e : ℝ) + 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((e : ℝ) + 1) by positivity)
    linarith
  have h4 : Real.log (gPrime p (e + 1) / gPrime p e) < 1 / ((e : ℝ) + 1) :=
    lt_of_lt_of_le h2 h3
  rw [lt_div_iff₀ (by positivity)] at h4
  rw [div_lt_div_iff₀ hlp (by positivity)]
  nlinarith

lemma Delta_lt_of_ge {p : ℕ} (hp : 2 ≤ p) {e k : ℕ} (hek : k ≤ e) :
    Delta p e < Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) / Real.log (p : ℝ) := by
  have h1 : Delta p e ≤ Delta p k := (Delta_strictAnti hp).antitone hek
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  refine lt_of_le_of_lt h1 ?_
  unfold Delta
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (div_pos (gPrime_pos hp _) (gPrime_pos hp _)) (gPrime_ratio_lt hp k)) hlp

lemma Delta_one_ge {p : ℕ} (hp : 2 ≤ p) :
    Real.log (4 / 3 : ℝ) / Real.log (p : ℝ) ≤ Delta p 1 := by
  unfold Delta
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  apply div_le_div_of_nonneg_right _ hlp.le
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ (gPrime_pos hp 1)]
  unfold gPrime
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hinv : 1 / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  push_cast
  linarith

lemma exists_Delta_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 2 ≤ p) : ∃ e : ℕ, Delta p e ≤ ε := by
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  obtain ⟨e, he⟩ := exists_nat_gt (1 / (ε * Real.log (p : ℝ)))
  refine ⟨e, le_of_lt (lt_trans (Delta_lt_div hp e) ?_)⟩
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 1 / (ε * Real.log (p : ℝ)) < (e : ℝ) + 1 := by linarith
  rw [div_lt_iff₀ (by positivity)] at h1
  nlinarith

noncomputable def optExp (ε : ℝ) (p : ℕ) : ℕ :=
  if h : 0 < ε ∧ p.Prime then
    @Nat.find (fun e => Delta p e ≤ ε) (Classical.decPred _) (exists_Delta_le h.1 h.2.two_le)
  else 0

lemma Delta_optExp_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    Delta p (optExp ε p) ≤ ε := by
  unfold optExp
  rw [dif_pos (And.intro hε hp)]
  exact Nat.find_spec (exists_Delta_le hε hp.two_le)

lemma lt_Delta_of_lt_optExp {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : e < optExp ε p) : ε < Delta p e := by
  unfold optExp at he
  rw [dif_pos (And.intro hε hp)] at he
  exact lt_of_not_ge (Nat.find_min (exists_Delta_le hε hp.two_le) he)

lemma Delta_le_of_optExp_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : optExp ε p ≤ e) : Delta p e ≤ ε :=
  le_trans ((Delta_strictAnti hp.two_le).antitone he) (Delta_optExp_le hε hp)

lemma optExp_eq_zero_of_Delta_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime)
    (h0 : Delta p 0 ≤ ε) : optExp ε p = 0 := by
  by_contra hne
  have := lt_Delta_of_lt_optExp hε hp (Nat.pos_of_ne_zero hne)
  linarith

lemma optExp_eq_one_of_lt_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime)
    (h0 : ε < Delta p 0) (h1 : Delta p 1 ≤ ε) : optExp ε p = 1 := by
  have hge1 : 1 ≤ optExp ε p := by
    by_contra hc
    have hzero : optExp ε p = 0 := by omega
    have := Delta_optExp_le hε hp
    rw [hzero] at this; linarith
  have hle1 : optExp ε p ≤ 1 := by
    by_contra hc
    have := lt_Delta_of_lt_optExp hε hp (show 1 < optExp ε p by omega)
    linarith
  omega

lemma optExp_anti {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) {p : ℕ} (hp : p.Prime) :
    optExp ε₂ p ≤ optExp ε₁ p := by
  by_contra hc
  have hlt : optExp ε₁ p < optExp ε₂ p := by omega
  have ha := lt_Delta_of_lt_optExp (lt_of_lt_of_le h1 h12) hp hlt
  have hb := Delta_optExp_le h1 hp
  linarith

lemma optExp_eq_zero_of_gt {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime)
    (hbig : Real.exp (Real.log 2 / ε) < (p : ℝ)) : optExp ε p = 0 := by
  apply optExp_eq_zero_of_Delta_le hε hp
  rw [Delta_zero_eq_phi]
  unfold phi
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [div_le_iff₀ hlp]
  have h1 : Real.log (2 - 1 / (p : ℝ)) < Real.log 2 := by
    apply Real.log_lt_log
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have : 0 < 1 / (p : ℝ) := by positivity
      linarith
  have h2 : Real.log 2 / ε < Real.log (p : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hbig
    rwa [Real.log_exp] at this
  rw [div_lt_iff₀ hε] at h2
  linarith

noncomputable def supBound (ε : ℝ) : ℕ :=
  Nat.ceil (Real.exp (Real.log 2 / ε))

noncomputable def supPrimes (ε : ℝ) : Finset ℕ :=
  (Finset.Icc 2 (supBound ε)).filter Nat.Prime

noncomputable def N_sup (ε : ℝ) : ℕ :=
  ∏ p ∈ supPrimes ε, p ^ optExp ε p

lemma optExp_eq_zero_of_not_mem_supPrimes {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ supPrimes ε) : optExp ε p = 0 := by
  apply optExp_eq_zero_of_gt hε hp
  simp only [supPrimes, mem_filter, mem_Icc, not_and] at hnot
  have hgt : supBound ε < p := by
    by_contra hc
    exact hnot ⟨hp.two_le, by omega⟩ hp
  calc Real.exp (Real.log 2 / ε) ≤ (supBound ε : ℝ) := Nat.le_ceil _
    _ < (p : ℝ) := by exact_mod_cast hgt

lemma N_sup_pos (ε : ℝ) : 0 < N_sup ε := by
  unfold N_sup
  refine Finset.prod_pos fun p hp => ?_
  have hpp : p.Prime := (mem_filter.1 hp).2
  exact pow_pos hpp.pos _

lemma N_sup_ne_zero (ε : ℝ) : N_sup ε ≠ 0 := (N_sup_pos ε).ne'

lemma N_sup_factorization {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    (N_sup ε).factorization p = optExp ε p := by
  unfold N_sup
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (mem_filter.1 hq).2.ne_zero)]
  rw [Finsupp.finsetSum_apply]
  by_cases hmem : p ∈ supPrimes ε
  · rw [Finset.sum_eq_single p]
    · have hpp : p.Prime := (mem_filter.1 hmem).2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hpp.factorization_self, mul_one]
    · intro q hq hqp
      have hqp' : q.Prime := (mem_filter.1 hq).2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hqp'.factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · by_cases hpp : p.Prime
      · exact (optExp_eq_zero_of_not_mem_supPrimes hε hpp hmem).symm
      · simp [optExp, hpp]
    · intro q hq
      have hqp' : q.Prime := (mem_filter.1 hq).2
      have hne : q ≠ p := fun h => hmem (h ▸ hq)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hqp'.factorization, Finsupp.single_eq_of_ne hne.symm, mul_zero]

lemma N_sup_primeFactors_subset {ε : ℝ} (hε : 0 < ε) :
    (N_sup ε).primeFactors ⊆ supPrimes ε := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpos := hpp.factorization_pos_of_dvd (N_sup_ne_zero ε) (Nat.dvd_of_mem_primeFactors hp)
  rw [N_sup_factorization hε] at hpos
  by_contra hnot
  have := optExp_eq_zero_of_not_mem_supPrimes hε hpp hnot
  omega

/-- Individual prime deficit at slope `ε`. -/
noncomputable def bDef (ε : ℝ) (p e : ℕ) : ℝ :=
  (Real.log (gPrime p (optExp ε p)) - ε * (optExp ε p : ℝ) * Real.log (p : ℝ)) -
  (Real.log (gPrime p e) - ε * (e : ℝ) * Real.log (p : ℝ))

lemma bDef_self (ε : ℝ) (p : ℕ) : bDef ε p (optExp ε p) = 0 := by simp [bDef]

lemma log_gPrime_sub_eq_sum {p : ℕ} (hp : 2 ≤ p) {a b : ℕ} (hab : a ≤ b) :
    Real.log (gPrime p b) - Real.log (gPrime p a) =
      ∑ j ∈ Finset.Ico a b, Delta p j * Real.log (p : ℝ) := by
  have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < p by omega))).ne'
  have hterm : ∀ j, Delta p j * Real.log (p : ℝ) =
      Real.log (gPrime p (j + 1)) - Real.log (gPrime p j) := fun j => by
    unfold Delta
    rw [div_mul_cancel₀ _ hlp, Real.log_div (gPrime_pos hp _).ne' (gPrime_pos hp _).ne']
  simp_rw [hterm]
  exact (Finset.sum_Ico_sub (fun j => Real.log (gPrime p j)) hab).symm

lemma bDef_eq_sum_of_gt {p : ℕ} (hp : 2 ≤ p) (ε : ℝ) {e : ℕ} (he : optExp ε p ≤ e) :
    bDef ε p e = ∑ j ∈ Finset.Ico (optExp ε p) e, (ε - Delta p j) * Real.log (p : ℝ) := by
  unfold bDef
  have hsum := log_gPrime_sub_eq_sum hp he
  have hcard : (∑ _j ∈ Finset.Ico (optExp ε p) e, ε * Real.log (p : ℝ)) =
      ((e : ℝ) - (optExp ε p : ℝ)) * (ε * Real.log (p : ℝ)) := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub he]
  have hsub : ∑ j ∈ Finset.Ico (optExp ε p) e, (ε - Delta p j) * Real.log (p : ℝ) =
      (∑ _j ∈ Finset.Ico (optExp ε p) e, ε * Real.log (p : ℝ)) -
      (∑ j ∈ Finset.Ico (optExp ε p) e, Delta p j * Real.log (p : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub, hcard, ← hsum]
  ring

lemma bDef_eq_sum_of_lt {p : ℕ} (hp : 2 ≤ p) (ε : ℝ) {e : ℕ} (he : e ≤ optExp ε p) :
    bDef ε p e = ∑ j ∈ Finset.Ico e (optExp ε p), (Delta p j - ε) * Real.log (p : ℝ) := by
  unfold bDef
  have hsum := log_gPrime_sub_eq_sum hp he
  have hcard : (∑ _j ∈ Finset.Ico e (optExp ε p), ε * Real.log (p : ℝ)) =
      ((optExp ε p : ℝ) - (e : ℝ)) * (ε * Real.log (p : ℝ)) := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub he]
  have hsub : ∑ j ∈ Finset.Ico e (optExp ε p), (Delta p j - ε) * Real.log (p : ℝ) =
      (∑ j ∈ Finset.Ico e (optExp ε p), Delta p j * Real.log (p : ℝ)) -
      (∑ _j ∈ Finset.Ico e (optExp ε p), ε * Real.log (p : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub, hcard, ← hsum]
  ring

lemma bDef_nonneg {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    0 ≤ bDef ε p e := by
  have hlp : 0 ≤ Real.log (p : ℝ) := (Real.log_pos (by exact_mod_cast hp.one_lt)).le
  rcases le_total (optExp ε p) e with h | h
  · rw [bDef_eq_sum_of_gt hp.two_le ε h]
    refine Finset.sum_nonneg fun j hj => ?_
    have hle := Delta_le_of_optExp_le hε hp (Finset.mem_Ico.1 hj).1
    exact mul_nonneg (sub_nonneg.2 hle) hlp
  · rw [bDef_eq_sum_of_lt hp.two_le ε h]
    refine Finset.sum_nonneg fun j hj => ?_
    have hlt := lt_Delta_of_lt_optExp hε hp (Finset.mem_Ico.1 hj).2
    exact mul_nonneg (sub_nonneg.2 hlt.le) hlp

lemma bDef_ge_term_of_gt {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) {e j : ℕ}
    (hj1 : optExp ε p ≤ j) (hj2 : j < e) :
    (ε - Delta p j) * Real.log (p : ℝ) ≤ bDef ε p e := by
  have hlp : 0 ≤ Real.log (p : ℝ) := (Real.log_pos (by exact_mod_cast hp.one_lt)).le
  rw [bDef_eq_sum_of_gt hp.two_le ε (le_trans hj1 hj2.le)]
  exact Finset.single_le_sum (fun i hi => mul_nonneg (sub_nonneg.2
    (Delta_le_of_optExp_le hε hp (Finset.mem_Ico.1 hi).1)) hlp)
    (Finset.mem_Ico.2 ⟨hj1, hj2⟩)

lemma bDef_ge_term_of_lt {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) {e j : ℕ}
    (hj1 : e ≤ j) (hj2 : j < optExp ε p) :
    (Delta p j - ε) * Real.log (p : ℝ) ≤ bDef ε p e := by
  have hlp : 0 ≤ Real.log (p : ℝ) := (Real.log_pos (by exact_mod_cast hp.one_lt)).le
  rw [bDef_eq_sum_of_lt hp.two_le ε (le_trans hj1 hj2.le)]
  exact Finset.single_le_sum (fun i hi => mul_nonneg (sub_nonneg.2
    (lt_Delta_of_lt_optExp hε hp (Finset.mem_Ico.1 hi).2).le) hlp)
    (Finset.mem_Ico.2 ⟨hj1, hj2⟩)

/-- Total deficit of `m` at slope `ε`. -/
noncomputable def BDef (ε : ℝ) (m : ℕ) : ℝ :=
  (Real.log (pillai (N_sup ε) : ℝ) - (1 + ε) * Real.log (N_sup ε : ℝ)) -
  (Real.log (pillai m : ℝ) - (1 + ε) * Real.log (m : ℝ))

lemma BDef_eq_sum {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ}
    (hSm : m.primeFactors ⊆ S) (hSN : (N_sup ε).primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    BDef ε m = ∑ p ∈ S, bDef ε p (m.factorization p) := by
  unfold BDef
  have hN1 := log_pillai_sub_log_eq_sum (N_sup_ne_zero ε) hSN hSp
  have hN2 := log_nat_eq_sum (N_sup_ne_zero ε) hSN hSp
  have hm1 := log_pillai_sub_log_eq_sum hm hSm hSp
  have hm2 := log_nat_eq_sum hm hSm hSp
  have hNfac : ∀ p ∈ S, (N_sup ε).factorization p = optExp ε p := fun p _ => N_sup_factorization hε p
  have eN : Real.log (pillai (N_sup ε) : ℝ) - (1 + ε) * Real.log (N_sup ε : ℝ) =
      ∑ p ∈ S, (Real.log (gPrime p (optExp ε p)) - ε * (optExp ε p : ℝ) * Real.log (p : ℝ)) := by
    have : Real.log (pillai (N_sup ε) : ℝ) - (1 + ε) * Real.log (N_sup ε : ℝ) =
        (Real.log (pillai (N_sup ε) : ℝ) - Real.log (N_sup ε : ℝ)) - ε * Real.log (N_sup ε : ℝ) := by ring
    rw [this, hN1, hN2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hNfac p hp]; ring
  have em : Real.log (pillai m : ℝ) - (1 + ε) * Real.log (m : ℝ) =
      ∑ p ∈ S, (Real.log (gPrime p (m.factorization p)) - ε * (m.factorization p : ℝ) * Real.log (p : ℝ)) := by
    have : Real.log (pillai m : ℝ) - (1 + ε) * Real.log (m : ℝ) =
        (Real.log (pillai m : ℝ) - Real.log (m : ℝ)) - ε * Real.log (m : ℝ) := by ring
    rw [this, hm1, hm2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => by ring
  rw [eN, em, ← Finset.sum_sub_distrib]
  rfl

lemma BDef_nonneg {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : m ≠ 0) : 0 ≤ BDef ε m := by
  classical
  let S := m.primeFactors ∪ (N_sup ε).primeFactors
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => by
    rcases mem_union.1 hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
  rw [BDef_eq_sum hε hm subset_union_left subset_union_right hSp]
  exact Finset.sum_nonneg fun p hp => bDef_nonneg hε (hSp p hp) _

lemma log_pillai_sub_eq {ε : ℝ} {m : ℕ} :
    Real.log (pillai m : ℝ) - Real.log (pillai (N_sup ε) : ℝ) =
      (1 + ε) * (Real.log (m : ℝ) - Real.log (N_sup ε : ℝ)) - BDef ε m := by
  unfold BDef; ring

lemma pillai_lt_of_lt_N_sup {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < N_sup ε) :
    pillai m < pillai (N_sup ε) := by
  have hm0 : m ≠ 0 := by omega
  have hB := BDef_nonneg hε hm0
  have hlogm : Real.log (m : ℝ) < Real.log (N_sup ε : ℝ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hm2)
  have hdiff : Real.log (pillai m : ℝ) < Real.log (pillai (N_sup ε) : ℝ) := by
    have := log_pillai_sub_eq (ε := ε) (m := m)
    nlinarith
  have hpm : (0 : ℝ) < (pillai m : ℝ) := by exact_mod_cast pillai_pos (by omega)
  have hpN : (0 : ℝ) < (pillai (N_sup ε) : ℝ) := by exact_mod_cast pillai_pos (N_sup_pos ε)
  exact_mod_cast (Real.log_lt_log_iff hpm hpN).1 hdiff

/-! Part 3: Calculus bounds, window upper bound, and local record count -/

lemma log_199_div_100_gt : (68 / 100 : ℝ) < Real.log (199 / 100 : ℝ) := by
  have h2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hrat : (199 / 100 : ℝ) = 2 * (199 / 200 : ℝ) := by norm_num
  rw [hrat, Real.log_mul (by norm_num) (by norm_num)]
  have hsub : 1 - (199 / 200 : ℝ)⁻¹ ≤ Real.log (199 / 200 : ℝ) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  norm_num at hsub
  linarith

lemma log_le_div_twenty {y : ℝ} (hy : 100 ≤ y) : Real.log y ≤ y / 20 := by
  have h100 : Real.log 100 < 5 := by
    have hlt : (100 : ℝ) < 2 ^ 7 := by norm_num
    have h1 := Real.log_lt_log (by norm_num) hlt
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    norm_num at h1 ⊢
    linarith
  have hdiv : Real.log (y / 100) ≤ y / 100 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have heq : Real.log y = Real.log 100 + Real.log (y / 100) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  linarith

lemma hasDerivAt_phi {y : ℝ} (hy : 2 ≤ y) :
    HasDerivAt phi ((Real.log y / (2 * y - 1) - Real.log (2 - 1 / y)) / (y * (Real.log y) ^ 2)) y := by
  have hy0 : y ≠ 0 := by linarith
  have h2y : 2 - 1 / y ≠ 0 := by
    have : 1 / y ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hly : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
  have h1 : HasDerivAt (fun t : ℝ => 2 - 1 / t) (1 / y ^ 2) y := by
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-1 / y ^ 2) y := (hasDerivAt_id y).inv hy0
    have hsub : HasDerivAt (fun t : ℝ => 2 - t⁻¹) (0 - (-1 / y ^ 2)) y :=
      (hasDerivAt_const y (2 : ℝ)).sub hinv
    have hsub' : HasDerivAt (fun t : ℝ => 2 - 1 / t) (0 - (-1 / y ^ 2)) y := by
      simpa only [← one_div] using hsub
    exact hsub'.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => Real.log (2 - 1 / t)) ((1 / y ^ 2) / (2 - 1 / y)) y :=
    h1.log h2y
  have h3 : HasDerivAt Real.log (1 / y) y := by
    simpa [one_div] using Real.hasDerivAt_log hy0
  refine (h2.div h3 hly).congr_deriv ?_
  have h2y1 : 2 * y - 1 ≠ 0 := by linarith
  have h2yeq : 2 - 1 / y = (2 * y - 1) / y := by field_simp
  rw [h2yeq]
  field_simp

lemma phi_deriv_bounds {y : ℝ} (hy : 100 ≤ y) :
    -1 / (y * (Real.log y) ^ 2) ≤
      (Real.log y / (2 * y - 1) - Real.log (2 - 1 / y)) / (y * (Real.log y) ^ 2) ∧
    (Real.log y / (2 * y - 1) - Real.log (2 - 1 / y)) / (y * (Real.log y) ^ 2) ≤
      -(1 / 2) / (y * (Real.log y) ^ 2) := by
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hden : 0 < y * (Real.log y) ^ 2 := by positivity
  have hlog_hi : Real.log (2 - 1 / y) < 1 := by
    have hlt : 2 - 1 / y < 2 := by
      have : 0 < 1 / y := by positivity
      linarith
    have hpos : 0 < 2 - 1 / y := by
      have : 1 / y ≤ 1 / 100 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have := Real.log_lt_log hpos hlt
    have := Real.log_two_lt_d9
    linarith
  have hlog_lo : (68 / 100 : ℝ) < Real.log (2 - 1 / y) := by
    refine lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_)
    have : 1 / y ≤ 1 / 100 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hfrac_pos : 0 < Real.log y / (2 * y - 1) := by
    apply div_pos hly; linarith
  have hfrac_hi : Real.log y / (2 * y - 1) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    have := log_le_div_twenty hy
    linarith
  constructor
  · apply div_le_div_of_nonneg_right _ hden.le
    linarith
  · apply div_le_div_of_nonneg_right _ hden.le
    linarith

lemma phi_mvt_bounds {a b : ℝ} (ha : 100 ≤ a) (hab : a ≤ b) :
    (b - a) / (2 * b * (Real.log b) ^ 2) ≤ phi a - phi b ∧
    phi a - phi b ≤ (b - a) / (a * (Real.log a) ^ 2) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcont : ContinuousOn phi (Set.Icc a b) := fun y hy =>
    (hasDerivAt_phi (by linarith [hy.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ phi (Set.Ioo a b) := fun y hy =>
    (hasDerivAt_phi (by linarith [hy.1])).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope phi hlt hcont hdiff
  have hc100 : 100 ≤ c := by linarith [hc.1]
  have hder := (hasDerivAt_phi (by linarith)).deriv
  rw [hder] at hslope
  obtain ⟨hlo, hhi⟩ := phi_deriv_bounds hc100
  rw [hslope] at hlo hhi
  have hba : 0 < b - a := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlc : 0 < Real.log c := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hca : a * (Real.log a) ^ 2 ≤ c * (Real.log c) ^ 2 :=
    mul_le_mul hc.1.le (pow_le_pow_left₀ hla.le (Real.log_le_log (by linarith) hc.1.le) 2)
      (sq_nonneg _) (by linarith)
  have hcb : c * (Real.log c) ^ 2 ≤ b * (Real.log b) ^ 2 :=
    mul_le_mul hc.2.le (pow_le_pow_left₀ hlc.le (Real.log_le_log (by linarith) hc.2.le) 2)
      (sq_nonneg _) (by linarith)
  have hb0 : 0 < b := by linarith
  have hd_a : 0 < a * (Real.log a) ^ 2 := by positivity
  have hd_c : 0 < c * (Real.log c) ^ 2 := by positivity
  have hd_b : 0 < b * (Real.log b) ^ 2 := by positivity
  rw [neg_div] at hlo hhi
  constructor
  · have h1 : (1 / 2) / (c * (Real.log c) ^ 2) ≤ (phi a - phi b) / (b - a) := by
      have : (phi b - phi a) / (b - a) = -((phi a - phi b) / (b - a)) := by ring
      linarith
    have h2 : (1 / 2) / (b * (Real.log b) ^ 2) ≤ (1 / 2) / (c * (Real.log c) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hd_c hcb
    have h3 : (1 / 2) / (b * (Real.log b) ^ 2) ≤ (phi a - phi b) / (b - a) := le_trans h2 h1
    rw [le_div_iff₀ hba] at h3
    calc (b - a) / (2 * b * (Real.log b) ^ 2)
        = (1 / 2) / (b * (Real.log b) ^ 2) * (b - a) := by ring
      _ ≤ phi a - phi b := h3
  · have h1 : (phi a - phi b) / (b - a) ≤ 1 / (c * (Real.log c) ^ 2) := by
      have : (phi b - phi a) / (b - a) = -((phi a - phi b) / (b - a)) := by ring
      linarith
    have h2 : 1 / (c * (Real.log c) ^ 2) ≤ 1 / (a * (Real.log a) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hd_a hca
    have h3 : (phi a - phi b) / (b - a) ≤ 1 / (a * (Real.log a) ^ 2) := le_trans h1 h2
    rw [div_le_iff₀ hba] at h3
    calc phi a - phi b ≤ 1 / (a * (Real.log a) ^ 2) * (b - a) := h3
      _ = (b - a) / (a * (Real.log a) ^ 2) := by ring

lemma phi_strictAntiOn : StrictAntiOn phi (Set.Ici 100) := by
  intro a ha b hb hab
  have h1 := (phi_mvt_bounds ha hab.le).1
  have hpos : 0 < (b - a) / (2 * b * (Real.log b) ^ 2) := by
    have : 0 < Real.log b := Real.log_pos (by linarith [ha.out, hab])
    have : 0 < b := by linarith [ha.out, hab]
    have : 0 < b - a := by linarith
    positivity
  linarith

lemma phi_lt_phi {a b : ℝ} (ha : 100 ≤ a) (hab : a < b) : phi b < phi a :=
  phi_strictAntiOn ha (show (100 : ℝ) ≤ b by linarith) hab

lemma phi_le_phi {a b : ℝ} (ha : 100 ≤ a) (hab : a ≤ b) : phi b ≤ phi a :=
  phi_strictAntiOn.antitoneOn ha (show (100 : ℝ) ≤ b by linarith) hab

lemma exists_x0_of_mem_Icc {a b ε : ℝ} (ha : 100 ≤ a) (hab : a ≤ b)
    (hε1 : phi b ≤ ε) (hε2 : ε ≤ phi a) :
    ∃ x₀ ∈ Set.Icc a b, phi x₀ = ε := by
  have hcont : ContinuousOn phi (Set.Icc a b) := fun y hy =>
    (hasDerivAt_phi (by linarith [hy.1])).continuousAt.continuousWithinAt
  have hmem : ε ∈ Set.Icc (phi b) (phi a) := ⟨hε1, hε2⟩
  exact intermediate_value_Icc' hab hcont hmem

/-- `hFunc ε t = ε * t - log (2 - exp (-t))` (so `hFunc ε (log y) = ε * log y - log (2 - 1/y)`). -/
noncomputable def hExp (ε t : ℝ) : ℝ :=
  ε * t - Real.log (2 - Real.exp (-t))

lemma hasDerivAt_hExp {ε t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (hExp ε) (ε - 1 / (2 * Real.exp t - 1)) t := by
  have hexp : 2 < Real.exp t := by
    have h1 := Real.add_one_le_exp t
    have h2 := Real.exp_one_gt_d9
    calc (2 : ℝ) < Real.exp 1 := by linarith
      _ ≤ Real.exp t := Real.exp_le_exp.2 ht
  have hpos : 0 < 2 - Real.exp (-t) := by
    rw [Real.exp_neg]
    have : (Real.exp t)⁻¹ < 1 / 2 := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos t) (by norm_num)]; linarith
    linarith
  have h1 : HasDerivAt (fun s : ℝ => 2 - Real.exp (-s)) (Real.exp (-t)) t := by
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t := hneg.exp
    have hsub : HasDerivAt (fun s : ℝ => 2 - Real.exp (-s)) (0 - Real.exp (-t) * -1) t :=
      (hasDerivAt_const t (2 : ℝ)).sub he
    exact hsub.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => Real.log (2 - Real.exp (-s))) (Real.exp (-t) / (2 - Real.exp (-t))) t :=
    h1.log hpos.ne'
  have h3 : HasDerivAt (fun s : ℝ => ε * s) ε t := by
    simpa using (hasDerivAt_id t).const_mul ε
  refine (h3.sub h2).congr_deriv ?_
  have hepos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have h2e : 2 * Real.exp t - 1 ≠ 0 := by linarith
  have hrew : 2 - Real.exp (-t) = (2 * Real.exp t - 1) / Real.exp t := by
    rw [Real.exp_neg]; field_simp
  rw [hrew, Real.exp_neg]
  field_simp

lemma hExp_lower_bound {ε a b : ℝ} (ha : 100 ≤ a) (hab : a ≤ b) (hinv : 2 / a ≤ ε) :
    (ε / 2) * Real.log (b / a) ≤ hExp ε (Real.log b) - hExp ε (Real.log a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hla : 1 ≤ Real.log a := by
    have h1 : Real.exp 1 < 100 := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 ha)
    rw [Real.log_exp] at this; linarith
  have hlab : Real.log a < Real.log b := Real.log_lt_log (by linarith) hlt
  have hcont : ContinuousOn (hExp ε) (Set.Icc (Real.log a) (Real.log b)) := fun t ht =>
    (hasDerivAt_hExp (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (hExp ε) (Set.Ioo (Real.log a) (Real.log b)) := fun t ht =>
    (hasDerivAt_hExp (by linarith [ht.1])).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (hExp ε) hlab hcont hdiff
  rw [(hasDerivAt_hExp (by linarith [hc.1])).deriv] at hslope
  have hca : a ≤ Real.exp c := by
    have := Real.exp_le_exp.2 hc.1.le
    rwa [Real.exp_log (by linarith)] at this
  have hbound : 1 / (2 * Real.exp c - 1) ≤ ε / 2 := by
    have h1 : 1 / (2 * Real.exp c - 1) ≤ 1 / a :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have h2 : 1 / a = (2 / a) / 2 := by ring
    linarith
  have hge : ε / 2 ≤ (hExp ε (Real.log b) - hExp ε (Real.log a)) / (Real.log b - Real.log a) := by
    rw [← hslope]; linarith
  rw [le_div_iff₀ (by linarith)] at hge
  rw [Real.log_div (by linarith) (by linarith)]
  exact hge

/-- `fFunc x₀ t = log (2 - exp (-t) / x₀)` and its derivative `fDeriv x₀ t`. -/
noncomputable def fFunc (x₀ t : ℝ) : ℝ :=
  Real.log (2 - Real.exp (-t) / x₀)

noncomputable def fDeriv (x₀ t : ℝ) : ℝ :=
  (Real.exp (-t) / x₀) / (2 - Real.exp (-t) / x₀)

lemma fDeriv_pos {x₀ t : ℝ} (hx : 100 ≤ x₀) (ht : -1 ≤ t) : 0 < fDeriv x₀ t := by
  unfold fDeriv
  have he : Real.exp (-t) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have h1 : Real.exp (-t) / x₀ < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact div_pos (by positivity) (by linarith)

lemma hasDerivAt_fFunc {x₀ t : ℝ} (hx : 100 ≤ x₀) (ht : -1 ≤ t) :
    HasDerivAt (fFunc x₀) (fDeriv x₀ t) t := by
  have he : Real.exp (-t) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hpos : 0 < 2 - Real.exp (-t) / x₀ := by
    have : Real.exp (-t) / x₀ < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h1 : HasDerivAt (fun s : ℝ => 2 - Real.exp (-s) / x₀) (Real.exp (-t) / x₀) t := by
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have he' : HasDerivAt (fun s : ℝ => Real.exp (-s) / x₀) (Real.exp (-t) * -1 / x₀) t :=
      hneg.exp.div_const x₀
    have hsub : HasDerivAt (fun s : ℝ => 2 - Real.exp (-s) / x₀) (0 - Real.exp (-t) * -1 / x₀) t :=
      (hasDerivAt_const t (2 : ℝ)).sub he'
    exact hsub.congr_deriv (by ring)
  exact h1.log hpos.ne'

lemma fDeriv_anti {x₀ s t : ℝ} (hx : 100 ≤ x₀) (hs : -1 ≤ s) (hst : s ≤ t) :
    fDeriv x₀ t ≤ fDeriv x₀ s := by
  unfold fDeriv
  have hes : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  have he3 : Real.exp (-s) < 3 := by
    have := Real.exp_le_exp.2 (show -s ≤ 1 by linarith)
    have := Real.exp_one_lt_d9; linarith
  have hden_s : 0 < 2 - Real.exp (-s) / x₀ := by
    have : Real.exp (-s) / x₀ < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hden_t : 0 < 2 - Real.exp (-t) / x₀ := by
    have : Real.exp (-t) / x₀ ≤ Real.exp (-s) / x₀ := div_le_div_of_nonneg_right hes (by linarith)
    linarith
  rw [div_le_div_iff₀ hden_t hden_s]
  have : Real.exp (-t) / x₀ ≤ Real.exp (-s) / x₀ := div_le_div_of_nonneg_right hes (by linarith)
  nlinarith

lemma fDeriv_diff_le {x₀ U : ℝ} (hx : 100 ≤ x₀) (hU0 : 0 ≤ U) (hU1 : U ≤ 1 / 10) :
    fDeriv x₀ (-U) - fDeriv x₀ U ≤ 2 * U / x₀ := by
  unfold fDeriv
  simp only [neg_neg]
  have heU : Real.exp U ≤ 1 + 2 * U := by
    have h1 := Real.exp_bound (x := U) (n := 2) (by rw [abs_of_nonneg hU0]; linarith) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h2 := (abs_le.1 h1).2
    nlinarith
  have heneg : 1 - U ≤ Real.exp (-U) := by
    have := Real.add_one_le_exp (-U); linarith
  have heU_lt : Real.exp U ≤ 2 := by linarith
  have hd1 : (19 / 10 : ℝ) ≤ 2 - Real.exp U / x₀ := by
    have : Real.exp U / x₀ ≤ 2 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hd2 : (19 / 10 : ℝ) ≤ 2 - Real.exp (-U) / x₀ := by
    have : Real.exp (-U) ≤ Real.exp U := Real.exp_le_exp.2 (by linarith)
    have : Real.exp (-U) / x₀ ≤ Real.exp U / x₀ := div_le_div_of_nonneg_right this (by linarith)
    linarith
  have heq : (Real.exp U / x₀) / (2 - Real.exp U / x₀) -
      (Real.exp (-U) / x₀) / (2 - Real.exp (-U) / x₀) =
      (2 * (Real.exp U - Real.exp (-U)) / x₀) / ((2 - Real.exp U / x₀) * (2 - Real.exp (-U) / x₀)) := by
    have h1 : 2 - Real.exp U / x₀ ≠ 0 := by linarith
    have h2 : 2 - Real.exp (-U) / x₀ ≠ 0 := by linarith
    have hx0 : x₀ ≠ 0 := by linarith
    rw [div_sub_div _ _ h1 h2]
    congr 1
    ring
  rw [heq, div_le_iff₀ (by positivity)]
  have hdiff : Real.exp U - Real.exp (-U) ≤ 3 * U := by linarith
  have hprod : (3 : ℝ) ≤ (2 - Real.exp U / x₀) * (2 - Real.exp (-U) / x₀) := by nlinarith
  have hnum : 2 * (Real.exp U - Real.exp (-U)) / x₀ ≤ 6 * U / x₀ := by
    apply div_le_div_of_nonneg_right _ (by linarith); linarith
  calc 2 * (Real.exp U - Real.exp (-U)) / x₀
      ≤ 6 * U / x₀ := hnum
    _ = (2 * U / x₀) * 3 := by ring
    _ ≤ (2 * U / x₀) * ((2 - Real.exp U / x₀) * (2 - Real.exp (-U) / x₀)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

lemma fFunc_mvt_bounds {x₀ U a b : ℝ} (hx : 100 ≤ x₀) (hU1 : U ≤ 1 / 10)
    (ha : -U ≤ a) (hab : a ≤ b) (hb : b ≤ U) :
    fDeriv x₀ U * (b - a) ≤ fFunc x₀ b - fFunc x₀ a ∧
    fFunc x₀ b - fFunc x₀ a ≤ fDeriv x₀ (-U) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcont : ContinuousOn (fFunc x₀) (Set.Icc a b) := fun t ht =>
    (hasDerivAt_fFunc hx (by linarith [ht.1, ha, hU1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fFunc x₀) (Set.Ioo a b) := fun t ht =>
    (hasDerivAt_fFunc hx (by linarith [ht.1, ha, hU1])).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fFunc x₀) hlt hcont hdiff
  rw [(hasDerivAt_fFunc hx (by linarith [hc.1, ha, hU1])).deriv] at hslope
  have hlo : fDeriv x₀ U ≤ fDeriv x₀ c := fDeriv_anti hx (by linarith [hc.1, ha, hU1]) (by linarith [hc.2, hb])
  have hhi : fDeriv x₀ c ≤ fDeriv x₀ (-U) := fDeriv_anti hx (by linarith [hU1]) (by linarith [hc.1, ha])
  rw [hslope] at hlo hhi
  have hba : 0 < b - a := by linarith
  rw [le_div_iff₀ hba] at hlo
  rw [div_le_iff₀ hba] at hhi
  exact ⟨hlo, hhi⟩

lemma fFunc_eq_log_gPrime_one {x₀ y : ℝ} (hx : 0 < x₀) (hy : 0 < y) :
    fFunc x₀ (Real.log (y / x₀)) = Real.log (2 - 1 / y) := by
  unfold fFunc
  rw [← Real.log_inv, Real.exp_log (by positivity), inv_div]
  congr 2
  field_simp

lemma hExp_log_eq {ε y : ℝ} (hy : 0 < y) :
    hExp ε (Real.log y) = ε * Real.log y - Real.log (2 - 1 / y) := by
  unfold hExp
  rw [Real.exp_neg, Real.exp_log hy, inv_eq_one_div]

lemma hExp_log_x0 {x₀ : ℝ} (hx : 2 ≤ x₀) :
    hExp (phi x₀) (Real.log x₀) = 0 := by
  rw [hExp_log_eq (by linarith)]
  unfold phi
  have hlx : Real.log x₀ ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [div_mul_cancel₀ _ hlx, sub_self]

/-- Key window upper bound: for any `m` in `[N_sup ε, N_sup ε * exp U]` at a good slope `ε = phi x₀`,
`log P(m) - log P(N_sup ε) ≤ (1 + fDeriv x₀ U) * log (m / N_sup ε) + 2 * U ^ 2 / x₀`. -/
lemma window_upper_bound {x₀ U γ : ℝ} (hx : 100 ≤ x₀) (hU0 : 0 < U) (hU1 : U ≤ 1 / 10)
    (hγ : 0 < γ) (hgap : ∀ p e : ℕ, p.Prime → 1 ≤ e → γ ≤ |Delta p e - phi x₀|)
    (hεU : phi x₀ * U < γ * Real.log 2)
    (hsmall : ∀ p : ℕ, p.Prime → Delta p 1 ≤ phi x₀ → 100 ≤ (p : ℝ) ∧ 2 / (p : ℝ) ≤ phi x₀)
    {m : ℕ} (hm1 : N_sup (phi x₀) ≤ m)
    (hm2 : Real.log (m : ℝ) - Real.log (N_sup (phi x₀) : ℝ) ≤ U) :
    Real.log (pillai m : ℝ) - Real.log (pillai (N_sup (phi x₀)) : ℝ) ≤
      (1 + fDeriv x₀ U) * (Real.log (m : ℝ) - Real.log (N_sup (phi x₀) : ℝ)) + 2 * U ^ 2 / x₀ := by
  set ε := phi x₀ with hε_def
  have hεpos : 0 < ε := by
    rw [hε_def]; unfold phi
    have h1 : 0 < Real.log (2 - 1 / x₀) := by
      refine lt_trans (by norm_num : (0 : ℝ) < 68 / 100) ?_
      refine lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_)
      have : 1 / x₀ ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have h2 : 0 < Real.log x₀ := Real.log_pos (by linarith)
    exact div_pos h1 h2
  have hm0 : m ≠ 0 := by have := N_sup_pos ε; omega
  have hu0 : 0 ≤ Real.log (m : ℝ) - Real.log (N_sup ε : ℝ) := by
    have : Real.log (N_sup ε : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by exact_mod_cast N_sup_pos ε) (by exact_mod_cast hm1)
    linarith
  by_cases hB : ε * U ≤ BDef ε m
  · have hfd : 0 < fDeriv x₀ U := fDeriv_pos hx (by linarith)
    have hsq : 0 ≤ 2 * U ^ 2 / x₀ := by positivity
    rw [log_pillai_sub_eq]
    nlinarith
  · push Not at hB
    classical
    let S := m.primeFactors ∪ (N_sup ε).primeFactors
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => by
      rcases mem_union.1 hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    have hBsum : BDef ε m = ∑ p ∈ S, bDef ε p (m.factorization p) :=
      BDef_eq_sum hεpos hm0 subset_union_left subset_union_right hSp
    have hb_lt : ∀ p ∈ S, bDef ε p (m.factorization p) < γ * Real.log 2 := fun p hp => by
      have h1 : bDef ε p (m.factorization p) ≤ BDef ε m := by
        rw [hBsum]
        exact Finset.single_le_sum (fun q hq => bDef_nonneg hεpos (hSp q hq) _) hp
      linarith
    -- Every prime p ∈ S either keeps its optExp, or toggles between 0 and 1.
    have htoggle : ∀ p ∈ S,
        m.factorization p = optExp ε p ∨
        (optExp ε p = 1 ∧ m.factorization p = 0) ∨
        (optExp ε p = 0 ∧ m.factorization p = 1) := by
      intro p hp
      have hpp := hSp p hp
      have hlp2 : Real.log 2 ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hpp.two_le)
      have hb := hb_lt p hp
      set e := m.factorization p
      set eo := optExp ε p
      by_cases heq : e = eo
      · exact Or.inl heq
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · -- e < eo
          by_cases heo1 : eo = 1
          · exact Or.inr (Or.inl ⟨heo1, by omega⟩)
          · exfalso
            have hge1 : 1 ≤ eo - 1 := by omega
            have hlt1 : eo - 1 < eo := by omega
            have hle1 : e ≤ eo - 1 := by omega
            have hterm := bDef_ge_term_of_lt hεpos hpp hle1 hlt1
            have hDgt : ε < Delta p (eo - 1) := lt_Delta_of_lt_optExp hεpos hpp hlt1
            have hgap1 := hgap p (eo - 1) hpp hge1
            rw [abs_of_pos (sub_pos.2 hDgt)] at hgap1
            have : γ * Real.log 2 ≤ (Delta p (eo - 1) - ε) * Real.log (p : ℝ) :=
              mul_le_mul hgap1 hlp2 (Real.log_nonneg (by norm_num)) (by linarith)
            linarith
        · -- eo < e
          by_cases hcase : eo = 0 ∧ e = 1
          · exact Or.inr (Or.inr hcase)
          · exfalso
            set j := max eo 1
            have hj1 : eo ≤ j := le_max_left _ _
            have hj2 : j < e := by
              simp only [j, max_lt_iff]
              exact ⟨hgt, by omega⟩
            have hj_ge1 : 1 ≤ j := le_max_right _ _
            have hterm := bDef_ge_term_of_gt hεpos hpp hj1 hj2
            have hDle : Delta p j ≤ ε := Delta_le_of_optExp_le hεpos hpp hj1
            have hgap1 := hgap p j hpp hj_ge1
            rw [abs_of_nonpos (sub_nonpos.2 hDle), neg_sub] at hgap1
            have : γ * Real.log 2 ≤ (ε - Delta p j) * Real.log (p : ℝ) :=
              mul_le_mul hgap1 hlp2 (Real.log_nonneg (by norm_num)) (by linarith)
            linarith
    -- Define P_rem and Q_add
    let Prem := S.filter (fun p => optExp ε p = 1 ∧ m.factorization p = 0)
    let Qadd := S.filter (fun p => optExp ε p = 0 ∧ m.factorization p = 1)
    have hdisj : Disjoint Prem Qadd := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    -- Bounds on p ∈ Prem and q ∈ Qadd
    have hPrem_prop : ∀ p ∈ Prem, 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x₀ ∧ 2 / (p : ℝ) ≤ ε ∧
        (ε / 2) * Real.log (x₀ / (p : ℝ)) ≤ bDef ε p 0 := by
      intro p hp
      have hpS : p ∈ S := (mem_filter.1 hp).1
      have hpp := hSp p hpS
      have heo1 : optExp ε p = 1 := (mem_filter.1 hp).2.1
      have hD1 : Delta p 1 ≤ ε := by rw [← heo1]; exact Delta_optExp_le hεpos hpp
      have hD0 : ε < Delta p 0 := lt_Delta_of_lt_optExp hεpos hpp (by omega)
      obtain ⟨hp100, hpinv⟩ := hsmall p hpp hD1
      have hple : (p : ℝ) ≤ x₀ := by
        by_contra hc
        push Not at hc
        have := phi_strictAntiOn (by exact hx) (by exact hp100) hc
        rw [Delta_zero_eq_phi] at hD0
        linarith
      refine ⟨hp100, hple, hpinv, ?_⟩
      have hb_eq : bDef ε p 0 = hExp ε (Real.log x₀) - hExp ε (Real.log (p : ℝ)) := by
        rw [hExp_log_x0 (by linarith), hExp_log_eq (by linarith)]
        unfold bDef
        rw [heo1, gPrime_one, gPrime_zero, Real.log_one]
        push_cast; ring
      rw [hb_eq]
      exact hExp_lower_bound hp100 hple hpinv
    have hQadd_prop : ∀ q ∈ Qadd, x₀ ≤ (q : ℝ) ∧
        (ε / 2) * Real.log ((q : ℝ) / x₀) ≤ bDef ε q 1 := by
      intro q hq
      have hqS : q ∈ S := (mem_filter.1 hq).1
      have hqp := hSp q hqS
      have heo0 : optExp ε q = 0 := (mem_filter.1 hq).2.1
      have hD0 : Delta q 0 ≤ ε := by rw [← heo0]; exact Delta_optExp_le hεpos hqp
      have hq100 : 100 ≤ (q : ℝ) := by
        have hD1 : Delta q 1 ≤ ε := le_trans ((Delta_strictAnti hqp.two_le) (by norm_num)).le hD0
        exact (hsmall q hqp hD1).1
      have hxle : x₀ ≤ (q : ℝ) := by
        by_contra hc
        push Not at hc
        have := phi_strictAntiOn (by exact hq100) (by exact hx) hc
        rw [Delta_zero_eq_phi] at hD0
        linarith
      refine ⟨hxle, ?_⟩
      have hxinv : 2 / x₀ ≤ ε := by
        have h1 : (68 / 100 : ℝ) < Real.log (2 - 1 / x₀) := by
          refine lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_)
          have : 1 / x₀ ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
        have h2 : Real.log x₀ ≤ x₀ / 20 := log_le_div_twenty hx
        have hlx : 0 < Real.log x₀ := Real.log_pos (by linarith)
        rw [hε_def]; unfold phi
        rw [div_le_div_iff₀ (by linarith) hlx]
        nlinarith
      have hb_eq : bDef ε q 1 = hExp ε (Real.log (q : ℝ)) - hExp ε (Real.log x₀) := by
        rw [hExp_log_x0 (by linarith), hExp_log_eq (by linarith)]
        unfold bDef
        rw [heo0, gPrime_one, gPrime_zero, Real.log_one]
        push_cast; ring
      rw [hb_eq]
      exact hExp_lower_bound hx hxle hxinv
    -- Bound A + C < 2 * U
    set A := ∑ q ∈ Qadd, Real.log ((q : ℝ) / x₀)
    set C := ∑ p ∈ Prem, Real.log (x₀ / (p : ℝ))
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun q hq =>
      Real.log_nonneg (by rw [one_le_div (by linarith)]; exact (hQadd_prop q hq).1)
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun p hp =>
      Real.log_nonneg (by
        have hpp := hPrem_prop p hp
        rw [one_le_div (by linarith)]; exact hpp.2.1)
    have hAC_lt : A + C < 2 * U := by
      have hsum1 : (ε / 2) * A + (ε / 2) * C ≤ BDef ε m := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hleA : ∑ q ∈ Qadd, (ε / 2) * Real.log ((q : ℝ) / x₀) ≤
            ∑ q ∈ Qadd, bDef ε q (m.factorization q) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [(mem_filter.1 hq).2.2]
          exact (hQadd_prop q hq).2
        have hleC : ∑ p ∈ Prem, (ε / 2) * Real.log (x₀ / (p : ℝ)) ≤
            ∑ p ∈ Prem, bDef ε p (m.factorization p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [(mem_filter.1 hp).2.2]
          exact (hPrem_prop p hp).2.2.2
        have hleU : (∑ q ∈ Qadd, bDef ε q (m.factorization q)) +
            (∑ p ∈ Prem, bDef ε p (m.factorization p)) ≤ BDef ε m := by
          rw [add_comm, ← Finset.sum_union hdisj, hBsum]
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.union_subset (filter_subset _ _) (filter_subset _ _)) ?_
          intro p hp _
          exact bDef_nonneg hεpos (hSp p hp) _
        linarith
      nlinarith
    -- Express log m - log (N_sup ε) via Prem and Qadd
    have hlogm_diff : Real.log (m : ℝ) - Real.log (N_sup ε : ℝ) =
        ((Qadd.card : ℝ) - (Prem.card : ℝ)) * Real.log x₀ + (A + C) := by
      rw [log_nat_eq_sum hm0 subset_union_left hSp,
        log_nat_eq_sum (N_sup_ne_zero ε) subset_union_right hSp,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ p ∈ S,
          (m.factorization p : ℝ) * Real.log (p : ℝ) -
          ((N_sup ε).factorization p : ℝ) * Real.log (p : ℝ) =
          (if p ∈ Qadd then Real.log (p : ℝ) else 0) -
          (if p ∈ Prem then Real.log (p : ℝ) else 0) := by
        intro p hp
        rw [N_sup_factorization hεpos p]
        rcases htoggle p hp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hnotQ : p ∉ Qadd := by simp only [Qadd, mem_filter]; intro hc; omega
          have hnotP : p ∉ Prem := by simp only [Prem, mem_filter]; intro hc; omega
          rw [if_neg hnotQ, if_neg hnotP, h]; ring
        · have hnotQ : p ∉ Qadd := by simp only [Qadd, mem_filter]; intro hc; omega
          have hmemP : p ∈ Prem := mem_filter.2 ⟨hp, h1, h2⟩
          rw [if_neg hnotQ, if_pos hmemP, h1, h2]; simp
        · have hmemQ : p ∈ Qadd := mem_filter.2 ⟨hp, h1, h2⟩
          have hnotP : p ∉ Prem := by simp only [Prem, mem_filter]; intro hc; omega
          rw [if_pos hmemQ, if_neg hnotP, h1, h2]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.2 (filter_subset _ _),
        Finset.inter_eq_right.2 (filter_subset _ _)]
      have hQA : ∑ q ∈ Qadd, Real.log (q : ℝ) = (Qadd.card : ℝ) * Real.log x₀ + A := by
        have h1 : ∀ q ∈ Qadd, Real.log (q : ℝ) = Real.log x₀ + Real.log ((q : ℝ) / x₀) := fun q hq => by
          have hqpos : (0 : ℝ) < (q : ℝ) := by linarith [(hQadd_prop q hq).1]
          rw [Real.log_div hqpos.ne' (by linarith)]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hPC : ∑ p ∈ Prem, Real.log (p : ℝ) = (Prem.card : ℝ) * Real.log x₀ - C := by
        have h1 : ∀ p ∈ Prem, Real.log (p : ℝ) = Real.log x₀ - Real.log (x₀ / (p : ℝ)) := fun p hp => by
          have hppos : (0 : ℝ) < (p : ℝ) := by linarith [(hPrem_prop p hp).1]
          rw [Real.log_div (by linarith) hppos.ne']; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hQA, hPC]; ring
    -- Deduce Qadd.card = Prem.card
    have hcard_eq : Qadd.card = Prem.card := by
      have hlx : 1 < Real.log x₀ := by
        have h1 : Real.exp 1 < 100 := by have := Real.exp_one_lt_d9; linarith
        have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
        rwa [Real.log_exp] at this
      have habs : |((Qadd.card : ℝ) - (Prem.card : ℝ))| * Real.log x₀ < 1 := by
        rw [← abs_of_pos (by linarith : 0 < Real.log x₀), ← abs_mul]
        have h1 : ((Qadd.card : ℝ) - (Prem.card : ℝ)) * Real.log x₀ =
            (Real.log (m : ℝ) - Real.log (N_sup ε : ℝ)) - (A + C) := by linarith
        rw [h1, abs_lt]
        constructor <;> linarith
      have habs1 : |((Qadd.card : ℝ) - (Prem.card : ℝ))| < 1 := by nlinarith
      rw [abs_lt] at habs1
      have hlt1 : (Qadd.card : ℤ) - (Prem.card : ℤ) < 1 := by exact_mod_cast habs1.2
      have hgt1 : (-1 : ℤ) < (Qadd.card : ℤ) - (Prem.card : ℤ) := by exact_mod_cast habs1.1
      omega
    -- Hence A + C = u ≤ U
    have hAC_eq : A + C = Real.log (m : ℝ) - Real.log (N_sup ε : ℝ) := by
      rw [hlogm_diff, hcard_eq, sub_self, zero_mul, zero_add]
    -- Now bound log g(m) - log g(N_sup ε) using fFunc_mvt_bounds
    have hlogg_diff : (Real.log (pillai m : ℝ) - Real.log (m : ℝ)) -
        (Real.log (pillai (N_sup ε) : ℝ) - Real.log (N_sup ε : ℝ)) =
        (∑ q ∈ Qadd, (fFunc x₀ (Real.log ((q : ℝ) / x₀)) - fFunc x₀ 0)) +
        (∑ p ∈ Prem, (fFunc x₀ 0 - fFunc x₀ (-Real.log (x₀ / (p : ℝ))))) := by
      rw [log_pillai_sub_log_eq_sum hm0 subset_union_left hSp,
        log_pillai_sub_log_eq_sum (N_sup_ne_zero ε) subset_union_right hSp,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ p ∈ S,
          Real.log (gPrime p (m.factorization p)) - Real.log (gPrime p ((N_sup ε).factorization p)) =
          (if p ∈ Qadd then Real.log (2 - 1 / (p : ℝ)) else 0) -
          (if p ∈ Prem then Real.log (2 - 1 / (p : ℝ)) else 0) := by
        intro p hp
        rw [N_sup_factorization hεpos p]
        rcases htoggle p hp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hnotQ : p ∉ Qadd := by simp only [Qadd, mem_filter]; intro hc; omega
          have hnotP : p ∉ Prem := by simp only [Prem, mem_filter]; intro hc; omega
          rw [if_neg hnotQ, if_neg hnotP, h]; ring
        · have hnotQ : p ∉ Qadd := by simp only [Qadd, mem_filter]; intro hc; omega
          have hmemP : p ∈ Prem := mem_filter.2 ⟨hp, h1, h2⟩
          rw [if_neg hnotQ, if_pos hmemP, h1, h2, gPrime_zero, gPrime_one, Real.log_one]
        · have hmemQ : p ∈ Qadd := mem_filter.2 ⟨hp, h1, h2⟩
          have hnotP : p ∉ Prem := by simp only [Prem, mem_filter]; intro hc; omega
          rw [if_pos hmemQ, if_neg hnotP, h1, h2, gPrime_zero, gPrime_one, Real.log_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.2 (filter_subset _ _),
        Finset.inter_eq_right.2 (filter_subset _ _)]
      have hQeq : ∑ q ∈ Qadd, Real.log (2 - 1 / (q : ℝ)) =
          (Qadd.card : ℝ) * fFunc x₀ 0 + ∑ q ∈ Qadd, (fFunc x₀ (Real.log ((q : ℝ) / x₀)) - fFunc x₀ 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have h1 : ∀ q ∈ Qadd, fFunc x₀ (Real.log ((q : ℝ) / x₀)) = Real.log (2 - 1 / (q : ℝ)) := fun q hq =>
          fFunc_eq_log_gPrime_one (by linarith) (by linarith [(hQadd_prop q hq).1])
        rw [Finset.sum_congr rfl h1]; ring
      have hPeq : ∑ p ∈ Prem, Real.log (2 - 1 / (p : ℝ)) =
          (Prem.card : ℝ) * fFunc x₀ 0 - ∑ p ∈ Prem, (fFunc x₀ 0 - fFunc x₀ (-Real.log (x₀ / (p : ℝ)))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have h1 : ∀ p ∈ Prem, fFunc x₀ (-Real.log (x₀ / (p : ℝ))) = Real.log (2 - 1 / (p : ℝ)) := fun p hp => by
          have hppos : (0 : ℝ) < (p : ℝ) := by linarith [(hPrem_prop p hp).1]
          rw [← Real.log_inv, inv_div]
          exact fFunc_eq_log_gPrime_one (by linarith) hppos
        rw [Finset.sum_congr rfl h1]; ring
      rw [hQeq, hPeq, hcard_eq]; ring
    have hlogg_le : (Real.log (pillai m : ℝ) - Real.log (m : ℝ)) -
        (Real.log (pillai (N_sup ε) : ℝ) - Real.log (N_sup ε : ℝ)) ≤
        fDeriv x₀ (-U) * (A + C) := by
      rw [hlogg_diff, mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add ?_ ?_
      · refine Finset.sum_le_sum fun q hq => ?_
        have ht0 : 0 ≤ Real.log ((q : ℝ) / x₀) :=
          Real.log_nonneg (by rw [one_le_div (by linarith)]; exact (hQadd_prop q hq).1)
        have htU : Real.log ((q : ℝ) / x₀) ≤ U := by
          have h1 : Real.log ((q : ℝ) / x₀) ≤ A := by
            have h1' : Real.log ((q : ℝ) / x₀) ≤ ∑ r ∈ Qadd, Real.log ((r : ℝ) / x₀) :=
              Finset.single_le_sum (f := fun r : ℕ => Real.log ((r : ℝ) / x₀)) (fun r hr =>
                Real.log_nonneg (by
                  have hrx := (hQadd_prop r hr).1
                  rw [one_le_div (by linarith)]; exact hrx)) hq
            exact h1'
          linarith
        have := (fFunc_mvt_bounds hx hU1 (by linarith) ht0 htU).2
        linarith
      · refine Finset.sum_le_sum fun p hp => ?_
        have ht0 : 0 ≤ Real.log (x₀ / (p : ℝ)) :=
          Real.log_nonneg (by
            have hpp := hPrem_prop p hp
            rw [one_le_div (by linarith)]; exact hpp.2.1)
        have htU : Real.log (x₀ / (p : ℝ)) ≤ U := by
          have h1 : Real.log (x₀ / (p : ℝ)) ≤ C := by
            have h1' : Real.log (x₀ / (p : ℝ)) ≤ ∑ r ∈ Prem, Real.log (x₀ / (r : ℝ)) :=
              Finset.single_le_sum (f := fun r : ℕ => Real.log (x₀ / (r : ℝ))) (fun r hr =>
                Real.log_nonneg (by
                  have hrr := hPrem_prop r hr
                  rw [one_le_div (by linarith)]; exact hrr.2.1)) hp
            exact h1'
          linarith
        have := (fFunc_mvt_bounds hx hU1 (by linarith) (show -Real.log (x₀ / (p : ℝ)) ≤ 0 by linarith)
          (by linarith)).2
        linarith
    have hfd_diff := fDeriv_diff_le hx hU0.le hU1
    have hfinal : fDeriv x₀ (-U) * (Real.log (m : ℝ) - Real.log (N_sup ε : ℝ)) ≤
        fDeriv x₀ U * (Real.log (m : ℝ) - Real.log (N_sup ε : ℝ)) + 2 * U ^ 2 / x₀ := by
      have h1 : (fDeriv x₀ (-U) - fDeriv x₀ U) * (Real.log (m : ℝ) - Real.log (N_sup ε : ℝ)) ≤
          (2 * U / x₀) * U :=
        mul_le_mul hfd_diff hm2 hu0 (by positivity)
      have : (2 * U / x₀) * U = 2 * U ^ 2 / x₀ := by ring
      linarith
    rw [hAC_eq] at hlogg_le
    linarith

/-- Candidate lower bound for `m = N_sup ε / p * q` with `optExp ε p = 1`, `optExp ε q = 0`. -/
lemma candidate_lower_bound {x₀ U : ℝ} (hx : 100 ≤ x₀) (hU1 : U ≤ 1 / 10)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heop : optExp (phi x₀) p = 1) (heoq : optExp (phi x₀) q = 0)
    (hpx : (p : ℝ) ≤ x₀) (hxq : x₀ ≤ (q : ℝ)) (hqp : p < q)
    (hlogU : Real.log ((q : ℝ) / (p : ℝ)) ≤ U) :
    let m := N_sup (phi x₀) / p * q
    N_sup (phi x₀) < m ∧
    (m : ℝ) = (N_sup (phi x₀) : ℝ) * ((q : ℝ) / (p : ℝ)) ∧
    Real.log (m : ℝ) - Real.log (N_sup (phi x₀) : ℝ) = Real.log ((q : ℝ) / (p : ℝ)) ∧
    (1 + fDeriv x₀ U) * (Real.log (m : ℝ) - Real.log (N_sup (phi x₀) : ℝ)) ≤
      Real.log (pillai m : ℝ) - Real.log (pillai (N_sup (phi x₀)) : ℝ) := by
  set ε := phi x₀
  have hεpos : 0 < ε := by
    unfold ε phi
    have h1 : 0 < Real.log (2 - 1 / x₀) := by
      refine lt_trans (by norm_num : (0 : ℝ) < 68 / 100) ?_
      refine lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_)
      have : 1 / x₀ ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    exact div_pos h1 (Real.log_pos (by linarith))
  have hp_dvd : p ∣ N_sup ε := by
    have h1 : p ^ 1 ∣ N_sup ε :=
      (hp.pow_dvd_iff_le_factorization (N_sup_ne_zero ε)).2 (by rw [N_sup_factorization hεpos p, heop])
    simpa using h1
  have hq_ndvd : ¬ q ∣ N_sup ε := by
    intro hdvd
    have hpos := hq.factorization_pos_of_dvd (N_sup_ne_zero ε) hdvd
    rw [N_sup_factorization hεpos q, heoq] at hpos
    omega
  set k := N_sup ε / p with hk_def
  have hNk : N_sup ε = p * k := (Nat.mul_div_cancel' hp_dvd).symm
  have hk_pos : 0 < k := by
    have hNp := N_sup_pos ε
    by_contra hc
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hc
    rw [hk0, mul_zero] at hNk; omega
  have hcop_pk : Nat.Coprime p k := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have h2 : p ^ 2 ∣ N_sup ε := by
      rcases hdvd with ⟨t, ht⟩
      exact ⟨t, by rw [hNk, ht]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization (N_sup_ne_zero ε)).1 h2
    rw [N_sup_factorization hεpos p, heop] at hle
    omega
  have hcop_qk : Nat.Coprime q k := by
    rw [hq.coprime_iff_not_dvd]
    intro hdvd
    exact hq_ndvd (dvd_trans hdvd ⟨p, by rw [hNk]; ring⟩)
  have hm_eq : k * q = N_sup ε / p * q := rfl
  have hlt : N_sup ε < k * q := by
    rw [hNk, mul_comm k q]
    exact Nat.mul_lt_mul_of_pos_right hqp hk_pos
  have hreal_eq : ((k * q : ℕ) : ℝ) = (N_sup ε : ℝ) * ((q : ℝ) / (p : ℝ)) := by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hNk]; push_cast; field_simp
  have hlog_eq : Real.log ((k * q : ℕ) : ℝ) - Real.log (N_sup ε : ℝ) =
      Real.log ((q : ℝ) / (p : ℝ)) := by
    have hNpos : (0 : ℝ) < (N_sup ε : ℝ) := by exact_mod_cast N_sup_pos ε
    have hqppos : (0 : ℝ) < (q : ℝ) / (p : ℝ) := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      positivity
    rw [hreal_eq, Real.log_mul hNpos.ne' hqppos.ne']; ring
  refine ⟨hlt, hreal_eq, hlog_eq, ?_⟩
  have hPm : pillai (k * q) = pillai k * pillai q := by
    rw [mul_comm, pillai_mul hcop_qk, mul_comm]
  have hPN : pillai (N_sup ε) = pillai p * pillai k := by
    rw [hNk, pillai_mul hcop_pk]
  have hpk_pos : (0 : ℝ) < (pillai k : ℝ) := by exact_mod_cast pillai_pos hk_pos
  have hpp_pos : (0 : ℝ) < (pillai p : ℝ) := by exact_mod_cast pillai_pos hp.pos
  have hpq_pos : (0 : ℝ) < (pillai q : ℝ) := by exact_mod_cast pillai_pos hq.pos
  have hlogP : Real.log (pillai (k * q) : ℝ) - Real.log (pillai (N_sup ε) : ℝ) =
      Real.log ((q : ℝ) / (p : ℝ)) + (Real.log (2 - 1 / (q : ℝ)) - Real.log (2 - 1 / (p : ℝ))) := by
    rw [hPm, hPN]; push_cast
    rw [Real.log_mul hpk_pos.ne' hpq_pos.ne', Real.log_mul hpp_pos.ne' hpk_pos.ne']
    have h1 := pillai_prime_pow_div hp 1
    have h2 := pillai_prime_pow_div hq 1
    simp only [pow_one, gPrime_one] at h1 h2
    have hpp' : (pillai p : ℝ) = (p : ℝ) * (2 - 1 / (p : ℝ)) := by
      have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [← h1]; field_simp
    have hpq' : (pillai q : ℝ) = (q : ℝ) * (2 - 1 / (q : ℝ)) := by
      have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
      rw [← h2]; field_simp
    have h2p : 0 < 2 - 1 / (p : ℝ) := by rw [← gPrime_one]; exact gPrime_pos hp.two_le 1
    have h2q : 0 < 2 - 1 / (q : ℝ) := by rw [← gPrime_one]; exact gPrime_pos hq.two_le 1
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    rw [hpp', hpq', Real.log_mul hq0 h2q.ne', Real.log_mul hp0 h2p.ne', Real.log_div hq0 hp0]
    ring
  rw [hlogP, hlog_eq]
  have htq0 : 0 ≤ Real.log ((q : ℝ) / x₀) :=
    Real.log_nonneg (by rw [one_le_div (by linarith)]; exact hxq)
  have htp0 : 0 ≤ Real.log (x₀ / (p : ℝ)) :=
    Real.log_nonneg (by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      rw [one_le_div this]; exact hpx)
  have hsum_t : Real.log ((q : ℝ) / x₀) + Real.log (x₀ / (p : ℝ)) = Real.log ((q : ℝ) / (p : ℝ)) := by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    rw [Real.log_div hq0 (by linarith), Real.log_div (by linarith) hp0, Real.log_div hq0 hp0]; ring
  have htqU : Real.log ((q : ℝ) / x₀) ≤ U := by linarith
  have htpU : Real.log (x₀ / (p : ℝ)) ≤ U := by linarith
  have hfq := (fFunc_mvt_bounds hx hU1 (by linarith) htq0 htqU).1
  have hfp := (fFunc_mvt_bounds hx hU1 (by linarith) (show -Real.log (x₀ / (p : ℝ)) ≤ 0 by linarith)
    (by linarith)).1
  have hfq_eq : fFunc x₀ (Real.log ((q : ℝ) / x₀)) = Real.log (2 - 1 / (q : ℝ)) :=
    fFunc_eq_log_gPrime_one (by linarith) (by exact_mod_cast hq.pos)
  have hfp_eq : fFunc x₀ (-Real.log (x₀ / (p : ℝ))) = Real.log (2 - 1 / (p : ℝ)) := by
    rw [← Real.log_inv, inv_div]
    exact fFunc_eq_log_gPrime_one (by linarith) (by exact_mod_cast hp.pos)
  rw [hfq_eq, sub_zero] at hfq
  rw [hfp_eq, sub_neg_eq_add, zero_add] at hfp
  have hmul : fDeriv x₀ U * Real.log ((q : ℝ) / x₀) + fDeriv x₀ U * Real.log (x₀ / (p : ℝ)) =
      fDeriv x₀ U * Real.log ((q : ℝ) / (p : ℝ)) := by
    rw [← mul_add, hsum_t]
  linarith

open Classical in
/-- Given a strictly increasing list/sequence of integers `c 0 < c 1 < ... < c (L-1)` above `N`
such that `pillai (c 0) > max_{1 ≤ m ≤ N} pillai m` and `pillai (c (t+1)) > max_{1 ≤ m ≤ c t} pillai m`,
there are at least `L` strict records in `(N, c (L-1)]`. -/
lemma records_from_chain {N L : ℕ} {c : ℕ → ℕ}
    (hN : 1 ≤ N)
    (hgt0 : N < c 0)
    (hmono : ∀ t, t + 1 < L → c t < c (t + 1))
    (hbeat0 : ∀ m, 1 ≤ m → m ≤ N → pillai m < pillai (c 0))
    (hbeat : ∀ t, t + 1 < L → ∀ m, 1 ≤ m → m ≤ c t → pillai m < pillai (c (t + 1))) :
    L ≤ ((Finset.Ioc N (c (L - 1))).filter IsRecord).card := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · simp
  -- For each t < L, define prev t = if t = 0 then N else c (t - 1), and find a record in (prev t, c t].
  let prev : ℕ → ℕ := fun t => if t = 0 then N else c (t - 1)
  have hprev_lt : ∀ t < L, prev t < c t := by
    intro t ht
    by_cases h0 : t = 0
    · simp [prev, h0, hgt0]
    · simp only [prev, if_neg h0]
      have := hmono (t - 1) (by omega)
      rwa [show t - 1 + 1 = t by omega] at this
  have hprev_beat : ∀ t < L, ∀ m, 1 ≤ m → m ≤ prev t → pillai m < pillai (c t) := by
    intro t ht m hm1 hm2
    by_cases h0 : t = 0
    · simp only [prev, if_pos h0] at hm2; rw [h0]; exact hbeat0 m hm1 hm2
    · simp only [prev, if_neg h0] at hm2
      have := hbeat (t - 1) (by omega) m hm1 hm2
      rwa [show t - 1 + 1 = t by omega] at this
  have hex_rec : ∀ t < L, ∃ r, prev t < r ∧ r ≤ c t ∧ IsRecord r := by
    intro t ht
    have hBne : ((Finset.Icc 1 (prev t)).image pillai).Nonempty := by
      refine Finset.Nonempty.image ?_ _
      refine ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ?_⟩⟩
      by_cases h0 : t = 0
      · simp [prev, h0, hN]
      · simp only [prev, if_neg h0]
        have : N < c (t - 1) := by
          have hstep : ∀ s < L, N < c s := by
            intro s hs
            induction s with
            | zero => exact hgt0
            | succ s ih => exact lt_trans (ih (by omega)) (hmono s hs)
          exact hstep (t - 1) (by omega)
        omega
    let B := ((Finset.Icc 1 (prev t)).image pillai).max' hBne
    have hB_ge : ∀ m, 1 ≤ m → m ≤ prev t → pillai m ≤ B := fun m hm1 hm2 =>
      Finset.le_max' _ _ (Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ⟨hm1, hm2⟩, rfl⟩)
    have hB_lt : B < pillai (c t) := by
      have hmem := Finset.max'_mem ((Finset.Icc 1 (prev t)).image pillai) hBne
      rcases Finset.mem_image.1 hmem with ⟨m, hm, hm_eq⟩
      dsimp only [B]
      rw [← hm_eq]
      exact hprev_beat t ht m (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).2
    obtain ⟨r, hr_rec, hr_le, hr_gt⟩ := first_above B
    refine ⟨r, ?_, ?_, hr_rec⟩
    · by_contra hc
      have h1 := hB_ge r hr_rec.1 (by omega)
      omega
    · by_contra hc
      have h1 := hr_le (c t) (by omega)
      omega
  -- Choose r(t) for each t < L; they are strictly increasing hence injective, and all lie in Ioc N (c (L - 1)).
  choose r hr using fun t : Fin L => hex_rec t.1 t.2
  have hmono_c : ∀ {a b : ℕ}, a ≤ b → b < L → c a ≤ c b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ b ih =>
      rcases hab.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (hmono b hb).le
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hri : r i ≤ c i.1 := (hr i).2.1
    have hrj : prev j.1 < r j := (hr j).1
    have hj0 : j.1 ≠ 0 := by omega
    simp only [prev, if_neg hj0] at hrj
    have hci : c i.1 ≤ c (j.1 - 1) := hmono_c (by omega) (by omega)
    rw [hij] at hri
    omega
  have hsub : Finset.univ.image r ⊆ (Finset.Ioc N (c (L - 1))).filter IsRecord := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨?_, ?_⟩, (hr i).2.2⟩
    · have h1 := (hr i).1
      by_cases h0 : i.1 = 0
      · simp only [prev, if_pos h0] at h1; exact h1
      · simp only [prev, if_neg h0] at h1
        have h0le := hmono_c (show 0 ≤ i.1 - 1 by omega) (by omega)
        omega
    · exact le_trans (hr i).2.1 (hmono_c (by omega) (by omega))
  calc L = (Finset.univ : Finset (Fin L)).card := by simp
    _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.Ioc N (c (L - 1))).filter IsRecord).card := Finset.card_le_card hsub

/-! Part 4: Pair candidates, good bins, Chebyshev bound, and global record lower bound -/

open Classical in
lemma records_in_good_step {x : ℕ} {x₀ U γ : ℝ}
    (hx100 : 100 ≤ x) (hx₀_lo : (x : ℝ) ≤ x₀)
    (hU0 : 0 < U) (hU1 : U ≤ 1 / 10)
    (hγ : 0 < γ)
    (hgap : ∀ p e : ℕ, p.Prime → 1 ≤ e → γ ≤ |Delta p e - phi x₀|)
    (hεU : phi x₀ * U < γ * Real.log 2)
    (hsmall : ∀ p : ℕ, p.Prime → Delta p 1 ≤ phi x₀ → 100 ≤ (p : ℝ) ∧ 2 / (p : ℝ) ≤ phi x₀)
    (hsep : 64 * (x : ℝ) * U ^ 2 < 1)
    {Lp Rp : Finset ℕ}
    (hLp : ∀ p ∈ Lp, p.Prime ∧ p ≤ 4 * x ∧ optExp (phi x₀) p = 1 ∧ (p : ℝ) ≤ x₀)
    (hRp : ∀ q ∈ Rp, q.Prime ∧ q ≤ 4 * x ∧ optExp (phi x₀) q = 0 ∧ x₀ ≤ (q : ℝ))
    (hLR : ∀ p ∈ Lp, ∀ q ∈ Rp, p < q ∧ Real.log ((q : ℝ) / (p : ℝ)) ≤ U) :
    Lp.card * Rp.card ≤
      ((Finset.Ioc (N_sup (phi x₀)) ⌊(N_sup (phi x₀) : ℝ) * Real.exp U⌋₊).filter IsRecord).card := by
  set ε := phi x₀ with hε_def
  set N := N_sup ε with hN_def
  have hx₀100 : 100 ≤ x₀ := by
    have : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100
    linarith
  have hεpos : 0 < ε := by
    rw [hε_def]; unfold phi
    have h1 : 0 < Real.log (2 - 1 / x₀) := by
      refine lt_trans (by norm_num : (0 : ℝ) < 68 / 100) ?_
      refine lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_)
      have : 1 / x₀ ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    exact div_pos h1 (Real.log_pos (by linarith))
  -- Build candidate finset C = image of (p, q) ↦ N / p * q
  let cand : ℕ × ℕ → ℕ := fun pq => N / pq.1 * pq.2
  let C := (Lp ×ˢ Rp).image cand
  have hinj : Set.InjOn cand ↑(Lp ×ˢ Rp) := by
    intro pq₁ h1 pq₂ h2 heq
    rcases Finset.mem_product.1 (Finset.mem_coe.1 h1) with ⟨hp1, hq1⟩
    rcases Finset.mem_product.1 (Finset.mem_coe.1 h2) with ⟨hp2, hq2⟩
    obtain ⟨hpp1, _, heo1, hpx1⟩ := hLp pq₁.1 hp1
    obtain ⟨hqp1, _, heoq1, hxq1⟩ := hRp pq₁.2 hq1
    obtain ⟨hpp2, _, heo2, hpx2⟩ := hLp pq₂.1 hp2
    obtain ⟨hqp2, _, heoq2, hxq2⟩ := hRp pq₂.2 hq2
    have hcand1 := candidate_lower_bound hx₀100 hU1 hpp1 hqp1 heo1 heoq1 hpx1 hxq1
      (hLR _ hp1 _ hq1).1 (hLR _ hp1 _ hq1).2
    have hcand2 := candidate_lower_bound hx₀100 hU1 hpp2 hqp2 heo2 heoq2 hpx2 hxq2
      (hLR _ hp2 _ hq2).1 (hLR _ hp2 _ hq2).2
    have hreal : (N : ℝ) * ((pq₁.2 : ℝ) / (pq₁.1 : ℝ)) = (N : ℝ) * ((pq₂.2 : ℝ) / (pq₂.1 : ℝ)) := by
      have h1' : (cand pq₁ : ℝ) = (N : ℝ) * ((pq₁.2 : ℝ) / (pq₁.1 : ℝ)) := hcand1.2.1
      have h2' : (cand pq₂ : ℝ) = (N : ℝ) * ((pq₂.2 : ℝ) / (pq₂.1 : ℝ)) := hcand2.2.1
      rw [← h1', ← h2', heq]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast N_sup_ne_zero ε
    have hdiv : (pq₁.2 : ℝ) / (pq₁.1 : ℝ) = (pq₂.2 : ℝ) / (pq₂.1 : ℝ) := mul_left_cancel₀ hN0 hreal
    have hnat : pq₁.2 * pq₂.1 = pq₂.2 * pq₁.1 := by
      have hp10 : (pq₁.1 : ℝ) ≠ 0 := by exact_mod_cast hpp1.ne_zero
      have hp20 : (pq₂.1 : ℝ) ≠ 0 := by exact_mod_cast hpp2.ne_zero
      have hmul : (pq₁.2 : ℝ) * (pq₂.1 : ℝ) = (pq₂.2 : ℝ) * (pq₁.1 : ℝ) := by
        rwa [div_eq_div_iff hp10 hp20] at hdiv
      exact_mod_cast hmul
    have hdvd : pq₁.1 ∣ pq₁.2 * pq₂.1 := ⟨pq₂.2, by rw [hnat]; ring⟩
    have hp1_eq : pq₁.1 = pq₂.1 := by
      rcases hpp1.dvd_mul.1 hdvd with h | h
      · exfalso
        have := (Nat.prime_dvd_prime_iff_eq hpp1 hqp1).1 h
        have := (hLR _ hp1 _ hq1).1
        omega
      · exact (Nat.prime_dvd_prime_iff_eq hpp1 hpp2).1 h
    have hq1_eq : pq₁.2 = pq₂.2 := by
      rw [hp1_eq] at hnat
      exact Nat.mul_right_cancel hpp2.pos hnat
    exact Prod.ext hp1_eq hq1_eq
  have hCcard : C.card = Lp.card * Rp.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  rcases Nat.eq_zero_or_pos C.card with h0 | hCpos
  · rw [← hCcard, h0]; exact Nat.zero_le _
  let emb := C.orderEmbOfFin rfl
  let c : ℕ → ℕ := fun t => if ht : t < C.card then emb ⟨t, ht⟩ else 0
  have hc_mem : ∀ t (ht : t < C.card), c t ∈ C := fun t ht => by
    simp only [c, dif_pos ht]
    exact Finset.orderEmbOfFin_mem C rfl ⟨t, ht⟩
  have hmono : ∀ t, t + 1 < C.card → c t < c (t + 1) := fun t ht => by
    simp only [c, dif_pos (show t < C.card by omega), dif_pos ht]
    exact emb.strictMono (by exact Fin.mk_lt_mk.2 (by omega))
  -- Every m ∈ C corresponds to some (p, q) ∈ Lp ×ˢ Rp
  have hc_spec : ∀ m ∈ C, ∃ p ∈ Lp, ∃ q ∈ Rp,
      m = N / p * q ∧ N < m ∧
      (m : ℝ) = (N : ℝ) * ((q : ℝ) / (p : ℝ)) ∧
      Real.log (m : ℝ) - Real.log (N : ℝ) = Real.log ((q : ℝ) / (p : ℝ)) ∧
      (1 + fDeriv x₀ U) * (Real.log (m : ℝ) - Real.log (N : ℝ)) ≤
        Real.log (pillai m : ℝ) - Real.log (pillai N : ℝ) ∧
      m ≤ ⌊(N : ℝ) * Real.exp U⌋₊ := by
    intro m hm
    rcases Finset.mem_image.1 hm with ⟨⟨p, q⟩, hpq, rfl⟩
    rcases Finset.mem_product.1 hpq with ⟨hp, hq⟩
    obtain ⟨hpp, _, heo, hpx⟩ := hLp p hp
    obtain ⟨hqp, _, heoq, hxq⟩ := hRp q hq
    have hc := candidate_lower_bound hx₀100 hU1 hpp hqp heo heoq hpx hxq
      (hLR p hp q hq).1 (hLR p hp q hq).2
    refine ⟨p, hp, q, hq, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_⟩
    apply Nat.le_floor
    rw [hc.2.1]
    have hle : (q : ℝ) / (p : ℝ) ≤ Real.exp U := by
      have := Real.exp_le_exp.2 (hLR p hp q hq).2
      have hqppos : (0 : ℝ) < (q : ℝ) / (p : ℝ) := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        positivity
      rwa [Real.exp_log hqppos] at this
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hgt0 : N < c 0 := by
    obtain ⟨_, _, _, _, _, hgt, _, _, _, _⟩ := hc_spec (c 0) (hc_mem 0 hCpos)
    exact hgt
  have hbeat0 : ∀ m, 1 ≤ m → m ≤ N → pillai m < pillai (c 0) := by
    intro m hm1 hm2
    obtain ⟨p, hp, q, hq, _, hgt, _, hlog, hlow, _⟩ := hc_spec (c 0) (hc_mem 0 hCpos)
    have hP0 : pillai N < pillai (c 0) := by
      have hfd : 0 < fDeriv x₀ U := fDeriv_pos hx₀100 (by linarith)
      have hlogpos : 0 < Real.log ((c 0 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N_sup_pos ε
        have hgtR : (N : ℝ) < ((c 0 : ℕ) : ℝ) := by exact_mod_cast hgt
        have := Real.log_lt_log hNposR hgtR
        linarith
      have hlogP : Real.log (pillai N : ℝ) < Real.log (pillai (c 0) : ℝ) := by nlinarith
      have h1 : (0 : ℝ) < (pillai N : ℝ) := by exact_mod_cast pillai_pos (N_sup_pos ε)
      have h2 : (0 : ℝ) < (pillai (c 0) : ℝ) := by exact_mod_cast pillai_pos (by have := N_sup_pos ε; omega)
      exact_mod_cast (Real.log_lt_log_iff h1 h2).1 hlogP
    rcases hm2.eq_or_lt with rfl | hlt
    · exact hP0
    · exact lt_trans (pillai_lt_of_lt_N_sup hεpos hm1 hlt) hP0
  have hbeat : ∀ t, t + 1 < C.card → ∀ m, 1 ≤ m → m ≤ c t → pillai m < pillai (c (t + 1)) := by
    intro t ht m hm1 hm2
    obtain ⟨p₁, hp1, q₁, hq1, _, hgt1, hreal1, hlog1, hlow1, _⟩ := hc_spec (c t) (hc_mem t (by omega))
    obtain ⟨p₂, hp2, q₂, hq2, _, hgt2, hreal2, hlog2, hlow2, _⟩ := hc_spec (c (t + 1)) (hc_mem (t + 1) ht)
    have hlt_c : c t < c (t + 1) := hmono t ht
    have hlogP2_gt_N : pillai N < pillai (c (t + 1)) := by
      have hfd : 0 < fDeriv x₀ U := fDeriv_pos hx₀100 (by linarith)
      have hlogpos : 0 < Real.log ((c (t + 1) : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N_sup_pos ε
        have hgtR : (N : ℝ) < ((c (t + 1) : ℕ) : ℝ) := by exact_mod_cast hgt2
        have := Real.log_lt_log hNposR hgtR
        linarith
      have hlogP : Real.log (pillai N : ℝ) < Real.log (pillai (c (t + 1)) : ℝ) := by nlinarith
      have h1 : (0 : ℝ) < (pillai N : ℝ) := by exact_mod_cast pillai_pos (N_sup_pos ε)
      have h2 : (0 : ℝ) < (pillai (c (t + 1)) : ℝ) := by exact_mod_cast pillai_pos (by have := N_sup_pos ε; omega)
      exact_mod_cast (Real.log_lt_log_iff h1 h2).1 hlogP
    by_cases hmN : m < N
    · exact lt_trans (pillai_lt_of_lt_N_sup hεpos hm1 hmN) hlogP2_gt_N
    · push Not at hmN
      -- m ∈ [N, c t], apply window_upper_bound
      have hlog_m_le_ct : Real.log (m : ℝ) - Real.log (N : ℝ) ≤
          Real.log ((c t : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hleR : (m : ℝ) ≤ ((c t : ℕ) : ℝ) := by exact_mod_cast hm2
        have := Real.log_le_log hmposR hleR
        linarith
      have hlog_m_le_U : Real.log (m : ℝ) - Real.log (N : ℝ) ≤ U := by
        have := (hLR p₁ hp1 q₁ hq1).2
        linarith
      have hup := window_upper_bound hx₀100 hU0 hU1 hγ hgap hεU hsmall hmN hlog_m_le_U
      -- Show log (c (t+1)) - log (c t) > 2 * U^2 / x₀
      have hq1_le := (hRp q₁ hq1).2.1
      have hp1_le := (hLp p₁ hp1).2.1
      have hq2_le := (hRp q₂ hq2).2.1
      have hp2_le := (hLp p₂ hp2).2.1
      have hpp1 := (hLp p₁ hp1).1
      have hqp1 := (hRp q₁ hq1).1
      have hpp2 := (hLp p₂ hp2).1
      have hqp2 := (hRp q₂ hq2).1
      have hrat_lt : (q₁ : ℝ) / (p₁ : ℝ) < (q₂ : ℝ) / (p₂ : ℝ) := by
        have hlt_r : ((c t : ℕ) : ℝ) < ((c (t + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_c
        rw [hreal1, hreal2] at hlt_r
        exact lt_of_mul_lt_mul_left hlt_r (by positivity)
      have hnat_lt : q₁ * p₂ < q₂ * p₁ := by
        have hp1pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hpp1.pos
        have hp2pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hpp2.pos
        rw [div_lt_div_iff₀ hp1pos hp2pos] at hrat_lt
        exact_mod_cast hrat_lt
      have hgap_log : 2 * U ^ 2 / x₀ < Real.log ((q₂ : ℝ) / (p₂ : ℝ)) - Real.log ((q₁ : ℝ) / (p₁ : ℝ)) := by
        have h1 : Real.log ((q₂ : ℝ) / (p₂ : ℝ)) - Real.log ((q₁ : ℝ) / (p₁ : ℝ)) =
            Real.log (((q₂ : ℝ) * (p₁ : ℝ)) / ((q₁ : ℝ) * (p₂ : ℝ))) := by
          have hp10 : (p₁ : ℝ) ≠ 0 := by exact_mod_cast hpp1.ne_zero
          have hq10 : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hqp1.ne_zero
          have hp20 : (p₂ : ℝ) ≠ 0 := by exact_mod_cast hpp2.ne_zero
          have hq20 : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hqp2.ne_zero
          rw [← Real.log_div (by positivity) (by positivity)]
          congr 1; field_simp
        rw [h1]
        have hpos_rat : 0 < ((q₂ : ℝ) * (p₁ : ℝ)) / ((q₁ : ℝ) * (p₂ : ℝ)) := by
          have : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hpp1.pos
          have : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hqp1.pos
          have : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hpp2.pos
          have : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hqp2.pos
          positivity
        have hlog_ge : 1 - (((q₂ : ℝ) * (p₁ : ℝ)) / ((q₁ : ℝ) * (p₂ : ℝ)))⁻¹ ≤
            Real.log (((q₂ : ℝ) * (p₁ : ℝ)) / ((q₁ : ℝ) * (p₂ : ℝ))) :=
          Real.one_sub_inv_le_log_of_pos hpos_rat
        have hdiff_ge : (1 : ℝ) ≤ (q₂ : ℝ) * (p₁ : ℝ) - (q₁ : ℝ) * (p₂ : ℝ) := by
          have : q₁ * p₂ + 1 ≤ q₂ * p₁ := hnat_lt
          have h' : (q₁ : ℝ) * (p₂ : ℝ) + 1 ≤ (q₂ : ℝ) * (p₁ : ℝ) := by exact_mod_cast this
          linarith
        have hprod_le : (q₂ : ℝ) * (p₁ : ℝ) ≤ 16 * (x : ℝ) ^ 2 := by
          have hq2' : (q₂ : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast hq2_le
          have hp1' : (p₁ : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast hp1_le
          nlinarith
        have hinv_ge : 1 / (16 * (x : ℝ) ^ 2) ≤
            1 - (((q₂ : ℝ) * (p₁ : ℝ)) / ((q₁ : ℝ) * (p₂ : ℝ)))⁻¹ := by
          have hp1pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hpp1.pos
          have hq2pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hqp2.pos
          rw [inv_div]
          have hsub : 1 - (q₁ : ℝ) * (p₂ : ℝ) / ((q₂ : ℝ) * (p₁ : ℝ)) =
              ((q₂ : ℝ) * (p₁ : ℝ) - (q₁ : ℝ) * (p₂ : ℝ)) / ((q₂ : ℝ) * (p₁ : ℝ)) := by
            field_simp
          rw [hsub]
          calc 1 / (16 * (x : ℝ) ^ 2) ≤ 1 / ((q₂ : ℝ) * (p₁ : ℝ)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod_le
            _ ≤ ((q₂ : ℝ) * (p₁ : ℝ) - (q₁ : ℝ) * (p₂ : ℝ)) / ((q₂ : ℝ) * (p₁ : ℝ)) :=
                div_le_div_of_nonneg_right hdiff_ge (by positivity)
        have hstrict : 2 * U ^ 2 / x₀ < 1 / (16 * (x : ℝ) ^ 2) := by
          have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
          calc 2 * U ^ 2 / x₀ ≤ 2 * U ^ 2 / (x : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hxpos hx₀_lo
            _ < 1 / (16 * (x : ℝ) ^ 2) := by
                rw [div_lt_div_iff₀ hxpos (by positivity)]
                have heq : 2 * U ^ 2 * (16 * (x : ℝ) ^ 2) = (32 * (x : ℝ) * U ^ 2) * (x : ℝ) := by ring
                rw [heq, one_mul]
                have h32 : 32 * (x : ℝ) * U ^ 2 < 1 := by
                  have hnn : 0 ≤ (x : ℝ) * U ^ 2 := by positivity
                  linarith
                calc (32 * (x : ℝ) * U ^ 2) * (x : ℝ) < 1 * (x : ℝ) :=
                      mul_lt_mul_of_pos_right h32 hxpos
                  _ = (x : ℝ) := one_mul _
        linarith
      have hfd : 0 < fDeriv x₀ U := fDeriv_pos hx₀100 (by linarith only [hU0])
      have hlogP_lt : Real.log (pillai m : ℝ) < Real.log (pillai (c (t + 1)) : ℝ) := by
        have h1' : (1 + fDeriv x₀ U) * (Real.log (m : ℝ) - Real.log (N : ℝ)) ≤
            (1 + fDeriv x₀ U) * (Real.log ((c t : ℕ) : ℝ) - Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_m_le_ct (by linarith only [hfd])
        have hdiff : 2 * U ^ 2 / x₀ < (Real.log ((c (t + 1) : ℕ) : ℝ) - Real.log (N : ℝ)) -
            (Real.log ((c t : ℕ) : ℝ) - Real.log (N : ℝ)) := by
          rw [hlog1, hlog2]; exact hgap_log
        have hpos_d : 0 < (Real.log ((c (t + 1) : ℕ) : ℝ) - Real.log (N : ℝ)) -
            (Real.log ((c t : ℕ) : ℝ) - Real.log (N : ℝ)) := by
          have hnn : 0 ≤ 2 * U ^ 2 / x₀ := by positivity
          linarith only [hdiff, hnn]
        have hmul : (Real.log ((c (t + 1) : ℕ) : ℝ) - Real.log (N : ℝ)) -
            (Real.log ((c t : ℕ) : ℝ) - Real.log (N : ℝ)) ≤
            (1 + fDeriv x₀ U) * ((Real.log ((c (t + 1) : ℕ) : ℝ) - Real.log (N : ℝ)) -
              (Real.log ((c t : ℕ) : ℝ) - Real.log (N : ℝ))) := by
          have h0 : 0 ≤ fDeriv x₀ U * ((Real.log ((c (t + 1) : ℕ) : ℝ) - Real.log (N : ℝ)) -
              (Real.log ((c t : ℕ) : ℝ) - Real.log (N : ℝ))) := mul_nonneg hfd.le hpos_d.le
          linarith only [h0]
        have h2' : (1 + fDeriv x₀ U) * (Real.log ((c t : ℕ) : ℝ) - Real.log (N : ℝ)) + 2 * U ^ 2 / x₀ <
            (1 + fDeriv x₀ U) * (Real.log ((c (t + 1) : ℕ) : ℝ) - Real.log (N : ℝ)) := by
          linarith only [hdiff, hmul]
        linarith only [hup, hlow2, h1', h2']
      have h1 : (0 : ℝ) < (pillai m : ℝ) := by exact_mod_cast pillai_pos (by omega)
      have h2 : (0 : ℝ) < (pillai (c (t + 1)) : ℝ) := by exact_mod_cast pillai_pos (by have := N_sup_pos ε; omega)
      exact_mod_cast (Real.log_lt_log_iff h1 h2).1 hlogP_lt
  have hchain := records_from_chain (N_sup_pos ε) hgt0 hmono hbeat0 hbeat
  have hlast_le : c (C.card - 1) ≤ ⌊(N : ℝ) * Real.exp U⌋₊ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hle⟩ := hc_spec (c (C.card - 1)) (hc_mem (C.card - 1) (by omega))
    exact hle
  calc Lp.card * Rp.card = C.card := hCcard.symm
    _ ≤ ((Finset.Ioc N (c (C.card - 1))).filter IsRecord).card := hchain
    _ ≤ ((Finset.Ioc N ⌊(N : ℝ) * Real.exp U⌋₊).filter IsRecord).card := by
      refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
      exact Finset.Ioc_subset_Ioc_right hlast_le

lemma sum_j_mul_sub (k : ℕ) :
    (∑ j ∈ Finset.range k, ((j : ℝ) * ((k : ℝ) - (j : ℝ)))) = (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range k, (j : ℝ) * ((k + 1 : ℕ) - (j : ℝ)) =
        (∑ j ∈ Finset.range k, (j : ℝ) * ((k : ℝ) - (j : ℝ))) + ∑ j ∈ Finset.range k, (j : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hlin : ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have hr : (∑ j ∈ Finset.range k, (j : ℝ)) = ((k * (k - 1) / 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, Finset.sum_range_id]
      rw [hr]
      have h2 : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
      rcases k with _ | k'
      · simp
      · have hcast : ((2 * ((k' + 1) * k' / 2) : ℕ) : ℝ) = (((k' + 1) * k' : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' h2
        push_cast at hcast ⊢
        linarith
    rw [hsplit, ih, hlin]
    push_cast
    ring

lemma jensen_cube {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, f i) ^ 3 ≤ (S.card : ℝ) ^ 2 * ∑ i ∈ S, (f i) ^ 3 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hne.card_pos
  set sumf := ∑ i ∈ S, f i
  have hsum0 : 0 ≤ sumf := Finset.sum_nonneg hf
  set c := sumf / (S.card : ℝ)
  have hc0 : 0 ≤ c := div_nonneg hsum0 hcard.le
  have hterm : ∀ i ∈ S, 0 ≤ (f i) ^ 3 - c ^ 3 - 3 * c ^ 2 * (f i - c) := fun i hi => by
    have hfi := hf i hi
    have hfac : (f i) ^ 3 - c ^ 3 - 3 * c ^ 2 * (f i - c) = (f i - c) ^ 2 * (f i + 2 * c) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hsum_ge : 0 ≤ ∑ i ∈ S, ((f i) ^ 3 - c ^ 3 - 3 * c ^ 2 * (f i - c)) :=
    Finset.sum_nonneg hterm
  have hexp : ∑ i ∈ S, ((f i) ^ 3 - c ^ 3 - 3 * c ^ 2 * (f i - c)) =
      (∑ i ∈ S, (f i) ^ 3) - (S.card : ℝ) * c ^ 3 - 3 * c ^ 2 * (sumf - (S.card : ℝ) * c) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hzero : sumf - (S.card : ℝ) * c = 0 := by
    simp only [c]; field_simp; ring
  rw [hexp, hzero, mul_zero, sub_zero] at hsum_ge
  have hcube : (S.card : ℝ) ^ 2 * ((S.card : ℝ) * c ^ 3) = sumf ^ 3 := by
    simp only [c]; field_simp
  nlinarith

lemma chebyshev_primes_Ioc :
    ∀ᶠ x : ℕ in Filter.atTop,
      (x : ℝ) / Real.log (4 * (x : ℝ)) ≤ (((Finset.Ioc x (4 * x)).filter Nat.Prime).card : ℝ) := by
  have h1 : Filter.Tendsto (fun x : ℕ => Real.log (4 * (x : ℝ) + 1) / (x : ℝ)) Filter.atTop (nhds 0) := by
    have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
    have hcomp : Filter.Tendsto (fun x : ℕ => Real.log (4 * (x : ℝ) + 1) / (4 * (x : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have ht : Filter.Tendsto (fun x : ℕ => 4 * (x : ℝ) + 1) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_add_const_right _ 1 ?_
        exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      refine (hlog.tendsto_div_nhds_zero.comp ht).congr fun x => by simp [Real.rpow_one]
    have hmul : Filter.Tendsto (fun x : ℕ => (4 * (x : ℝ) + 1) / (x : ℝ)) Filter.atTop (nhds 4) := by
      have hinv : Filter.Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hadd := (tendsto_const_nhds (x := (4 : ℝ))).add hinv
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
      field_simp
    have hprod := hcomp.mul hmul
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hpos : (4 * (x : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have h2 : Filter.Tendsto (fun x : ℕ => (4 * Real.sqrt (x : ℝ) * Real.log (4 * (x : ℝ))) / (x : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have ht : Filter.Tendsto (fun x : ℕ => 4 * (x : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have hcomp := (hlog.tendsto_div_nhds_zero.comp ht).const_mul (8 : ℝ)
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hrpow : (4 * (x : ℝ)) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt (x : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [Function.comp_apply, hrpow]
    have hs0 : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.2 hxpos).ne'
    field_simp
    rw [Real.sq_sqrt hxpos.le]
    ring
  have hev1 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  have hev2 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  filter_upwards [Filter.eventually_ge_atTop 10, hev1, hev2] with x hx hlt1 hlt2
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hge := Chebyshev.theta_ge (4 * x)
  have hle := Chebyshev.theta_le_log4_mul_x (x := (x : ℝ)) hxpos.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hsqrt4 : Real.sqrt ((4 * x : ℕ) : ℝ) = 2 * Real.sqrt (x : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have h1' : Real.log (4 * (x : ℝ) + 1) < (1 / 10) * (x : ℝ) := by
    rwa [div_lt_iff₀ hxpos] at hlt1
  have h2' : 4 * Real.sqrt (x : ℝ) * Real.log (4 * (x : ℝ)) < (1 / 10) * (x : ℝ) := by
    rwa [div_lt_iff₀ hxpos] at hlt2
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hdiff_theta : (x : ℝ) ≤ Chebyshev.theta (4 * (x : ℝ)) - Chebyshev.theta (x : ℝ) := by
    have hge' : (4 * (x : ℝ)) * Real.log 2 - Real.log (4 * (x : ℝ) + 1) -
        2 * (2 * Real.sqrt (x : ℝ)) * Real.log (4 * (x : ℝ)) ≤ Chebyshev.theta (4 * (x : ℝ)) := by
      have hcast : ((4 * x : ℕ) : ℝ) = 4 * (x : ℝ) := by push_cast; rfl
      rw [← hcast, ← hsqrt4]
      simpa [Nat.cast_add, Nat.cast_mul] using hge
    rw [hlog4] at hle
    nlinarith
  have htheta_diff_eq : Chebyshev.theta (4 * (x : ℝ)) - Chebyshev.theta (x : ℝ) =
      ∑ p ∈ (Finset.Ioc x (4 * x)).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
    have hf1 : ⌊4 * (x : ℝ)⌋₊ = 4 * x := by
      rw [show 4 * (x : ℝ) = ((4 * x : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    have hf2 : ⌊(x : ℝ)⌋₊ = x := Nat.floor_natCast x
    rw [hf1, hf2]
    have hsub : (Finset.Icc 0 x).filter Nat.Prime ⊆ (Finset.Icc 0 (4 * x)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega))
    have hsdiff : ((Finset.Icc 0 (4 * x)).filter Nat.Prime) \ ((Finset.Icc 0 x).filter Nat.Prime) =
        (Finset.Ioc x (4 * x)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, h1⟩, hp⟩, hnot⟩
        refine ⟨⟨?_, h1⟩, hp⟩
        by_contra hle
        exact hnot ⟨⟨Nat.zero_le _, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨⟨Nat.zero_le _, h2⟩, hp⟩, fun h => by omega⟩
    rw [← Finset.sum_sdiff hsub, hsdiff]; ring
  have hsum_le : ∑ p ∈ (Finset.Ioc x (4 * x)).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((Finset.Ioc x (4 * x)).filter Nat.Prime).card : ℝ) * Real.log (4 * (x : ℝ)) := by
    calc ∑ p ∈ (Finset.Ioc x (4 * x)).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Ioc x (4 * x)).filter Nat.Prime, Real.log (4 * (x : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
          have hp2 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
          exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
            (by exact_mod_cast hp2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hx10 : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  rw [div_le_iff₀ (Real.log_pos (by linarith))]
  linarith

lemma log_three_halves_div_lt :
    Real.log (3 / 2 : ℝ) / Real.log (199 / 100 : ℝ) < 3 / 5 := by
  have hden : 0 < Real.log (199 / 100 : ℝ) := lt_trans (by norm_num) log_199_div_100_gt
  rw [div_lt_iff₀ hden]
  have hpow : ((3 / 2 : ℝ) ^ 5) < ((199 / 100 : ℝ) ^ 3) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma log_four_thirds_div_lt :
    Real.log (4 / 3 : ℝ) / Real.log (199 / 100 : ℝ) < 1 / 2 := by
  have hden : 0 < Real.log (199 / 100 : ℝ) := lt_trans (by norm_num) log_199_div_100_gt
  rw [div_lt_iff₀ hden]
  have hpow : ((4 / 3 : ℝ) ^ 2) < (199 / 100 : ℝ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma bad_slope_bounds {x p e : ℕ} (hx : 100 ≤ x) (hp : p.Prime) (he : 1 ≤ e)
    (hge : phi (4 * (x : ℝ)) ≤ Delta p e) :
    (p : ℝ) ≤ (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) ∧
    (2 ≤ e → (p : ℝ) ≤ (4 * (x : ℝ)) ^ ((1 : ℝ) / 2)) ∧
    (e : ℝ) ≤ 4 * Real.log (4 * (x : ℝ)) := by
  have hx4 : (400 : ℝ) ≤ 4 * (x : ℝ) := by
    have : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have hl4x : 0 < Real.log (4 * (x : ℝ)) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hphi_lo : Real.log (199 / 100 : ℝ) / Real.log (4 * (x : ℝ)) ≤ phi (4 * (x : ℝ)) := by
    unfold phi
    apply div_le_div_of_nonneg_right _ hl4x.le
    apply Real.log_le_log (by norm_num)
    have : 1 / (4 * (x : ℝ)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have h199_pos : 0 < Real.log (199 / 100 : ℝ) := lt_trans (by norm_num) log_199_div_100_gt
  refine ⟨?_, ?_, ?_⟩
  · have hD := Delta_lt_of_ge hp.two_le he
    have hnum : (((1 : ℕ) : ℝ) + 2) / (((1 : ℕ) : ℝ) + 1) = 3 / 2 := by norm_num
    rw [hnum] at hD
    have hlt : Real.log (199 / 100 : ℝ) / Real.log (4 * (x : ℝ)) < Real.log (3 / 2 : ℝ) / Real.log (p : ℝ) :=
      lt_of_le_of_lt (le_trans hphi_lo hge) hD
    rw [div_lt_div_iff₀ hl4x hlp] at hlt
    have hrat := log_three_halves_div_lt
    rw [div_lt_iff₀ h199_pos] at hrat
    have hlogp_lt : Real.log (p : ℝ) < (3 / 5 : ℝ) * Real.log (4 * (x : ℝ)) := by nlinarith
    have hexp := Real.exp_le_exp.2 hlogp_lt.le
    rw [Real.exp_log (show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp.pos)] at hexp
    rw [Real.rpow_def_of_pos (by linarith)]
    simpa [mul_comm] using hexp
  · intro he2
    have hD := Delta_lt_of_ge hp.two_le he2
    have hnum : (((2 : ℕ) : ℝ) + 2) / (((2 : ℕ) : ℝ) + 1) = 4 / 3 := by norm_num
    rw [hnum] at hD
    have hlt : Real.log (199 / 100 : ℝ) / Real.log (4 * (x : ℝ)) < Real.log (4 / 3 : ℝ) / Real.log (p : ℝ) :=
      lt_of_le_of_lt (le_trans hphi_lo hge) hD
    rw [div_lt_div_iff₀ hl4x hlp] at hlt
    have hrat := log_four_thirds_div_lt
    rw [div_lt_iff₀ h199_pos] at hrat
    have hlogp_lt : Real.log (p : ℝ) < (1 / 2 : ℝ) * Real.log (4 * (x : ℝ)) := by nlinarith
    have hexp := Real.exp_le_exp.2 hlogp_lt.le
    rw [Real.exp_log (show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp.pos)] at hexp
    rw [Real.rpow_def_of_pos (by linarith)]
    simpa [mul_comm] using hexp
  · have hD := Delta_lt_div hp.two_le e
    have hlp2 : (69 / 100 : ℝ) < Real.log (p : ℝ) := by
      have h1 : Real.log 2 ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
      have h2 := Real.log_two_gt_d9
      linarith
    have hlt : (68 / 100 : ℝ) / Real.log (4 * (x : ℝ)) < 1 / (((e : ℝ) + 1) * Real.log (p : ℝ)) := by
      have h1 : (68 / 100 : ℝ) / Real.log (4 * (x : ℝ)) < Real.log (199 / 100 : ℝ) / Real.log (4 * (x : ℝ)) :=
        div_lt_div_of_pos_right log_199_div_100_gt hl4x
      linarith
    rw [div_lt_div_iff₀ hl4x (by positivity)] at hlt
    nlinarith

/-- Finite superset of all bad pairs `(p, e)` with `p.Prime`, `1 ≤ e`, `phi (4 * x) ≤ Delta p e`. -/
noncomputable def badPairBox (x : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊) ×ˢ {1}) ∪
  ((Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊) ×ˢ (Finset.Icc 2 ⌊4 * Real.log (4 * (x : ℝ))⌋₊))

lemma mem_badPairBox {x p e : ℕ} (hx : 100 ≤ x) (hp : p.Prime) (he : 1 ≤ e)
    (hge : phi (4 * (x : ℝ)) ≤ Delta p e) : (p, e) ∈ badPairBox x := by
  obtain ⟨h1, h2, h3⟩ := bad_slope_bounds hx hp he hge
  unfold badPairBox
  by_cases he1 : e = 1
  · refine Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hp.two_le, Nat.le_floor h1⟩, ?_⟩)
    simp [he1]
  · have he2 : 2 ≤ e := by omega
    refine Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hp.two_le, Nat.le_floor (h2 he2)⟩,
      Finset.mem_Icc.2 ⟨he2, Nat.le_floor h3⟩⟩)

lemma badPairBox_card_le :
    ∀ᶠ x : ℕ in Filter.atTop,
      ((badPairBox x).card : ℝ) ≤ 2 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by
  have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have ht : Filter.Tendsto (fun x : ℕ => 4 * (x : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun x : ℕ => 4 * Real.log (4 * (x : ℝ)) / (4 * (x : ℝ)) ^ ((1 : ℝ) / 10))
      Filter.atTop (nhds 0) := by
    have := (hlog.tendsto_div_nhds_zero.comp ht).const_mul (4 : ℝ)
    rw [mul_zero] at this
    simpa [mul_div_assoc] using this
  filter_upwards [Filter.eventually_ge_atTop 100, hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with x hx hlt
  have hx4 : (0 : ℝ) < 4 * (x : ℝ) := by positivity
  have hcard : (badPairBox x).card ≤
      ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ + ⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ * ⌊4 * Real.log (4 * (x : ℝ))⌋₊ := by
    unfold badPairBox
    calc ((Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ ×ˢ {1}) ∪
          (Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ ×ˢ Finset.Icc 2 ⌊4 * Real.log (4 * (x : ℝ))⌋₊)).card
        ≤ (Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ ×ˢ {1}).card +
          (Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ ×ˢ Finset.Icc 2 ⌊4 * Real.log (4 * (x : ℝ))⌋₊).card :=
          Finset.card_union_le _ _
      _ = (Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊).card * 1 +
          (Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊).card *
          (Finset.Icc 2 ⌊4 * Real.log (4 * (x : ℝ))⌋₊).card := by
          simp [Finset.card_product]
      _ ≤ ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ +
          ⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ * ⌊4 * Real.log (4 * (x : ℝ))⌋₊ := by
          have h1 : (Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊).card ≤ ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ := by
            rw [Nat.card_Icc]; omega
          have h2 : (Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊).card ≤ ⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ := by
            rw [Nat.card_Icc]; omega
          have h3 : (Finset.Icc 2 ⌊4 * Real.log (4 * (x : ℝ))⌋₊).card ≤ ⌊4 * Real.log (4 * (x : ℝ))⌋₊ := by
            rw [Nat.card_Icc]; omega
          have := Nat.mul_le_mul h2 h3
          omega
  have hcast : ((badPairBox x).card : ℝ) ≤
      (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) + (4 * (x : ℝ)) ^ ((1 : ℝ) / 2) * (4 * Real.log (4 * (x : ℝ))) := by
    have h1 : (⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ : ℝ) ≤ (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) :=
      Nat.floor_le (by positivity)
    have h2 : (⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ : ℝ) ≤ (4 * (x : ℝ)) ^ ((1 : ℝ) / 2) :=
      Nat.floor_le (by positivity)
    have hx100R : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h3 : (⌊4 * Real.log (4 * (x : ℝ))⌋₊ : ℝ) ≤ 4 * Real.log (4 * (x : ℝ)) :=
      Nat.floor_le (by have := Real.log_pos (show (1 : ℝ) < 4 * (x : ℝ) by linarith); positivity)
    have hcardR : ((badPairBox x).card : ℝ) ≤
        (⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ : ℝ) +
        (⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ : ℝ) * (⌊4 * Real.log (4 * (x : ℝ))⌋₊ : ℝ) := by
      exact_mod_cast hcard
    have hmul : (⌊(4 * (x : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ : ℝ) * (⌊4 * Real.log (4 * (x : ℝ))⌋₊ : ℝ) ≤
        (4 * (x : ℝ)) ^ ((1 : ℝ) / 2) * (4 * Real.log (4 * (x : ℝ))) :=
      mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)
    linarith
  have hlt' : 4 * Real.log (4 * (x : ℝ)) ≤ (4 * (x : ℝ)) ^ ((1 : ℝ) / 10) := by
    rw [div_lt_iff₀ (by positivity)] at hlt; linarith
  have hpow_eq : (4 * (x : ℝ)) ^ ((1 : ℝ) / 2) * (4 * (x : ℝ)) ^ ((1 : ℝ) / 10) =
      (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by
    rw [← Real.rpow_add hx4]; norm_num
  have hsecond : (4 * (x : ℝ)) ^ ((1 : ℝ) / 2) * (4 * Real.log (4 * (x : ℝ))) ≤ (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by
    calc (4 * (x : ℝ)) ^ ((1 : ℝ) / 2) * (4 * Real.log (4 * (x : ℝ)))
        ≤ (4 * (x : ℝ)) ^ ((1 : ℝ) / 2) * (4 * (x : ℝ)) ^ ((1 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left hlt' (by positivity)
      _ = (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := hpow_eq
  linarith

lemma log_N_sup_le :
    ∀ᶠ x : ℕ in Filter.atTop, ∀ ε : ℝ,
      phi (4 * (x : ℝ)) ≤ ε → ε ≤ phi (x : ℝ) →
      Real.log (N_sup ε : ℝ) ≤ 7 * (x : ℝ) := by
  have hlog2 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)
  have ht : Filter.Tendsto (fun x : ℕ => 4 * (x : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun x : ℕ => 4 * (Real.log (4 * (x : ℝ))) ^ 2 / (4 * (x : ℝ)) ^ ((2 : ℝ) / 5))
      Filter.atTop (nhds 0) := by
    have h1 := hlog2.tendsto_div_nhds_zero.comp ht
    have h2 := (h1.mul h1).const_mul (4 : ℝ)
    rw [mul_zero, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hx4 : (0 : ℝ) < 4 * (x : ℝ) := by positivity
    simp only [Function.comp_apply]
    have hadd : (4 * (x : ℝ)) ^ ((1 : ℝ) / 5) * (4 * (x : ℝ)) ^ ((1 : ℝ) / 5) =
        (4 * (x : ℝ)) ^ ((2 : ℝ) / 5) := by rw [← Real.rpow_add hx4]; norm_num
    rw [div_mul_div_comm, hadd, ← sq, mul_div_assoc]
  filter_upwards [Filter.eventually_ge_atTop 100, hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
    with x hx hlt ε hε1 hε2
  have hx100R : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx4 : (0 : ℝ) < 4 * (x : ℝ) := by positivity
  have hεpos : 0 < ε := by
    refine lt_of_lt_of_le ?_ hε1
    unfold phi
    have h1 : 0 < Real.log (2 - 1 / (4 * (x : ℝ))) := by
      refine lt_trans (by norm_num : (0 : ℝ) < 68 / 100) (lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_))
      have : 1 / (4 * (x : ℝ)) ≤ 1 / 100 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h2 : 0 < Real.log (4 * (x : ℝ)) := Real.log_pos (by linarith)
    exact div_pos h1 h2
  -- Every prime factor p of N_sup ε satisfies p ≤ 4 * x
  have hpf_le : ∀ p ∈ (N_sup ε).primeFactors, p ≤ 4 * x := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos := hpp.factorization_pos_of_dvd (N_sup_ne_zero ε) (Nat.dvd_of_mem_primeFactors hp)
    rw [N_sup_factorization hεpos p] at hpos
    have hD0 : ε < Delta p 0 := lt_Delta_of_lt_optExp hεpos hpp hpos
    by_contra hgt
    push Not at hgt
    have hp100 : 100 ≤ (p : ℝ) := by
      have : 4 * (x : ℝ) < (p : ℝ) := by exact_mod_cast hgt
      linarith
    have hanti := phi_strictAntiOn (show (100 : ℝ) ≤ 4 * (x : ℝ) by linarith) hp100 (by exact_mod_cast hgt)
    rw [Delta_zero_eq_phi] at hD0
    linarith
  let P4 := (Finset.Icc 0 (4 * x)).filter Nat.Prime
  have hsub : (N_sup ε).primeFactors ⊆ P4 := fun p hp =>
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.zero_le _, hpf_le p hp⟩, Nat.prime_of_mem_primeFactors hp⟩
  have hP4p : ∀ p ∈ P4, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  rw [log_nat_eq_sum (N_sup_ne_zero ε) hsub hP4p]
  have hfac : ∀ p ∈ P4, ((N_sup ε).factorization p : ℝ) * Real.log (p : ℝ) =
      (optExp ε p : ℝ) * Real.log (p : ℝ) := fun p _ => by rw [N_sup_factorization hεpos p]
  rw [Finset.sum_congr rfl hfac]
  -- Split optExp ε p ≤ 1 + (optExp ε p - 1)
  have hsplit : ∑ p ∈ P4, (optExp ε p : ℝ) * Real.log (p : ℝ) ≤
      (∑ p ∈ P4, Real.log (p : ℝ)) +
      ∑ p ∈ P4.filter (fun p => 2 ≤ optExp ε p), (optExp ε p : ℝ) * Real.log (p : ℝ) := by
    have h1 : ∀ p ∈ P4, (optExp ε p : ℝ) * Real.log (p : ℝ) ≤
        Real.log (p : ℝ) + if 2 ≤ optExp ε p then (optExp ε p : ℝ) * Real.log (p : ℝ) else 0 := by
      intro p hp
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP4p p hp).one_lt.le)
      by_cases h2 : 2 ≤ optExp ε p
      · rw [if_pos h2]; linarith
      · rw [if_neg h2, add_zero]
        have hle1 : (optExp ε p : ℝ) ≤ 1 := by exact_mod_cast (show optExp ε p ≤ 1 by omega)
        nlinarith
    calc ∑ p ∈ P4, (optExp ε p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ P4, (Real.log (p : ℝ) + if 2 ≤ optExp ε p then (optExp ε p : ℝ) * Real.log (p : ℝ) else 0) :=
          Finset.sum_le_sum h1
      _ = (∑ p ∈ P4, Real.log (p : ℝ)) +
          ∑ p ∈ P4.filter (fun p => 2 ≤ optExp ε p), (optExp ε p : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact (Finset.sum_filter _ _).symm
  -- First sum = theta(4x) ≤ log 4 * 4x ≤ 6x
  have hsum1 : ∑ p ∈ P4, Real.log (p : ℝ) ≤ 6 * (x : ℝ) := by
    have hth : ∑ p ∈ P4, Real.log (p : ℝ) = Chebyshev.theta (4 * (x : ℝ)) := by
      rw [Chebyshev.theta_eq_sum_Icc]
      have hf : ⌊4 * (x : ℝ)⌋₊ = 4 * x := by
        rw [show 4 * (x : ℝ) = ((4 * x : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      rw [hf]
    rw [hth]
    have hle := Chebyshev.theta_le_log4_mul_x (x := 4 * (x : ℝ)) (by positivity)
    have hlog4 : Real.log 4 < 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    nlinarith
  -- Second sum: every p with 2 ≤ optExp ε p has Delta p 1 > ε ≥ phi(4x), so p ≤ (4x)^(3/5) and optExp ε p ≤ 4 * log(4x)
  have hsum2 : ∑ p ∈ P4.filter (fun p => 2 ≤ optExp ε p), (optExp ε p : ℝ) * Real.log (p : ℝ) ≤ (x : ℝ) := by
    have hsub2 : P4.filter (fun p => 2 ≤ optExp ε p) ⊆ Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ := by
      intro p hp
      have hpP4 := (Finset.mem_filter.1 hp).1
      have hpp := hP4p p hpP4
      have h2 := (Finset.mem_filter.1 hp).2
      have hD1 : phi (4 * (x : ℝ)) ≤ Delta p 1 := le_trans hε1 (lt_Delta_of_lt_optExp hεpos hpp (by omega)).le
      exact Finset.mem_Icc.2 ⟨hpp.two_le, Nat.le_floor (bad_slope_bounds hx hpp le_rfl hD1).1⟩
    have hterm_le : ∀ p ∈ P4.filter (fun p => 2 ≤ optExp ε p),
        (optExp ε p : ℝ) * Real.log (p : ℝ) ≤ 4 * (Real.log (4 * (x : ℝ))) ^ 2 := by
      intro p hp
      have hpP4 := (Finset.mem_filter.1 hp).1
      have hpp := hP4p p hpP4
      have h2 := (Finset.mem_filter.1 hp).2
      have hDprev : phi (4 * (x : ℝ)) ≤ Delta p (optExp ε p - 1) :=
        le_trans hε1 (lt_Delta_of_lt_optExp hεpos hpp (by omega)).le
      have hbound := (bad_slope_bounds hx hpp (by omega) hDprev).2.2
      have he_le : (optExp ε p : ℝ) ≤ 4 * Real.log (4 * (x : ℝ)) := by
        have hD := Delta_lt_div hpp.two_le (optExp ε p - 1)
        have hsub1 : ((optExp ε p - 1 : ℕ) : ℝ) + 1 = (optExp ε p : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ optExp ε p)]; push_cast; ring
        rw [hsub1] at hD
        have hl4x : 0 < Real.log (4 * (x : ℝ)) := Real.log_pos (by linarith)
        have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
        have hlp2 : (69 / 100 : ℝ) < Real.log (p : ℝ) := by
          have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpp.two_le)
          have := Real.log_two_gt_d9; linarith
        have hphi_lo : (68 / 100 : ℝ) / Real.log (4 * (x : ℝ)) < phi (4 * (x : ℝ)) := by
          unfold phi
          apply div_lt_div_of_pos_right _ hl4x
          refine lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_)
          have : 1 / (4 * (x : ℝ)) ≤ 1 / 100 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hltD : (68 / 100 : ℝ) / Real.log (4 * (x : ℝ)) < 1 / ((optExp ε p : ℝ) * Real.log (p : ℝ)) := by
          linarith
        have heo_pos : (0 : ℝ) < (optExp ε p : ℝ) := by exact_mod_cast (show 0 < optExp ε p by omega)
        rw [div_lt_div_iff₀ hl4x (by positivity)] at hltD
        nlinarith
      have hlp_le : Real.log (p : ℝ) ≤ Real.log (4 * (x : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 hpP4).1).2)
      have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hl4x0 : 0 ≤ Real.log (4 * (x : ℝ)) := Real.log_nonneg (by linarith)
      calc (optExp ε p : ℝ) * Real.log (p : ℝ)
          ≤ (4 * Real.log (4 * (x : ℝ))) * Real.log (4 * (x : ℝ)) :=
            mul_le_mul he_le hlp_le hlp0 (by positivity)
        _ = 4 * (Real.log (4 * (x : ℝ))) ^ 2 := by ring
    have hcard_le : ((P4.filter (fun p => 2 ≤ optExp ε p)).card : ℝ) ≤ (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by
      have h1 : (P4.filter (fun p => 2 ≤ optExp ε p)).card ≤ ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ := by
        calc (P4.filter (fun p => 2 ≤ optExp ε p)).card
            ≤ (Finset.Icc 2 ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊).card := Finset.card_le_card hsub2
          _ ≤ ⌊(4 * (x : ℝ)) ^ ((3 : ℝ) / 5)⌋₊ := by rw [Nat.card_Icc]; omega
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    calc ∑ p ∈ P4.filter (fun p => 2 ≤ optExp ε p), (optExp ε p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ P4.filter (fun p => 2 ≤ optExp ε p), (4 * (Real.log (4 * (x : ℝ))) ^ 2) :=
          Finset.sum_le_sum hterm_le
      _ = ((P4.filter (fun p => 2 ≤ optExp ε p)).card : ℝ) * (4 * (Real.log (4 * (x : ℝ))) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) * (4 * (Real.log (4 * (x : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) * ((1 / 4 : ℝ) * (4 * (x : ℝ)) ^ ((2 : ℝ) / 5)) := by
          rw [div_lt_iff₀ (by positivity)] at hlt
          exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ = (x : ℝ) := by
          have hadd : (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) * (4 * (x : ℝ)) ^ ((2 : ℝ) / 5) = 4 * (x : ℝ) := by
            rw [← Real.rpow_add hx4]; norm_num
          linarith
  linarith

/-! Part 5: Binning, summing over good bins, and the final disproof -/

lemma small_prime_of_Delta_one {x : ℕ} (hx : 10000 ≤ x)
    (hls1 : Real.log (4 * (x : ℝ)) / (x : ℝ) ^ ((1 : ℝ) / 5) < 1 / 1000000)
    {ε : ℝ} (hε1 : phi (4 * (x : ℝ)) ≤ ε) (hε2 : ε ≤ phi (x : ℝ))
    {p : ℕ} (hpp : p.Prime) (hD1 : Delta p 1 ≤ ε) :
    100 ≤ (p : ℝ) ∧ 2 / (p : ℝ) ≤ ε := by
  have hxR100 : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 100 ≤ x by omega)
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hx4 : (0 : ℝ) < 4 * (x : ℝ) := by positivity
  have hlx : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hl4x : 1 < Real.log (4 * (x : ℝ)) := by
    have h1 : Real.exp 1 < 400 := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 (by linarith : (400 : ℝ) ≤ 4 * (x : ℝ)))
    rwa [Real.log_exp] at this
  have h1 := Delta_one_ge hpp.two_le
  have hphix : phi (x : ℝ) ≤ Real.log 2 / Real.log (x : ℝ) := by
    unfold phi
    apply div_le_div_of_nonneg_right _ hlx.le
    apply Real.log_le_log
    · have : 1 / (x : ℝ) ≤ 1 / 100 := by rw [div_le_div_iff₀ hxpos (by norm_num)]; linarith
      linarith
    · have : 0 < 1 / (x : ℝ) := by positivity
      linarith
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
  have hlog_ge : (Real.log (4 / 3 : ℝ) / Real.log 2) * Real.log (x : ℝ) ≤ Real.log (p : ℝ) := by
    have hchain : Real.log (4 / 3 : ℝ) / Real.log (p : ℝ) ≤ Real.log 2 / Real.log (x : ℝ) :=
      le_trans h1 (le_trans hD1 (le_trans hε2 hphix))
    rw [div_le_div_iff₀ hlp hlx] at hchain
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_mul_eq_mul_div, div_le_iff₀ hl2]
    linarith
  have hrat_ge : (1 / 3 : ℝ) < Real.log (4 / 3 : ℝ) / Real.log 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num) hl2]
    have hpow : (2 : ℝ) < (4 / 3 : ℝ) ^ 3 := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  have hp_rpow : (x : ℝ) ^ ((1 : ℝ) / 3) ≤ (p : ℝ) := by
    have hlog3 : (1 / 3 : ℝ) * Real.log (x : ℝ) ≤ Real.log (p : ℝ) := by nlinarith
    have hexp := Real.exp_le_exp.2 hlog3
    rw [Real.exp_log (show (0 : ℝ) < (p : ℝ) by exact_mod_cast hpp.pos)] at hexp
    rw [Real.rpow_def_of_pos hxpos]
    simpa [mul_comm] using hexp
  have hp_rpow15 : (x : ℝ) ^ ((1 : ℝ) / 5) ≤ (p : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hp_rpow
  have hls1' : Real.log (4 * (x : ℝ)) < (1 / 1000000 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 5) := by
    rwa [div_lt_iff₀ (by positivity)] at hls1
  have hp100 : 100 ≤ (p : ℝ) := by linarith
  refine ⟨hp100, ?_⟩
  have hphi4_lo : (1 / 2 : ℝ) / Real.log (4 * (x : ℝ)) ≤ phi (4 * (x : ℝ)) := by
    unfold phi
    apply div_le_div_of_nonneg_right _ (by linarith)
    refine le_trans (by norm_num : (1 / 2 : ℝ) ≤ 68 / 100) ?_
    refine (lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_)).le
    have : 1 / (4 * (x : ℝ)) ≤ 1 / 100 := by rw [div_le_div_iff₀ hx4 (by norm_num)]; linarith
    linarith
  have h2p : 2 / (p : ℝ) ≤ (1 / 2 : ℝ) / Real.log (4 * (x : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  linarith

open Classical in
lemma good_bin_one_step {x M K : ℕ} {δ U γ : ℝ}
    (hx : 10000 ≤ x)
    (hδ_pos : 0 < δ) (hU_pos : 0 < U) (hU1 : U ≤ 1 / 10) (hγ_pos : 0 < γ)
    (hγ_eq : γ = (K : ℝ) * δ)
    (hsep : 64 * (x : ℝ) * U ^ 2 < 1)
    (hεU_top : phi (x : ℝ) * U < γ * Real.log 2)
    (hsmall_all : ∀ ε : ℝ, phi (4 * (x : ℝ)) ≤ ε → ε ≤ phi (x : ℝ) →
      ∀ p : ℕ, p.Prime → Delta p 1 ≤ ε → 100 ≤ (p : ℝ) ∧ 2 / (p : ℝ) ≤ ε)
    (hlogN : ∀ ε : ℝ, phi (4 * (x : ℝ)) ≤ ε → ε ≤ phi (x : ℝ) → Real.log (N_sup ε : ℝ) ≤ 7 * (x : ℝ))
    (hbin_diam : ∀ i : ℕ, ∀ p₁ : ℕ, p₁ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
      (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) →
      ∀ p₂ : ℕ, p₂ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
      (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) →
      |(p₂ : ℝ) - (p₁ : ℝ)| ≤ (x : ℝ) * U)
    {p : ℕ}
    (hp : p ∈ ((Finset.range M).filter (fun i => ¬ (i < K + 2 ∨ M ≤ i + K + 2 ∨
      ∃ pe ∈ badPairBox x, |Delta pe.1 pe.2 - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ ((K : ℝ) + 1) * δ))).biUnion
      (fun i =>
        let Pi := ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
          (fun r : ℕ => ⌊(phi (r : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i)
        Pi.filter (fun p => ∃ q ∈ Pi, p < q))) :
    let P := (Finset.Ioc x (4 * x)).filter Nat.Prime
    let bin : ℕ → ℕ := fun r => ⌊(phi (r : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊
    let IsBadBin : ℕ → Prop := fun i =>
      i < K + 2 ∨ M ≤ i + K + 2 ∨
      ∃ pe ∈ badPairBox x, |Delta pe.1 pe.2 - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ ((K : ℝ) + 1) * δ
    let GoodBins := (Finset.range M).filter (fun i => ¬ IsBadBin i)
    ∃ i ∈ GoodBins, ∃ q ∈ P.filter (fun r => bin r = i),
      p ∈ P.filter (fun r => bin r = i) ∧ p < q ∧
      (∀ r ∈ P.filter (fun r => bin r = i), p < r → q ≤ r) ∧
      let ε := (phi (p : ℝ) + phi (q : ℝ)) / 2
      phi (4 * (x : ℝ)) ≤ ε ∧ ε ≤ phi (x : ℝ) ∧
      ((P.filter (fun r => bin r = i ∧ r ≤ p)).card *
       (P.filter (fun r => bin r = i ∧ q ≤ r)).card) ≤
      ((Finset.Ioc (N_sup ε) ⌊(N_sup ε : ℝ) * Real.exp U⌋₊).filter IsRecord).card ∧
      ⌊(N_sup ε : ℝ) * Real.exp U⌋₊ ≤ ⌊Real.exp (8 * (x : ℝ))⌋₊ := by
  intro P bin IsBadBin GoodBins
  have hx100 : 100 ≤ x := by omega
  have hxR100 : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hx4 : (0 : ℝ) < 4 * (x : ℝ) := by positivity
  have hl4x : 1 < Real.log (4 * (x : ℝ)) := by
    have h1 : Real.exp 1 < 400 := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 (by linarith : (400 : ℝ) ≤ 4 * (x : ℝ)))
    rwa [Real.log_exp] at this
  rcases Finset.mem_biUnion.1 hp with ⟨i, hi, hp_filt⟩
  rcases Finset.mem_filter.1 hp_filt with ⟨hpPi, hgt_ex⟩
  let Pi := P.filter (fun r => bin r = i)
  let Above := Pi.filter (fun r => p < r)
  have hAbove_ne : Above.Nonempty := by
    rcases hgt_ex with ⟨q, hq, hpq⟩
    exact ⟨q, Finset.mem_filter.2 ⟨hq, hpq⟩⟩
  let q := Above.min' hAbove_ne
  have hq_mem : q ∈ Above := Finset.min'_mem Above hAbove_ne
  have hqPi : q ∈ Pi := (Finset.mem_filter.1 hq_mem).1
  have hpq : p < q := (Finset.mem_filter.1 hq_mem).2
  have hq_min : ∀ r ∈ Pi, p < r → q ≤ r := fun r hr hpr =>
    Finset.min'_le Above r (Finset.mem_filter.2 ⟨hr, hpr⟩)
  set ε := (phi (p : ℝ) + phi (q : ℝ)) / 2 with hε_def
  have hpP : p ∈ P := (Finset.mem_filter.1 hpPi).1
  have hqP : q ∈ P := (Finset.mem_filter.1 hqPi).1
  have hp100 : (100 : ℝ) ≤ (p : ℝ) := by
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hpP).1).1; exact_mod_cast (show 100 ≤ p by omega)
  have hq100 : (100 : ℝ) ≤ (q : ℝ) := by
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hqP).1).1; exact_mod_cast (show 100 ≤ q by omega)
  have hq4x : (q : ℝ) ≤ 4 * (x : ℝ) := by
    exact_mod_cast (Finset.mem_Ioc.1 (Finset.mem_filter.1 hqP).1).2
  have hpx : (x : ℝ) < (p : ℝ) := by
    exact_mod_cast (Finset.mem_Ioc.1 (Finset.mem_filter.1 hpP).1).1
  have hphipq : phi (q : ℝ) < phi (p : ℝ) := phi_lt_phi hp100 (by exact_mod_cast hpq)
  have hε_lo : phi (4 * (x : ℝ)) ≤ ε := by
    have h1 : phi (4 * (x : ℝ)) ≤ phi (q : ℝ) := phi_le_phi hq100 hq4x
    linarith
  have hε_hi : ε ≤ phi (x : ℝ) := by
    have h1 : phi (p : ℝ) < phi (x : ℝ) := phi_lt_phi hxR100 hpx
    linarith
  obtain ⟨x₀, ⟨hx0_lo, hx0_hi⟩, hx0_eq⟩ := exists_x0_of_mem_Icc (ε := ε) hp100
    (show (p : ℝ) ≤ (q : ℝ) by exact_mod_cast hpq.le)
    (by linarith) (by linarith)
  have hx0_x : (x : ℝ) ≤ x₀ := by linarith
  have hnotbad : ¬ IsBadBin i := (Finset.mem_filter.1 hi).2
  have hiM : i < M := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  have hi_lo : K + 2 ≤ i := by
    by_contra hc; exact hnotbad (Or.inl (by omega))
  have hi_hi : i + K + 2 < M := by
    by_contra hc; exact hnotbad (Or.inr (Or.inl (by omega)))
  have hε_in_bin : phi (4 * (x : ℝ)) + (i : ℝ) * δ ≤ ε ∧
      ε < phi (4 * (x : ℝ)) + ((i : ℝ) + 1) * δ := by
    have hin : ∀ r ∈ Pi, phi (4 * (x : ℝ)) + (i : ℝ) * δ ≤ phi (r : ℝ) ∧
        phi (r : ℝ) < phi (4 * (x : ℝ)) + ((i : ℝ) + 1) * δ := fun r hr => by
      have hbr : bin r = i := (Finset.mem_filter.1 hr).2
      have hrP := (Finset.mem_filter.1 hr).1
      have hr_le : (r : ℝ) ≤ 4 * (x : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.1 (Finset.mem_filter.1 hrP).1).2
      have hr100 : (100 : ℝ) ≤ (r : ℝ) := by
        have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hrP).1).1
        exact_mod_cast (show 100 ≤ r by omega)
      have hnonneg : 0 ≤ (phi (r : ℝ) - phi (4 * (x : ℝ))) / δ :=
        div_nonneg (sub_nonneg.2 (phi_le_phi hr100 hr_le)) hδ_pos.le
      have h1 : (i : ℝ) ≤ (phi (r : ℝ) - phi (4 * (x : ℝ))) / δ := by rw [← hbr]; exact Nat.floor_le hnonneg
      have h2 : (phi (r : ℝ) - phi (4 * (x : ℝ))) / δ < (i : ℝ) + 1 := by rw [← hbr]; exact Nat.lt_floor_add_one _
      rw [le_div_iff₀ hδ_pos] at h1; rw [div_lt_iff₀ hδ_pos] at h2
      exact ⟨by linarith, by linarith⟩
    have h1 := hin p hpPi
    have h2 := hin q hqPi
    exact ⟨by linarith, by linarith⟩
  have hgap : ∀ r e : ℕ, r.Prime → 1 ≤ e → γ ≤ |Delta r e - phi x₀| := by
    intro r e hrr he1
    rw [hx0_eq]
    by_cases hbelow : Delta r e < phi (4 * (x : ℝ))
    · rw [abs_of_neg (by linarith)]
      have hiK : ((K : ℝ) + 2) * δ ≤ (i : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi_lo) hδ_pos.le
      rw [hγ_eq]; linarith
    · push Not at hbelow
      have hmem := mem_badPairBox hx100 hrr he1 hbelow
      have hgt : ((K : ℝ) + 1) * δ < |Delta r e - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| := by
        by_contra hc
        push Not at hc
        exact hnotbad (Or.inr (Or.inr ⟨(r, e), hmem, hc⟩))
      have htri := abs_sub_abs_le_abs_sub (Delta r e - (phi (4 * (x : ℝ)) + (i : ℝ) * δ))
        (ε - (phi (4 * (x : ℝ)) + (i : ℝ) * δ))
      have hsub : (Delta r e - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)) -
          (ε - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)) = Delta r e - ε := by ring
      rw [hsub] at htri
      have hεd : |ε - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ δ := by
        rw [abs_of_nonneg (by linarith)]; linarith
      rw [hγ_eq]; linarith
  have hεU : phi x₀ * U < γ * Real.log 2 := by
    rw [hx0_eq]
    have : ε * U ≤ phi (x : ℝ) * U := mul_le_mul_of_nonneg_right hε_hi hU_pos.le
    linarith
  have hsmall : ∀ r : ℕ, r.Prime → Delta r 1 ≤ phi x₀ → 100 ≤ (r : ℝ) ∧ 2 / (r : ℝ) ≤ phi x₀ := by
    rw [hx0_eq]; exact hsmall_all ε hε_lo hε_hi
  let Lp := P.filter (fun r => bin r = i ∧ r ≤ p)
  let Rp := P.filter (fun r => bin r = i ∧ q ≤ r)
  have hεpos : 0 < ε := by
    refine lt_of_lt_of_le ?_ hε_lo
    unfold phi
    have h1 : 0 < Real.log (2 - 1 / (4 * (x : ℝ))) := by
      refine lt_trans (by norm_num : (0 : ℝ) < 68 / 100) (lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_))
      have : 1 / (4 * (x : ℝ)) ≤ 1 / 100 := by rw [div_le_div_iff₀ hx4 (by norm_num)]; linarith
      linarith
    exact div_pos h1 (by linarith)
  have hLp : ∀ r ∈ Lp, r.Prime ∧ r ≤ 4 * x ∧ optExp (phi x₀) r = 1 ∧ (r : ℝ) ≤ x₀ := by
    intro r hr
    have hrP := (Finset.mem_filter.1 hr).1
    have hrp := (Finset.mem_filter.1 hrP).2
    have hrl := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hrP).1).1
    have hru := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hrP).1).2
    have hr_lep : r ≤ p := (Finset.mem_filter.1 hr).2.2
    refine ⟨hrp, hru, ?_, ?_⟩
    · rw [hx0_eq]
      apply optExp_eq_one_of_lt_le hεpos hrp
      · rw [Delta_zero_eq_phi]
        have hr100 : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 100 ≤ r by omega)
        have h1 : phi (p : ℝ) ≤ phi (r : ℝ) := phi_le_phi hr100 (by exact_mod_cast hr_lep)
        linarith
      · by_contra hc
        push Not at hc
        have hb := (bad_slope_bounds hx100 hrp le_rfl (le_trans hε_lo hc.le)).1
        have hr_gt : (x : ℝ) < (r : ℝ) := by exact_mod_cast hrl
        have hpow_lt : (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) < (x : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hxpos.le]
          have h4 : (4 : ℝ) ^ ((3 : ℝ) / 5) ≤ 4 := by
            calc (4 : ℝ) ^ ((3 : ℝ) / 5) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := Real.rpow_one 4
          have h2 : (4 : ℝ) < (x : ℝ) ^ ((2 : ℝ) / 5) := by
            have : (4 : ℝ) ^ 5 < (x : ℝ) ^ 2 := by
              have : (10000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
              nlinarith
            have hpow := Real.rpow_lt_rpow (by positivity) this (show (0 : ℝ) < 1 / 5 by norm_num)
            rw [← Real.rpow_natCast (4 : ℝ) 5, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_mul hxpos.le] at hpow
            norm_num at hpow; exact hpow
          have hmul : (x : ℝ) ^ ((3 : ℝ) / 5) * (x : ℝ) ^ ((2 : ℝ) / 5) = (x : ℝ) := by
            rw [← Real.rpow_add hxpos]; norm_num
          nlinarith [Real.rpow_pos_of_pos hxpos ((3 : ℝ) / 5)]
        linarith
    · exact le_trans (by exact_mod_cast hr_lep) hx0_lo
  have hRp : ∀ r ∈ Rp, r.Prime ∧ r ≤ 4 * x ∧ optExp (phi x₀) r = 0 ∧ x₀ ≤ (r : ℝ) := by
    intro r hr
    have hrP := (Finset.mem_filter.1 hr).1
    have hrp := (Finset.mem_filter.1 hrP).2
    have hru := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hrP).1).2
    have hr_geq : q ≤ r := (Finset.mem_filter.1 hr).2.2
    refine ⟨hrp, hru, ?_, ?_⟩
    · rw [hx0_eq]
      apply optExp_eq_zero_of_Delta_le hεpos hrp
      rw [Delta_zero_eq_phi]
      have h1 : phi (r : ℝ) ≤ phi (q : ℝ) := phi_le_phi hq100 (by exact_mod_cast hr_geq)
      linarith
    · exact le_trans hx0_hi (by exact_mod_cast hr_geq)
  have hLR : ∀ r₁ ∈ Lp, ∀ r₂ ∈ Rp, r₁ < r₂ ∧ Real.log ((r₂ : ℝ) / (r₁ : ℝ)) ≤ U := by
    intro r₁ hr1 r₂ hr2
    have hr1_lep : r₁ ≤ p := (Finset.mem_filter.1 hr1).2.2
    have hr2_geq : q ≤ r₂ := (Finset.mem_filter.1 hr2).2.2
    refine ⟨by omega, ?_⟩
    have hr1_Pi : r₁ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
        (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) :=
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr1).1, (Finset.mem_filter.1 hr1).2.1⟩
    have hr2_Pi : r₂ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
        (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) :=
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr2).1, (Finset.mem_filter.1 hr2).2.1⟩
    have hdist := hbin_diam i r₁ hr1_Pi r₂ hr2_Pi
    rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast (show r₁ ≤ r₂ by omega)))] at hdist
    have hr1_gt_x : (x : ℝ) < (r₁ : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hr1).1).1).1
    have hlog_le : Real.log ((r₂ : ℝ) / (r₁ : ℝ)) ≤ ((r₂ : ℝ) - (r₁ : ℝ)) / (r₁ : ℝ) := by
      have hr1_pos : (0 : ℝ) < (r₁ : ℝ) := by linarith
      have hr2_pos : (0 : ℝ) < (r₂ : ℝ) := by
        have : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (show r₁ ≤ r₂ by omega)
        linarith
      have h1 := Real.log_le_sub_one_of_pos (div_pos hr2_pos hr1_pos)
      have h2 : (r₂ : ℝ) / (r₁ : ℝ) - 1 = ((r₂ : ℝ) - (r₁ : ℝ)) / (r₁ : ℝ) := by
        have : (r₁ : ℝ) ≠ 0 := by linarith
        field_simp
      linarith
    have hdiv_le : ((r₂ : ℝ) - (r₁ : ℝ)) / (r₁ : ℝ) ≤ U := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact le_trans hlog_le hdiv_le
  have hstep_cnt := records_in_good_step hx100 hx0_x hU_pos hU1 hγ_pos hgap hεU hsmall hsep hLp hRp hLR
  rw [hx0_eq] at hstep_cnt
  have htop_le : ⌊(N_sup ε : ℝ) * Real.exp U⌋₊ ≤ ⌊Real.exp (8 * (x : ℝ))⌋₊ := by
    apply Nat.floor_mono
    have h1 := hlogN ε hε_lo hε_hi
    have h2 : (N_sup ε : ℝ) ≤ Real.exp (7 * (x : ℝ)) := by
      have := Real.exp_le_exp.2 h1
      rwa [Real.exp_log (by exact_mod_cast N_sup_pos ε)] at this
    calc (N_sup ε : ℝ) * Real.exp U
        ≤ Real.exp (7 * (x : ℝ)) * Real.exp U := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (7 * (x : ℝ) + U) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (8 * (x : ℝ)) := Real.exp_le_exp.2 (by linarith)
  exact ⟨i, hi, q, hqPi, hpPi, hpq, hq_min, hε_lo, hε_hi, hstep_cnt, htop_le⟩

open Classical in
lemma good_bins_step_records {x M K : ℕ} {δ U γ : ℝ}
    (hx : 10000 ≤ x)
    (hδ_pos : 0 < δ) (hU_pos : 0 < U) (hU1 : U ≤ 1 / 10) (hγ_pos : 0 < γ)
    (hγ_eq : γ = (K : ℝ) * δ)
    (hsep : 64 * (x : ℝ) * U ^ 2 < 1)
    (hεU_top : phi (x : ℝ) * U < γ * Real.log 2)
    (hsmall_all : ∀ ε : ℝ, phi (4 * (x : ℝ)) ≤ ε → ε ≤ phi (x : ℝ) →
      ∀ p : ℕ, p.Prime → Delta p 1 ≤ ε → 100 ≤ (p : ℝ) ∧ 2 / (p : ℝ) ≤ ε)
    (hlogN : ∀ ε : ℝ, phi (4 * (x : ℝ)) ≤ ε → ε ≤ phi (x : ℝ) → Real.log (N_sup ε : ℝ) ≤ 7 * (x : ℝ))
    (hbin_diam : ∀ i : ℕ, ∀ p₁ : ℕ, p₁ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
      (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) →
      ∀ p₂ : ℕ, p₂ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
      (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) →
      |(p₂ : ℝ) - (p₁ : ℝ)| ≤ (x : ℝ) * U) :
    let P := (Finset.Ioc x (4 * x)).filter Nat.Prime
    let bin : ℕ → ℕ := fun p => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊
    let IsBadBin : ℕ → Prop := fun i =>
      i < K + 2 ∨ M ≤ i + K + 2 ∨
      ∃ pe ∈ badPairBox x, |Delta pe.1 pe.2 - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ ((K : ℝ) + 1) * δ
    let GoodBins := (Finset.range M).filter (fun i => ¬ IsBadBin i)
    (∑ i ∈ GoodBins,
      let k := (P.filter (fun r => bin r = i)).card
      (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 6) ≤
    (((Finset.Icc 1 ⌊Real.exp (8 * (x : ℝ))⌋₊).filter IsRecord).card : ℝ) := by
  intro P bin IsBadBin GoodBins
  have hx100 : 100 ≤ x := by omega
  have hxR100 : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hx4 : (0 : ℝ) < 4 * (x : ℝ) := by positivity
  have hl4x : 1 < Real.log (4 * (x : ℝ)) := by
    have h1 : Real.exp 1 < 400 := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 (by linarith : (400 : ℝ) ≤ 4 * (x : ℝ)))
    rwa [Real.log_exp] at this
  let StepSet := GoodBins.biUnion (fun i =>
    let Pi := P.filter (fun p => bin p = i)
    Pi.filter (fun p => ∃ q ∈ Pi, p < q))
  have hstep_data : ∀ p ∈ StepSet,
      ∃ i ∈ GoodBins, ∃ q ∈ P.filter (fun r => bin r = i),
        p ∈ P.filter (fun r => bin r = i) ∧ p < q ∧
        (∀ r ∈ P.filter (fun r => bin r = i), p < r → q ≤ r) ∧
        let ε := (phi (p : ℝ) + phi (q : ℝ)) / 2
        phi (4 * (x : ℝ)) ≤ ε ∧ ε ≤ phi (x : ℝ) ∧
        ((P.filter (fun r => bin r = i ∧ r ≤ p)).card *
         (P.filter (fun r => bin r = i ∧ q ≤ r)).card) ≤
        ((Finset.Ioc (N_sup ε) ⌊(N_sup ε : ℝ) * Real.exp U⌋₊).filter IsRecord).card ∧
        ⌊(N_sup ε : ℝ) * Real.exp U⌋₊ ≤ ⌊Real.exp (8 * (x : ℝ))⌋₊ :=
    fun _ hp => good_bin_one_step hx hδ_pos hU_pos hU1 hγ_pos hγ_eq hsep hεU_top hsmall_all hlogN hbin_diam hp
  choose idx_of hidx_mem next_of hnext_mem hp_in_bin hp_lt_next hnext_min hε_lo_of hε_hi_of hcnt_of htop_of using
    fun p : {p // p ∈ StepSet} => hstep_data p.1 p.2
  let εOf : {p // p ∈ StepSet} → ℝ := fun p => (phi (p.1 : ℝ) + phi (next_of p : ℝ)) / 2
  have hdisj_steps : Set.PairwiseDisjoint (Finset.univ : Finset {p // p ∈ StepSet})
      (fun p => (Finset.Ioc (N_sup (εOf p)) ⌊(N_sup (εOf p) : ℝ) * Real.exp U⌋₊).filter IsRecord) := by
    intro a ha b hb hab
    clear ha hb
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hra hrb
    have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this hab.symm hrb hra hab_val.symm (by omega)
    have hnext_le_b : next_of a ≤ b.1 := by
      have haP : a.1 ∈ P := (Finset.mem_filter.1 (hp_in_bin a)).1
      have hbP : b.1 ∈ P := (Finset.mem_filter.1 (hp_in_bin b)).1
      have hnaP : next_of a ∈ P := (Finset.mem_filter.1 (hnext_mem a)).1
      by_cases hsame : bin b.1 = idx_of a
      · exact hnext_min a b.1 (Finset.mem_filter.2 ⟨hbP, hsame⟩) hlt
      · have hba : bin a.1 = idx_of a := (Finset.mem_filter.1 (hp_in_bin a)).2
        have hbna : bin (next_of a) = idx_of a := (Finset.mem_filter.1 (hnext_mem a)).2
        have hphi_lt : phi (b.1 : ℝ) < phi (a.1 : ℝ) :=
          phi_lt_phi (by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 haP).1).1; exact_mod_cast (show 100 ≤ a.1 by omega))
            (by exact_mod_cast hlt)
        have hbin_le : bin b.1 ≤ bin a.1 :=
          Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
        have hbin_lt : bin b.1 < bin (next_of a) := by omega
        by_contra hc
        push Not at hc
        have hphi_le : phi (next_of a : ℝ) < phi (b.1 : ℝ) :=
          phi_lt_phi (by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hbP).1).1; exact_mod_cast (show 100 ≤ b.1 by omega))
            (by exact_mod_cast hc)
        have := Nat.floor_mono (div_le_div_of_nonneg_right (show phi (next_of a : ℝ) - phi (4 * (x : ℝ)) ≤
            phi (b.1 : ℝ) - phi (4 * (x : ℝ)) by linarith) hδ_pos.le)
        change bin (next_of a) ≤ bin b.1 at this
        omega
    have haP : a.1 ∈ P := (Finset.mem_filter.1 (hp_in_bin a)).1
    have hbP : b.1 ∈ P := (Finset.mem_filter.1 (hp_in_bin b)).1
    have hnaP : next_of a ∈ P := (Finset.mem_filter.1 (hnext_mem a)).1
    have hnbP : next_of b ∈ P := (Finset.mem_filter.1 (hnext_mem b)).1
    have h100 : ∀ m ∈ P, (100 : ℝ) ≤ (m : ℝ) := fun m hm => by
      have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hm).1).1; exact_mod_cast (show 100 ≤ m by omega)
    have hphi_na_lt_a : phi (next_of a : ℝ) < phi (a.1 : ℝ) :=
      phi_lt_phi (h100 a.1 haP) (by exact_mod_cast hp_lt_next a)
    have hphi_nb_lt_b : phi (next_of b : ℝ) < phi (b.1 : ℝ) :=
      phi_lt_phi (h100 b.1 hbP) (by exact_mod_cast hp_lt_next b)
    have hphi_b_le_na : phi (b.1 : ℝ) ≤ phi (next_of a : ℝ) :=
      phi_le_phi (h100 (next_of a) hnaP) (by exact_mod_cast hnext_le_b)
    have hεb_lt_b : εOf b < phi (b.1 : ℝ) := by dsimp only [εOf]; linarith
    have hphib_lt_εa : phi (b.1 : ℝ) < εOf a := by dsimp only [εOf]; linarith
    have hεb_lt_εa : εOf b < εOf a := lt_trans hεb_lt_b hphib_lt_εa
    have hεb_pos : 0 < εOf b := by
      refine lt_of_lt_of_le ?_ (hε_lo_of b)
      unfold phi
      have h1 : 0 < Real.log (2 - 1 / (4 * (x : ℝ))) := by
        refine lt_trans (by norm_num : (0 : ℝ) < 68 / 100) (lt_of_lt_of_le log_199_div_100_gt (Real.log_le_log (by norm_num) ?_))
        have : 1 / (4 * (x : ℝ)) ≤ 1 / 100 := by rw [div_le_div_iff₀ hx4 (by norm_num)]; linarith
        linarith
      exact div_pos h1 (by linarith)
    have hεa_pos : 0 < εOf a := lt_trans hεb_pos hεb_lt_εa
    have hdvd_N : b.1 * N_sup (εOf a) ∣ N_sup (εOf b) := by
      have hbp : b.1.Prime := (Finset.mem_filter.1 hbP).2
      rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hbp.ne_zero (N_sup_ne_zero _)) (N_sup_ne_zero _)]
      intro q
      rw [Nat.factorization_mul hbp.ne_zero (N_sup_ne_zero _), Finsupp.add_apply,
        N_sup_factorization hεa_pos q, N_sup_factorization hεb_pos q]
      by_cases hqb : q = b.1
      · subst hqb
        rw [hbp.factorization_self]
        have h0 : optExp (εOf a) b.1 = 0 := by
          apply optExp_eq_zero_of_Delta_le hεa_pos hbp
          rw [Delta_zero_eq_phi]; exact hphib_lt_εa.le
        have hge1 : 1 ≤ optExp (εOf b) b.1 := by
          by_contra hc
          have hzero : optExp (εOf b) b.1 = 0 := by omega
          have := Delta_optExp_le hεb_pos hbp
          rw [hzero, Delta_zero_eq_phi] at this
          linarith
        omega
      · rw [hbp.factorization, Finsupp.single_eq_of_ne hqb, zero_add]
        by_cases hqp : q.Prime
        · exact optExp_anti hεb_pos hεb_lt_εa.le hqp
        · simp [optExp, hqp]
    have hle_Nb : b.1 * N_sup (εOf a) ≤ N_sup (εOf b) := Nat.le_of_dvd (N_sup_pos _) hdvd_N
    have h1 : r ≤ ⌊(N_sup (εOf a) : ℝ) * Real.exp U⌋₊ := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hra).1).2
    have h2 : N_sup (εOf b) < r := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hrb).1).1
    have hNa_exp : (N_sup (εOf a) : ℝ) * Real.exp U < (N_sup (εOf b) : ℝ) := by
      have hexp2 : Real.exp U < 2 := by
        have h1' := Real.exp_le_exp.2 hU1
        have : Real.exp (1 / 10 : ℝ) < 2 := by
          have hb := Real.exp_bound (x := (1 / 10 : ℝ)) (n := 2) (by norm_num) (by norm_num)
          simp [Finset.sum_range_succ, Nat.factorial] at hb
          have := (abs_le.1 hb).2; linarith
        linarith
      have hb_gt2 : (2 : ℝ) ≤ (b.1 : ℝ) := by
        have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hbP).1).1
        exact_mod_cast (show 2 ≤ b.1 by omega)
      have hNb_ge : (b.1 : ℝ) * (N_sup (εOf a) : ℝ) ≤ (N_sup (εOf b) : ℝ) := by exact_mod_cast hle_Nb
      have hNapos : (0 : ℝ) < (N_sup (εOf a) : ℝ) := by exact_mod_cast N_sup_pos _
      nlinarith
    have hr_le : (r : ℝ) ≤ (N_sup (εOf a) : ℝ) * Real.exp U :=
      le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    have hr_gt : (N_sup (εOf b) : ℝ) < (r : ℝ) := by exact_mod_cast h2
    linarith
  have hrec_ge_sum : (∑ p : {p // p ∈ StepSet},
      ((P.filter (fun r => bin r = idx_of p ∧ r ≤ p.1)).card *
       (P.filter (fun r => bin r = idx_of p ∧ next_of p ≤ r)).card : ℝ)) ≤
      (((Finset.Icc 1 ⌊Real.exp (8 * (x : ℝ))⌋₊).filter IsRecord).card : ℝ) := by
    have hnat_sum : ∑ p : {p // p ∈ StepSet},
        ((P.filter (fun r => bin r = idx_of p ∧ r ≤ p.1)).card *
         (P.filter (fun r => bin r = idx_of p ∧ next_of p ≤ r)).card) ≤
        ((Finset.Icc 1 ⌊Real.exp (8 * (x : ℝ))⌋₊).filter IsRecord).card := by
      calc ∑ p : {p // p ∈ StepSet},
            ((P.filter (fun r => bin r = idx_of p ∧ r ≤ p.1)).card *
             (P.filter (fun r => bin r = idx_of p ∧ next_of p ≤ r)).card)
          ≤ ∑ p : {p // p ∈ StepSet},
              ((Finset.Ioc (N_sup (εOf p)) ⌊(N_sup (εOf p) : ℝ) * Real.exp U⌋₊).filter IsRecord).card :=
            Finset.sum_le_sum fun p _ => hcnt_of p
        _ = ((Finset.univ : Finset {p // p ∈ StepSet}).biUnion
              (fun p => (Finset.Ioc (N_sup (εOf p)) ⌊(N_sup (εOf p) : ℝ) * Real.exp U⌋₊).filter IsRecord)).card :=
            (Finset.card_biUnion hdisj_steps).symm
        _ ≤ ((Finset.Icc 1 ⌊Real.exp (8 * (x : ℝ))⌋₊).filter IsRecord).card := by
            refine Finset.card_le_card ?_
            intro r hr
            rcases Finset.mem_biUnion.1 hr with ⟨p, _, hrp⟩
            rcases Finset.mem_filter.1 hrp with ⟨hrI, hrRec⟩
            rcases Finset.mem_Ioc.1 hrI with ⟨_, h2⟩
            refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hrRec.1, le_trans h2 (htop_of p)⟩, hrRec⟩
    exact_mod_cast hnat_sum
  have hsum_step_eq :
      (∑ i ∈ GoodBins,
        let k := (P.filter (fun r => bin r = i)).card
        (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 6) =
      ∑ p : {p // p ∈ StepSet},
        ((P.filter (fun r => bin r = idx_of p ∧ r ≤ p.1)).card *
         (P.filter (fun r => bin r = idx_of p ∧ next_of p ≤ r)).card : ℝ) := by
    have hdisj_bins : Set.PairwiseDisjoint (GoodBins : Set ℕ)
        (fun i => (P.filter (fun r => bin r = i)).filter (fun p => ∃ q ∈ P.filter (fun r => bin r = i), p < q)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : bin p = i := (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).2
      have h2 : bin p = j := (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).2
      exact hij (h1.symm.trans h2)
    have hterm_clean : ∀ p : {p // p ∈ StepSet},
        ((P.filter (fun r => bin r = idx_of p ∧ r ≤ p.1)).card *
         (P.filter (fun r => bin r = idx_of p ∧ next_of p ≤ r)).card : ℝ) =
        ((P.filter (fun r => bin r = bin p.1 ∧ r ≤ p.1)).card *
         (P.filter (fun r => bin r = bin p.1 ∧ p.1 < r)).card : ℝ) := by
      intro p
      have hbi : bin p.1 = idx_of p := (Finset.mem_filter.1 (hp_in_bin p)).2
      rw [hbi]
      congr 2
      congr 1
      ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hrP, hrbin, hrq⟩
        exact ⟨hrP, hrbin, lt_of_lt_of_le (hp_lt_next p) hrq⟩
      · rintro ⟨hrP, hrbin, hpr⟩
        exact ⟨hrP, hrbin, hnext_min p r (Finset.mem_filter.2 ⟨hrP, hrbin⟩) hpr⟩
    rw [Finset.sum_congr rfl fun p _ => hterm_clean p]
    rw [show (∑ p : {p // p ∈ StepSet},
        ((P.filter (fun r => bin r = bin p.1 ∧ r ≤ p.1)).card *
         (P.filter (fun r => bin r = bin p.1 ∧ p.1 < r)).card : ℝ)) =
        ∑ p ∈ StepSet,
        ((P.filter (fun r => bin r = bin p ∧ r ≤ p)).card *
         (P.filter (fun r => bin r = bin p ∧ p < r)).card : ℝ) by
      exact Finset.sum_coe_sort StepSet (fun p =>
        ((P.filter (fun r => bin r = bin p ∧ r ≤ p)).card *
         (P.filter (fun r => bin r = bin p ∧ p < r)).card : ℝ))]
    rw [Finset.sum_biUnion hdisj_bins]
    refine Finset.sum_congr rfl fun i _ => ?_
    set Pi := P.filter (fun r => bin r = i)
    set k := Pi.card with hk_def
    let e := Pi.orderEmbOfFin rfl
    have hPi_sum : (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 6 =
        ∑ j ∈ Finset.range k, ((j : ℝ) * ((k : ℝ) - (j : ℝ))) := (sum_j_mul_sub k).symm
    rw [hPi_sum]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hemp : Pi = ∅ := Finset.card_eq_zero.1 hk0
      rw [hemp]; simp [hk0]
    have hshift : ∑ j ∈ Finset.range k, ((j : ℝ) * ((k : ℝ) - (j : ℝ))) =
        ∑ t ∈ Finset.range (k - 1), (((t + 1 : ℕ) : ℝ) * ((k : ℝ) - ((t + 1 : ℕ) : ℝ))) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hk1]
      rw [Finset.sum_range_succ']
      simp
    rw [hshift]
    refine Finset.sum_bij (fun t ht => e ⟨t, by have := Finset.mem_range.1 ht; omega⟩) ?_ ?_ ?_ ?_
    · intro t ht
      have ht' : t < k - 1 := Finset.mem_range.1 ht
      refine Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem Pi rfl ⟨t, by omega⟩, ?_⟩
      refine ⟨e ⟨t + 1, by omega⟩, Finset.orderEmbOfFin_mem Pi rfl ⟨t + 1, by omega⟩, ?_⟩
      exact e.strictMono (Fin.mk_lt_mk.2 (by omega))
    · intro t₁ ht₁ t₂ ht₂ heq
      have := e.injective heq
      simpa [Fin.ext_iff] using this
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpPi, ⟨q, hqPi, hpq⟩⟩
      have hrng : Set.range e = (Pi : Set ℕ) := Finset.range_orderEmbOfFin Pi rfl
      have hp_mem : p ∈ Set.range e := by rw [hrng]; exact hpPi
      have hq_mem : q ∈ Set.range e := by rw [hrng]; exact hqPi
      rcases hp_mem with ⟨⟨t, ht⟩, rfl⟩
      rcases hq_mem with ⟨⟨s, hs⟩, rfl⟩
      have hts : t < s := by
        have := e.lt_iff_lt.1 hpq
        simpa [Fin.lt_def] using this
      exact ⟨t, Finset.mem_range.2 (by omega), rfl⟩
    · intro t ht
      have ht' : t < k - 1 := Finset.mem_range.1 ht
      set p := e ⟨t, by omega⟩
      have hpPi : p ∈ Pi := Finset.orderEmbOfFin_mem Pi rfl ⟨t, by omega⟩
      have hbp : bin p = i := (Finset.mem_filter.1 hpPi).2
      rw [hbp]
      have hle_eq : (P.filter (fun r => bin r = i ∧ r ≤ p)).card = t + 1 := by
        have hsub_eq : P.filter (fun r => bin r = i ∧ r ≤ p) =
            (Finset.univ.filter (fun s : Fin k => s.1 ≤ t)).image e := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hrP, hrbin, hrp⟩
            have hrPi : r ∈ Pi := Finset.mem_filter.2 ⟨hrP, hrbin⟩
            have hr_mem : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin Pi rfl]; exact hrPi
            rcases hr_mem with ⟨s, rfl⟩
            refine ⟨s, ?_, rfl⟩
            have := e.le_iff_le.1 hrp
            simpa [Fin.le_def] using this
          · rintro ⟨s, hs, rfl⟩
            have hsPi : e s ∈ Pi := Finset.orderEmbOfFin_mem Pi rfl s
            exact ⟨(Finset.mem_filter.1 hsPi).1, (Finset.mem_filter.1 hsPi).2,
              e.monotone (Fin.le_def.2 hs)⟩
        rw [hsub_eq, Finset.card_image_of_injective _ e.injective]
        have hcard_fin : (Finset.univ.filter (fun s : Fin k => s.1 ≤ t)).card = t + 1 := by
          have : (Finset.univ.filter (fun s : Fin k => s.1 ≤ t)).image Fin.val = Finset.range (t + 1) := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            constructor
            · rintro ⟨s, hs, rfl⟩; omega
            · intro hm; exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
        exact hcard_fin
      have hgt_eq : (P.filter (fun r => bin r = i ∧ p < r)).card = k - (t + 1) := by
        have hdisj_lr : Disjoint (P.filter (fun r => bin r = i ∧ r ≤ p))
            (P.filter (fun r => bin r = i ∧ p < r)) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          have := (Finset.mem_filter.1 h1).2.2
          have := (Finset.mem_filter.1 h2).2.2
          omega
        have hunion : P.filter (fun r => bin r = i ∧ r ≤ p) ∪ P.filter (fun r => bin r = i ∧ p < r) = Pi := by
          ext r; simp only [Pi, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; rcases le_or_gt r p with h | h
            · exact Or.inl ⟨h1, h2, h⟩
            · exact Or.inr ⟨h1, h2, h⟩
        have hsum_card := Finset.card_union_of_disjoint hdisj_lr
        rw [hunion, hle_eq, ← hk_def] at hsum_card
        omega
      rw [hle_eq, hgt_eq, Nat.cast_sub (by omega : t + 1 ≤ k)]
  linarith only [hrec_ge_sum, hsum_step_eq]

open Classical in
lemma bad_bins_card_le {x M K : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) :
    let IsBadBin : ℕ → Prop := fun i =>
      i < K + 2 ∨ M ≤ i + K + 2 ∨
      ∃ pe ∈ badPairBox x, |Delta pe.1 pe.2 - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ ((K : ℝ) + 1) * δ
    (((Finset.range M).filter IsBadBin).card : ℝ) ≤
      (2 * (K : ℝ) + 3) * ((badPairBox x).card : ℝ) + 2 * (K : ℝ) + 4 := by
  intro IsBadBin
  let BadBins := (Finset.range M).filter IsBadBin
  let B1 := (Finset.range M).filter (fun i => i < K + 2)
  let B2 := (Finset.range M).filter (fun i => M ≤ i + K + 2)
  let B3 : Finset ℕ := (badPairBox x).biUnion (fun pe =>
    (Finset.range M).filter (fun i : ℕ => |Delta pe.1 pe.2 - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ ((K : ℝ) + 1) * δ))
  have hsub_bad : BadBins ⊆ (B1 ∪ B2) ∪ B3 := by
    intro i hi
    rcases Finset.mem_filter.1 hi with ⟨hiM, hbad⟩
    rcases hbad with h1 | h2 | ⟨pe, hpe, h3⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hiM, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hiM, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨pe, hpe, Finset.mem_filter.2 ⟨hiM, h3⟩⟩)
  have hB1 : B1.card ≤ K + 2 := by
    have : B1 ⊆ Finset.range (K + 2) := fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    exact le_trans (Finset.card_le_card this) (by simp)
  have hB2 : B2.card ≤ K + 2 := by
    have : B2 ⊆ Finset.Ico (M - (K + 2)) M := fun i hi => by
      have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      have h2 := (Finset.mem_filter.1 hi).2
      exact Finset.mem_Ico.2 ⟨by omega, h1⟩
    exact le_trans (Finset.card_le_card this) (by rw [Nat.card_Ico]; omega)
  have hB3_each : ∀ pe ∈ badPairBox x,
      ((Finset.range M).filter (fun i : ℕ =>
        |Delta pe.1 pe.2 - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ ((K : ℝ) + 1) * δ)).card ≤ 2 * K + 3 := by
    intro pe _
    set S_pe : Finset ℕ := (Finset.range M).filter (fun i : ℕ =>
      |Delta pe.1 pe.2 - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ ((K : ℝ) + 1) * δ)
    rcases S_pe.eq_empty_or_nonempty with hemp | hne
    · rw [hemp]; simp
    let i0 := S_pe.min' hne
    have hi0 := (Finset.mem_filter.1 (Finset.min'_mem S_pe hne)).2
    have hsub_pe : S_pe ⊆ Finset.Icc i0 (i0 + 2 * K + 2) := by
      intro i hi
      have hi_ge : i0 ≤ i := Finset.min'_le S_pe i hi
      have hi_cond := (Finset.mem_filter.1 hi).2
      have hdist : ((i : ℝ) - (i0 : ℝ)) * δ ≤ (2 * (K : ℝ) + 2) * δ := by
        have h1 := abs_le.1 hi0
        have h2 := abs_le.1 hi_cond
        linarith
      have hleR : (i : ℝ) - (i0 : ℝ) ≤ 2 * (K : ℝ) + 2 := le_of_mul_le_mul_right hdist hδ_pos
      have hleN : i ≤ i0 + 2 * K + 2 := by
        have : (i : ℝ) ≤ ((i0 + 2 * K + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact Finset.mem_Icc.2 ⟨hi_ge, hleN⟩
    calc S_pe.card ≤ (Finset.Icc i0 (i0 + 2 * K + 2)).card := Finset.card_le_card hsub_pe
      _ = 2 * K + 3 := by rw [Nat.card_Icc]; omega
  have hB3 : B3.card ≤ (badPairBox x).card * (2 * K + 3) := by
    calc B3.card ≤ ∑ pe ∈ badPairBox x,
          ((Finset.range M).filter (fun i : ℕ =>
            |Delta pe.1 pe.2 - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ ((K : ℝ) + 1) * δ)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _pe ∈ badPairBox x, (2 * K + 3) := Finset.sum_le_sum hB3_each
      _ = (badPairBox x).card * (2 * K + 3) := by rw [Finset.sum_const, smul_eq_mul]
  have htot : BadBins.card ≤ (K + 2) + (K + 2) + (badPairBox x).card * (2 * K + 3) := by
    calc BadBins.card ≤ ((B1 ∪ B2) ∪ B3).card := Finset.card_le_card hsub_bad
      _ ≤ (B1 ∪ B2).card + B3.card := Finset.card_union_le _ _
      _ ≤ B1.card + B2.card + B3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := by omega
  have htotR : (BadBins.card : ℝ) ≤ ((K + 2 : ℕ) : ℝ) + ((K + 2 : ℕ) : ℝ) +
      ((badPairBox x).card : ℝ) * ((2 * K + 3 : ℕ) : ℝ) := by exact_mod_cast htot
  push_cast at htotR
  linarith

open Classical in
lemma bin_diam_le {x : ℕ} {δ U : ℝ} (hx100 : 100 ≤ x) (hδ_pos : 0 < δ)
    (hU_eq : U = 8 * (Real.log (4 * (x : ℝ))) ^ 2 * δ) :
    ∀ i : ℕ, ∀ p₁ : ℕ, p₁ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
      (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) →
      ∀ p₂ : ℕ, p₂ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
      (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) →
      |(p₂ : ℝ) - (p₁ : ℝ)| ≤ (x : ℝ) * U := by
  intro i p₁ hp1 p₂ hp2
  let P := (Finset.Ioc x (4 * x)).filter Nat.Prime
  let bin : ℕ → ℕ := fun p => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊
  have h1 := (Finset.mem_filter.1 hp1).1
  have h2 := (Finset.mem_filter.1 hp2).1
  have hb1 : bin p₁ = i := (Finset.mem_filter.1 hp1).2
  have hb2 : bin p₂ = i := (Finset.mem_filter.1 hp2).2
  have hp1_lo : (100 : ℝ) ≤ (p₁ : ℝ) := by
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 h1).1).1; exact_mod_cast (show 100 ≤ p₁ by omega)
  have hp2_lo : (100 : ℝ) ≤ (p₂ : ℝ) := by
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 h2).1).1; exact_mod_cast (show 100 ≤ p₂ by omega)
  have hp1_hi : (p₁ : ℝ) ≤ 4 * (x : ℝ) := by
    exact_mod_cast (Finset.mem_Ioc.1 (Finset.mem_filter.1 h1).1).2
  have hp2_hi : (p₂ : ℝ) ≤ 4 * (x : ℝ) := by
    exact_mod_cast (Finset.mem_Ioc.1 (Finset.mem_filter.1 h2).1).2
  have hphi_in : ∀ p ∈ P.filter (fun p : ℕ => bin p = i),
      phi (4 * (x : ℝ)) + (i : ℝ) * δ ≤ phi (p : ℝ) ∧
      phi (p : ℝ) < phi (4 * (x : ℝ)) + ((i : ℝ) + 1) * δ := fun p hp => by
    have hbp : bin p = i := (Finset.mem_filter.1 hp).2
    have hpP := (Finset.mem_filter.1 hp).1
    have hp_le : p ≤ 4 * x := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hpP).1).2
    have hnonneg : 0 ≤ (phi (p : ℝ) - phi (4 * (x : ℝ))) / δ := by
      apply div_nonneg _ hδ_pos.le
      have hp100' : (100 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hpP).1).1; exact_mod_cast (show 100 ≤ p by omega)
      have := phi_le_phi hp100' (by exact_mod_cast hp_le : (p : ℝ) ≤ 4 * (x : ℝ))
      linarith
    have hfl1 : (i : ℝ) ≤ (phi (p : ℝ) - phi (4 * (x : ℝ))) / δ := by
      rw [← hbp]; exact Nat.floor_le hnonneg
    have hfl2 : (phi (p : ℝ) - phi (4 * (x : ℝ))) / δ < (i : ℝ) + 1 := by
      rw [← hbp]; exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ hδ_pos] at hfl1
    rw [div_lt_iff₀ hδ_pos] at hfl2
    exact ⟨by linarith, by linarith⟩
  have hphi_diff : |phi (p₁ : ℝ) - phi (p₂ : ℝ)| ≤ δ := by
    have hi1 := hphi_in p₁ hp1
    have hi2 := hphi_in p₂ hp2
    rw [abs_le]; constructor <;> linarith
  wlog hle : (p₁ : ℝ) ≤ (p₂ : ℝ) generalizing p₁ p₂
  · rw [abs_sub_comm]
    exact this p₂ hp2 p₁ hp1 h2 h1 hb2 hb1 hp2_lo hp1_lo hp2_hi hp1_hi (by rw [abs_sub_comm]; exact hphi_diff) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 hle)]
  have hmvt := (phi_mvt_bounds hp1_lo hle).1
  have hden_le : 2 * (p₂ : ℝ) * (Real.log (p₂ : ℝ)) ^ 2 ≤ 8 * (x : ℝ) * (Real.log (4 * (x : ℝ))) ^ 2 := by
    have hlp2 : Real.log (p₂ : ℝ) ≤ Real.log (4 * (x : ℝ)) := Real.log_le_log (by linarith) hp2_hi
    have hlp2_0 : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (p₂ : ℝ)) ^ 2 ≤ (Real.log (4 * (x : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlp2_0 hlp2 2
    have h1' : 2 * (p₂ : ℝ) ≤ 8 * (x : ℝ) := by linarith
    exact mul_le_mul h1' hsq (sq_nonneg _) (by positivity)
  have hphi_pos_diff : phi (p₁ : ℝ) - phi (p₂ : ℝ) ≤ δ := (abs_le.1 hphi_diff).2
  have hden_pos : 0 < 2 * (p₂ : ℝ) * (Real.log (p₂ : ℝ)) ^ 2 := by
    have : 0 < Real.log (p₂ : ℝ) := Real.log_pos (by linarith)
    positivity
  rw [div_le_iff₀ hden_pos] at hmvt
  calc (p₂ : ℝ) - (p₁ : ℝ)
      ≤ (phi (p₁ : ℝ) - phi (p₂ : ℝ)) * (2 * (p₂ : ℝ) * (Real.log (p₂ : ℝ)) ^ 2) := hmvt
    _ ≤ δ * (8 * (x : ℝ) * (Real.log (4 * (x : ℝ))) ^ 2) := by
        have h0 : 0 ≤ phi (p₁ : ℝ) - phi (p₂ : ℝ) := le_trans (by positivity) (phi_mvt_bounds hp1_lo hle).1
        exact mul_le_mul hphi_pos_diff hden_le hden_pos.le hδ_pos.le
    _ = (x : ℝ) * U := by rw [hU_eq]; ring

open Classical in
lemma bin_card_le {x : ℕ} {δ U : ℝ} (hU_pos : 0 < U)
    (hbin_diam : ∀ i : ℕ, ∀ p₁ : ℕ, p₁ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
      (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) →
      ∀ p₂ : ℕ, p₂ ∈ ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
      (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i) →
      |(p₂ : ℝ) - (p₁ : ℝ)| ≤ (x : ℝ) * U)
    (i : ℕ) :
    ((((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
      (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i)).card : ℝ) ≤ (x : ℝ) * U + 1 := by
  set Pi := ((Finset.Ioc x (4 * x)).filter Nat.Prime).filter
    (fun p : ℕ => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ = i)
  rcases Pi.eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; simp; positivity
  let p0 := Pi.min' hne
  have hp0 := Finset.min'_mem Pi hne
  have hsub_i : Pi ⊆ Finset.Icc p0 (p0 + ⌊(x : ℝ) * U⌋₊) := by
    intro p hp
    have hge : p0 ≤ p := Finset.min'_le Pi p hp
    have hdist := hbin_diam i p0 hp0 p hp
    rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hge))] at hdist
    have hle : p - p0 ≤ ⌊(x : ℝ) * U⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hge]; exact hdist)
    exact Finset.mem_Icc.2 ⟨hge, by omega⟩
  have hcard : Pi.card ≤ ⌊(x : ℝ) * U⌋₊ + 1 := by
    calc Pi.card ≤ (Finset.Icc p0 (p0 + ⌊(x : ℝ) * U⌋₊)).card := Finset.card_le_card hsub_i
      _ = ⌊(x : ℝ) * U⌋₊ + 1 := by rw [Nat.card_Icc]; omega
  have h1 : (Pi.card : ℝ) ≤ (⌊(x : ℝ) * U⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  have h2 : (⌊(x : ℝ) * U⌋₊ : ℝ) ≤ (x : ℝ) * U := Nat.floor_le (by positivity)
  linarith

open Classical in
lemma sgood_cube_div_ge {x : ℕ} {M_real S_good : ℝ} (hx : 10000 ≤ x)
    (hM_real_eq : M_real = 50000 * (Real.log (4 * (x : ℝ))) ^ 2 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5))
    (hS_lo : (x : ℝ) / (2 * Real.log (4 * (x : ℝ))) ≤ S_good) :
    (1 / (10 : ℝ) ^ 14) * (x : ℝ) ^ ((9 : ℝ) / 5) / (Real.log (4 * (x : ℝ))) ^ 7 ≤
      S_good ^ 3 / (6 * M_real ^ 2) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx4 : (0 : ℝ) < 4 * (x : ℝ) := by positivity
  have hl4x : 1 < Real.log (4 * (x : ℝ)) := by
    have h1 : Real.exp 1 < 400 := by have := Real.exp_one_lt_d9; linarith
    have hx400 : (400 : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast (show 400 ≤ 4 * x by omega)
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx400)
    rwa [Real.log_exp] at this
  have hl4x_pos : 0 < Real.log (4 * (x : ℝ)) := by linarith
  have hM_real_pos : 0 < M_real := by rw [hM_real_eq]; positivity
  have hS_pos : 0 ≤ S_good := le_trans (by positivity) hS_lo
  have hS3 : ((x : ℝ) / (2 * Real.log (4 * (x : ℝ)))) ^ 3 ≤ S_good ^ 3 :=
    pow_le_pow_left₀ (by positivity) hS_lo 3
  have hM2 : M_real ^ 2 ≤ (50000 ^ 2 * 4 ^ 2) * (Real.log (4 * (x : ℝ))) ^ 4 * (x : ℝ) ^ ((6 : ℝ) / 5) := by
    rw [hM_real_eq]
    have hpow2 : ((4 * (x : ℝ)) ^ ((3 : ℝ) / 5)) ^ 2 = (4 * (x : ℝ)) ^ ((6 : ℝ) / 5) := by
      rw [sq, ← Real.rpow_add hx4]; norm_num
    have hmul : (4 * (x : ℝ)) ^ ((6 : ℝ) / 5) = (4 : ℝ) ^ ((6 : ℝ) / 5) * (x : ℝ) ^ ((6 : ℝ) / 5) :=
      Real.mul_rpow (by norm_num) hxpos.le
    have h4le : (4 : ℝ) ^ ((6 : ℝ) / 5) ≤ 4 ^ 2 := by
      calc (4 : ℝ) ^ ((6 : ℝ) / 5) ≤ (4 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 ^ 2 := by norm_num
    calc (50000 * (Real.log (4 * (x : ℝ))) ^ 2 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5)) ^ 2
        = 50000 ^ 2 * (Real.log (4 * (x : ℝ))) ^ 4 * ((4 * (x : ℝ)) ^ ((3 : ℝ) / 5)) ^ 2 := by ring
      _ = 50000 ^ 2 * (Real.log (4 * (x : ℝ))) ^ 4 * ((4 : ℝ) ^ ((6 : ℝ) / 5) * (x : ℝ) ^ ((6 : ℝ) / 5)) := by
          rw [hpow2, hmul]
      _ ≤ 50000 ^ 2 * (Real.log (4 * (x : ℝ))) ^ 4 * (4 ^ 2 * (x : ℝ) ^ ((6 : ℝ) / 5)) := by
          gcongr
      _ = (50000 ^ 2 * 4 ^ 2) * (Real.log (4 * (x : ℝ))) ^ 4 * (x : ℝ) ^ ((6 : ℝ) / 5) := by ring
  have hden_le : 6 * M_real ^ 2 ≤ (6 * 50000 ^ 2 * 4 ^ 2) * (Real.log (4 * (x : ℝ))) ^ 4 * (x : ℝ) ^ ((6 : ℝ) / 5) := by
    linarith
  have hconst : (8 * (6 * 50000 ^ 2 * 4 ^ 2) : ℝ) ≤ (10 : ℝ) ^ 14 := by norm_num
  have hxpow : (x : ℝ) ^ 3 / (x : ℝ) ^ ((6 : ℝ) / 5) = (x : ℝ) ^ ((9 : ℝ) / 5) := by
    rw [div_eq_iff (by positivity), ← Real.rpow_add hxpos]
    norm_num
  calc (1 / (10 : ℝ) ^ 14) * (x : ℝ) ^ ((9 : ℝ) / 5) / (Real.log (4 * (x : ℝ))) ^ 7
      ≤ ((x : ℝ) / (2 * Real.log (4 * (x : ℝ)))) ^ 3 /
          ((6 * 50000 ^ 2 * 4 ^ 2) * (Real.log (4 * (x : ℝ))) ^ 4 * (x : ℝ) ^ ((6 : ℝ) / 5)) := by
        rw [div_pow, mul_pow, div_div]
        have hrew : (2 : ℝ) ^ 3 * (Real.log (4 * (x : ℝ))) ^ 3 *
            ((6 * 50000 ^ 2 * 4 ^ 2) * (Real.log (4 * (x : ℝ))) ^ 4 * (x : ℝ) ^ ((6 : ℝ) / 5)) =
            (8 * (6 * 50000 ^ 2 * 4 ^ 2)) * (Real.log (4 * (x : ℝ))) ^ 7 * (x : ℝ) ^ ((6 : ℝ) / 5) := by ring
        rw [hrew, ← hxpow]
        have hrew2 : (x : ℝ) ^ 3 / (x : ℝ) ^ ((6 : ℝ) / 5) / (Real.log (4 * (x : ℝ))) ^ 7 =
            (x : ℝ) ^ 3 / ((Real.log (4 * (x : ℝ))) ^ 7 * (x : ℝ) ^ ((6 : ℝ) / 5)) := by ring
        rw [mul_div_assoc, hrew2, one_div_mul_eq_div, div_div]
        have hrew3 : (Real.log (4 * (x : ℝ))) ^ 7 * (x : ℝ) ^ ((6 : ℝ) / 5) * (10 : ℝ) ^ 14 =
            (10 : ℝ) ^ 14 * (Real.log (4 * (x : ℝ))) ^ 7 * (x : ℝ) ^ ((6 : ℝ) / 5) := by ring
        rw [hrew3]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        gcongr
    _ ≤ S_good ^ 3 / (6 * M_real ^ 2) :=
        div_le_div₀ (by positivity) hS3 (by positivity) hden_le

open Classical in
lemma records_lower_bound_step {x M K : ℕ} {M_real δ U γ : ℝ}
    (hx : 10000 ≤ x)
    (hM_real_eq : M_real = 50000 * (Real.log (4 * (x : ℝ))) ^ 2 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5))
    (hM_hi : (M : ℝ) ≤ M_real)
    (hK_hi : (K : ℝ) ≤ 41 * Real.log (4 * (x : ℝ)))
    (hδ_pos : 0 < δ)
    (hU_eq : U = 8 * (Real.log (4 * (x : ℝ))) ^ 2 * δ)
    (hU_pos : 0 < U) (hU1 : U ≤ 1 / 10) (hU_le : U ≤ 96 / M_real)
    (hγ_pos : 0 < γ) (hγ_eq : γ = (K : ℝ) * δ)
    (hsep : 64 * (x : ℝ) * U ^ 2 < 1)
    (hεU_top : phi (x : ℝ) * U < γ * Real.log 2)
    (hsmall_all : ∀ ε : ℝ, phi (4 * (x : ℝ)) ≤ ε → ε ≤ phi (x : ℝ) →
      ∀ p : ℕ, p.Prime → Delta p 1 ≤ ε → 100 ≤ (p : ℝ) ∧ 2 / (p : ℝ) ≤ ε)
    (hlogN : ∀ ε : ℝ, phi (4 * (x : ℝ)) ≤ ε → ε ≤ phi (x : ℝ) → Real.log (N_sup ε : ℝ) ≤ 7 * (x : ℝ))
    (hcheb : (x : ℝ) / Real.log (4 * (x : ℝ)) ≤ (((Finset.Ioc x (4 * x)).filter Nat.Prime).card : ℝ))
    (hbadbox : ((badPairBox x).card : ℝ) ≤ 2 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5))
    (hls2 : (Real.log (4 * (x : ℝ))) ^ 2 / (x : ℝ) ^ ((1 : ℝ) / 5) < 1 / 100000000)
    (hbin_lt : ∀ p ∈ (Finset.Ioc x (4 * x)).filter Nat.Prime,
      ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊ < M) :
    (1 / (10 : ℝ) ^ 14) * (x : ℝ) ^ ((9 : ℝ) / 5) / (Real.log (4 * (x : ℝ))) ^ 7 - (x : ℝ) ≤
      (((Finset.Icc 1 ⌊Real.exp (8 * (x : ℝ))⌋₊).filter IsRecord).card : ℝ) := by
  have hx100 : 100 ≤ x := by omega
  have hxR100 : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx4 : (0 : ℝ) < 4 * (x : ℝ) := by positivity
  have hl4x : 1 < Real.log (4 * (x : ℝ)) := by
    have h1 : Real.exp 1 < 400 := by have := Real.exp_one_lt_d9; linarith
    have hx400 : (400 : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast (show 400 ≤ 4 * x by omega)
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx400)
    rwa [Real.log_exp] at this
  have hM_real_pos : 0 < M_real := by rw [hM_real_eq]; positivity
  let P := (Finset.Ioc x (4 * x)).filter Nat.Prime
  let bin : ℕ → ℕ := fun p => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊
  let IsBadBin : ℕ → Prop := fun i =>
    i < K + 2 ∨ M ≤ i + K + 2 ∨
    ∃ pe ∈ badPairBox x, |Delta pe.1 pe.2 - (phi (4 * (x : ℝ)) + (i : ℝ) * δ)| ≤ ((K : ℝ) + 1) * δ
  let GoodBins := (Finset.range M).filter (fun i => ¬ IsBadBin i)
  let BadBins := (Finset.range M).filter IsBadBin
  have hBadBins_card : (BadBins.card : ℝ) ≤ (2 * (K : ℝ) + 3) * ((badPairBox x).card : ℝ) + 2 * (K : ℝ) + 4 :=
    bad_bins_card_le hδ_pos
  have hbin_diam : ∀ i : ℕ, ∀ p₁ : ℕ, p₁ ∈ P.filter (fun p : ℕ => bin p = i) →
      ∀ p₂ : ℕ, p₂ ∈ P.filter (fun p : ℕ => bin p = i) →
      |(p₂ : ℝ) - (p₁ : ℝ)| ≤ (x : ℝ) * U :=
    bin_diam_le hx100 hδ_pos hU_eq
  have hbin_card_le : ∀ i, ((P.filter (fun p : ℕ => bin p = i)).card : ℝ) ≤ (x : ℝ) * U + 1 :=
    bin_card_le hU_pos hbin_diam
  have hgood_primes_sum : (x : ℝ) / (2 * Real.log (4 * (x : ℝ))) ≤
      ∑ i ∈ GoodBins, ((P.filter (fun p => bin p = i)).card : ℝ) := by
    have hpart : P.card = (∑ i ∈ GoodBins, (P.filter (fun p => bin p = i)).card) +
        (∑ i ∈ BadBins, (P.filter (fun p => bin p = i)).card) := by
      have h1 : P.card = ∑ i ∈ Finset.range M, (P.filter (fun p => bin p = i)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hp; exact ⟨bin p, hbin_lt p hp, hp, rfl⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro i _ j _ hij
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hij ((Finset.mem_filter.1 hp1).2.symm.trans (Finset.mem_filter.1 hp2).2)
      rw [h1]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range M) IsBadBin _).symm.trans (add_comm _ _)
    have hbad_sum : ∑ i ∈ BadBins, ((P.filter (fun p => bin p = i)).card : ℝ) ≤
        (x : ℝ) / (2 * Real.log (4 * (x : ℝ))) := by
      have h1 : ∑ i ∈ BadBins, ((P.filter (fun p => bin p = i)).card : ℝ) ≤
          (BadBins.card : ℝ) * ((x : ℝ) * U + 1) := by
        calc ∑ i ∈ BadBins, ((P.filter (fun p => bin p = i)).card : ℝ)
            ≤ ∑ _i ∈ BadBins, ((x : ℝ) * U + 1) := Finset.sum_le_sum fun i _ => hbin_card_le i
          _ = (BadBins.card : ℝ) * ((x : ℝ) * U + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hBad_hi : (BadBins.card : ℝ) ≤ 200 * Real.log (4 * (x : ℝ)) * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by
        have hbox : ((badPairBox x).card : ℝ) ≤ 2 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := hbadbox
        have hK1 : 2 * (K : ℝ) + 3 ≤ 85 * Real.log (4 * (x : ℝ)) := by linarith
        have h2 : (2 * (K : ℝ) + 3) * ((badPairBox x).card : ℝ) ≤
            170 * Real.log (4 * (x : ℝ)) * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by
          have : (2 * (K : ℝ) + 3) * ((badPairBox x).card : ℝ) ≤
              (85 * Real.log (4 * (x : ℝ))) * (2 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5)) :=
            mul_le_mul hK1 hbox (Nat.cast_nonneg _) (by positivity)
          linarith
        have h3 : 2 * (K : ℝ) + 4 ≤ 30 * Real.log (4 * (x : ℝ)) * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by
          have hpow : (10 : ℝ) ≤ (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by
            have h10 : (10 : ℝ) ^ 5 ≤ (4 * (x : ℝ)) ^ 3 := by
              have hx10000 : (10000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
              calc (10 : ℝ) ^ 5 ≤ (40000 : ℝ) ^ 3 := by norm_num
                _ ≤ (4 * (x : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
            have hpow' := Real.rpow_le_rpow (by positivity) h10 (show (0 : ℝ) ≤ 1 / 5 by norm_num)
            rw [← Real.rpow_natCast (10 : ℝ) 5, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (4 * (x : ℝ)) 3, ← Real.rpow_mul (by positivity)] at hpow'
            norm_num at hpow'; exact hpow'
          nlinarith
        linarith
      have hterm1 : (200 * Real.log (4 * (x : ℝ)) * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5)) * ((x : ℝ) * U) ≤
          (4 / 10 : ℝ) * (x : ℝ) / Real.log (4 * (x : ℝ)) := by
        have hU' : (x : ℝ) * U ≤ 96 * (x : ℝ) / M_real := by
          calc (x : ℝ) * U ≤ (x : ℝ) * (96 / M_real) := mul_le_mul_of_nonneg_left hU_le hxpos.le
            _ = 96 * (x : ℝ) / M_real := by ring
        calc (200 * Real.log (4 * (x : ℝ)) * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5)) * ((x : ℝ) * U)
            ≤ (200 * Real.log (4 * (x : ℝ)) * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5)) * (96 * (x : ℝ) / M_real) :=
              mul_le_mul_of_nonneg_left hU' (by positivity)
          _ = (19200 / 50000 : ℝ) * (x : ℝ) / Real.log (4 * (x : ℝ)) := by
              rw [hM_real_eq]
              have h4p : (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) ≠ 0 := by positivity
              have hl0 : Real.log (4 * (x : ℝ)) ≠ 0 := by linarith
              field_simp; ring
          _ ≤ (4 / 10 : ℝ) * (x : ℝ) / Real.log (4 * (x : ℝ)) := by
              apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
      have hterm2 : 200 * Real.log (4 * (x : ℝ)) * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) ≤
          (1 / 10 : ℝ) * (x : ℝ) / Real.log (4 * (x : ℝ)) := by
        rw [le_div_iff₀ (by linarith)]
        rw [div_lt_iff₀ (by positivity)] at hls2
        have hpow_le : (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) ≤ 4 * (x : ℝ) ^ ((3 : ℝ) / 5) := by
          rw [Real.mul_rpow (by norm_num) hxpos.le]
          have h4 : (4 : ℝ) ^ ((3 : ℝ) / 5) ≤ 4 := by
            calc (4 : ℝ) ^ ((3 : ℝ) / 5) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := Real.rpow_one 4
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
        have hmulx : (x : ℝ) ^ ((3 : ℝ) / 5) * (x : ℝ) ^ ((1 : ℝ) / 5) ≤ (x : ℝ) := by
          rw [← Real.rpow_add hxpos]
          calc (x : ℝ) ^ ((3 : ℝ) / 5 + (1 : ℝ) / 5) ≤ (x : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (x : ℝ) := Real.rpow_one _
        calc 200 * Real.log (4 * (x : ℝ)) * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) * Real.log (4 * (x : ℝ))
            = 200 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) * (Real.log (4 * (x : ℝ))) ^ 2 := by ring
          _ ≤ 200 * (4 * (x : ℝ) ^ ((3 : ℝ) / 5)) * ((1 / 100000000 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 5)) := by
              have h1 := mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 200)
              exact mul_le_mul h1 hls2.le (sq_nonneg _) (by positivity)
          _ = (800 / 100000000 : ℝ) * ((x : ℝ) ^ ((3 : ℝ) / 5) * (x : ℝ) ^ ((1 : ℝ) / 5)) := by ring
          _ ≤ (1 / 10 : ℝ) * (x : ℝ) := by nlinarith
      have hprod : (BadBins.card : ℝ) * ((x : ℝ) * U + 1) ≤
          (200 * Real.log (4 * (x : ℝ)) * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5)) * ((x : ℝ) * U + 1) :=
        mul_le_mul_of_nonneg_right hBad_hi (by positivity)
      have hadd : (4 / 10 : ℝ) * (x : ℝ) / Real.log (4 * (x : ℝ)) +
          (1 / 10 : ℝ) * (x : ℝ) / Real.log (4 * (x : ℝ)) = (x : ℝ) / (2 * Real.log (4 * (x : ℝ))) := by
        ring
      linarith
    have hpartR : (P.card : ℝ) = (∑ i ∈ GoodBins, ((P.filter (fun p => bin p = i)).card : ℝ)) +
        (∑ i ∈ BadBins, ((P.filter (fun p => bin p = i)).card : ℝ)) := by
      exact_mod_cast hpart
    change (x : ℝ) / Real.log (4 * (x : ℝ)) ≤ (P.card : ℝ) at hcheb
    have : (x : ℝ) / (2 * Real.log (4 * (x : ℝ))) =
        (x : ℝ) / Real.log (4 * (x : ℝ)) - (x : ℝ) / (2 * Real.log (4 * (x : ℝ))) := by ring
    linarith only [hpartR, hcheb, hbad_sum, this]
  have hgood_step :
      (∑ i ∈ GoodBins,
        let k := (P.filter (fun r => bin r = i)).card
        (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 6) ≤
      (((Finset.Icc 1 ⌊Real.exp (8 * (x : ℝ))⌋₊).filter IsRecord).card : ℝ) :=
    good_bins_step_records hx hδ_pos hU_pos hU1 hγ_pos hγ_eq hsep hεU_top hsmall_all hlogN hbin_diam
  set S_good := ∑ i ∈ GoodBins, ((P.filter (fun r => bin r = i)).card : ℝ)
  have hS_lo : (x : ℝ) / (2 * Real.log (4 * (x : ℝ))) ≤ S_good := hgood_primes_sum
  have hS_hi : S_good ≤ 4 * (x : ℝ) := by
    have h1 : ∑ i ∈ GoodBins, (P.filter (fun r => bin r = i)).card ≤ P.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro r hr; rcases Finset.mem_biUnion.1 hr with ⟨_, _, hr'⟩
        exact (Finset.mem_filter.1 hr').1
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro r hr1 hr2
        exact hij ((Finset.mem_filter.1 hr1).2.symm.trans (Finset.mem_filter.1 hr2).2)
    have h2 : P.card ≤ 4 * x := by
      calc P.card ≤ (Finset.Ioc x (4 * x)).card := Finset.card_filter_le _ _
        _ ≤ 4 * x := by rw [Nat.card_Ioc]; omega
    dsimp only [S_good]
    exact_mod_cast le_trans h1 h2
  have hG_le : (GoodBins.card : ℝ) ≤ M_real := by
    have h1 : GoodBins.card ≤ M := by
      calc GoodBins.card ≤ (Finset.range M).card := Finset.card_filter_le _ _
        _ = M := Finset.card_range M
    exact le_trans (by exact_mod_cast h1) hM_hi
  have hjen := jensen_cube GoodBins (fun i => ((P.filter (fun r => bin r = i)).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _)
  have hcube_lo : S_good ^ 3 / M_real ^ 2 ≤
      ∑ i ∈ GoodBins, ((P.filter (fun r => bin r = i)).card : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    calc S_good ^ 3 ≤ (GoodBins.card : ℝ) ^ 2 * ∑ i ∈ GoodBins, ((P.filter (fun r => bin r = i)).card : ℝ) ^ 3 := hjen
      _ ≤ M_real ^ 2 * ∑ i ∈ GoodBins, ((P.filter (fun r => bin r = i)).card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hG_le 2)
            (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) 3)
      _ = (∑ i ∈ GoodBins, ((P.filter (fun r => bin r = i)).card : ℝ) ^ 3) * M_real ^ 2 := mul_comm _ _
  have hmain_sum : S_good ^ 3 / (6 * M_real ^ 2) - (x : ℝ) ≤
      ∑ i ∈ GoodBins,
        let k := (P.filter (fun r => bin r = i)).card
        (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 6 := by
    have heq : (∑ i ∈ GoodBins,
        let k := (P.filter (fun r => bin r = i)).card
        (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 6) =
        (∑ i ∈ GoodBins, ((P.filter (fun r => bin r = i)).card : ℝ) ^ 3) / 6 - S_good / 6 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    have hdiv6 : S_good ^ 3 / (6 * M_real ^ 2) = (S_good ^ 3 / M_real ^ 2) / 6 := by ring
    linarith only [hcube_lo, hS_hi, hdiv6]
  have hS3_bound : (1 / (10 : ℝ) ^ 14) * (x : ℝ) ^ ((9 : ℝ) / 5) / (Real.log (4 * (x : ℝ))) ^ 7 ≤
      S_good ^ 3 / (6 * M_real ^ 2) :=
    sgood_cube_div_ge hx hM_real_eq hS_lo
  linarith only [hS3_bound, hmain_sum, hgood_step]

lemma log_asymptotics_eventually :
    ∀ᶠ x : ℕ in Filter.atTop,
      Real.log (4 * (x : ℝ)) / Real.log (x : ℝ) < 4 / 3 ∧
      Real.log (4 * (x : ℝ)) / (x : ℝ) ^ ((1 : ℝ) / 5) < 1 / 1000000 ∧
      (Real.log (4 * (x : ℝ))) ^ 2 / (x : ℝ) ^ ((1 : ℝ) / 5) < 1 / 100000000 := by
  have hlog_div : Filter.Tendsto (fun x : ℕ => Real.log (4 * (x : ℝ)) / Real.log (x : ℝ))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun x : ℕ => Real.log 4 / Real.log (x : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
    have hlx : Real.log (x : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < x by omega))).ne'
    rw [Real.log_mul (by norm_num) hxpos.ne']; field_simp; ring
  have hlog_small_pow : Filter.Tendsto (fun x : ℕ => Real.log (4 * (x : ℝ)) / (x : ℝ) ^ ((1 : ℝ) / 5))
      Filter.atTop (nhds 0) := by
    have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)
    have ht : Filter.Tendsto (fun x : ℕ => 4 * (x : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have h1 := (hlog.tendsto_div_nhds_zero.comp ht).const_mul ((4 : ℝ) ^ ((1 : ℝ) / 5))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
    simp only [Function.comp_apply]
    rw [Real.mul_rpow (by norm_num) hxpos.le]
    have h40 : (4 : ℝ) ^ ((1 : ℝ) / 5) ≠ 0 := by positivity
    field_simp
  have hlog2_small_pow : Filter.Tendsto (fun x : ℕ => (Real.log (4 * (x : ℝ))) ^ 2 / (x : ℝ) ^ ((1 : ℝ) / 5))
      Filter.atTop (nhds 0) := by
    have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
    have ht : Filter.Tendsto (fun x : ℕ => 4 * (x : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have h1 := hlog.tendsto_div_nhds_zero.comp ht
    have h2 := (h1.mul h1).const_mul ((4 : ℝ) ^ ((1 : ℝ) / 5))
    rw [mul_zero, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
    simp only [Function.comp_apply]
    have hadd : (4 * (x : ℝ)) ^ ((1 : ℝ) / 10) * (4 * (x : ℝ)) ^ ((1 : ℝ) / 10) =
        (4 * (x : ℝ)) ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add (by positivity)]; norm_num
    rw [div_mul_div_comm, hadd, ← sq, Real.mul_rpow (by norm_num) hxpos.le]
    have h40 : (4 : ℝ) ^ ((1 : ℝ) / 5) ≠ 0 := by positivity
    field_simp
  filter_upwards [hlog_div.eventually (gt_mem_nhds (show (1 : ℝ) < 4 / 3 by norm_num)),
    hlog_small_pow.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000000 by norm_num)),
    hlog2_small_pow.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100000000 by norm_num))]
    with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

open Classical in
lemma records_lower_bound :
    ∀ᶠ x : ℕ in Filter.atTop,
      (1 / (10 : ℝ) ^ 14) * (x : ℝ) ^ ((9 : ℝ) / 5) / (Real.log (4 * (x : ℝ))) ^ 7 - (x : ℝ) ≤
        (((Finset.Icc 1 ⌊Real.exp (8 * (x : ℝ))⌋₊).filter IsRecord).card : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 10000, chebyshev_primes_Ioc, badPairBox_card_le, log_N_sup_le,
    log_asymptotics_eventually]
    with x hx hcheb hbadbox hlogN ⟨hlograt, hls1, hls2⟩
  have hx100 : 100 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxR100 : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100
  have hx4 : (0 : ℝ) < 4 * (x : ℝ) := by positivity
  have hlx : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hl4x : 1 < Real.log (4 * (x : ℝ)) := by
    have h1 : Real.exp 1 < 400 := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 (by linarith : (400 : ℝ) ≤ 4 * (x : ℝ)))
    rwa [Real.log_exp] at this
  have hl4x_le : Real.log (4 * (x : ℝ)) ≤ (4 / 3 : ℝ) * Real.log (x : ℝ) := by
    rw [div_lt_iff₀ hlx] at hlograt; linarith
  -- Parameters M, K, δ, U, γ
  set M_real : ℝ := 50000 * (Real.log (4 * (x : ℝ))) ^ 2 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5)
  set M : ℕ := ⌊M_real⌋₊
  set K : ℕ := ⌈40 * Real.log (4 * (x : ℝ))⌉₊
  have hM_ge : (100000 : ℝ) ≤ M_real := by
    have h1 : (1 : ℝ) ≤ (Real.log (4 * (x : ℝ))) ^ 2 := by nlinarith
    have h2 : (2 : ℝ) ≤ (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by
      have h32 : (2 : ℝ) ^ 5 ≤ (4 * (x : ℝ)) ^ 3 := by
        have hx10000 : (10000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        calc (2 : ℝ) ^ 5 ≤ (40000 : ℝ) ^ 3 := by norm_num
          _ ≤ (4 * (x : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have hpow : ((2 : ℝ) ^ 5) ^ ((1 : ℝ) / 5) ≤ ((4 * (x : ℝ)) ^ 3) ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow (by positivity) h32 (by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (4 * (x : ℝ)) 3, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      exact hpow
    nlinarith
  have hM_pos : 0 < M := Nat.floor_pos.2 (by linarith)
  have hM_lo : (1 / 2 : ℝ) * M_real ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one M_real
    linarith
  have hM_hi : (M : ℝ) ≤ M_real := Nat.floor_le (by linarith)
  have hK_lo : 40 * Real.log (4 * (x : ℝ)) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_hi : (K : ℝ) ≤ 41 * Real.log (4 * (x : ℝ)) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 40 * Real.log (4 * (x : ℝ)) by positivity)
    linarith
  -- Bounds on Jlen = phi x - phi (4 * x)
  set Jlen : ℝ := phi (x : ℝ) - phi (4 * (x : ℝ))
  have hJ_bounds := phi_mvt_bounds hxR100 (show (x : ℝ) ≤ 4 * (x : ℝ) by linarith)
  have hJ_pos : 0 < Jlen := by
    have h3x : 0 < 4 * (x : ℝ) - (x : ℝ) := by linarith
    have : 0 < (4 * (x : ℝ) - (x : ℝ)) / (2 * (4 * (x : ℝ)) * (Real.log (4 * (x : ℝ))) ^ 2) := by positivity
    linarith
  have hJ_hi : Jlen ≤ 6 / (Real.log (4 * (x : ℝ))) ^ 2 := by
    have h1 : Jlen ≤ 3 / (Real.log (x : ℝ)) ^ 2 := by
      have heq : (4 * (x : ℝ) - (x : ℝ)) / ((x : ℝ) * (Real.log (x : ℝ)) ^ 2) = 3 / (Real.log (x : ℝ)) ^ 2 := by
        field_simp; ring
      linarith [hJ_bounds.2]
    have hsq : (Real.log (4 * (x : ℝ))) ^ 2 ≤ 2 * (Real.log (x : ℝ)) ^ 2 := by nlinarith
    have h2 : 3 / (Real.log (x : ℝ)) ^ 2 ≤ 6 / (Real.log (4 * (x : ℝ))) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans h1 h2
  set δ : ℝ := Jlen / (M : ℝ)
  have hδ_pos : 0 < δ := div_pos hJ_pos (by exact_mod_cast hM_pos)
  set U : ℝ := 8 * (Real.log (4 * (x : ℝ))) ^ 2 * δ
  set γ : ℝ := (K : ℝ) * δ
  have hU_pos : 0 < U := by positivity
  have hγ_pos : 0 < γ := by
    have : (0 : ℝ) < (K : ℝ) := by linarith
    positivity
  -- Bound U ≤ 96 / M_real
  have hU_le : U ≤ 96 / M_real := by
    have h1 : δ ≤ 6 / ((Real.log (4 * (x : ℝ))) ^ 2 * (M : ℝ)) := by
      simp only [δ]
      calc Jlen / (M : ℝ) ≤ (6 / (Real.log (4 * (x : ℝ))) ^ 2) / (M : ℝ) :=
            div_le_div_of_nonneg_right hJ_hi (by positivity)
        _ = 6 / ((Real.log (4 * (x : ℝ))) ^ 2 * (M : ℝ)) := by ring
    have h2 : U ≤ 48 / (M : ℝ) := by
      simp only [U]
      calc 8 * (Real.log (4 * (x : ℝ))) ^ 2 * δ
          ≤ 8 * (Real.log (4 * (x : ℝ))) ^ 2 * (6 / ((Real.log (4 * (x : ℝ))) ^ 2 * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 48 / (M : ℝ) := by field_simp; ring
    have h3 : 48 / (M : ℝ) ≤ 96 / M_real := by
      rw [div_le_div_iff₀ (by exact_mod_cast hM_pos) (by linarith)]
      linarith
    exact le_trans h2 h3
  have hU1 : U ≤ 1 / 10 := by
    have : 96 / M_real ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  -- Check 64 * x * U^2 < 1
  have hsep : 64 * (x : ℝ) * U ^ 2 < 1 := by
    have hU_lt : U ≤ 1 / (x : ℝ) ^ ((3 : ℝ) / 5) := by
      have h1 : (x : ℝ) ^ ((3 : ℝ) / 5) ≤ (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) :=
        Real.rpow_le_rpow hxpos.le (by linarith) (by norm_num)
      have h2 : 96 * (x : ℝ) ^ ((3 : ℝ) / 5) ≤ M_real := by
        have hlog1 : (1 : ℝ) ≤ (Real.log (4 * (x : ℝ))) ^ 2 := by nlinarith
        have : 96 * (x : ℝ) ^ ((3 : ℝ) / 5) ≤ 50000 * 1 * (4 * (x : ℝ)) ^ ((3 : ℝ) / 5) := by linarith
        nlinarith
      calc U ≤ 96 / M_real := hU_le
        _ ≤ 1 / (x : ℝ) ^ ((3 : ℝ) / 5) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    have hU2 : U ^ 2 ≤ 1 / (x : ℝ) ^ ((6 : ℝ) / 5) := by
      calc U ^ 2 ≤ (1 / (x : ℝ) ^ ((3 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ hU_pos.le hU_lt 2
        _ = 1 / ((x : ℝ) ^ ((3 : ℝ) / 5) * (x : ℝ) ^ ((3 : ℝ) / 5)) := by ring
        _ = 1 / (x : ℝ) ^ ((6 : ℝ) / 5) := by rw [← Real.rpow_add hxpos]; norm_num
    have h64 : (64 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [div_lt_iff₀ (by positivity)] at hls1
      linarith
    have hmul : (x : ℝ) * (1 / (x : ℝ) ^ ((6 : ℝ) / 5)) = 1 / (x : ℝ) ^ ((1 : ℝ) / 5) := by
      have hadd : (x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 5) = (x : ℝ) ^ ((6 : ℝ) / 5) := by
        calc (x : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 5)
            = (x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 5) := by rw [Real.rpow_one]
          _ = (x : ℝ) ^ ((6 : ℝ) / 5) := by rw [← Real.rpow_add hxpos]; norm_num
      rw [← hadd]; field_simp
    calc 64 * (x : ℝ) * U ^ 2 ≤ 64 * (x : ℝ) * (1 / (x : ℝ) ^ ((6 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hU2 (by positivity)
      _ = 64 / (x : ℝ) ^ ((1 : ℝ) / 5) := by rw [mul_assoc, hmul]; ring
      _ < 1 := by rw [div_lt_one (by positivity)]; exact h64
  -- Check phi x * U < γ * log 2 (hence phi x₀ * U < γ * log 2 for all x₀ ≥ x)
  have hεU_top : phi (x : ℝ) * U < γ * Real.log 2 := by
    have hphix : phi (x : ℝ) ≤ (4 / 3 : ℝ) * Real.log 2 / Real.log (4 * (x : ℝ)) := by
      unfold phi
      have h2 : Real.log (2 - 1 / (x : ℝ)) < Real.log 2 := by
        apply Real.log_lt_log
        · have : 1 / (x : ℝ) ≤ 1 / 100 := by rw [div_le_div_iff₀ hxpos (by norm_num)]; linarith
          linarith
        · have : 0 < 1 / (x : ℝ) := by positivity
          linarith
      rw [div_le_div_iff₀ hlx (by linarith)]
      calc Real.log (2 - 1 / (x : ℝ)) * Real.log (4 * (x : ℝ))
          ≤ Real.log 2 * ((4 / 3 : ℝ) * Real.log (x : ℝ)) :=
            mul_le_mul h2.le hl4x_le (by linarith) (Real.log_nonneg (by norm_num))
        _ = (4 / 3 : ℝ) * Real.log 2 * Real.log (x : ℝ) := by ring
    have hleft : phi (x : ℝ) * U ≤ (32 / 3 : ℝ) * Real.log 2 * Real.log (4 * (x : ℝ)) * δ := by
      calc phi (x : ℝ) * U
          ≤ ((4 / 3 : ℝ) * Real.log 2 / Real.log (4 * (x : ℝ))) * (8 * (Real.log (4 * (x : ℝ))) ^ 2 * δ) :=
            mul_le_mul_of_nonneg_right hphix hU_pos.le
        _ = (32 / 3 : ℝ) * Real.log 2 * Real.log (4 * (x : ℝ)) * δ := by field_simp; ring
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hright : 40 * Real.log 2 * Real.log (4 * (x : ℝ)) * δ ≤ γ * Real.log 2 := by
      calc 40 * Real.log 2 * Real.log (4 * (x : ℝ)) * δ
          = (40 * Real.log (4 * (x : ℝ))) * (δ * Real.log 2) := by ring
        _ ≤ (K : ℝ) * (δ * Real.log 2) := mul_le_mul_of_nonneg_right hK_lo (by positivity)
        _ = γ * Real.log 2 := by simp only [γ]; ring
    have hpos_prod : 0 < Real.log 2 * Real.log (4 * (x : ℝ)) * δ := by positivity
    linarith only [hleft, hright, hpos_prod]
  have hsmall_all : ∀ ε : ℝ, phi (4 * (x : ℝ)) ≤ ε → ε ≤ phi (x : ℝ) →
      ∀ p : ℕ, p.Prime → Delta p 1 ≤ ε → 100 ≤ (p : ℝ) ∧ 2 / (p : ℝ) ≤ ε :=
    fun _ hε1 hε2 _ hpp hD1 => small_prime_of_Delta_one hx hls1 hε1 hε2 hpp hD1
  -- Binning of primes in P = (Ioc x (4 * x)).filter Nat.Prime
  let P := (Finset.Ioc x (4 * x)).filter Nat.Prime
  let bin : ℕ → ℕ := fun p => ⌊(phi (p : ℝ) - phi (4 * (x : ℝ))) / δ⌋₊
  have hbin_lt : ∀ p ∈ P, bin p < M := by
    intro p hp
    have hp1 : x < p := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
    have hp2 : p ≤ 4 * x := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
    have hlt_phi : phi (p : ℝ) < phi (x : ℝ) := phi_lt_phi hxR100 (by exact_mod_cast hp1)
    have hlt_div : (phi (p : ℝ) - phi (4 * (x : ℝ))) / δ < (M : ℝ) := by
      simp only [δ]
      rw [div_div_eq_mul_div, div_lt_iff₀ hJ_pos]
      have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hlt_J : phi (p : ℝ) - phi (4 * (x : ℝ)) < Jlen := by
        show phi (p : ℝ) - phi (4 * (x : ℝ)) < phi (x : ℝ) - phi (4 * (x : ℝ))
        linarith only [hlt_phi]
      calc (phi (p : ℝ) - phi (4 * (x : ℝ))) * (M : ℝ) < Jlen * (M : ℝ) :=
            mul_lt_mul_of_pos_right hlt_J hMposR
        _ = (M : ℝ) * Jlen := mul_comm _ _
    have hp100 : (100 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 100 ≤ p by omega)
    have hge_phi : phi (4 * (x : ℝ)) ≤ phi (p : ℝ) := phi_le_phi hp100 (by exact_mod_cast hp2)
    exact (Nat.floor_lt (div_nonneg (sub_nonneg.2 hge_phi) hδ_pos.le)).2 hlt_div
  exact records_lower_bound_step hx rfl hM_hi hK_hi hδ_pos rfl hU_pos hU1 hU_le hγ_pos rfl
    hsep hεU_top hsmall_all hlogN hcheb hbadbox hls2 hbin_lt

open Classical in
lemma a_card_le_bound {M : ℕ} (hM : 1 ≤ M) :
    let n := ((Finset.Icc 1 M).filter IsRecord).card
    1 ≤ n ∧ a n ≤ M := by
  set n := ((Finset.Icc 1 M).filter IsRecord).card with hn_def
  have hrec1 : IsRecord 1 := ⟨le_rfl, fun j hj1 hj2 => by omega⟩
  have h1mem : 1 ∈ (Finset.Icc 1 M).filter IsRecord :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hM⟩, hrec1⟩
  have hn1 : 1 ≤ n := Finset.card_pos.2 ⟨1, h1mem⟩
  refine ⟨hn1, ?_⟩
  -- Prove Nat.count IsRecord (M + 1) = n
  have hcnt : Nat.count IsRecord (M + 1) = n := by
    rw [Nat.count_eq_card_filter_range, hn_def]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, hrec⟩; exact ⟨⟨hrec.1, by omega⟩, hrec⟩
    · rintro ⟨⟨_, hm⟩, hrec⟩; exact ⟨by omega, hrec⟩
  by_contra hgt
  push Not at hgt
  -- If M < a n = Nat.nth IsRecord (n - 1), then count IsRecord (a n) ≥ count IsRecord (M + 1) = n
  have hmono_cnt : Nat.count IsRecord (M + 1) ≤ Nat.count IsRecord (a n) :=
    Nat.count_monotone IsRecord (by omega)
  have hcnt_a : Nat.count IsRecord (a n) = n - 1 := by
    unfold a
    exact Nat.count_nth_of_infinite rec_infinite (n - 1)
  omega

end OMA.P_oeis_a360425_c3

open Classical Filter OMA.S_oeis_a360425_c3 OMA.P_oeis_a360425_c3 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360425_c3.main) := by
  intro h
  -- From IsEquivalent, eventually n ≤ 2 * (6 * (log (sqrt (a n)))^(7/4) + 1)
  have hpos_rhs : ∀ᶠ n : ℕ in atTop,
      6 * (Real.log (Real.sqrt (a n : ℝ))) ^ ((7 : ℝ) / 4) + 1 ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hrec := Nat.nth_mem_of_infinite rec_infinite (n - 1)
    have ha1 : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hrec.1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (a n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have hlog0 : 0 ≤ Real.log (Real.sqrt (a n : ℝ)) := Real.log_nonneg hsq1
    have hrpow0 : 0 ≤ (Real.log (Real.sqrt (a n : ℝ))) ^ ((7 : ℝ) / 4) := Real.rpow_nonneg hlog0 _
    linarith
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hpos_rhs).1 h
  have hbd := ht (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hbd
  -- Show (1 / 10^14) * x^(9/5) / (log(4x))^7 - x > 2 * (6 * (4x)^(7/4) + 1) and > N₀ eventually!
  have hdom : Filter.Tendsto (fun x : ℕ =>
      ((Real.log (4 * (x : ℝ))) ^ 7) / (x : ℝ) ^ ((1 : ℝ) / 20)) atTop (nhds 0) := by
    have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 140 by norm_num)
    have ht4 : Filter.Tendsto (fun x : ℕ => 4 * (x : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have h1 := hlog.tendsto_div_nhds_zero.comp ht4
    have h7 : Filter.Tendsto (fun x : ℕ => (Real.log (4 * (x : ℝ)) / (4 * (x : ℝ)) ^ ((1 : ℝ) / 140)) ^ 7)
        atTop (nhds 0) := by
      simpa using h1.pow 7
    have hmul := h7.const_mul ((4 : ℝ) ^ ((1 : ℝ) / 20))
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
    rw [div_pow, ← Real.rpow_natCast ((4 * (x : ℝ)) ^ ((1 : ℝ) / 140)) 7,
        ← Real.rpow_mul (by positivity)]
    have h7e : (1 : ℝ) / 140 * (7 : ℕ) = 1 / 20 := by norm_num
    rw [h7e, Real.mul_rpow (by norm_num) hxpos.le]
    have h40 : (4 : ℝ) ^ ((1 : ℝ) / 20) ≠ 0 := by positivity
    field_simp
  have hdom_ev := hdom.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (10 : ℝ) ^ 18 by norm_num))
  have hbig_ev : ∀ᶠ x : ℕ in atTop,
      (N₀ : ℝ) + 1000 * (x : ℝ) ^ ((7 : ℝ) / 4) < (1 / (10 : ℝ) ^ 14) * (x : ℝ) ^ ((9 : ℝ) / 5) /
        (Real.log (4 * (x : ℝ))) ^ 7 - (x : ℝ) := by
    have hpow_gt : Filter.Tendsto (fun x : ℕ => (x : ℝ) ^ ((7 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 4)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 10, hdom_ev, hpow_gt.eventually (eventually_ge_atTop ((N₀ : ℝ) + 10))]
      with x hx hlt hbig
    have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
    have hx10 : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hl4x : 0 < Real.log (4 * (x : ℝ)) := Real.log_pos (by linarith)
    rw [div_lt_iff₀ (by positivity)] at hlt
    have h95 : (x : ℝ) ^ ((9 : ℝ) / 5) = (x : ℝ) ^ ((7 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hdiv_ge : 10000 * (x : ℝ) ^ ((7 : ℝ) / 4) ≤
        (1 / (10 : ℝ) ^ 14) * (x : ℝ) ^ ((9 : ℝ) / 5) / (Real.log (4 * (x : ℝ))) ^ 7 := by
      rw [le_div_iff₀ (by positivity), h95]
      have h1 : (Real.log (4 * (x : ℝ))) ^ 7 ≤ (1 / (10 : ℝ) ^ 18) * (x : ℝ) ^ ((1 : ℝ) / 20) := hlt.le
      calc 10000 * (x : ℝ) ^ ((7 : ℝ) / 4) * (Real.log (4 * (x : ℝ))) ^ 7
          ≤ 10000 * (x : ℝ) ^ ((7 : ℝ) / 4) * ((1 / (10 : ℝ) ^ 18) * (x : ℝ) ^ ((1 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / (10 : ℝ) ^ 14) * ((x : ℝ) ^ ((7 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 20)) := by ring
    have hx_le : (x : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 4) := by
      calc (x : ℝ) = (x : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x : ℝ) ^ ((7 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  obtain ⟨x, hx1, hrec_lb, hbig⟩ :=
    ((eventually_ge_atTop 10).and (records_lower_bound.and hbig_ev)).exists
  set M := ⌊Real.exp (8 * (x : ℝ))⌋₊
  have hM1 : 1 ≤ M := by
    apply Nat.le_floor
    have := Real.add_one_le_exp (8 * (x : ℝ))
    have : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    push_cast
    linarith
  obtain ⟨hn1, han_le⟩ := a_card_le_bound hM1
  set n := ((Finset.Icc 1 M).filter IsRecord).card
  have hn_ge_N0 : N₀ ≤ n := by
    have h1 : (N₀ : ℝ) < (n : ℝ) := by
      have : (0 : ℝ) ≤ 1000 * (x : ℝ) ^ ((7 : ℝ) / 4) := by positivity
      linarith
    have : N₀ < n := by exact_mod_cast h1
    omega
  have hratio := hN₀ n hn_ge_N0
  change (n : ℝ) / (6 * (Real.log (Real.sqrt (a n : ℝ))) ^ ((7 : ℝ) / 4) + 1) < 2 at hratio
  -- Bound a n ≤ exp (8 * x), so log (sqrt (a n)) ≤ 4 * x
  have hlog_an : Real.log (Real.sqrt (a n : ℝ)) ≤ 4 * (x : ℝ) := by
    have ha_le_M : (a n : ℝ) ≤ (M : ℝ) := by exact_mod_cast han_le
    have ha_le_exp : (a n : ℝ) ≤ Real.exp (8 * (x : ℝ)) :=
      le_trans ha_le_M (Nat.floor_le (Real.exp_pos _).le)
    have hrec_n := Nat.nth_mem_of_infinite rec_infinite (n - 1)
    have hapos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast hrec_n.1
    rw [Real.log_sqrt hapos.le]
    have hlog_le : Real.log (a n : ℝ) ≤ 8 * (x : ℝ) := by
      have := Real.log_le_log hapos ha_le_exp
      rwa [Real.log_exp] at this
    linarith
  have hrec_n := Nat.nth_mem_of_infinite rec_infinite (n - 1)
  have ha1 : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hrec_n.1
  have hlog_nonneg : 0 ≤ Real.log (Real.sqrt (a n : ℝ)) := by
    apply Real.log_nonneg
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
  have hrhs_pos : 0 < 6 * (Real.log (Real.sqrt (a n : ℝ))) ^ ((7 : ℝ) / 4) + 1 := by
    have : 0 ≤ (Real.log (Real.sqrt (a n : ℝ))) ^ ((7 : ℝ) / 4) := Real.rpow_nonneg hlog_nonneg _
    linarith
  have hrhs_le : 6 * (Real.log (Real.sqrt (a n : ℝ))) ^ ((7 : ℝ) / 4) + 1 ≤
      200 * (x : ℝ) ^ ((7 : ℝ) / 4) := by
    have hpow : (Real.log (Real.sqrt (a n : ℝ))) ^ ((7 : ℝ) / 4) ≤ (4 * (x : ℝ)) ^ ((7 : ℝ) / 4) :=
      Real.rpow_le_rpow hlog_nonneg hlog_an (by norm_num)
    have h4pow : (4 * (x : ℝ)) ^ ((7 : ℝ) / 4) ≤ 16 * (x : ℝ) ^ ((7 : ℝ) / 4) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h4 : (4 : ℝ) ^ ((7 : ℝ) / 4) ≤ 16 := by
        calc (4 : ℝ) ^ ((7 : ℝ) / 4) ≤ (4 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 16 := by norm_num
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have hx1' : (1 : ℝ) ≤ (x : ℝ) ^ ((7 : ℝ) / 4) := by
      have : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
      exact Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  rw [div_lt_iff₀ hrhs_pos] at hratio
  nlinarith

