import OMAReductions.R_Erdos382_erdos_382_parts_i_R3
import Mathlib

-- Step Erdos382.erdos_382.parts.i.R3.H2
-- Credit: @Cube-Oakley


-- K. Ramachandra's bound v - u <= v^(1/2+o(1)) for products of consecutive integers whose
-- largest prime factor is repeated, as reported by P. Erdos and R. Graham, Old and new
-- problems and results in combinatorial number theory (1980).
-- https://www.erdosproblems.com/382
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos382.erdos_382.variants.ramachandra.lean (via LTS Wiki)
-- Credit: @Vigants, shortened from the earlier proof by @Genbox

namespace Ramachandra382

/-! Shortened proof of the Ramachandra variant of Erdos 382.
Argument: let k = v - u with k > v^(1/2+ε). As in the incumbent, the largest prime p of the
product over [u,v] satisfies p ≤ k (if p > k it divides only one factor m, so p^2 ≤ m ≤ v < k^2),
hence every prime factor q of C(v,k) is at most k (via the descending factorial). New step: since
2k < v (Erdos382.lt_two_mul_of_largestPrimeRepeated), Mathlib's factorization_choose_of_lt_three_mul
also excludes primes in (v/3, k], so all prime factors are at most m = min k (v/3). Then
17^m ≤ 2*4^m*C(3m,m) ≤ 2*4^m*C(v,k) ≤ 2*4^m*v^sqrt(v)*4^m, contradicting log v = o(v^ε) and
log v = o(√v). This replaces the incumbent's Chebyshev/Stirling prime-in-(3v/4,v] machinery.
Reused from the incumbent: the overall reduction to a binomial bound, the upper bound lemma
choose_upper (sqrt split of prime factors, primorial_le_four_pow; generalized from k to m), the
Vandermonde-step induction pattern of choose_lower (here for C(3m,m) with base 17/4), the
largest-prime-repeated argument of repeated_bound (inlined), prime_in_product (inlined), and the
final rpow/isLittleO_log_rpow_atTop manipulation of the main theorem. -/

open Finset Filter Real Asymptotics



private theorem lower (m : ℕ) : 17^m ≤ 2*4^m*(3*m).choose m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m < 3
    · interval_cases m <;> decide
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    have h := single_le_sum (f := fun ij : ℕ × ℕ ↦ (3*j).choose ij.1 * (9:ℕ).choose ij.2)
      (fun i _ ↦ Nat.zero_le _) (show (j,3) ∈ antidiagonal (j+3) by simp)
    rw [← Nat.add_choose_eq] at h
    change (3*j).choose j * 84 ≤ _ at h
    rw [show 3*(j+3) = 3*j+9 by ring, pow_add, pow_add]
    nlinarith [ih j (by omega), Nat.mul_le_mul_left (4^j) h, Nat.zero_le (4^j*(3*j).choose j)]

private theorem choose_upper {v k m : ℕ} (hv : 0 < v) (hk : k ≤ v)
    (fac : ∀ p ∈ (v.choose k).primeFactors, p ≤ m) : v.choose k ≤ v^v.sqrt*4^m := by
  let T := (v.choose k).primeFactors
  let A := T.filter (· ≤ v.sqrt)
  let B := T.filter (fun p ↦ ¬ p ≤ v.sqrt)
  let w (p : ℕ) := p^(v.choose k).factorization p
  have split : (∏ p ∈ A, w p)*(∏ p ∈ B, w p) = v.choose k := by
    rw [prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.choose_pos hk).ne'
  have ac : A.card ≤ v.sqrt := by
    simpa using card_le_card (show A ⊆ Icc 1 v.sqrt from fun p hp ↦
      mem_Icc.2 ⟨((Nat.mem_primeFactors.1 (mem_filter.1 hp).1).1).pos, (mem_filter.1 hp).2⟩)
  have ha : ∏ p ∈ A, w p ≤ v^v.sqrt := calc
    _ ≤ ∏ _p ∈ A, v := prod_le_prod' fun _ _ ↦ Nat.pow_factorization_choose_le hv
    _ ≤ _ := by simpa using Nat.pow_le_pow_right hv ac
  have hb : ∏ p ∈ B, w p ≤ 4^m := calc
    _ ≤ ∏ p ∈ B, p := prod_le_prod' fun p hp ↦ (Nat.pow_le_pow_right
      ((Nat.mem_primeFactors.1 (mem_filter.1 hp).1).1).pos (Nat.factorization_choose_le_one
        (Nat.sqrt_lt'.1 (lt_of_not_ge (mem_filter.1 hp).2)))).trans_eq (pow_one p)
    _ ≤ ∏ p ∈ m.primesLE, p := prod_le_prod_of_subset_of_one_le'
      (fun p hp ↦ Nat.mem_primesLE.2 ⟨fac p (mem_filter.1 hp).1,
        (Nat.mem_primeFactors.1 (mem_filter.1 hp).1).1⟩)
      (fun _ hp _ ↦ (Nat.prime_of_mem_primesLE hp).pos)
    _ ≤ _ := primorial_le_four_pow m
  exact split ▸ Nat.mul_le_mul ha hb




theorem reused_main : type_of% @Erdos382.erdos_382.variants.ramachandra := by
  intro ε hε
  have hc : 0 < log 17 - 2*log 4 := by
    have := log_lt_log (by norm_num) (show (4:ℝ)^2 < 17 by norm_num)
    rw [log_pow] at this
    push_cast at this
    linarith
  set c := log 17 - 2*log 4 with hcd
  have T := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [((isLittleO_log_rpow_atTop hε).comp_tendsto T).bound (by positivity : 0 < c/24),
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto T).bound
      (by positivity : 0 < c/24),
    (tendsto_sqrt_atTop.comp T).eventually_ge_atTop (24/c), eventually_ge_atTop 16]
    with v l1 l2 hA V
  intro u h
  have U := Erdos382.lt_two_mul_of_largestPrimeRepeated h
  obtain ⟨hu, huv, -, hrep⟩ := h
  set k := v - u with hk
  obtain ⟨m, hm⟩ : ∃ m, m = min k (v/3) := ⟨_, rfl⟩
  have L : (1:ℝ) ≤ v := mod_cast (by omega : 1 ≤ v)
  have hv := zero_lt_one.trans_le L
  have he : 1 ≤ (v:ℝ)^ε := one_le_rpow L hε.le
  by_contra! bad
  rw [rpow_add hv, ← sqrt_eq_rpow] at bad
  have S : √(v:ℝ) < k := lt_of_le_of_lt (le_mul_of_one_le_right (sqrt_nonneg _) he) bad
  have hsq : v < k^2 := mod_cast (sqrt_lt' ((sqrt_nonneg _).trans_lt S)).1 S
  have H : (∏ m ∈ Icc u v, m) ≠ 0 := prod_ne_zero_iff.2 fun m hm ↦ by
    have := (mem_Icc.1 hm).1; omega
  have pk : Nat.maxPrimeFac (∏ m ∈ Icc u v, m) ≤ k := by
    generalize E : Nat.maxPrimeFac (∏ m ∈ Icc u v, m) = p at hrep
    by_contra! e
    have hp : p.Prime := E ▸ Nat.prime_maxPrimeFac_of_one_lt _ ((show 1 < v by omega).trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero H) (dvd_prod_of_mem _ (mem_Icc.2 ⟨huv, le_rfl⟩))))
    obtain ⟨m, hm, hpm⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1
      (E ▸ Nat.maxPrimeFac_dvd : p ∣ ∏ m ∈ Icc u v, m)
    rw [← mul_prod_erase _ _ hm] at hrep
    have := mem_Icc.1 hm
    have hc : Nat.Coprime (p^2) (∏ x ∈ (Icc u v).erase m, x) := Nat.Coprime.prod_right fun x hx ↦
      (hp.coprime_iff_not_dvd.2 fun hx' ↦ by
        obtain ⟨neq, hx⟩ := mem_erase.1 hx
        have := mem_Icc.1 hx
        rcases neq.lt_or_gt with g | g
        · exact absurd (Nat.le_of_dvd (by omega) (Nat.dvd_sub hpm hx')) (by omega)
        · exact absurd (Nat.le_of_dvd (by omega) (Nat.dvd_sub hx' hpm)) (by omega)).pow_left 2
    have := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right hrep)
    have := Nat.pow_lt_pow_left e two_ne_zero
    omega
  have K : k ≤ v := by omega
  have factors (q : ℕ) (hq : q ∈ (v.choose k).primeFactors) : q ≤ m := by
    have ⟨Q, qd, _⟩ := Nat.mem_primeFactors.1 hq
    have hh : q ∣ v.descFactorial k := Nat.descFactorial_eq_factorial_mul_choose v k ▸
      dvd_mul_of_dvd_right qd _
    rw [Nat.descFactorial_eq_prod_range] at hh
    obtain ⟨i, hi, hd⟩ := (Prime.dvd_finsetProd_iff Q.prime _).1 hh
    have qk := (Nat.le_maxPrimeFac H Q (hd.trans (dvd_prod_of_mem _ (mem_Icc.2
      ⟨by have := mem_range.1 hi; omega, by omega⟩)))).trans pk
    by_contra! h3
    have := Q.factorization_pos_of_dvd (Nat.choose_pos K).ne' qd
    rw [Nat.factorization_choose_of_lt_three_mul (by omega) qk (by omega) (by omega)] at this
    exact lt_irrefl 0 this
  have mono j (hj : m ≤ j) : j ≤ k → v.choose m ≤ v.choose j := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ j _ ih => exact fun h4 ↦
        (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have cc := (lower m).trans (Nat.mul_le_mul_left _ ((Nat.choose_le_choose m (by omega)).trans
    ((mono k (by omega) le_rfl).trans (choose_upper (by omega) K factors))))
  have cr : (17:ℝ)^m ≤ 2*4^m*((v:ℝ)^v.sqrt*4^m) := mod_cast cc
  have l := log_le_log (by positivity) cr
  simp (disch := positivity) only [log_mul, log_pow] at l
  have N := log_nonneg L
  have sv := mul_self_sqrt hv.le
  simp only [Function.comp_apply] at l1 l2 hA
  rw [← sqrt_eq_rpow, norm_of_nonneg N, norm_of_nonneg (sqrt_nonneg _)] at l2
  rw [norm_of_nonneg N, norm_of_nonneg (by positivity)] at l1
  rw [div_le_iff₀ hc] at hA
  have hm' : (m:ℝ)*c = m*log 17 - 2*(m*log 4) := by rw [hcd]; ring
  have F1 : (m:ℝ)*c ≤ 1 + √(v:ℝ)*log v := by
    nlinarith [mul_le_mul_of_nonneg_right (nat_sqrt_le_real_sqrt (a := v)) N, log_two_lt_d9]
  rcases (by omega : m = k ∨ v ≤ 6*m) with h1 | h1
  · subst h1
    nlinarith [mul_le_mul_of_nonneg_left l1 (sqrt_nonneg (v:ℝ)), mul_lt_mul_of_pos_right bad hc,
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sqrt_nonneg (v:ℝ)) he) hc.le]
  · have h6 : (v:ℝ) ≤ 6*m := mod_cast h1
    have P1 := mul_le_mul_of_nonneg_left l2 (sqrt_nonneg (v:ℝ))
    have P3 := mul_le_mul_of_nonneg_left hA (sqrt_nonneg (v:ℝ))
    rw [mul_left_comm, sv] at P1
    rw [← mul_assoc, sv] at P3
    nlinarith [mul_le_mul_of_nonneg_right h6 hc.le, one_le_sqrt.2 L]

theorem main : ∀ ε : ℝ, 1 / 2 < ε → ε < 1 → ∀ᶠ v : ℕ in Filter.atTop, ∀ u : ℕ,
    Erdos382.LargestPrimeRepeated u v → ((v - u : ℕ) : ℝ) ≤ (v : ℝ) ^ ε := by
  intro ε hε _
  have h := reused_main (ε - 1 / 2) (by linarith)
  rwa [show (1 : ℝ) / 2 + (ε - 1 / 2) = ε by ring] at h

end Ramachandra382

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_i_R3.H2 :=
  Ramachandra382.main
