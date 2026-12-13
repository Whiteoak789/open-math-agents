import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R1.H2.R1.H2.R1
-- Credit: @AlbertYe2

/-!
# Large prime factors near the end of a progression

If n(t) = M(t+1) − 1, the proportion of t < T at which n(t)−(k+1)
has a prime factor exceeding n(t)^(3/4) is eventually at most 28.8%.
This implies the required 30% bound, including the extra square test.

The main estimate is a version of partial summation with no partition
parameter. In any interval l ≤ log p ≤ u with l > 9, the sum of 1/p
over a set of primes is at most log(u/(l−9)). Start the running amount
at l−9 and add log(p)/p in increasing order. Its value after each addition
is at most log p, by the weighted factorial estimate, so the change of
its logarithm pays for 1/p.

The initial T/10000 indices cost at most 0.01%, and the extra endpoint
per residue class costs at most another 0.01% by Chebyshev's bound.
The reciprocal-prime estimate costs at most 28.78%. The doubled constant
in the lower prime cutoff accounts for the floor of T/10000.
-/

namespace OMA.E396Tail

open Finset
open scoped Classical ArithmeticFunction
open ArithmeticFunction hiding log id

/-- Sum the von Mangoldt divisor identity by induction on the upper
limit, keeping one fixed finite index set throughout. -/
theorem log_factorial_sum {n N : ℕ} (hn : n ≤ N) :
    ∑ d ∈ Ioc 0 N, Λ d * ((n / d : ℕ) : ℝ) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : ((Ioc 0 N).filter fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      rw [mem_filter,mem_Ioc,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2,by omega⟩
      · rintro ⟨h,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),(Nat.le_of_dvd (by omega) h).trans hn⟩,h⟩
    have hlog : (∑ d ∈ Ioc 0 N, if d ∣ n+1 then Λ d else 0) =
        Real.log ((n+1 : ℕ) : ℝ) := by
      rw [← sum_filter,he,vonMangoldt_sum]
    calc
      _ = (∑ d ∈ Ioc 0 N, Λ d * ((n / d : ℕ) : ℝ)) +
            ∑ d ∈ Ioc 0 N, if d ∣ n+1 then Λ d else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun d _ => ?_
        rw [Nat.succ_div]
        by_cases h : d ∣ n+1 <;> simp [h,mul_add]
      _ = _ := by
        rw [ih (by omega), hlog,Nat.factorial_succ,Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity),add_comm]

/-- A uniform weighted estimate, including prime powers.  This only needs
the elementary Chebyshev bound and the exponential series. -/
theorem weighted_bounds (n : ℕ) (hn : 0 < n) :
    Real.log (n : ℝ) - 1 ≤ ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ) ∧
    (∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)) ≤ Real.log (n : ℝ) + 7 := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hfac : (0:ℝ) < n.factorial := by positivity
  have hsum := log_factorial_sum (n := n) (le_refl n)
  have low : (n:ℝ)*Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have h := Real.log_le_log (by positivity)
      (Real.pow_div_factorial_le_exp (n:ℝ) hnr.le n)
    rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
    linarith
  have upp : Real.log (n.factorial : ℝ) ≤ (n:ℝ)*Real.log n := by
    have h := Real.log_le_log hfac
      (show (n.factorial : ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
    rwa [Real.log_pow] at h
  have hpsi : (∑ d ∈ Ioc 0 n, Λ d) ≤ 7 * (n:ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self hnr.le
    rw [Chebyshev.psi,Nat.floor_natCast] at h
    have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    nlinarith
  constructor
  · apply le_of_mul_le_mul_left _ hnr
    rw [mul_sub,mul_one, mul_sum]
    refine low.trans ?_
    rw [← hsum]
    refine sum_le_sum fun d _ => ?_
    calc
      _ ≤ Λ d * ((n : ℝ) / d) := mul_le_mul_of_nonneg_left
        Nat.cast_div_le vonMangoldt_nonneg
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hnr
    rw [mul_add, mul_sum, mul_comm (n : ℝ) 7]
    refine le_trans ?_ (add_le_add upp hpsi)
    rw [← hsum,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd' := (mem_Ioc.mp hd).1
    have ha : (0:ℝ) < d := by exact_mod_cast hd'
    have hlt : (n:ℝ) / d ≤ ((n/d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ ha, add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := n) hd').le
    calc
      _ = Λ d * ((n:ℝ) / d) := by ring
      _ ≤ Λ d * (((n / d : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlt vonMangoldt_nonneg
      _ = _ := by ring

/-- A finite subset of primes in a logarithmic interval. We include all
prime powers between the first and the last prime in the upper bound. -/
theorem weighted_interval (S : Finset ℕ) (l u : ℝ) (hle : l ≤ u)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ l ≤ Real.log p ∧ Real.log p ≤ u) :
    (∑ p ∈ S, Λ p / (p:ℝ)) ≤ u - l + 9 := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h,sum_empty]; linarith
  let a := S.min' h - 1
  let b := S.max' h
  have hmin := hs _ (S.min'_mem h)
  have hmax := hs _ (S.max'_mem h)
  have hm := hmin.1.two_le
  have hab : a ≤ b := by
    have hl := S.min'_le _ (S.max'_mem h)
    unfold a b
    omega
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := ha.trans_le hab
  have ha' : l ≤ Real.log a + 1 := by
    have h2 : (S.min' h : ℝ) ≤ 2 * a := by
      exact_mod_cast (show S.min' h ≤ 2*a by unfold a; omega)
    have hlog := Real.log_le_log (by exact_mod_cast hmin.1.pos) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    have hl2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith [hmin.2.1]
  have hb' : Real.log b ≤ u := hmax.2.2
  have sub : (Ioc 0 a) ⊆ (Ioc 0 b) :=
    fun _ hi => mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans hab⟩
  have iss : S ⊆ Ioc 0 b \ Ioc 0 a := by
    intro p hp
    have hp0 := (hs p hp).1.pos
    refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hp0,S.le_max' _ hp⟩,?_⟩
    intro hpa
    have h1 := S.min'_le p hp
    have h2 := (mem_Ioc.mp hpa).2
    unfold a at h2
    omega
  calc
    _ ≤ ∑ d ∈ Ioc 0 b \ Ioc 0 a, Λ d / (d:ℝ) :=
      sum_le_sum_of_subset_of_nonneg iss fun _ _ _ =>
        div_nonneg vonMangoldt_nonneg (by positivity)
    _ ≤ _ := by
      rw [sum_sdiff_eq_sub sub]
      linarith [(weighted_bounds a ha).1,(weighted_bounds b hb).2]

/-- One increment of the logarithm pays for the full price 1/p. -/
theorem price_of_increment {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (he : b = a + Real.log p / p) (hu : b ≤ Real.log p) :
    1 / p ≤ Real.log b - Real.log a := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have e : a / b ≤ 1 - 1 / p := by
    rw [div_le_iff₀ hb,sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith [div_le_div_of_nonneg_right hu hp.le]
  linarith

/-- Discrete partial summation with no partition parameter. For each prefix,
l−9 plus its Mangoldt mass is at most the log of its last prime. -/
theorem log_price (S : Finset ℕ) (l : ℝ) (hl : 9 < l)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ l ≤ Real.log p) :
    (∑ p ∈ S, (1:ℝ)/p) ≤
      Real.log (l-9 + ∑ p ∈ S, Λ p / (p:ℝ)) - Real.log (l-9) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hh := hs p (mem_insert_self p S)
    have hp : (0:ℝ) < p := by exact_mod_cast hh.1.pos
    have hm := weighted_interval (insert p S) l (Real.log p) hh.2 (by
      intro q hq
      obtain ⟨hq',hlq⟩ := hs q hq
      refine ⟨hq',hlq,Real.log_le_log (by exact_mod_cast hq'.pos) ?_⟩
      rcases mem_insert.mp hq with rfl|h
      · exact le_rfl
      · exact_mod_cast (hlt q h).le)
    have hi := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hnon (T : Finset ℕ) : 0 < l-9 + ∑ q ∈ T, Λ q / (q:ℝ) :=
      add_pos_of_pos_of_nonneg (by linarith)
        (sum_nonneg fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
    have hn : p ∉ S := fun h => (hlt p h).false
    have hinc := price_of_increment (hnon S) (hnon (insert p S)) hp (by
      rw [sum_insert hn,vonMangoldt_apply_prime hh.1]; ring) (by linarith)
    rw [sum_insert hn]
    linarith

theorem reciprocal_log_bound (S : Finset ℕ) (l u : ℝ) (hl : 9 < l) (hle : l ≤ u)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ l ≤ Real.log p ∧ Real.log p ≤ u) :
    (∑ p ∈ S, (1:ℝ)/p) ≤ Real.log (u / (l-9)) := by
  have ha := weighted_interval S l u hle hs
  have hb := log_price S l hl (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)
  have hv : 0 < l-9 + ∑ q ∈ S, Λ q / (q:ℝ) :=
    add_pos_of_pos_of_nonneg (by linarith)
      (sum_nonneg fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  rw [Real.log_div (by linarith : u ≠ 0) (by linarith : l-9 ≠ 0)]
  exact hb.trans (sub_le_sub (Real.log_le_log hv (by linarith)) le_rfl)

/-- A rational upper bound with room for an additive error of 1009
in the lower logarithmic endpoint. -/
theorem numerical_log {u : ℝ} (hu : 100000000 ≤ u) :
    Real.log (u / (3*u/4 - 1000 - 9)) ≤ 2878 / 10000 := by
  have hd : 0 < 3*u/4 - 1000 - 9 := by linarith
  refine (Real.log_le_iff_le_exp (div_pos (by linarith) hd)).mpr ?_
  calc
    _ ≤ 13334 / 10000 := by rw [div_le_iff₀ hd]; linarith
    _ ≤ ∑ i ∈ range 5, ((2878:ℝ)/10000)^i / (i.factorial:ℝ) := by
      norm_num [sum_range_succ,Nat.factorial]
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by norm_num) _

theorem log_window {x p : ℕ} (hx : 0 < x) (hp : Nat.Prime p)
    (h1 : x^3 < 20000^3 * p^4) (h2 : p ≤ x) :
    3 * Real.log x / 4 - 1000 ≤ Real.log p ∧ Real.log p ≤ Real.log x := by
  have hpr : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hxr : (0:ℝ) < x := by exact_mod_cast hx
  have ha := Real.log_lt_log (by positivity : (0:ℝ) < (x:ℝ)^3)
    (show (x:ℝ)^3 < 20000^3 * (p:ℝ)^4 by exact_mod_cast h1)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at ha
  have hc := Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num)
  have hd := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have he : Real.log 20000 = Real.log 2 + 2 * Real.log 100 := by
    rw [show (20000:ℝ) = 2*100^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  norm_num at ha
  exact ⟨by linarith,Real.log_le_log hpr (by exact_mod_cast h2)⟩

/-- All primes in P are large. Hence their number is bounded by the
Chebyshev theta function divided by the lower logarithmic endpoint. -/
theorem rounding {M T : ℕ} (hM : 0 < M) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ M*T ∧ 30000*(M:ℝ) ≤ Real.log p) :
    10000 * P.card ≤ T := by
  have hsub : P ⊆ Nat.primesLE (M*T) := fun p h =>
    Nat.mem_primesLE.mpr ⟨(hP p h).2.1,(hP p h).1⟩
  have hc : (P.card:ℝ) * (30000*(M:ℝ)) ≤ 3 * ((M*T:ℕ):ℝ) := by
    calc
      _ = ∑ _p ∈ P, (30000:ℝ)*M := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, Real.log p := sum_le_sum fun p h => (hP p h).2.2
      _ ≤ ∑ p ∈ Nat.primesLE (M*T), Real.log p := by
        refine sum_le_sum_of_subset_of_nonneg hsub ?_
        intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
      _ = Chebyshev.theta (M*T:ℕ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4 * ((M*T:ℕ):ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) (by positivity)
  push_cast at hc
  have h : (10000:ℝ) * P.card ≤ T := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3*M by positivity)
    linarith
  exact_mod_cast h

theorem prime_count_bound : ∀ M : ℕ, 0 < M → ∃ N : ℕ, ∀ T ≥ N,
    let x := M * T
    let P := (range (x + 1)).filter (fun p => Nat.Prime p ∧ x ^ 3 < 20000 ^ 3 * p ^ 4)
    10000 * (∑ p ∈ P, (T / p + 1)) ≤ 2879 * T := by
  intro M hM
  obtain ⟨A,hA⟩ := exists_nat_gt (Real.exp (100000000*(M:ℝ)))
  refine ⟨A, ?_⟩
  intro T hT
  let x := M*T
  let P := (range (x+1)).filter (fun p => Nat.Prime p ∧ x^3 < 20000^3 * p^4)
  change 10000 * (∑ p ∈ P, (T / p + 1)) ≤ 2879 * T
  have hx : Real.exp (100000000*(M:ℝ)) < (x:ℝ) :=
    hA.trans_le (by exact_mod_cast hT.trans (Nat.le_mul_of_pos_left T hM))
  have hx0 : 0 < x := by exact_mod_cast (Real.exp_pos _).trans hx
  have hl := Real.log_lt_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hl
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hu : 100000000 ≤ Real.log x := by linarith
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ x ∧ x^3 < 20000^3*p^4 := by
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp hp
    exact ⟨h₁,Nat.le_of_lt_succ (mem_range.mp h₀),h₂⟩
  have hlog (p : ℕ) (hp : p ∈ P) :=
    log_window hx0 (hP p hp).1 (hP p hp).2.2 (hP p hp).2.1
  have hrec := (reciprocal_log_bound P (3*Real.log x/4-1000) (Real.log x)
    (by linarith) (by linarith) (fun p h => ⟨(hP p h).1,hlog p h⟩)).trans (numerical_log hu)
  have hcard : 10000 * P.card ≤ T := rounding hM P
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,by linarith [(hlog p hp).1]⟩)
  have hmain : ((∑ p ∈ P, T / p : ℕ) : ℝ) ≤ T * (2878 / 10000 : ℝ) := by
    rw [Nat.cast_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg (α := ℝ) T))
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [← mul_div_assoc, mul_one]
    exact Nat.cast_div_le
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hr : (10000:ℝ) * P.card ≤ T := by exact_mod_cast hcard
  have hgoal : (10000:ℝ)*(((∑ p ∈ P, T / p : ℕ) : ℝ)+P.card) ≤ 2879*(T:ℝ) := by
    linarith
  exact_mod_cast hgoal

/-- Count exceptional progression points by a prefix and prime residue classes.
The prefix uses 10000, while the prime filter has a factor 20000 to absorb
the endpoint in `T / 10000 ≤ t`. -/
theorem count_progression : ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let x := M * T
  let P := (range (x + 1)).filter
    (fun p => Nat.Prime p ∧ x ^ 3 < 20000 ^ 3 * p ^ 4)
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ (n t) ^ 3 < p ^ 4
  ((range T).filter E).card ≤ T / 10000 + ∑ p ∈ P, (T / p + 1) := by
  intro k M hKM
  refine ⟨20000 * M ^ 2, ?_⟩
  intro T hT
  dsimp
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ (n t) ^ 3 < p ^ 4
  let x := M * T
  let P := (Finset.range (x + 1)).filter
    (fun p => Nat.Prime p ∧ x ^ 3 < 20000 ^ 3 * p ^ 4)
  let L := (Finset.range T).filter (fun t => t < T / 10000)
  let Q := fun p : ℕ => (Finset.range T).filter
    (fun t => T / 10000 ≤ t ∧ p ∣ n t - (k + 1))
  let S := (Finset.range T).filter E
  have hTM : 20000 * M ^ 2 ≤ T := hT
  have hL : L.card ≤ T / 10000 := by
    refine (card_le_card ?_).trans_eq (card_range _)
    intro t ht
    exact Finset.mem_range.2 (Finset.mem_filter.1 ht).2
  have hQ : ∀ p : ℕ, p.Prime → M < p → (Q p).card ≤ T / p + 1 := by
    intro p hp hpM
    refine (card_le_card_of_injOn (s := Q p) (t := Finset.range (T / p + 1))
      (fun t => t / p) ?_ ?_).trans_eq (card_range _)
    · intro t ht
      have htT : t < T := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
      have hdiv : t / p ≤ T / p := Nat.div_le_div_right htT.le
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_of_le hdiv
    · intro a ha b hb hab
      have ha' := Finset.mem_filter.1 ha
      have hb' := Finset.mem_filter.1 hb
      have hna : k + 1 ≤ n a := by
        dsimp [n]
        have hmul : M ≤ M * (a + 1) := Nat.le_mul_of_pos_right M (by omega)
        omega
      have hnb : k + 1 ≤ n b := by
        dsimp [n]
        have hmul : M ≤ M * (b + 1) := Nat.le_mul_of_pos_right M (by omega)
        omega
      have hca : n a ≡ k + 1 [MOD p] :=
        ((Nat.modEq_iff_dvd' hna).2 ha'.2.2).symm
      have hcb : n b ≡ k + 1 [MOD p] :=
        ((Nat.modEq_iff_dvd' hnb).2 hb'.2.2).symm
      have hcab : n a ≡ n b [MOD p] := hca.trans hcb.symm
      have hpa : n a + 1 = M * (a + 1) := by
        dsimp [n]
        have hpos : 0 < M * (a + 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.sub_add_cancel (by omega)
      have hpb : n b + 1 = M * (b + 1) := by
        dsimp [n]
        have hpos : 0 < M * (b + 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.sub_add_cancel (by omega)
      have hab' : M * (a + 1) ≡ M * (b + 1) [MOD p] := by
        simpa [hpa, hpb] using hcab.add_right 1
      have hcop : Nat.Coprime p M := Nat.coprime_of_lt_prime (by omega) hpM hp
      have hab'' : a + 1 ≡ b + 1 [MOD p] := hab'.cancel_left_of_coprime hcop
      have habmod : a ≡ b [MOD p] := hab''.add_right_cancel' 1
      have habmod' : a % p = b % p := habmod
      have habdiv : a / p = b / p := hab
      calc
        a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
        _ = p * (b / p) + b % p := by rw [habdiv, habmod']
        _ = b := Nat.div_add_mod b p
  have hPM : ∀ p : ℕ, p ∈ P → M < p := by
    intro p hpP
    have hpP' := Finset.mem_filter.1 hpP
    have hMpos : 0 < M := by omega
    have hMx : 20000 * M ^ 3 ≤ x := by
      dsimp [x]
      calc
        20000 * M ^ 3 = M * (20000 * M ^ 2) := by ring
        _ ≤ M * T := Nat.mul_le_mul_left M hTM
    have hMx3 : (20000 * M ^ 3) ^ 3 ≤ x ^ 3 :=
      Nat.pow_le_pow_left hMx 3
    have hMpow : M ^ 4 ≤ M ^ 9 :=
      Nat.pow_le_pow_right (by omega : M > 0) (by omega : 4 ≤ 9)
    have hMprod : 20000 ^ 3 * M ^ 4 ≤ 20000 ^ 3 * M ^ 9 :=
      Nat.mul_le_mul_left (20000 ^ 3) hMpow
    have hxlower : 20000 ^ 3 * M ^ 4 ≤ x ^ 3 := by
      calc
        20000 ^ 3 * M ^ 4 ≤ 20000 ^ 3 * M ^ 9 := hMprod
        _ = (20000 * M ^ 3) ^ 3 := by ring
        _ ≤ x ^ 3 := hMx3
    by_contra hle
    have hpM : p ≤ M := Nat.le_of_not_gt hle
    have hp4 : p ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hpM 4
    have hpupper : 20000 ^ 3 * p ^ 4 ≤ 20000 ^ 3 * M ^ 4 :=
      Nat.mul_le_mul_left (20000 ^ 3) hp4
    exact (not_lt_of_ge (hpupper.trans hxlower)) hpP'.2.2
  change S.card ≤ T / 10000 + ∑ p ∈ P, (T / p + 1)
  have hsubset : S ⊆ L ∪ P.biUnion Q := by
    intro t ht
    have htS := Finset.mem_filter.1 ht
    by_cases hlow : t < T / 10000
    · exact Finset.mem_union.2 <| Or.inl <| Finset.mem_filter.2 ⟨htS.1, hlow⟩
    · refine Finset.mem_union.2 (Or.inr ?_)
      have htlow : T / 10000 ≤ t := Nat.le_of_not_gt hlow
      obtain ⟨p, hp, hpd, hsmall, hpow⟩ := htS.2
      have htT : t < T := Finset.mem_range.1 htS.1
      have hntx : n t ≤ x := by
        dsimp [n, x]
        have hmul : M * (t + 1) ≤ M * T :=
          Nat.mul_le_mul_left M (by omega)
        omega
      have hntpos : 0 < n t := by
        dsimp [n]
        have hmul : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
        omega
      have hTlt : T < (t + 1) * 10000 := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 10000)).1
        omega
      have hMTlt : M * T < M * ((t + 1) * 10000) :=
        (Nat.mul_lt_mul_left (by omega : 0 < M)).2 hTlt
      have hntadd : n t + 1 = M * (t + 1) := by
        dsimp [n]
        have hpos : 0 < M * (t + 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.sub_add_cancel (by omega)
      have hxt : x < 20000 * n t := by
        have hbase : x < 10000 * (n t + 1) := by
          dsimp [x]
          calc
            M * T < M * ((t + 1) * 10000) := hMTlt
            _ = 10000 * (M * (t + 1)) := by ring
            _ = 10000 * (n t + 1) := by rw [hntadd]
        have hdouble : 10000 * (n t + 1) ≤ 20000 * n t := by
          have hnn : n t + 1 ≤ 2 * n t := by omega
          calc
            10000 * (n t + 1) ≤ 10000 * (2 * n t) :=
              Nat.mul_le_mul_left 10000 hnn
            _ = 20000 * n t := by ring
        exact hbase.trans_le hdouble
      have hpcond : x ^ 3 < 20000 ^ 3 * p ^ 4 := by
        calc
          x ^ 3 < (20000 * n t) ^ 3 :=
            Nat.pow_lt_pow_left hxt (by decide : (3 : ℕ) ≠ 0)
          _ = 20000 ^ 3 * (n t) ^ 3 := by ring
          _ < 20000 ^ 3 * p ^ 4 :=
            (Nat.mul_lt_mul_left (by positivity : 0 < 20000 ^ 3)).2 hpow
      have hdiffpos : 0 < n t - (k + 1) := by
        dsimp [n]
        have hmul : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
        omega
      have hp_le_diff : p ≤ n t - (k + 1) :=
        Nat.le_of_dvd hdiffpos hpd
      have hp_le_x : p ≤ x := by
        exact (hp_le_diff.trans (Nat.sub_le _ _)).trans hntx
      have hpP : p ∈ P := by
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp, hpcond⟩
      exact Finset.mem_biUnion.2 ⟨p, hpP,
        Finset.mem_filter.2 ⟨htS.1, htlow, hpd⟩⟩
  calc
    S.card ≤ (L ∪ P.biUnion Q).card := Finset.card_le_card hsubset
    _ ≤ L.card + (P.biUnion Q).card := Finset.card_union_le _ _
    _ ≤ T / 10000 + ∑ p ∈ P, (T / p + 1) := by
      have hbi : (P.biUnion Q).card ≤ ∑ p ∈ P, (Q p).card :=
        Finset.card_biUnion_le
      have hsum : (∑ p ∈ P, (Q p).card) ≤
          ∑ p ∈ P, (T / p + 1) := by
        exact Finset.sum_le_sum fun p hpP => hQ p
          (Finset.mem_filter.1 hpP).2.1 (hPM p hpP)
      omega

/-- Quantitative upper bound after both rounding margins. -/
theorem upper_tail : ∀ k M : ℕ, k + 2 < M → ∃ N : ℕ, ∀ T ≥ N,
  let n := fun t : ℕ => M * (t + 1) - 1
  let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k + 1) ∧
    2 * n t < p * p ∧ (n t) ^ 3 < p ^ 4
  125 * ((range T).filter E).card ≤ 36 * T := by
  intro k M hM
  obtain ⟨A, ha⟩ := count_progression k M hM
  obtain ⟨B, hb⟩ := prime_count_bound M (by omega)
  refine ⟨max A B, fun T ht => ?_⟩
  have h := ha T (by omega)
  have g := hb T (by omega)
  dsimp only at h g ⊢
  omega

end OMA.E396Tail

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro k M hM
  obtain ⟨N, hN⟩ := OMA.E396Tail.upper_tail k M hM
  refine ⟨N, fun T hT => ?_⟩
  have h := hN T hT
  dsimp only at h ⊢
  omega
