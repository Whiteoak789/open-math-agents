import OMAReductions.R_oeis_a154727_R3_H1_R1_H2_R1

-- Step oeis-a154727.R3.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Extension of the finite check of the weighted Möbius sum to 308 < n ≤ 616.
-- On this interval n^2 < 14^5, so only divisors below 14 contribute; the negative terms come
-- from 2, 3, 5, 7, 11 and 13. One rational bracket for log n covers the whole interval.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/oeis-a154727.R3.H1.R1.H1.lean#L17-L260 (via LTS Wiki)
-- Credit: @mattdax (https://github.com/lefttosolve2/open-math-agents/pull/373438), adapted to the next range.
-- Credit: @teamwong111 for the small-divisor estimate in the parent reduction.

namespace OMA.P_oeis_a154727_R3_H1_R1_H2_R1_H1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Lower and upper bounds for 100 log n. -/
private def lo (_ : ℕ) : ℕ := 554

private def hi (_ : ℕ) : ℕ := 644

private def cost (n l : ℕ) : ℕ := 2 * hi n - 5 * l

private def debt (n q : ℕ) : ℕ :=
  (if 2 ∣ q then cost n 69 else 0) +
  (if 3 ∣ q then cost n 109 else 0) +
  (if 5 ∣ q then cost n 160 else 0) +
  (if 7 ∣ q then cost n 160 else 0) +
  (if 11 ∣ q then cost n 230 else 0) +
  (if 13 ∣ q then cost n 230 else 0)

/-- Bit p marks a prime among 0 through 616. -/
private def pr (p : ℕ) : Bool :=
  Nat.testBit 34534376247139460807561429537629701730203856775171321731595883580450001021433654929957405619984659625067488784396096260644373399253363646908855957781769924971467471955542181866344425644 p

/-- Bit q marks a squarefree integer among 0 through 1232. -/
private def sf (q : ℕ) : Bool :=
  Nat.testBit 68444279826167395378237934821377900283048751860298873555750844180650134080167553488724341100026889238345790286231752087263526747071863761515429784051835223840522325785483110742087721796306592571847508970519162948923026286182012842367439810063953733004122913093031323948658181307412215382066442919211003943310148632312343586652298648196072780017253089190794494044424301806 q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem primes_checked : ∀ p : Fin 617, pr p.val = true ↔ p.val.Prime := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private theorem sf_checked : ∀ q : Fin 1233, sf q.val = true ↔ Squarefree q.val := by
  decide +kernel

/-- Sum f over the eligible complements q = 2n - p with p < k. -/
private def tally (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => tally n f p + if pr p && sf (2 * n - p) then f (2 * n - p) else 0

private def row (n : ℕ) : Prop :=
  50000 * n + 2 * lo n * tally n (debt n) n < 2 * lo n * tally n (fun _ => 2 * lo n) n

private instance (n : ℕ) : Decidable (row n) := by unfold row; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private theorem rows0 : ∀ i : Fin 80, row (i.val + 309) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private theorem rows1 : ∀ i : Fin 80, row (i.val + 389) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private theorem rows2 : ∀ i : Fin 80, row (i.val + 469) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private theorem rows3 : ∀ i : Fin 68, row (i.val + 549) := by
  decide +kernel

private theorem rows_checked {n : ℕ} (hn : 309 ≤ n) (hu : n ≤ 616) : row n := by
  by_cases h0 : n < 389
  · have hr : row (n - 309 + 309) := rows0 ⟨n - 309, by omega⟩
    rwa [Nat.sub_add_cancel (by omega : 309 ≤ n)] at hr
  by_cases h1 : n < 469
  · have hr : row (n - 389 + 389) := rows1 ⟨n - 389, by omega⟩
    rwa [Nat.sub_add_cancel (by omega : 389 ≤ n)] at hr
  by_cases h2 : n < 549
  · have hr : row (n - 469 + 469) := rows2 ⟨n - 469, by omega⟩
    rwa [Nat.sub_add_cancel (by omega : 469 ≤ n)] at hr
  · have hr : row (n - 549 + 549) := rows3 ⟨n - 549, by omega⟩
    rwa [Nat.sub_add_cancel (by omega : 549 ≤ n)] at hr

private lemma tally_eq {n k : ℕ} (hn : n ≤ 616) (hk : k ≤ n) (f : ℕ → ℕ) :
    tally n f k = ∑ p ∈ (range k).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
      f (2 * n - p) := by
  rw [sum_filter]
  induction k with
  | zero => simp [tally]
  | succ p ih =>
    have hp : pr p = true ↔ p.Prime := primes_checked ⟨p, by omega⟩
    have hq : sf (2 * n - p) = true ↔ Squarefree (2 * n - p) :=
      sf_checked ⟨2 * n - p, by omega⟩
    rw [sum_range_succ, tally, ih (by omega)]
    simp only [Bool.and_eq_true, hp, hq]

private lemma bracket {n a b L H : ℕ} (ha : 0 < a) (han : a ≤ n) (hnb : n ≤ b)
    (hl : (L : ℝ) ≤ 100 * Real.log a) (hh : 100 * Real.log b ≤ (H : ℝ)) :
    (L : ℝ) ≤ 100 * Real.log n ∧ 100 * Real.log n ≤ (H : ℝ) := by
  have hn := ha.trans_le han
  have h₁ := Real.log_le_log (by exact_mod_cast ha : 0 < (a : ℝ))
    (by exact_mod_cast han : (a : ℝ) ≤ n)
  have h₂ := Real.log_le_log (by exact_mod_cast hn : 0 < (n : ℝ))
    (by exact_mod_cast hnb : (n : ℝ) ≤ b)
  exact ⟨hl.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)),
    (mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans hh⟩

private lemma log_bounds {n : ℕ} (hn : 309 ≤ n) (hu : n ≤ 616) :
    (lo n : ℝ) ≤ 100 * Real.log n ∧ 100 * Real.log n ≤ (hi n : ℝ) := by
  have l2 := Real.log_two_gt_d9
  have u5 := Real.log_five_lt_d9
  have h256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have h625 : Real.log 625 = 4 * Real.log 5 := by
    rw [show (625 : ℝ) = 5 ^ 4 by norm_num, Real.log_pow]
    norm_num
  unfold lo hi
  refine bracket (a := 256) (b := 625) (by decide) (by omega) (by omega) ?_ ?_ <;>
    norm_num <;> linarith

/-- From 14 on the kernel is zero. -/
private lemma cutoff {n d : ℕ} (hn : 309 ≤ n) (hu : n ≤ 616) (hd : 14 ≤ d) :
    2 * Real.log n / 5 ≤ Real.log d := by
  have hpos : 0 < n := by omega
  have hpow : (n : ℝ) ^ 2 ≤ (14 : ℝ) ^ 5 := by
    calc (n : ℝ) ^ 2 ≤ (616 : ℝ) ^ 2 := by gcongr; exact_mod_cast hu
      _ ≤ (14 : ℝ) ^ 5 := by norm_num
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact (show 2 * Real.log n / 5 ≤ Real.log 14 by linarith).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hd))

private lemma log10_ge : (230 : ℝ) ≤ 100 * Real.log 10 := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

private lemma prime_cost {n d l : ℕ} (hn : 309 ≤ n) (hu : n ≤ 616)
    (hd : d.Prime) (hl : (l : ℝ) ≤ 100 * Real.log d) :
    -(cost n l : ℝ) ≤ 500 * ((μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0) := by
  have hc : 2 * (hi n : ℝ) ≤ (cost n l : ℝ) + 5 * l := by
    exact_mod_cast (show 2 * hi n ≤ cost n l + 5 * l by unfold cost; omega)
  have hm : max (2 * Real.log n / 5 - Real.log d) 0 ≤ (cost n l : ℝ) / 500 :=
    max_le (by linarith [(log_bounds hn hu).2]) (by positivity)
  rw [moebius_apply_prime hd]
  push_cast
  linarith

private lemma single {n d : ℕ} (hn : 309 ≤ n) (hu : n ≤ 616) (hd : 0 < d) :
    (if d = 1 then 2 * (lo n : ℝ) else 0) -
      ((if d = 2 then (cost n 69 : ℝ) else 0) +
       (if d = 3 then (cost n 109 : ℝ) else 0) +
       (if d = 5 then (cost n 160 : ℝ) else 0) +
       (if d = 7 then (cost n 160 : ℝ) else 0) +
       (if d = 11 then (cost n 230 : ℝ) else 0) +
       (if d = 13 then (cost n 230 : ℝ) else 0)) ≤
    500 * ((μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0) := by
  by_cases h : d < 14
  · interval_cases d <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero, zero_sub, sub_zero]
    · rw [moebius_apply_one, Int.cast_one, Nat.cast_one, Real.log_one, sub_zero, one_mul]
      linarith [(log_bounds hn hu).1, le_max_left (2 * Real.log n / 5) (0 : ℝ)]
    · exact prime_cost (d := 2) (l := 69) hn hu (by decide)
        (by norm_num; linarith [Real.log_two_gt_d9])
    · exact prime_cost (d := 3) (l := 109) hn hu (by decide)
        (by norm_num; linarith [Real.log_three_gt_d9])
    · simp [show μ 4 = 0 by decide +kernel]
    · exact prime_cost (d := 5) (l := 160) hn hu (by decide)
        (by norm_num; linarith [Real.log_five_gt_d9])
    · simp [show μ 6 = 1 by decide +kernel]
    · have h57 : Real.log 5 ≤ Real.log 7 := Real.log_le_log (by norm_num) (by norm_num)
      exact prime_cost (d := 7) (l := 160) hn hu (by decide)
        (by norm_num; linarith [Real.log_five_gt_d9])
    · simp [show μ 8 = 0 by decide +kernel]
    · simp [show μ 9 = 0 by decide +kernel]
    · simp [show μ 10 = 1 by decide +kernel]
    · have h11 : Real.log 10 ≤ Real.log 11 := Real.log_le_log (by norm_num) (by norm_num)
      exact prime_cost (d := 11) (l := 230) hn hu (by decide)
        (by norm_num; linarith [log10_ge])
    · simp [show μ 12 = 0 by decide +kernel]
    · have h13 : Real.log 10 ≤ Real.log 13 := Real.log_le_log (by norm_num) (by norm_num)
      exact prime_cost (d := 13) (l := 230) hn hu (by decide)
        (by norm_num; linarith [log10_ge])
  · have hz := max_eq_right (sub_nonpos.mpr (cutoff hn hu (Nat.le_of_not_lt h)))
    simp [hz, show d ≠ 1 by omega, show d ≠ 2 by omega, show d ≠ 3 by omega,
      show d ≠ 5 by omega, show d ≠ 7 by omega, show d ≠ 11 by omega, show d ≠ 13 by omega]

private lemma sum_bound {n q : ℕ} (hn : 309 ≤ n) (hu : n ≤ 616) (hq : 0 < q) :
    2 * (lo n : ℝ) - (debt n q : ℝ) ≤
      500 * ∑ d ∈ q.divisors, (μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0 := by
  have h := Finset.sum_le_sum (s := q.divisors)
    (fun _ hd => single hn hu (Nat.pos_of_mem_divisors hd))
  rw [← Finset.mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h
  simpa only [sum_ite_eq', Nat.mem_divisors, ne_eq, hq.ne', not_false_eq_true, and_true,
    one_dvd, ↓reduceIte,
    debt, Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero] using h

private lemma certified {n : ℕ} (hn : 309 ≤ n) (hu : n ≤ 616) :
    50000 * (n : ℝ) < 2 * (lo n : ℝ) *
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
        (2 * (lo n : ℝ) - (debt n (2 * n - p) : ℝ)) := by
  have hr := rows_checked hn hu
  unfold row at hr
  have h : 50000 * (n : ℝ) + 2 * (lo n : ℝ) * (tally n (debt n) n : ℝ) <
      2 * (lo n : ℝ) * (tally n (fun _ => 2 * lo n) n : ℝ) := by exact_mod_cast hr
  rw [tally_eq hu le_rfl, tally_eq hu le_rfl] at h
  push_cast at h
  rw [sum_sub_distrib, mul_sub, lt_sub_iff_add_lt]
  exact h

private lemma unscale {n : ℕ} (hn : 309 ≤ n) (hu : n ≤ 616) {x : ℝ}
    (hx : 50000 * (n : ℝ) < 2 * (lo n : ℝ) * (500 * x)) :
    (n : ℝ) / (2 * Real.log n) < x := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hxpos : 0 < x := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (lo n : ℝ) by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 500 by norm_num) h)
    exact (not_lt_of_ge (h'.trans (by positivity))) hx
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (log_bounds hn hu).1 hxpos.le]

end OMA.P_oeis_a154727_R3_H1_R1_H2_R1_H1

open Finset OMA.P_oeis_a154727_R3_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a154727_R3_H1_R1_H2_R1.H1 := by
  intro n hn hu
  replace hn : 309 ≤ n := hn
  apply unscale hn hu
  apply lt_of_lt_of_le (certified hn hu)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpn := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  exact sum_bound hn hu (by omega)
