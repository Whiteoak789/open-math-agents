import OMAReductions.R_oeis_a168375_R1_H1_R1
import Mathlib

-- Step oeis-a168375.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a168375.R1.H1.R1
-- Credit: @Cube-Oakley
-- H2 := ∃ K : ℕ, ∀ k ≥ K,   let X := 10 ^ k   let P := (Nat.primesBelow (Nat.sqrt (18*X^3) + 1)).filter fun p => p^25 ≤ X^12   let roots := fun p : ℕ => ((range p).filter (fun a => p ∣ 10 + a^3)).image     (fun a => (a * X) % p)   let D := P.powerset.filter fun s => (∏ p ∈ s, p)^50 ≤ X^49   let M := fun s : Finset ℕ => (X : ℚ) * ∏ p ∈ s, (((roots p).card : ℚ) / p)   let E := fun n : ℕ => P.filter fun p => n % p ∈ roots p   let A := fun s : Finset ℕ => ∑ n ∈ Ico X (2*X), if s ⊆ E n then (1 : ℚ) else 0   (∑ s ∈ D, |M s - A s|) ≤ (X : ℚ) / (k+1 : ℚ)^2

-- Standard sieve remainder estimate: the count of a union of r residue classes in an interval
-- differs from its expected value by at most r (see e.g. Halberstam and Richert, Sieve Methods,
-- 1974, https://en.wikipedia.org/wiki/Sieve_theory). The total is bounded by Rankin's trick
-- (R. A. Rankin, 1938, https://en.wikipedia.org/wiki/Smooth_number).

open scoped Classical
open Finset

namespace A168375Err

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/BalancedPrimes.balanced_primes.R1.H2.lean#L883-L1054 (via LTS Wiki)
-- Credit: @ivillar (originally from proofs/Erdos16.erdos_16.variant.romanoff.R1.H1.lean, PR 2471)

theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp.pos, ← ih hS']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-! ## Selberg's sieve for residue conditions -/

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card


/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring


theorem cubic_roots_le {p : ℕ} (hp : p.Prime) :
    ((range p).filter (fun a => p ∣ 10 + a^3)).card ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  set f : Polynomial (ZMod p) := Polynomial.X ^ 3 - Polynomial.C (-10) with hf
  have h0 : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) _
  calc ((range p).filter (fun a => p ∣ 10 + a^3)).card ≤ f.roots.toFinset.card := by
        refine card_le_card_of_injOn (fun a : ℕ => (a : ZMod p)) ?_ ?_
        · intro a ha
          simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha
          have h := (ZMod.natCast_eq_zero_iff _ _).mpr ha.2
          push_cast at h
          rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h0]
          simp only [Polynomial.IsRoot.def, hf, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]
          linear_combination h
        · intro a ha b hb h
          simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
          have := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
          exact this.eq_of_lt_of_lt ha.1 hb.1
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ 3 := Polynomial.card_roots_X_pow_sub_C (by norm_num) _

noncomputable def rk (p : ℕ) : ℝ := 3 * ((p : ℝ) ^ (101/100 : ℝ))⁻¹

theorem rk_nonneg (p : ℕ) : 0 ≤ rk p := by unfold rk; positivity

noncomputable def rkC : ℝ := Real.exp (∑' n : ℕ, rk n)

theorem rankin (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (D : Finset (Finset ℕ))
    (hD : D ⊆ P.powerset) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ s ∈ D, ((∏ p ∈ s, p : ℕ) : ℝ) ^ (101/100 : ℝ) ≤ B) :
    ∑ s ∈ D, (3 : ℝ) ^ s.card ≤ B * rkC := by
  calc ∑ s ∈ D, (3 : ℝ) ^ s.card ≤ ∑ s ∈ D, B * ∏ p ∈ s, rk p := by
        refine sum_le_sum fun s hs => ?_
        have hpos : ∀ p ∈ s, (0 : ℝ) < p := fun p hp => by
          exact_mod_cast (hP p (mem_powerset.mp (hD hs) hp)).pos
        have e : ∏ p ∈ s, rk p = 3 ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ) ^ (101/100 : ℝ) := by
          unfold rk
          rw [prod_mul_distrib, prod_const, prod_inv_distrib, Nat.cast_prod,
            Real.finsetProd_rpow _ _ (fun p hp => (hpos p hp).le), div_eq_mul_inv, div_eq_mul_inv]
        have hd : (0 : ℝ) < ((∏ p ∈ s, p : ℕ) : ℝ) ^ (101/100 : ℝ) := by
          apply Real.rpow_pos_of_pos
          rw [Nat.cast_prod]; exact prod_pos hpos
        rw [e, ← mul_div_assoc, le_div_iff₀ hd, mul_comm B]
        exact mul_le_mul_of_nonneg_left (h s hs) (by positivity)
    _ = B * ∑ s ∈ D, ∏ p ∈ s, rk p := by rw [mul_sum]
    _ ≤ B * rkC := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        calc ∑ s ∈ D, ∏ p ∈ s, rk p ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, rk p :=
              sum_le_sum_of_subset_of_nonneg hD fun s _ _ => prod_nonneg fun p _ => rk_nonneg p
          _ = ∏ p ∈ P, (1 + rk p) := (prod_one_add P).symm
          _ ≤ Real.exp (∑ p ∈ P, rk p) := Real.prod_one_add_le_exp_sum P rk_nonneg
          _ ≤ rkC := by
              apply Real.exp_le_exp.mpr
              have hs : Summable rk :=
                (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 101/100)).mul_left 3
              exact hs.sum_le_tsum P fun p _ => rk_nonneg p

noncomputable def gr : ℝ := (10 : ℝ) ^ (4949/5000 : ℝ)

theorem gr_pos : 0 < gr := Real.rpow_pos_of_pos (by norm_num) _

theorem gr_lt : gr < 10 := by
  unfold gr
  calc (10 : ℝ) ^ (4949/5000 : ℝ) < (10 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 10 := Real.rpow_one _

theorem pow_bound {d k : ℕ} (hd : 0 < d) (h : d ^ 50 ≤ (10 ^ k) ^ 49) :
    (d : ℝ) ^ (101/100 : ℝ) ≤ gr ^ k := by
  have h' : (d : ℝ) ^ (50 : ℕ) ≤ ((10 : ℝ) ^ k) ^ (49 : ℕ) := by exact_mod_cast h
  have hd' : (0 : ℝ) ≤ d := by positivity
  calc (d : ℝ) ^ (101/100 : ℝ) = ((d : ℝ) ^ (50 : ℕ)) ^ (101/5000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd']; norm_num
    _ ≤ (((10 : ℝ) ^ k) ^ (49 : ℕ)) ^ (101/5000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h' (by norm_num)
    _ = gr ^ k := by
        unfold gr
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast (10 ^ _),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring

theorem eventually_small : ∃ K : ℕ, ∀ k ≥ K, gr ^ k * rkC ≤ (10 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := by
  have hq : 1 < 10 / gr := (one_lt_div gr_pos).mpr gr_lt
  have hC : 0 < rkC := Real.exp_pos _
  have := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2 hq).bound
    (show 0 < 1 / (4 * rkC) by positivity)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp this
  refine ⟨K + 1, fun k hk => ?_⟩
  have h := hK k (by omega)
  have hg : 0 < gr ^ k := pow_pos gr_pos k
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_pow] at h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h2 : 4 * rkC * (k : ℝ) ^ 2 ≤ (10 : ℝ) ^ k / gr ^ k := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  rw [le_div_iff₀ hg] at h2
  rw [le_div_iff₀ (by positivity)]
  have h3 : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  calc gr ^ k * rkC * ((k : ℝ) + 1) ^ 2 ≤ gr ^ k * rkC * (4 * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 4 * rkC * (k : ℝ) ^ 2 * gr ^ k := by ring
    _ ≤ _ := h2

theorem core (k X : ℕ) (hX : X = 10 ^ k)
    (hsmall : gr ^ k * rkC ≤ (10 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (roots : ℕ → Finset ℕ)
    (hr : ∀ p ∈ P, roots p ⊆ range p ∧ (roots p).card ≤ 3)
    (D : Finset (Finset ℕ)) (hD : ∀ s ∈ D, s ⊆ P ∧ (∏ p ∈ s, p) ^ 50 ≤ X ^ 49)
    (A : Finset ℕ → ℚ)
    (hA : ∀ s ∈ D, A s = (((range X).filter (fun n => ∀ p ∈ s, (X + n) % p ∈ roots p)).card : ℚ)) :
    (∑ s ∈ D, |(X : ℚ) * (∏ p ∈ s, (((roots p).card : ℚ) / p)) - A s|) ≤ (X : ℚ) / (k+1 : ℚ)^2 := by
  let C : ℕ → ℕ → Prop := fun p n => (X + n) % p ∈ roots p
  have hper : ∀ p n, C p n ↔ C p (n % p) := by
    intro p n; simp only [C, Nat.add_mod_mod]
  have hω : ∀ p ∈ P, omega C p = (roots p).card := by
    intro p hp
    have hpp := (hP p hp).pos
    have := card_filter_range_shift (fun n => n % p ∈ roots p) hpp (Nat.coprime_one_left p)
      (fun n => by simp only [Nat.mod_mod]) X
    have e : (range p).filter (fun n => n % p ∈ roots p) = roots p := by
      ext n
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hn, h⟩; rwa [Nat.mod_eq_of_lt hn] at h
      · intro h
        have hn := mem_range.mp ((hr p hp).1 h)
        exact ⟨hn, by rwa [Nat.mod_eq_of_lt hn]⟩
    rw [e] at this
    rw [← this]
    unfold omega
    congr 1
    ext n
    simp only [C, one_mul, mem_filter]
  have key : ∑ s ∈ D, |(X : ℝ) * (∏ p ∈ s, (((roots p).card : ℝ) / p)) - (A s : ℝ)|
      ≤ (X : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    calc _ ≤ ∑ s ∈ D, (3 : ℝ) ^ s.card := by
          refine sum_le_sum fun s hs => ?_
          have hsP := (hD s hs).1
          have h1 := card_residue_error C hper s (fun p hp => hP p (hsP hp)) X
          have e1 : ∏ p ∈ s, ((omega C p : ℝ) / p) = ∏ p ∈ s, (((roots p).card : ℝ) / p) :=
            prod_congr rfl fun p hp => by rw [hω p (hsP hp)]
          have e2 : ∏ p ∈ s, (omega C p : ℝ) ≤ (3 : ℝ) ^ s.card := by
            rw [← prod_const]
            refine prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
            rw [hω p (hsP hp)]
            exact_mod_cast (hr p (hsP hp)).2
          rw [e1, abs_sub_comm] at h1
          rw [hA s hs]
          push_cast
          refine le_trans (le_of_eq ?_) (h1.trans e2)
          congr
      _ ≤ gr ^ k * rkC := by
          refine rankin P hP D (fun s hs => mem_powerset.mpr (hD s hs).1) _
            (pow_pos gr_pos k).le fun s hs => ?_
          exact pow_bound (prod_pos fun p hp => (hP p ((hD s hs).1 hp)).pos)
            (hX ▸ (hD s hs).2)
      _ ≤ _ := by rw [hX]; push_cast; exact hsmall
  have key' : ((∑ s ∈ D, |(X : ℚ) * (∏ p ∈ s, (((roots p).card : ℚ) / p)) - A s| : ℚ) : ℝ)
      ≤ (((X : ℚ) / (k+1 : ℚ)^2 : ℚ) : ℝ) := by
    push_cast
    exact key
  exact_mod_cast key'

end A168375Err

theorem OMA.solution : OMA.R_oeis_a168375_R1_H1_R1.H2 := by
  obtain ⟨K, hK⟩ := A168375Err.eventually_small
  refine ⟨K, fun k hk => ?_⟩
  intro X P roots D M E A
  have hP : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
  have hD : ∀ s ∈ D, s ⊆ P ∧ (∏ p ∈ s, p) ^ 50 ≤ X ^ 49 := fun s hs =>
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
  refine A168375Err.core k X rfl (hK k hk) P hP roots ?_ D hD A ?_
  · intro p hp
    refine ⟨?_, Finset.card_image_le.trans (A168375Err.cubic_roots_le (hP p hp))⟩
    intro r hr
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ (hP p hp).pos)
  · intro s hs
    simp only [A]
    rw [show 2 * X = X + X by ring, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      Finset.sum_boole]
    congr 2
    apply Finset.filter_congr
    intro n _
    constructor
    · intro h p hp
      exact (Finset.mem_filter.mp (h hp)).2
    · intro h p hp
      exact Finset.mem_filter.mpr ⟨(hD s hs).1 hp, h p hp⟩
