import OMAReductions.R_Erdos390_erdos_390_R1_H2_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization

open scoped Nat
open Filter

namespace Erdos390H1Proof

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h
    _ = 1 := Real.log_exp 1

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 2 * 2 := by
    rw [← Real.exp_add]
    norm_num
    exact hexp
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log hpos hlt

private lemma log_four_lt_two : Real.log 4 < 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  linarith [log_two_lt_one]

private lemma strictMono_add_le {g : ℕ → ℕ} (hg : StrictMono g) (i : ℕ) :
    g 0 + i ≤ g i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hlt : g i < g (i + 1) := hg (Nat.lt_succ_self i)
    omega

private lemma factorial_gt_self {n : ℕ} (hn : 3 ≤ n) : n < n ! := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hlt
    · decide
    · have hih := ih (by omega)
      rw [Nat.factorial_succ]
      nlinarith

private lemma f_set_nonempty {n : ℕ} (hn : 3 ≤ n) :
    ({m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
      n < g 0 ∧ g (k - 1) = m ∧ ∏ i ∈ Finset.Iio k, g i = n !}).Nonempty := by
  refine ⟨n !, 1, fun i => n ! + i, fun a b hab => by dsimp only; omega, ?_, by simp, ?_⟩
  · simpa using factorial_gt_self hn
  · rw [Nat.Iio_eq_range]
    simp

private lemma erdos390_lower_bound {n : ℕ} (hn : 3 ≤ n) :
    (-2 : ℝ) ≤ ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hgpos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos (by linarith) hlogn
  rw [le_div_iff₀ hgpos]
  set m := Erdos390.f n
  by_cases h2n : 2 * n ≤ m
  · have hmR : (2 * n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2n
    have hneg : (-2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ 0 := by nlinarith
    linarith
  · have hm_lt : m < 2 * n := Nat.lt_of_not_ge h2n
    have hmem : m ∈ {m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
        n < g 0 ∧ g (k - 1) = m ∧ ∏ i ∈ Finset.Iio k, g i = n !} :=
      Nat.sInf_mem (f_set_nonempty hn)
    rcases hmem with ⟨k, g, hg, h0, hgm, hprod⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk : k = 0 := by omega
      subst hk
      rw [Nat.Iio_eq_range] at hprod
      simp only [Finset.range_zero, Finset.prod_empty] at hprod
      have hgt := factorial_gt_self hn
      omega
    have hk_le : k ≤ m - n := by
      have hstep := strictMono_add_le hg (k - 1)
      omega
    have hn_le_m : n ≤ m := by
      have hstep := strictMono_add_le hg (k - 1)
      omega
    have hfac_le : n ! ≤ (2 * n) ^ (m - n) := by
      calc n ! = ∏ i ∈ Finset.Iio k, g i := hprod.symm
        _ ≤ ∏ _i ∈ Finset.Iio k, (2 * n) := by
          refine Finset.prod_le_prod' fun i hi => ?_
          have hik : i < k := Finset.mem_Iio.mp hi
          have hgi : g i ≤ g (k - 1) := hg.monotone (by omega)
          omega
        _ = (2 * n) ^ k := by
          rw [Nat.Iio_eq_range, Finset.prod_const, Finset.card_range]
        _ ≤ (2 * n) ^ (m - n) := Nat.pow_le_pow_right (by omega) hk_le
    have hpow_le_exp : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n ! : ℝ) := by
      have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (by linarith : (0 : ℝ) ≤ (n : ℝ)) n
      have hfacpos : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
      exact (div_le_iff₀ hfacpos).mp h1
    have hfac_leR : (n ! : ℝ) ≤ (2 * (n : ℝ)) ^ (m - n) := by
      exact_mod_cast hfac_le
    have hchain : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (2 * (n : ℝ)) ^ (m - n) :=
      hpow_le_exp.trans (mul_le_mul_of_nonneg_left hfac_leR (Real.exp_pos _).le)
    have hlog_chain :
        Real.log ((n : ℝ) ^ n) ≤ Real.log (Real.exp (n : ℝ) * (2 * (n : ℝ)) ^ (m - n)) :=
      Real.log_le_log (by positivity) hchain
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlog_chain
    have hsub : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hn_le_m
    rw [hsub] at hlog_chain
    have h2n_sub_pos : 0 < 2 * (n : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hm_lt
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hstep1 :
        (2 * (n : ℝ) - (m : ℝ)) * (Real.log 2 + Real.log (n : ℝ)) ≤
          (n : ℝ) * (1 + Real.log 2) := by
      nlinarith
    have hstep2 :
        (2 * (n : ℝ) - (m : ℝ)) * Real.log (n : ℝ) ≤
          (2 * (n : ℝ) - (m : ℝ)) * (Real.log 2 + Real.log (n : ℝ)) := by
      nlinarith
    have hstep3 : (n : ℝ) * (1 + Real.log 2) ≤ 2 * (n : ℝ) := by
      nlinarith [log_two_lt_one]
    have hfinal : (2 * (n : ℝ) - (m : ℝ)) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) :=
      (hstep2.trans hstep1).trans hstep3
    have hdiv : 2 * (n : ℝ) - (m : ℝ) ≤ 2 * (n : ℝ) / Real.log (n : ℝ) :=
      (le_div_iff₀ hlogn).mpr hfinal
    have heq : (-2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) = -(2 * (n : ℝ) / Real.log (n : ℝ)) := by
      ring
    linarith

private lemma factorial_mul_prod_Ioc (n k : ℕ) :
    n ! * ∏ x ∈ Finset.Ioc n (n + k), x = (n + k) ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega,
      Finset.prod_Ioc_succ_top (by omega : n ≤ n + k),
      Nat.factorial_succ]
    calc n ! * ((∏ x ∈ Finset.Ioc n (n + k), x) * (n + k + 1))
        = (n + k + 1) * (n ! * ∏ x ∈ Finset.Ioc n (n + k), x) := by ring
      _ = (n + k + 1) * (n + k) ! := by rw [ih]

private lemma choose_two_mul_mul_factorial (n : ℕ) :
    Nat.choose (2 * n) n * n ! = ∏ x ∈ Finset.Ioc n (2 * n), x := by
  have h1 : n ! * ∏ x ∈ Finset.Ioc n (2 * n), x = (2 * n) ! := by
    simpa [two_mul] using factorial_mul_prod_Ioc n n
  have h2 : Nat.choose (2 * n) n * n ! * n ! = (2 * n) ! := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [show 2 * n - n = n by omega] using hc
  have h3 : n ! * (Nat.choose (2 * n) n * n !) = n ! * ∏ x ∈ Finset.Ioc n (2 * n), x := by
    rw [h1, ← h2]
    ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) h3

private def scaleExp (n q : ℕ) : ℕ := Nat.log 2 (2 * n / q)

private lemma scaleExp_mul_le {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ 2 * n) :
    2 ^ scaleExp n q * q ≤ 2 * n := by
  have hq0 : 0 < 2 * n / q := Nat.div_pos hqn hq
  exact (Nat.mul_le_mul_right q (Nat.pow_log_le_self 2 hq0.ne')).trans
    (Nat.div_mul_le_self (2 * n) q)

private lemma lt_scaleExp_mul {n q : ℕ} (hq : 1 ≤ q) (_hqn : q ≤ 2 * n) :
    n < 2 ^ scaleExp n q * q := by
  by_contra h
  have hle : 2 ^ scaleExp n q * q ≤ n := Nat.le_of_not_lt h
  have h2 : 2 ^ (scaleExp n q + 1) * q ≤ 2 * n := by
    rw [pow_succ']
    calc 2 * 2 ^ scaleExp n q * q = 2 * (2 ^ scaleExp n q * q) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hle
  have hdiv : 2 ^ (scaleExp n q + 1) ≤ 2 * n / q := (Nat.le_div_iff_mul_le hq).mpr h2
  have hlt : 2 * n / q < 2 ^ (scaleExp n q + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * n / q)
  omega

private def scaleVal (n : ℕ) (p : ℕ) : ℕ :=
  let q := p ^ (Nat.choose (2 * n) n).factorization p
  2 ^ scaleExp n q * q

private lemma scaleVal_mem_Ioc {n p : ℕ} (hn : 1 ≤ n)
    (hp : p ∈ (Nat.choose (2 * n) n).primeFactors) :
    scaleVal n p ∈ Finset.Ioc n (2 * n) := by
  have hB0 : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ Nat.choose (2 * n) n := Nat.dvd_of_mem_primeFactors hp
  have he : 1 ≤ (Nat.choose (2 * n) n).factorization p :=
    hp'.factorization_pos_of_dvd hB0 hdvd
  have hq1 : 1 ≤ p ^ (Nat.choose (2 * n) n).factorization p :=
    Nat.one_le_pow _ _ hp'.pos
  have hqn : p ^ (Nat.choose (2 * n) n).factorization p ≤ 2 * n :=
    Nat.pow_factorization_choose_le (by omega)
  exact Finset.mem_Ioc.mpr ⟨lt_scaleExp_mul hq1 hqn, scaleExp_mul_le hq1 hqn⟩

private lemma scaleVal_injOn {n : ℕ} :
    Set.InjOn (scaleVal n) ((Nat.choose (2 * n) n).primeFactors : Set ℕ) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hB0 : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hp₁' : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
  have hp₂' : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
  have he₁ : (Nat.choose (2 * n) n).factorization p₁ ≠ 0 :=
    (hp₁'.factorization_pos_of_dvd hB0 (Nat.dvd_of_mem_primeFactors hp₁)).ne'
  have he₂ : (Nat.choose (2 * n) n).factorization p₂ ≠ 0 :=
    (hp₂'.factorization_pos_of_dvd hB0 (Nat.dvd_of_mem_primeFactors hp₂)).ne'
  by_cases h1 : p₁ = 2
  · by_cases h2 : p₂ = 2
    · exact h1.trans h2.symm
    · have hd : p₂ ∣ scaleVal n p₁ := by
        rw [heq]
        exact dvd_mul_of_dvd_right (dvd_pow_self p₂ he₂) _
      unfold scaleVal at hd
      rcases hp₂'.dvd_mul.mp hd with hpow2 | hpow1
      · have h2dvd : p₂ ∣ 2 := hp₂'.dvd_of_dvd_pow hpow2
        exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hp₂' Nat.prime_two).mp h2dvd))
      · have hp21 : p₂ ∣ p₁ := hp₂'.dvd_of_dvd_pow hpow1
        exact ((Nat.prime_dvd_prime_iff_eq hp₂' hp₁').mp hp21).symm
  · have hd : p₁ ∣ scaleVal n p₂ := by
      rw [← heq]
      exact dvd_mul_of_dvd_right (dvd_pow_self p₁ he₁) _
    unfold scaleVal at hd
    rcases hp₁'.dvd_mul.mp hd with hpow2 | hpow2'
    · have h2dvd : p₁ ∣ 2 := hp₁'.dvd_of_dvd_pow hpow2
      exact False.elim (h1 ((Nat.prime_dvd_prime_iff_eq hp₁' Nat.prime_two).mp h2dvd))
    · have hp12 : p₁ ∣ p₂ := hp₁'.dvd_of_dvd_pow hpow2'
      exact (Nat.prime_dvd_prime_iff_eq hp₁' hp₂').mp hp12

private lemma f_le_of_finset_prod {n M : ℕ} (A : Finset ℕ) (hne : A.Nonempty)
    (hlo : ∀ x ∈ A, n < x) (hhi : ∀ x ∈ A, x ≤ M) (hprod : ∏ x ∈ A, x = n !) :
    Erdos390.f n ≤ M := by
  set k := A.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hne
  let e : Fin k ↪o ℕ := A.orderEmbOfFin rfl
  let g : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else M + 1 + (i - k)
  have hg_mono : StrictMono g := by
    intro a b hab
    by_cases hb : b < k
    · have ha : a < k := hab.trans hb
      simp only [g, dif_pos ha, dif_pos hb]
      exact e.strictMono (show (⟨a, ha⟩ : Fin k) < ⟨b, hb⟩ from hab)
    · by_cases ha : a < k
      · simp only [g, dif_pos ha, dif_neg hb]
        have hmem : e ⟨a, ha⟩ ∈ A := Finset.orderEmbOfFin_mem A rfl ⟨a, ha⟩
        have hle : e ⟨a, ha⟩ ≤ M := hhi _ hmem
        omega
      · simp only [g, dif_neg ha, dif_neg hb]
        omega
  have hg0 : n < g 0 := by
    simp only [g, dif_pos hk_pos]
    exact hlo _ (Finset.orderEmbOfFin_mem A rfl ⟨0, hk_pos⟩)
  have hgk_le : g (k - 1) ≤ M := by
    have hk1 : k - 1 < k := by omega
    simp only [g, dif_pos hk1]
    exact hhi _ (Finset.orderEmbOfFin_mem A rfl ⟨k - 1, hk1⟩)
  have hgprod : ∏ i ∈ Finset.Iio k, g i = n ! := by
    rw [Nat.Iio_eq_range, ← Fin.prod_univ_eq_prod_range]
    have h1 : (∏ i : Fin k, g i.1) = ∏ i : Fin k, e i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [g, i.2]
    rw [h1, ← hprod]
    refine Finset.prod_bij (fun (i : Fin k) _ => e i)
      (fun i _ => Finset.orderEmbOfFin_mem A rfl i)
      (fun i₁ _ i₂ _ h => e.injective h)
      (fun x hx => ?_)
      (fun _ _ => rfl)
    have hrange : Set.range e = (A : Set ℕ) := Finset.range_orderEmbOfFin A rfl
    have hx' : x ∈ Set.range e := hrange.symm ▸ hx
    rcases hx' with ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, hi⟩
  have hmem : g (k - 1) ∈ {m : ℕ | ∃ k', ∃ f : ℕ → ℕ, StrictMono f ∧
      n < f 0 ∧ f (k' - 1) = m ∧ ∏ i ∈ Finset.Iio k', f i = n !} :=
    ⟨k, g, hg_mono, hg0, rfl, hgprod⟩
  exact (Nat.sInf_le hmem).trans hgk_le

private def totalTwoExp (n : ℕ) : ℕ :=
  ∑ p ∈ (Nat.choose (2 * n) n).primeFactors,
    scaleExp n (p ^ (Nat.choose (2 * n) n).factorization p)

private lemma erdos390_upper_from_doubling {n : ℕ} (hn : 2 ≤ n)
    (hsmall : totalTwoExp n + (Nat.choose (2 * n) n).primeFactors.card ≤ n) :
    Erdos390.f n ≤ 2 * n + 2 * (totalTwoExp n + (Nat.choose (2 * n) n).primeFactors.card) := by
  set B := Nat.choose (2 * n) n
  set P := B.primeFactors
  set D := P.image (scaleVal n)
  set S₀ := Finset.Ioc n (2 * n) \ D
  set m := totalTwoExp n
  have hBpos : 0 < B := Nat.choose_pos (by omega)
  have hDsub : D ⊆ Finset.Ioc n (2 * n) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    exact scaleVal_mem_Ioc (by omega) hp
  have hDprod : ∏ y ∈ D, y = 2 ^ m * B := by
    rw [Finset.prod_image (fun a ha b hb h => scaleVal_injOn ha hb h)]
    simp only [scaleVal]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hfac : B.factorization.prod (fun p e => p ^ e) = B :=
      Nat.prod_factorization_pow_eq_self hBpos.ne'
    simpa [Finsupp.prod, Nat.support_factorization, P] using hfac
  have hS0prod : 2 ^ m * ∏ y ∈ S₀, y = n ! := by
    have hsplit : (∏ y ∈ D, y) * (∏ y ∈ S₀, y) = ∏ y ∈ Finset.Ioc n (2 * n), y := by
      rw [mul_comm]
      exact Finset.prod_sdiff hDsub
    rw [← choose_two_mul_mul_factorial n, hDprod] at hsplit
    have hcancel : B * (2 ^ m * ∏ y ∈ S₀, y) = B * n ! := by
      calc B * (2 ^ m * ∏ y ∈ S₀, y) = 2 ^ m * B * ∏ y ∈ S₀, y := by ring
        _ = B * n ! := hsplit
    exact Nat.eq_of_mul_eq_mul_left hBpos hcancel
  set L := m + P.card
  have hDcard : D.card ≤ P.card := Finset.card_image_le
  set W := Finset.Ioc n (n + L) \ D
  have hWsub : W ⊆ S₀ := by
    intro y hy
    simp only [W, S₀, Finset.mem_sdiff, Finset.mem_Ioc] at hy ⊢
    exact ⟨⟨hy.1.1, by omega⟩, hy.2⟩
  have hmW : m ≤ W.card := by
    have hcard : (Finset.Ioc n (n + L)).card = L := by
      rw [Nat.card_Ioc]
      omega
    have hsdiff : (Finset.Ioc n (n + L)).card - D.card ≤ W.card :=
      Finset.le_card_sdiff D (Finset.Ioc n (n + L))
    omega
  obtain ⟨T, hTW, hTcard⟩ := Finset.exists_subset_card_eq hmW
  have hTS0 : T ⊆ S₀ := hTW.trans hWsub
  set A := (S₀ \ T) ∪ T.image (2 * ·)
  have hdisj : Disjoint (S₀ \ T) (T.image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hy1' : y ≤ 2 * n := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1).1).1).2
    rcases Finset.mem_image.mp hy2 with ⟨t, ht, rfl⟩
    have ht_gt : n < t := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (hTW ht)).1).1
    omega
  have hAprod : ∏ y ∈ A, y = n ! := by
    rw [Finset.prod_union hdisj]
    have himg : ∏ y ∈ T.image (2 * ·), y = 2 ^ m * ∏ t ∈ T, t := by
      rw [Finset.prod_image (fun a _ b _ h => by omega)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hTcard]
    rw [himg]
    calc (∏ y ∈ S₀ \ T, y) * (2 ^ m * ∏ t ∈ T, t)
        = 2 ^ m * ((∏ y ∈ S₀ \ T, y) * ∏ t ∈ T, t) := by ring
      _ = 2 ^ m * ∏ y ∈ S₀, y := by rw [Finset.prod_sdiff hTS0]
      _ = n ! := hS0prod
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.prod_empty] at hAprod
    have hfac2 : 2 ≤ n ! := by
      calc 2 = 2 ! := by decide
        _ ≤ n ! := Nat.factorial_le hn
    omega
  have hAlo : ∀ y ∈ A, n < y := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1).1).1).1
    · rcases Finset.mem_image.mp hy2 with ⟨t, ht, rfl⟩
      have ht_gt : n < t := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (hTW ht)).1).1
      omega
  have hAhi : ∀ y ∈ A, y ≤ 2 * n + 2 * L := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · have hy1' : y ≤ 2 * n := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1).1).1).2
      omega
    · rcases Finset.mem_image.mp hy2 with ⟨t, ht, rfl⟩
      have ht_le : t ≤ n + L := (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (hTW ht)).1).2
      omega
  exact f_le_of_finset_prod A hAne hAlo hAhi hAprod

private lemma primeFactors_choose_subset_primesLE (n : ℕ) (hn : 1 ≤ n) :
    (Nat.choose (2 * n) n).primeFactors ⊆ Nat.primesLE (2 * n) := by
  intro p hp
  have hB0 : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ (Nat.choose (2 * n) n).factorization p :=
    hp'.factorization_pos_of_dvd hB0 (Nat.dvd_of_mem_primeFactors hp)
  have hp_le : p ≤ 2 * n :=
    (Nat.le_self_pow (show (Nat.choose (2 * n) n).factorization p ≠ 0 by omega) p).trans
      (Nat.pow_factorization_choose_le (by omega))
  exact Nat.mem_primesLE.mpr ⟨hp_le, hp'⟩

private lemma totalTwoExp_le_sum_primeCounting {n : ℕ} (hn : 1 ≤ n) :
    totalTwoExp n ≤
      ∑ j ∈ Finset.Icc 1 (Nat.log 2 (2 * n)), Nat.primeCounting (2 * n / 2 ^ j) := by
  set K := Nat.log 2 (2 * n)
  have hsub := primeFactors_choose_subset_primesLE n hn
  have h1 : totalTwoExp n ≤ ∑ p ∈ Nat.primesLE (2 * n), Nat.log 2 (2 * n / p) := by
    calc totalTwoExp n
        ≤ ∑ p ∈ (Nat.choose (2 * n) n).primeFactors, Nat.log 2 (2 * n / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hB0 : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
          have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
          have he : 1 ≤ (Nat.choose (2 * n) n).factorization p :=
            hp'.factorization_pos_of_dvd hB0 (Nat.dvd_of_mem_primeFactors hp)
          exact Nat.log_mono_right (Nat.div_le_div_left (Nat.le_self_pow (by omega) p) hp'.pos)
      _ ≤ ∑ p ∈ Nat.primesLE (2 * n), Nat.log 2 (2 * n / p) :=
          Finset.sum_le_sum_of_subset hsub
  have h2 : ∀ p ∈ Nat.primesLE (2 * n),
      Nat.log 2 (2 * n / p) =
        ∑ j ∈ Finset.Icc 1 K, (if 2 ^ j * p ≤ 2 * n then 1 else 0) := by
    intro p hp
    have hp_le : p ≤ 2 * n := Nat.le_of_mem_primesLE hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
    have hdiv_pos : 0 < 2 * n / p := Nat.div_pos hp_le hp_pos
    have hlog_le : Nat.log 2 (2 * n / p) ≤ K := Nat.log_mono_right (Nat.div_le_self _ _)
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 K).filter (fun j => 2 ^ j * p ≤ 2 * n) =
        Finset.Icc 1 (Nat.log 2 (2 * n / p)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj1, _⟩, hmul⟩
        have hle_div : 2 ^ j ≤ 2 * n / p := (Nat.le_div_iff_mul_le hp_pos).mpr hmul
        exact ⟨hj1, (Nat.le_log_iff_pow_le (by norm_num) hdiv_pos.ne').mpr hle_div⟩
      · rintro ⟨hj1, hj2⟩
        refine ⟨⟨hj1, hj2.trans hlog_le⟩, ?_⟩
        exact (Nat.le_div_iff_mul_le hp_pos).mp
          ((Nat.le_log_iff_pow_le (by norm_num) hdiv_pos.ne').mp hj2)
    rw [hfilt, Nat.card_Icc]
    omega
  calc totalTwoExp n
      ≤ ∑ p ∈ Nat.primesLE (2 * n), Nat.log 2 (2 * n / p) := h1
    _ = ∑ p ∈ Nat.primesLE (2 * n),
          ∑ j ∈ Finset.Icc 1 K, (if 2 ^ j * p ≤ 2 * n then 1 else 0) :=
        Finset.sum_congr rfl h2
    _ = ∑ j ∈ Finset.Icc 1 K,
          ∑ p ∈ Nat.primesLE (2 * n), (if 2 ^ j * p ≤ 2 * n then 1 else 0) :=
        Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.Icc 1 K, Nat.primeCounting (2 * n / 2 ^ j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.card_filter, ← Nat.primesLE_card_eq_primeCounting]
        refine Finset.card_le_card fun p hp => ?_
        simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
        refine ⟨?_, hp.1.2⟩
        exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ j)).mpr
          (by rw [mul_comm]; exact hp.2)

private lemma primeCounting_le_self (m : ℕ) : Nat.primeCounting m ≤ m := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma sum_half_pow_Icc_le_one (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ j ≤ 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsum : ∑ j ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ j = 1 - (1 / 2 : ℝ) ^ K := by
      clear ih
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ihK, pow_succ]
        ring
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), hsum, pow_succ]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    linarith

private lemma primeCounting_div_pow_bound {n j : ℕ} (hn : 4 ≤ n) :
    (Nat.primeCounting (2 * n / 2 ^ j) : ℝ) ≤
      (16 * (n : ℝ) / Real.log (n : ℝ)) * (1 / 2 : ℝ) ^ j + Real.sqrt (2 * (n : ℝ)) := by
  set x : ℝ := (2 * (n : ℝ)) / (2 : ℝ) ^ j
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hle_x : ((2 * n / 2 ^ j : ℕ) : ℝ) ≤ x := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
    have hnat : (2 * n / 2 ^ j) * 2 ^ j ≤ 2 * n := Nat.div_mul_le_self (2 * n) (2 ^ j)
    exact_mod_cast hnat
  by_cases hx : Real.sqrt (2 * (n : ℝ)) ≤ x
  · have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * (n : ℝ)) := by
      have h4lt : (4 : ℝ) < 2 * (n : ℝ) := by linarith
      calc (2 : ℝ) = Real.sqrt 4 := by norm_num
        _ < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_lt_sqrt (by norm_num) h4lt
    have hx1 : 1 < x := by linarith
    have hfl : 2 * n / 2 ^ j ≤ ⌊x⌋₊ := Nat.le_floor hle_x
    have hmono : (Nat.primeCounting (2 * n / 2 ^ j) : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.monotone_primeCounting hfl
    have hcheb := Chebyshev.pi_le_log4_mul_div hx1
    have hx_le_2n : x ≤ 2 * (n : ℝ) := by
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      exact div_le_self (by linarith) hpow1
    have hsqrt_le : Real.sqrt x ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hx_le_2n
    have hlog_sqrt_x : Real.log (n : ℝ) / 4 ≤ Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt (by linarith)]
      have h1 : Real.log (Real.sqrt (2 * (n : ℝ))) ≤ Real.log x :=
        Real.log_le_log (by linarith) hx
      rw [Real.log_sqrt (by linarith)] at h1
      have h2 : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hlog_sqrt_pos : 0 < Real.log (Real.sqrt x) := by linarith
    have hterm1 :
        Real.log 4 * x / Real.log (Real.sqrt x) ≤
          (16 * (n : ℝ) / Real.log (n : ℝ)) * (1 / 2 : ℝ) ^ j := by
      have hx_eq : x = (2 * (n : ℝ)) * (1 / 2 : ℝ) ^ j := by
        dsimp only [x]; rw [div_eq_mul_inv, one_div, inv_pow]
      calc Real.log 4 * x / Real.log (Real.sqrt x)
          ≤ 2 * x / Real.log (Real.sqrt x) := by
            refine div_le_div_of_nonneg_right ?_ hlog_sqrt_pos.le
            nlinarith [log_four_lt_two]
        _ ≤ 2 * x / (Real.log (n : ℝ) / 4) := by
            exact div_le_div_of_nonneg_left (by linarith) (by linarith) hlog_sqrt_x
        _ = (16 * (n : ℝ) / Real.log (n : ℝ)) * (1 / 2 : ℝ) ^ j := by
            rw [hx_eq]
            ring
    linarith [hmono.trans hcheb]
  · have hx_lt : x < Real.sqrt (2 * (n : ℝ)) := lt_of_not_ge hx
    have htriv : (Nat.primeCounting (2 * n / 2 ^ j) : ℝ) ≤ ((2 * n / 2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast primeCounting_le_self (2 * n / 2 ^ j)
    have hnonneg : 0 ≤ (16 * (n : ℝ) / Real.log (n : ℝ)) * (1 / 2 : ℝ) ^ j := by positivity
    linarith

private lemma nat_log_two_le_two_mul_real_log {m : ℕ} (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  nlinarith [half_lt_log_two]

private lemma eventually_log_sq_le_quarter_sqrt :
    ∀ᶠ n : ℕ in atTop, (Real.log (2 * (n : ℝ))) ^ 2 ≤ (1 / 4 : ℝ) * Real.sqrt (2 * (n : ℝ)) := by
  have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have htend : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually hlo] with n hn
  have h1 : Real.log (2 * (n : ℝ)) ^ (2 : ℝ) = (Real.log (2 * (n : ℝ))) ^ 2 :=
    Real.rpow_two _
  have h2' : (2 * (n : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (2 * (n : ℝ)) :=
    (Real.sqrt_eq_rpow _).symm
  rw [h1, h2', Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  exact hn

private lemma erdos390_upper_bound :
    ∀ᶠ n : ℕ in atTop,
      ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n) ≤ 60 := by
  have hlog_large : ∀ᶠ n : ℕ in atTop, (30 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 30)
  filter_upwards [eventually_ge_atTop 4, eventually_log_sq_le_quarter_sqrt, hlog_large]
    with n hn4 hsq hlog30
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hlogn : 0 < Real.log (n : ℝ) := by linarith
  have hgpos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos (by linarith) hlogn
  have hlog_le_2n : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn]
    have hlog2n_ge1 : (1 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by linarith
    have h1 : Real.log (n : ℝ) * Real.sqrt (2 * (n : ℝ)) ≤
        (Real.log (2 * (n : ℝ))) ^ 2 * Real.sqrt (2 * (n : ℝ)) := by
      have hlogn_le_sq : Real.log (n : ℝ) ≤ (Real.log (2 * (n : ℝ))) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hlogn_le_sq (Real.sqrt_nonneg _)
    have h2 : (Real.log (2 * (n : ℝ))) ^ 2 * Real.sqrt (2 * (n : ℝ)) ≤
        (1 / 4 : ℝ) * (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ))) := by
      nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]
    rw [Real.mul_self_sqrt (by linarith)] at h2
    linarith
  have hK_sqrt_le : (Nat.log 2 (2 * n) : ℝ) * Real.sqrt (2 * (n : ℝ)) ≤
      (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn]
    have hK := nat_log_two_le_two_mul_real_log (show 1 ≤ 2 * n by omega)
    have hK' : (Nat.log 2 (2 * n) : ℝ) ≤ 2 * Real.log (2 * (n : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hK
    have h1 : (Nat.log 2 (2 * n) : ℝ) * Real.sqrt (2 * (n : ℝ)) * Real.log (n : ℝ) ≤
        2 * ((Real.log (2 * (n : ℝ))) ^ 2 * Real.sqrt (2 * (n : ℝ))) := by
      have hmul : (Nat.log 2 (2 * n) : ℝ) * Real.log (n : ℝ) ≤
          2 * (Real.log (2 * (n : ℝ))) ^ 2 := by
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (n : ℝ) by linarith)]
      nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]
    have h2 : (Real.log (2 * (n : ℝ))) ^ 2 * Real.sqrt (2 * (n : ℝ)) ≤
        (1 / 4 : ℝ) * (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ))) := by
      nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]
    rw [Real.mul_self_sqrt (by linarith)] at h2
    linarith
  have hP_bound : ((Nat.choose (2 * n) n).primeFactors.card : ℝ) ≤
      9 * ((n : ℝ) / Real.log (n : ℝ)) := by
    have hcard : (Nat.choose (2 * n) n).primeFactors.card ≤ Nat.primeCounting (2 * n) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card (primeFactors_choose_subset_primesLE n (by omega))
    have hcardR : ((Nat.choose (2 * n) n).primeFactors.card : ℝ) ≤
        (Nat.primeCounting (2 * n) : ℝ) := by exact_mod_cast hcard
    have hfl : ⌊(2 * (n : ℝ))⌋₊ = 2 * n := by
      have hcast : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Nat.floor_natCast]
    have hcheb := Chebyshev.pi_le_log4_mul_div (by linarith : (1 : ℝ) < 2 * (n : ℝ))
    rw [hfl] at hcheb
    have hlog_sqrt : Real.log (n : ℝ) / 2 ≤ Real.log (Real.sqrt (2 * (n : ℝ))) := by
      rw [Real.log_sqrt (by linarith)]
      linarith
    have hterm : Real.log 4 * (2 * (n : ℝ)) / Real.log (Real.sqrt (2 * (n : ℝ))) ≤
        8 * ((n : ℝ) / Real.log (n : ℝ)) := by
      calc Real.log 4 * (2 * (n : ℝ)) / Real.log (Real.sqrt (2 * (n : ℝ)))
          ≤ 2 * (2 * (n : ℝ)) / Real.log (Real.sqrt (2 * (n : ℝ))) := by
            refine div_le_div_of_nonneg_right ?_ (by linarith)
            nlinarith [log_four_lt_two]
        _ ≤ 2 * (2 * (n : ℝ)) / (Real.log (n : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) hlog_sqrt
        _ = 8 * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    linarith [hcardR.trans hcheb]
  have hm_bound : (totalTwoExp n : ℝ) ≤ 17 * ((n : ℝ) / Real.log (n : ℝ)) := by
    have hnat : (totalTwoExp n : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 (Nat.log 2 (2 * n)), (Nat.primeCounting (2 * n / 2 ^ j) : ℝ) := by
      exact_mod_cast totalTwoExp_le_sum_primeCounting (by omega)
    have hsum1 :
        ∑ j ∈ Finset.Icc 1 (Nat.log 2 (2 * n)), (Nat.primeCounting (2 * n / 2 ^ j) : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 (Nat.log 2 (2 * n)),
            ((16 * (n : ℝ) / Real.log (n : ℝ)) * (1 / 2 : ℝ) ^ j + Real.sqrt (2 * (n : ℝ))) :=
      Finset.sum_le_sum fun j _ => primeCounting_div_pow_bound hn4
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul] at hsum1
    have hsub_K : Nat.log 2 (2 * n) + 1 - 1 = Nat.log 2 (2 * n) := by omega
    rw [hsub_K] at hsum1
    have hgeom : (16 * (n : ℝ) / Real.log (n : ℝ)) *
        (∑ j ∈ Finset.Icc 1 (Nat.log 2 (2 * n)), (1 / 2 : ℝ) ^ j) ≤
        16 * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hg := sum_half_pow_Icc_le_one (Nat.log 2 (2 * n))
      have hpos16 : 0 ≤ 16 * (n : ℝ) / Real.log (n : ℝ) := by positivity
      calc (16 * (n : ℝ) / Real.log (n : ℝ)) *
            (∑ j ∈ Finset.Icc 1 (Nat.log 2 (2 * n)), (1 / 2 : ℝ) ^ j)
          ≤ (16 * (n : ℝ) / Real.log (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left hg hpos16
        _ = 16 * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    linarith [hnat.trans hsum1]
  have hsum_bound :
      ((totalTwoExp n + (Nat.choose (2 * n) n).primeFactors.card : ℕ) : ℝ) ≤
        26 * ((n : ℝ) / Real.log (n : ℝ)) := by
    push_cast
    linarith
  have hsmallR : ((totalTwoExp n + (Nat.choose (2 * n) n).primeFactors.card : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h26 : 26 * ((n : ℝ) / Real.log (n : ℝ)) ≤ (n : ℝ) := by
      have : 26 * (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
      calc 26 * ((n : ℝ) / Real.log (n : ℝ)) = 26 * (n : ℝ) / Real.log (n : ℝ) := by ring
        _ ≤ (n : ℝ) := (div_le_iff₀ hlogn).mpr this
    exact hsum_bound.trans h26
  have hsmall : totalTwoExp n + (Nat.choose (2 * n) n).primeFactors.card ≤ n := by
    exact_mod_cast hsmallR
  have hf_le : (Erdos390.f n : ℝ) ≤
      2 * (n : ℝ) + 2 * ((totalTwoExp n + (Nat.choose (2 * n) n).primeFactors.card : ℕ) : ℝ) := by
    exact_mod_cast erdos390_upper_from_doubling (by omega) hsmall
  rw [div_le_iff₀ hgpos]
  linarith

end Erdos390H1Proof

theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R2.H1 := by
  refine ⟨60, ?_⟩
  filter_upwards [eventually_ge_atTop 3, Erdos390H1Proof.erdos390_upper_bound] with n hn3 hup
  have hlo := Erdos390H1Proof.erdos390_lower_bound hn3
  exact ⟨by linarith, hup⟩
