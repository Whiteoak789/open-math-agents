import OMAReductions.R_mo_385398_R4
import Mathlib

namespace NaguraMO385398

open Finset BigOperators

/-! ### 1. Definitions: Chebyshev ψ, θ, T, U on ℕ -/

noncomputable def psi (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p

noncomputable def theta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p

noncomputable def T (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ)

noncomputable def U (n : ℕ) : ℝ :=
  T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30)

lemma psi_zero : psi 0 = 0 := by simp [psi]

lemma psi_nonneg (n : ℕ) : 0 ≤ psi n := by
  apply Finset.sum_nonneg
  intro p hp
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  positivity

lemma psi_eq_sum_of_le {n N : ℕ} (h : n ≤ N) :
    psi n = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p := by
  unfold psi
  apply Finset.sum_subset
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans h⟩, hp.2⟩
  · intro p hp hnot
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp hnot
    have hgt : n < p := by
      by_contra hle
      exact hnot ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    rw [Nat.log_eq_zero_iff.mpr (Or.inl hgt)]
    simp

lemma psi_mono {a b : ℕ} (h : a ≤ b) : psi a ≤ psi b := by
  rw [psi_eq_sum_of_le h]
  unfold psi
  apply Finset.sum_le_sum
  intro p hp
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hml : (Nat.log p a : ℝ) ≤ (Nat.log p b : ℝ) := by exact_mod_cast Nat.log_mono_right h
  exact mul_le_mul_of_nonneg_right hml hlog

lemma theta_le_psi (n : ℕ) : theta n ≤ psi n := by
  unfold theta psi
  apply Finset.sum_le_sum
  intro p hp
  have hp_mem := Finset.mem_filter.mp hp
  have hpn : p ≤ n := (Finset.mem_Icc.mp hp_mem.1).2
  have hp2 : 2 ≤ p := hp_mem.2.two_le
  have hlog_ge1 : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le (by omega) (by simpa using hpn)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have h1 : (1 : ℝ) ≤ (Nat.log p n : ℝ) := by exact_mod_cast hlog_ge1
  nlinarith

lemma psi_le_mul_log (n : ℕ) (hn : 1 ≤ n) : psi n ≤ (n : ℝ) * Real.log n := by
  unfold psi
  have hterm : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      (Nat.log p n : ℝ) * Real.log p ≤ Real.log n := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp2 : 2 ≤ p := hp_mem.2.two_le
    have hpow : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
    have hpow_r : ((p : ℝ) ^ Nat.log p n) ≤ (n : ℝ) := by exact_mod_cast hpow
    have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p n := by positivity
    calc (Nat.log p n : ℝ) * Real.log p
        = Real.log ((p : ℝ) ^ Nat.log p n) := (Real.log_pow (p : ℝ) (Nat.log p n)).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log hpos hpow_r
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) ≤ (n : ℝ) := by
    have hc : ((Finset.Icc 1 n).filter Nat.Prime).card ≤ (Finset.Icc 1 n).card :=
      Finset.card_filter_le _ _
    simp only [Nat.card_Icc] at hc
    exact_mod_cast (by omega : ((Finset.Icc 1 n).filter Nat.Prime).card ≤ n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact hsum.trans (mul_le_mul_of_nonneg_right hcard hlog_nn)

lemma psi_sub_theta_le (n : ℕ) (hn : 1 ≤ n) :
    psi n - theta n ≤ Real.sqrt n * Real.log n := by
  have hdiff : psi n - theta n =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((Nat.log p n : ℝ) - 1) * Real.log p := by
    unfold psi theta
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hdiff]
  have hsub : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((Nat.log p n : ℝ) - 1) * Real.log p =
      ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, ((Nat.log p n : ℝ) - 1) * Real.log p := by
    symm
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.sqrt_le_self n)⟩, hp.2⟩
    · intro p hp hnot
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp hnot
      have hgt : Nat.sqrt n < p := by
        by_contra hle
        exact hnot ⟨⟨hp.1.1, by omega⟩, hp.2⟩
      have hsq : n < p ^ 2 := by
        simpa [sq] using Nat.sqrt_lt'.mp hgt
      have hlog_le : Nat.log p n ≤ 1 := by
        by_contra h
        push Not at h
        have h2 : p ^ 2 ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp.2.pos h
        have h3 : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
        omega
      have hlog_ge : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.2.one_lt (by simpa using hp.1.2)
      have heq : Nat.log p n = 1 := by omega
      rw [heq]; simp
  rw [hsub]
  have hterm : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime,
      ((Nat.log p n : ℝ) - 1) * Real.log p ≤ Real.log n := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp2 : 2 ≤ p := hp_mem.2.two_le
    have hpow : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
    have hpow_r : ((p : ℝ) ^ Nat.log p n) ≤ (n : ℝ) := by exact_mod_cast hpow
    have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p n := by positivity
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    calc ((Nat.log p n : ℝ) - 1) * Real.log p
        ≤ (Nat.log p n : ℝ) * Real.log p := by nlinarith
      _ = Real.log ((p : ℝ) ^ Nat.log p n) := (Real.log_pow (p : ℝ) (Nat.log p n)).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log hpos hpow_r
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (((Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime).card : ℝ) ≤ Real.sqrt n := by
    have hc : ((Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime).card ≤ Nat.sqrt n := by
      calc ((Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime).card
          ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_filter_le _ _
        _ = Nat.sqrt n := by simp
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le n
    exact (by exact_mod_cast hc : (((Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime).card : ℝ) ≤ (Nat.sqrt n : ℝ)).trans hsq
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact hsum.trans (mul_le_mul_of_nonneg_right hcard hlog_nn)

/-! ### 2. Legendre / Chebyshev identity: T n = ∑ m ∈ Icc 1 n, psi (n / m) -/

lemma sum_log_div_eq_padicValNat_factorial {p n : ℕ} (hp : p.Prime) :
    ∑ m ∈ Finset.Icc 1 n, Nat.log p (n / m) = padicValNat p n.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_factorial (b := Nat.log p n + 1) (Nat.lt_succ_self _)]
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      Nat.log p (n / m) = ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), if m ≤ n / p ^ k then 1 else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hle : Nat.log p (n / m) ≤ Nat.log p n := Nat.log_mono_right (Nat.div_le_self n m)
    have hfilt : (Finset.Ico 1 (Nat.log p n + 1)).filter (fun k => m ≤ n / p ^ k) =
        Finset.Ico 1 (Nat.log p (n / m) + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hk1, _⟩, hmk⟩
        refine ⟨hk1, Nat.lt_succ_of_le ?_⟩
        have hpk : p ^ k ≤ n / m := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]
          have := (Nat.le_div_iff_mul_le (pow_pos hp.pos k)).mp hmk
          linarith [mul_comm m (p ^ k)]
        exact Nat.le_log_of_pow_le hp.one_lt hpk
      · rintro ⟨hk1, hk2⟩
        refine ⟨⟨hk1, by omega⟩, ?_⟩
        have hkl : k ≤ Nat.log p (n / m) := by omega
        have hnm_ne : n / m ≠ 0 := by
          intro h0
          rw [h0, Nat.log_zero_right] at hkl
          omega
        have hpk : p ^ k ≤ n / m :=
          (Nat.pow_le_pow_right hp.pos hkl).trans (Nat.pow_log_le_self p hnm_ne)
        rw [Nat.le_div_iff_mul_le (pow_pos hp.pos k)]
        have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hpk
        linarith [mul_comm m (p ^ k)]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 n).filter (fun m => m ≤ n / p ^ k) = Finset.Icc 1 (n / p ^ k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hdiv_le : n / p ^ k ≤ n := Nat.div_le_self n _
    omega
  rw [hfilt, Finset.sum_const, Nat.card_Icc]
  simp

lemma T_eq_sum_psi (n : ℕ) : T n = ∑ m ∈ Finset.Icc 1 n, psi (n / m) := by
  have hswap : ∑ m ∈ Finset.Icc 1 n, psi (n / m) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (padicValNat p n.factorial : ℝ) * Real.log p := by
    have h1 : ∀ m ∈ Finset.Icc 1 n,
        psi (n / m) = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (Nat.log p (n / m) : ℝ) * Real.log p :=
      fun m _ => psi_eq_sum_of_le (Nat.div_le_self n m)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_mul]
    congr 1
    rw [← Nat.cast_sum, sum_log_div_eq_padicValNat_factorial (Finset.mem_filter.mp hp).2]
  rw [hswap]
  unfold T
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ padicValNat p n.factorial := by
    have hcongr : ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ padicValNat p n.factorial =
        ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ n.factorial.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_def _ (Finset.mem_filter.mp hp).2]
    rw [hcongr]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hfac_ne]
    apply Finset.prod_subset
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ n := (hpp.dvd_factorial).mp hpdvd
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpp.pos, hple⟩, hpp⟩
    · intro p _ hnot
      have h0 : n.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [h0]; simp
  have hprod_r : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) ^ padicValNat p n.factorial := by
    exact_mod_cast hprod
  rw [hprod_r, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    exact Real.log_pow (p : ℝ) _
  · intro p hp
    have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    exact pow_ne_zero _ hpos.ne'

/-! ### 3. Abel summation on U(n) -/

def S (m : ℕ) : ℤ := (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ)

lemma S_zero : S 0 = 0 := by decide

lemma S_nonneg (m : ℕ) : 0 ≤ S m := by
  unfold S; omega

lemma S_le_one (m : ℕ) : S m ≤ 1 := by
  unfold S; omega

lemma S_sub_pred (m : ℕ) (hm : 1 ≤ m) :
    S m - S (m - 1) =
      1 - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
        (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0) := by
  have h2 : ((m / 2 : ℕ) : ℤ) - (((m - 1) / 2 : ℕ) : ℤ) = if 2 ∣ m then 1 else 0 := by
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  have h3 : ((m / 3 : ℕ) : ℤ) - (((m - 1) / 3 : ℕ) : ℤ) = if 3 ∣ m then 1 else 0 := by
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  have h5 : ((m / 5 : ℕ) : ℤ) - (((m - 1) / 5 : ℕ) : ℤ) = if 5 ∣ m then 1 else 0 := by
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  have h30 : ((m / 30 : ℕ) : ℤ) - (((m - 1) / 30 : ℕ) : ℤ) = if 30 ∣ m then 1 else 0 := by
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  unfold S
  have hm1 : ((m : ℕ) : ℤ) - (((m - 1 : ℕ) : ℕ) : ℤ) = 1 := by omega
  linarith

lemma sum_dvd_psi (n d : ℕ) (hd : 1 ≤ d) :
    ∑ m ∈ Finset.Icc 1 n, (if d ∣ m then (1 : ℝ) else 0) * psi (n / m) = T (n / d) := by
  rw [T_eq_sum_psi]
  have hfilt : ∑ m ∈ Finset.Icc 1 n, (if d ∣ m then (1 : ℝ) else 0) * psi (n / m) =
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m => d ∣ m), psi (n / m) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp
  rw [hfilt]
  apply Finset.sum_bij (fun m _ => m / d)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩ := hm
    have hk1 : 1 ≤ k := by nlinarith
    have hkd : d * k / d = k := Nat.mul_div_cancel_left k (by omega)
    rw [hkd]
    exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
  · intro m1 hm1 m2 hm2 heq
    have h1 := (Finset.mem_filter.mp hm1).2
    have h2 := (Finset.mem_filter.mp hm2).2
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨d * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega)).mp hk.2 |> fun h => by linarith⟩, dvd_mul_right d k⟩
  · intro m hm
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hm).2
    rw [Nat.mul_div_cancel_left k (by omega), Nat.div_div_eq_div_mul]

lemma U_eq_abel (n : ℕ) :
    U n = ∑ m ∈ Finset.Icc 1 n, (S m : ℝ) * (psi (n / m) - psi (n / (m + 1))) := by
  have h1 : U n = ∑ m ∈ Finset.Icc 1 n, ((S m - S (m - 1) : ℤ) : ℝ) * psi (n / m) := by
    have hterm : ∀ m ∈ Finset.Icc 1 n,
        ((S m - S (m - 1) : ℤ) : ℝ) * psi (n / m) =
          psi (n / m)
          - (if 2 ∣ m then (1 : ℝ) else 0) * psi (n / m)
          - (if 3 ∣ m then (1 : ℝ) else 0) * psi (n / m)
          - (if 5 ∣ m then (1 : ℝ) else 0) * psi (n / m)
          + (if 30 ∣ m then (1 : ℝ) else 0) * psi (n / m) := by
      intro m hm
      rw [S_sub_pred m (Finset.mem_Icc.mp hm).1]
      push_cast
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← T_eq_sum_psi n, sum_dvd_psi n 2 (by omega), sum_dvd_psi n 3 (by omega),
        sum_dvd_psi n 5 (by omega), sum_dvd_psi n 30 (by omega)]
    rfl
  rw [h1]
  have hpart : ∀ k : ℕ,
      ∑ m ∈ Finset.Icc 1 k, ((S m - S (m - 1) : ℤ) : ℝ) * psi (n / m) =
        (∑ m ∈ Finset.Icc 1 k, (S m : ℝ) * (psi (n / m) - psi (n / (m + 1))))
          + (S k : ℝ) * psi (n / (k + 1)) := by
    intro k
    induction k with
    | zero =>
      have h0 : Finset.Icc 1 0 = ∅ := by decide
      rw [h0]; simp [S_zero]
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]
      rw [Nat.add_sub_cancel]
      push_cast
      ring
  have hn := hpart n
  have hzero : psi (n / (n + 1)) = 0 := by
    rw [Nat.div_eq_of_lt (Nat.lt_succ_self n), psi_zero]
  rw [hzero, mul_zero, add_zero] at hn
  exact hn

lemma U_le_psi (n : ℕ) : U n ≤ psi n := by
  rw [U_eq_abel]
  have h1 : ∑ m ∈ Finset.Icc 1 n, (S m : ℝ) * (psi (n / m) - psi (n / (m + 1))) ≤
      ∑ m ∈ Finset.Icc 1 n, (psi (n / m) - psi (n / (m + 1))) := by
    apply Finset.sum_le_sum
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hS : (S m : ℝ) ≤ 1 := by exact_mod_cast S_le_one m
    have hd : 0 ≤ psi (n / m) - psi (n / (m + 1)) :=
      sub_nonneg.mpr (psi_mono (Nat.div_le_div_left (Nat.le_succ m) (by omega)))
    nlinarith
  have htele : ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 k, (psi (n / m) - psi (n / (m + 1))) =
      psi n - psi (n / (k + 1)) := by
    intro k
    induction k with
    | zero =>
      have h0 : Finset.Icc 1 0 = ∅ := by decide
      rw [h0]; simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      ring
  have ht := htele n
  rw [Nat.div_eq_of_lt (Nat.lt_succ_self n), psi_zero, sub_zero] at ht
  linarith

lemma psi_le_U_add (n : ℕ) (hn : 10 ≤ n) :
    psi n ≤ U n + psi (n / 6) - psi (n / 7) + psi (n / 10) := by
  rw [U_eq_abel]
  let sub : Finset ℕ := {1, 2, 3, 4, 5, 7, 8, 9}
  have hsub : sub ⊆ Finset.Icc 1 n := by
    intro m hm
    simp only [sub, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_Icc]; omega
  have hge : ∑ m ∈ sub, (S m : ℝ) * (psi (n / m) - psi (n / (m + 1))) ≤
      ∑ m ∈ Finset.Icc 1 n, (S m : ℝ) * (psi (n / m) - psi (n / (m + 1))) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro m hm _
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hS : (0 : ℝ) ≤ (S m : ℝ) := by exact_mod_cast S_nonneg m
    have hd : 0 ≤ psi (n / m) - psi (n / (m + 1)) :=
      sub_nonneg.mpr (psi_mono (Nat.div_le_div_left (Nat.le_succ m) (by omega)))
    exact mul_nonneg hS hd
  have heval : ∑ m ∈ sub, (S m : ℝ) * (psi (n / m) - psi (n / (m + 1))) =
      (psi n - psi (n / 6)) + (psi (n / 7) - psi (n / 10)) := by
    dsimp only [sub]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    have hS1 : (S 1 : ℝ) = 1 := by norm_num [S]
    have hS2 : (S 2 : ℝ) = 1 := by norm_num [S]
    have hS3 : (S 3 : ℝ) = 1 := by norm_num [S]
    have hS4 : (S 4 : ℝ) = 1 := by norm_num [S]
    have hS5 : (S 5 : ℝ) = 1 := by norm_num [S]
    have hS7 : (S 7 : ℝ) = 1 := by norm_num [S]
    have hS8 : (S 8 : ℝ) = 1 := by norm_num [S]
    have hS9 : (S 9 : ℝ) = 1 := by norm_num [S]
    rw [hS1, hS2, hS3, hS4, hS5, hS7, hS8, hS9, Nat.div_one]
    norm_num
    ring
  linarith

/-! ### 4. Elementary Stirling bounds on T(n) and bounds on U(n) -/

lemma T_lower (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) * Real.log n - n ≤ T n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [T]
    · have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      have hT : T (k + 2) = T (k + 1) + Real.log ((k + 2 : ℕ) : ℝ) := by
        unfold T
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        ring
      rw [hT]
      set a : ℝ := ((k + 1 : ℕ) : ℝ)
      set b : ℝ := ((k + 2 : ℕ) : ℝ)
      have ha : 0 < a := by positivity
      have hb : 0 < b := by positivity
      have hba : b = a + 1 := by simp only [a, b]; push_cast; ring
      have hlog : Real.log (b / a) ≤ b / a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at hlog
      have hmul : a * (Real.log b - Real.log a) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hlog ha.le
        have h2 : a * (b / a - 1) = 1 := by field_simp; linarith
        linarith
      have hbl : b * Real.log b = a * Real.log b + Real.log b := by rw [hba]; ring
      linarith

lemma T_upper (n : ℕ) (hn : 1 ≤ n) : T n ≤ (n : ℝ) * Real.log n - n + Real.log n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [T]
    · have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      have hT : T (k + 2) = T (k + 1) + Real.log ((k + 2 : ℕ) : ℝ) := by
        unfold T
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        ring
      rw [hT]
      set a : ℝ := ((k + 1 : ℕ) : ℝ)
      set b : ℝ := ((k + 2 : ℕ) : ℝ)
      have ha : 0 < a := by positivity
      have hb : 0 < b := by positivity
      have hba : b = a + 1 := by simp only [a, b]; push_cast; ring
      have hlog : Real.log (a / b) ≤ a / b - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at hlog
      have hmul : b * (Real.log a - Real.log b) ≤ -1 := by
        have h1 := mul_le_mul_of_nonneg_left hlog hb.le
        have h2 : b * (a / b - 1) = -1 := by field_simp; linarith
        linarith
      have hal : a * Real.log a = b * Real.log a - Real.log a := by
        have : a = b - 1 := by linarith
        rw [this]; ring
      linarith

private lemma f_sub_le {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) :
    (a * Real.log a - a) - (b * Real.log b - b) ≤ (a - b) * Real.log a := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [Real.log_div ha0.ne' hb0.ne'] at hlog
  have hmul : b * (Real.log a - Real.log b) ≤ a - b := by
    have h1 := mul_le_mul_of_nonneg_left hlog hb0.le
    have h2 : b * (a / b - 1) = a - b := by field_simp
    linarith
  linarith

private lemma f_mono {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) :
    b * Real.log b - b ≤ a * Real.log a - a := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hlog
  have hmul : a * (Real.log b - Real.log a) ≤ b - a := by
    have h1 := mul_le_mul_of_nonneg_left hlog ha0.le
    have h2 : a * (b / a - 1) = b - a := by field_simp
    linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb
  nlinarith

private lemma T_div_lower {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (n : ℝ) / k - Real.log n ≤ T (n / k) := by
  have hm1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlo := T_lower (n / k) hm1
  have hle : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
    exact_mod_cast Nat.div_mul_le_self n k
  have hge : (n : ℝ) / k - 1 ≤ ((n / k : ℕ) : ℝ) := by
    have hlt : n < (n / k + 1) * k := by
      have := Nat.div_add_mod n k
      have := Nat.mod_lt n (by omega : 0 < k)
      nlinarith
    have hlt_r : (n : ℝ) < (((n / k : ℕ) : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add]
    exact le_of_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))).mpr hlt_r)
  have hsub := f_sub_le (a := (n : ℝ) / k) (b := ((n / k : ℕ) : ℝ)) (by exact_mod_cast hm1) hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_le : Real.log ((n : ℝ) / k) ≤ Real.log (n : ℝ) := by
    apply Real.log_le_log (div_pos hn_pos hk_pos)
    exact div_le_self hn_pos.le (by exact_mod_cast hk)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / k) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity : (0 : ℝ) < (k : ℝ))]
    exact_mod_cast hn
  have hdiff : ((n : ℝ) / k - ((n / k : ℕ) : ℝ)) * Real.log ((n : ℝ) / k) ≤ Real.log n := by
    nlinarith
  linarith

private lemma T_div_upper {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    T (n / k) ≤ ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (n : ℝ) / k + Real.log n + 1 := by
  have hm1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm_pos : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / k)
  have hup := T_upper (n / k) hm1
  have hle : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
    exact_mod_cast Nat.div_mul_le_self n k
  have hf := f_mono (a := (n : ℝ) / k) (b := ((n / k : ℕ) : ℝ)) (by exact_mod_cast hm1) hle
  have hlog_le : Real.log ((n / k : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast Nat.div_le_self n k)
  linarith

noncomputable def A_const : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

private lemma f_comb_eq (n : ℕ) (hn : 30 ≤ n) :
    let f (x : ℝ) := x * Real.log x - x
    f n - f (n / 2) - f (n / 3) - f (n / 5) + f (n / 30) = A_const * n := by
  intro f
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have h2 : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 := Real.log_div hn0.ne' (by norm_num)
  have h3 : Real.log ((n : ℝ) / 3) = Real.log n - Real.log 3 := Real.log_div hn0.ne' (by norm_num)
  have h5 : Real.log ((n : ℝ) / 5) = Real.log n - Real.log 5 := Real.log_div hn0.ne' (by norm_num)
  have h30 : Real.log ((n : ℝ) / 30) = Real.log n - (Real.log 2 + Real.log 3 + Real.log 5) := by
    rw [Real.log_div hn0.ne' (by norm_num)]
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  simp only [f, h2, h3, h5, h30, A_const]
  ring

lemma U_lower (n : ℕ) (hn : 30 ≤ n) :
    A_const * n - 4 * Real.log n - 3 ≤ U n := by
  unfold U
  have h1 := T_lower n (by omega)
  have h2 := T_div_upper (n := n) (k := 2) (by omega) (by omega)
  have h3 := T_div_upper (n := n) (k := 3) (by omega) (by omega)
  have h5 := T_div_upper (n := n) (k := 5) (by omega) (by omega)
  have h30 := T_div_lower (n := n) (k := 30) (by omega) hn
  have hcomb := f_comb_eq n hn
  linarith

lemma U_upper (n : ℕ) (hn : 30 ≤ n) :
    U n ≤ A_const * n + 5 * Real.log n + 2 := by
  unfold U
  have h1 := T_upper n (by omega)
  have h2 := T_div_lower (n := n) (k := 2) (by omega) (by omega)
  have h3 := T_div_lower (n := n) (k := 3) (by omega) (by omega)
  have h5 := T_div_lower (n := n) (k := 5) (by omega) (by omega)
  have h30 := T_div_upper (n := n) (k := 30) (by omega) hn
  have hcomb := f_comb_eq n hn
  linarith

/-! ### 5. Rational bounds on A_const and log upper bound -/

lemma A_const_bounds : (92 / 100 : ℝ) < A_const ∧ A_const < (922 / 1000 : ℝ) := by
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl3_lo : (19 / 12 : ℝ) * Real.log 2 < Real.log 3 := by
    have h : ((2 : ℝ) ^ 19) < ((3 : ℝ) ^ 12) := by norm_num
    have hlog := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hl3_hi : Real.log 3 < (46 / 29 : ℝ) * Real.log 2 := by
    have h : ((3 : ℝ) ^ 29) < ((2 : ℝ) ^ 46) := by norm_num
    have hlog := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hl5_lo : (44 / 19 : ℝ) * Real.log 2 < Real.log 5 := by
    have h : ((2 : ℝ) ^ 44) < ((5 : ℝ) ^ 19) := by norm_num
    have hlog := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hl5_hi : Real.log 5 < (72 / 31 : ℝ) * Real.log 2 := by
    have h : ((5 : ℝ) ^ 31) < ((2 : ℝ) ^ 72) := by norm_num
    have hlog := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  unfold A_const
  constructor <;> linarith

lemma log_le_sqrt_sqrt (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ Real.sqrt (Real.sqrt x) / 4 + 8 := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx0)
  have h1 : Real.log (Real.sqrt (Real.sqrt x) / 16) ≤ Real.sqrt (Real.sqrt x) / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hs0.ne' (by norm_num)] at h1
  have hss : Real.log (Real.sqrt (Real.sqrt x)) = Real.log x / 4 := by
    rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx0.le]; ring
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    have : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  rw [hss, h16] at h1
  linarith

/-! ### 6. Induction upper bound: psi n ≤ (27/25) * n + 85 * √n -/

lemma psi_upper (n : ℕ) : psi n ≤ (27 / 25 : ℝ) * n + 85 * Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [psi_zero]
    by_cases hn300 : n < 300
    · have h1 := psi_le_mul_log n (by omega)
      have hlog : Real.log (n : ℝ) ≤ 5.9 := by
        have hlt : ((n : ℝ) ^ 2) ≤ (2 : ℝ) ^ 17 := by
          have : n ^ 2 ≤ 131072 := by nlinarith
          exact_mod_cast this
        have hl : Real.log ((n : ℝ) ^ 2) ≤ Real.log ((2 : ℝ) ^ 17) :=
          Real.log_le_log (by positivity) hlt
        rw [Real.log_pow, Real.log_pow] at hl
        have hl2 := Real.log_two_lt_d9
        push_cast at hl
        linarith
      have hsq : Real.sqrt (n : ℝ) ≤ 17.5 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have : (n : ℝ) ≤ 300 := by exact_mod_cast (by omega : n ≤ 300)
        linarith
      have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
      have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      nlinarith
    · push Not at hn300
      have hstep := psi_le_U_add n (by omega)
      have hU := U_upper n (by omega)
      have h6 := ih (n / 6) (Nat.div_lt_self (by omega) (by omega))
      have h10 := ih (n / 10) (Nat.div_lt_self (by omega) (by omega))
      have h7 : A_const * ((n / 7 : ℕ) : ℝ) - 4 * Real.log ((n / 7 : ℕ) : ℝ) - 3 ≤ psi (n / 7) :=
        (U_lower (n / 7) (by omega)).trans (U_le_psi (n / 7))
      have hA := A_const_bounds
      have h6_le : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 6
      have h10_le : ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) / 10 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 10
      have h7_ge : (n : ℝ) / 7 - 1 ≤ ((n / 7 : ℕ) : ℝ) := by
        have hlt : n < (n / 7 + 1) * 7 := by
          have := Nat.div_add_mod n 7; have := Nat.mod_lt n (by omega : 0 < 7); nlinarith
        have hlt_r : (n : ℝ) < (((n / 7 : ℕ) : ℝ) + 1) * 7 := by exact_mod_cast hlt
        linarith
      have h7_pos : (0 : ℝ) < ((n / 7 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 7)
      have hlog7 : Real.log ((n / 7 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log h7_pos (by exact_mod_cast Nat.div_le_self n 7)
      have hsq6 : Real.sqrt ((n / 6 : ℕ) : ℝ) ≤ (41 / 100 : ℝ) * Real.sqrt n := by
        have h1 : Real.sqrt ((n / 6 : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / 6) := Real.sqrt_le_sqrt h6_le
        have h2 : Real.sqrt ((n : ℝ) / 6) ≤ (41 / 100 : ℝ) * Real.sqrt n := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 41 / 100), ← Real.sqrt_mul (by positivity)]
          apply Real.sqrt_le_sqrt
          nlinarith
        exact h1.trans h2
      have hsq10 : Real.sqrt ((n / 10 : ℕ) : ℝ) ≤ (32 / 100 : ℝ) * Real.sqrt n := by
        have h1 : Real.sqrt ((n / 10 : ℕ) : ℝ) ≤ Real.sqrt ((n : ℝ) / 10) := Real.sqrt_le_sqrt h10_le
        have h2 : Real.sqrt ((n : ℝ) / 10) ≤ (32 / 100 : ℝ) * Real.sqrt n := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32 / 100), ← Real.sqrt_mul (by positivity)]
          apply Real.sqrt_le_sqrt
          nlinarith
        exact h1.trans h2
      have hlog_n : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) - 2 := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n))
        rw [Real.log_sqrt (by positivity)] at h1
        linarith
      have hsq_ge : (17 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : 289 ≤ n := by omega
        exact_mod_cast this
      have hA_lo : (92 / 100 : ℝ) * ((n : ℝ) / 7 - 1) ≤ A_const * ((n / 7 : ℕ) : ℝ) := by
        nlinarith [hA.1, h7_ge]
      have hA_hi : A_const * (n : ℝ) ≤ (922 / 1000 : ℝ) * (n : ℝ) := by
        nlinarith [hA.2]
      linarith

/-! ### 7. Large-m Nagura (m ≥ 26000000) -/

lemma nagura_large (m : ℕ) (hm : 26000000 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ 5 * p < 6 * m := by
  let mp : ℕ := (6 * m - 1) / 5
  have hmp_ge : (6 * (m : ℝ) / 5) - 1 ≤ (mp : ℝ) := by
    have hle : 6 * m - 1 ≤ mp * 5 + 4 := by
      have := Nat.div_add_mod (6 * m - 1) 5
      have := Nat.mod_lt (6 * m - 1) (by omega : 0 < 5)
      omega
    have hle' : 6 * m ≤ mp * 5 + 5 := by omega
    have h1 : (6 * (m : ℝ)) ≤ (mp : ℝ) * 5 + 5 := by exact_mod_cast hle'
    linarith
  have hmp_le : (mp : ℝ) ≤ (6 / 5 : ℝ) * m := by
    have : mp * 5 ≤ 6 * m - 1 := Nat.div_mul_le_self _ 5
    have : (mp : ℝ) * 5 ≤ 6 * (m : ℝ) := by exact_mod_cast (by omega : mp * 5 ≤ 6 * m)
    linarith
  have hmp30 : 30 ≤ mp := by omega
  have hth_lo : A_const * (mp : ℝ) - 4 * Real.log mp - 3 - Real.sqrt mp * Real.log mp ≤ theta mp := by
    have h1 := (U_lower mp hmp30).trans (U_le_psi mp)
    have h2 := psi_sub_theta_le mp (by omega)
    linarith
  have hth_hi : theta m ≤ (27 / 25 : ℝ) * m + 85 * Real.sqrt m :=
    (theta_le_psi m).trans (psi_upper m)
  have hlt : theta m < theta mp := by
    have hA := A_const_bounds
    have hlog_mp := log_le_sqrt_sqrt (mp : ℝ) (by exact_mod_cast (by omega : 1 ≤ mp))
    have hsq_mp : Real.sqrt (mp : ℝ) ≤ (11 / 10 : ℝ) * Real.sqrt m := by
      have h1 : Real.sqrt (mp : ℝ) ≤ Real.sqrt ((6 / 5 : ℝ) * m) := Real.sqrt_le_sqrt hmp_le
      have h2 : Real.sqrt ((6 / 5 : ℝ) * m) ≤ (11 / 10 : ℝ) * Real.sqrt m := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10), ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt; nlinarith
      exact h1.trans h2
    have hss_mp : Real.sqrt (Real.sqrt (mp : ℝ)) ≤ (105 / 100 : ℝ) * Real.sqrt (Real.sqrt m) := by
      have h1 : Real.sqrt (Real.sqrt (mp : ℝ)) ≤ Real.sqrt ((11 / 10 : ℝ) * Real.sqrt m) :=
        Real.sqrt_le_sqrt hsq_mp
      have h2 : Real.sqrt ((11 / 10 : ℝ) * Real.sqrt m) ≤ (105 / 100 : ℝ) * Real.sqrt (Real.sqrt m) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 105 / 100), ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt; nlinarith [Real.sqrt_nonneg (m : ℝ)]
      exact h1.trans h2
    set s := Real.sqrt (Real.sqrt (m : ℝ))
    have hs_ge : (71 : ℝ) ≤ s := by
      have hm_r : ((71 : ℝ) ^ 2) ^ 2 ≤ (m : ℝ) := by
        have : 25411681 ≤ m := by omega
        exact_mod_cast this
      have h1 : (71 : ℝ) ^ 2 ≤ Real.sqrt (m : ℝ) :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr hm_r
      exact (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)).mpr h1
    have hs2 : s ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hs4 : s ^ 4 = (m : ℝ) := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [hs2]
        _ = (m : ℝ) := Real.sq_sqrt (by positivity)
    have hsq_nn : 0 ≤ Real.sqrt (mp : ℝ) := Real.sqrt_nonneg _
    have hlog_ub : Real.log (mp : ℝ) ≤ (105 / 400 : ℝ) * s + 8 := by linarith
    have hprod_ub : Real.sqrt (mp : ℝ) * Real.log (mp : ℝ) ≤
        (11 / 10 : ℝ) * s ^ 2 * ((105 / 400 : ℝ) * s + 8) := by
      have h1 : Real.sqrt (mp : ℝ) * Real.log (mp : ℝ) ≤
          Real.sqrt (mp : ℝ) * ((105 / 400 : ℝ) * s + 8) :=
        mul_le_mul_of_nonneg_left hlog_ub hsq_nn
      have h2 : Real.sqrt (mp : ℝ) * ((105 / 400 : ℝ) * s + 8) ≤
          ((11 / 10 : ℝ) * s ^ 2) * ((105 / 400 : ℝ) * s + 8) := by
        apply mul_le_mul_of_nonneg_right (by linarith [hs2]) (by linarith [hs_ge])
      exact h1.trans h2
    have hpoly : (27 / 25 : ℝ) * s ^ 4 + 85 * s ^ 2 <
        (92 / 100 : ℝ) * ((6 / 5 : ℝ) * s ^ 4 - 1) - 4 * ((105 / 400 : ℝ) * s + 8) - 3 -
          (11 / 10 : ℝ) * s ^ 2 * ((105 / 400 : ℝ) * s + 8) := by
      nlinarith [sq_nonneg (s - 71), mul_nonneg (by linarith : (0 : ℝ) ≤ s - 71) (sq_nonneg s)]
    have hA_lo : (92 / 100 : ℝ) * (mp : ℝ) ≤ A_const * (mp : ℝ) := by
      nlinarith [hA.1]
    linarith
  by_contra hno
  push Not at hno
  have hsub : (Finset.Icc 1 mp).filter Nat.Prime ⊆ (Finset.Icc 1 m).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    by_contra hgt
    push Not at hgt
    have h5p : 5 * p < 6 * m := by
      have : mp * 5 ≤ 6 * m - 1 := Nat.div_mul_le_self _ 5
      omega
    exact absurd h5p (not_lt.mpr (hno p hp.2 hgt))
  have hle : theta mp ≤ theta m := by
    unfold theta
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  linarith

/-! ### 8. Prime ladder for 25 ≤ m < 26000000 -/

private def primeLadder : List ℕ :=
  [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409,
   487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981,
   7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051,
   63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931,
   472711, 567209, 680633, 816743, 980081, 1176089, 1411297, 1693553, 2032253, 2438693,
   2926421, 3511693, 4214009, 5056781, 6068137, 7281751, 8738101, 10485721, 12582853,
   15099419, 18119291, 21743131, 26091727]

private lemma ladder_primes : ∀ p ∈ primeLadder, p.Prime := by
  intro p hp
  simp only [primeLadder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def checkChain (lo : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => decide (lo < p ∧ 5 * p < 6 * lo) && checkChain p ps

private lemma chain_covers :
    ∀ (L : List ℕ) (lo m : ℕ), checkChain lo L = true →
      lo ≤ m → m < L.getLastD lo → ∃ p ∈ L, m < p ∧ 5 * p < 6 * m := by
  intro L
  induction L with
  | nil => intro lo m _ h1 h2; simp at h2; omega
  | cons p ps ih =>
    intro lo m hch hlo hlt
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hmp : m < p
    · exact ⟨p, List.mem_cons_self .., hmp, by omega⟩
    · have hps : ps ≠ [] := by
        intro hnil; subst hnil; simp at hlt; omega
      have hlast : (p :: ps).getLastD lo = ps.getLastD p := by
        cases ps with
        | nil => contradiction
        | cons q qs => simp [List.getLastD]
      rw [hlast] at hlt
      obtain ⟨q, hq, hmq, h5q⟩ := ih p m hch.2 (by omega) hlt
      exact ⟨q, List.mem_cons_of_mem p hq, hmq, h5q⟩

lemma nagura (m : ℕ) (hm : 25 ≤ m) : ∃ p : ℕ, p.Prime ∧ m < p ∧ 5 * p < 6 * m := by
  by_cases hbig : 26000000 ≤ m
  · exact nagura_large m hbig
  · have hch : checkChain 25 primeLadder = true := by decide
    have hlast : primeLadder.getLastD 25 = 26091727 := by decide
    obtain ⟨p, hp_mem, hmp, h5p⟩ := chain_covers primeLadder 25 m hch hm (by omega)
    exact ⟨p, ladder_primes p hp_mem, hmp, h5p⟩

end NaguraMO385398

theorem OMA.solution : OMA.R_mo_385398_R4.H3 := by
  constructor
  · intro n hn
    obtain ⟨q, hq_prime, hq_lo, hq_hi⟩ := NaguraMO385398.nagura (5 * n / 6) (by omega)
    exact ⟨q, hq_prime, by omega, by omega⟩
  · intro n hn
    obtain ⟨p, hp_prime, hp_lo, hp_hi⟩ := NaguraMO385398.nagura (n / 2) (by omega)
    exact ⟨p, hp_prime, by omega, by omega⟩
