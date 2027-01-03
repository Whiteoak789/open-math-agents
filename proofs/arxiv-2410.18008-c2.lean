import OMAStatements.S_arxiv_2410_18008_c2

open OMA.S_arxiv_2410_18008_c2
open MvPolynomial
open scoped Matrix

namespace OMA.P_arxiv_2410_18008_c2

noncomputable section

/-! ## Part 1: Weyl line invariants -/

def kLine (n : ℕ) {s : ℕ} (c : CurveClass s) : ℤ :=
  ((n : ℤ) + 1) * c.1 - ((n : ℤ) - 1) * ∑ i, c.2 i

def qLine (n : ℕ) {s : ℕ} (c : CurveClass s) : ℤ :=
  c.1 ^ 2 - ((n : ℤ) - 1) * ∑ i, (c.2 i) ^ 2

lemma kLine_cremona {s : ℕ} (n : ℕ) (I : Finset (Fin s)) (hI : I.card = n + 1)
    (c : CurveClass s) : kLine n (cremona n I c) = kLine n c := by
  unfold kLine cremona
  dsimp only
  set a : ℤ := c.1 - ∑ i ∈ I, c.2 i
  have hsum : (∑ i : Fin s, if i ∈ I then c.2 i + a else c.2 i) =
      (∑ i : Fin s, c.2 i) + ((n : ℤ) + 1) * a := by
    have h1 : ∀ i : Fin s, (if i ∈ I then c.2 i + a else c.2 i) =
        c.2 i + if i ∈ I then a else 0 := by
      intro i; split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hI]
    push_cast
    ring
  rw [hsum]
  ring

lemma qLine_cremona {s : ℕ} (n : ℕ) (I : Finset (Fin s)) (hI : I.card = n + 1)
    (c : CurveClass s) : qLine n (cremona n I c) = qLine n c := by
  unfold qLine cremona
  dsimp only
  set S : ℤ := ∑ i ∈ I, c.2 i
  set a : ℤ := c.1 - S
  have hsum : (∑ i : Fin s, (if i ∈ I then c.2 i + a else c.2 i) ^ 2) =
      (∑ i : Fin s, (c.2 i) ^ 2) + 2 * a * S + ((n : ℤ) + 1) * a ^ 2 := by
    have h1 : ∀ i : Fin s, (if i ∈ I then c.2 i + a else c.2 i) ^ 2 =
        (c.2 i) ^ 2 + if i ∈ I then 2 * a * c.2 i + a ^ 2 else 0 := by
      intro i; split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hI]
    push_cast
    simp only [S]
    ring
  rw [hsum]
  have ha : S = c.1 - a := by ring
  rw [ha]
  ring

lemma kqLine_of_isWeylLine {n s : ℕ} {c : CurveClass s} (hc : IsWeylLine n s c) :
    (kLine n c = (n : ℤ) + 1 ∧ qLine n c = 1) ∨
      (kLine n c = 2 ∧ qLine n c = 2 - (n : ℤ)) := by
  induction hc with
  | line =>
    left
    simp [kLine, qLine]
  | lineThrough i =>
    right
    simp [kLine, qLine]
    ring_nf
  | step I c hI _ ih =>
    rw [kLine_cremona n I hI c, qLine_cremona n I hI c]
    exact ih

lemma weylLine_bounds {n s : ℕ} (hns : (n = 5 ∧ s = 9) ∨ (n = 3 ∧ s = 8))
    {c : CurveClass s} (hc : IsWeylLine n s c) :
    1 ≤ c.1 ∧ ∑ i, |c.2 i| ≤ 3 * c.1 := by
  set S1 : ℤ := ∑ i : Fin s, c.2 i
  set S2 : ℤ := ∑ i : Fin s, (c.2 i) ^ 2
  have hcs : S1 ^ 2 ≤ (s : ℤ) * S2 := by
    simpa [S1, S2, Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin s))) (f := fun i => c.2 i))
  have hkq := kqLine_of_isWeylLine hc
  have hS2n : 0 ≤ S2 := Finset.sum_nonneg (fun i _ => sq_nonneg (c.2 i))
  have habs_sq : ∑ i : Fin s, |c.2 i| ≤ S2 := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [abs_nonneg (c.2 i), sq_abs (c.2 i)]
  have hS1_abs : |S1| ≤ ∑ i : Fin s, |c.2 i| := Finset.abs_sum_le_sum_abs _ _
  have hS1_le_S2 : |S1| ≤ S2 := hS1_abs.trans habs_sq
  have hd : 1 ≤ c.1 := by
    rcases hns with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hkq with ⟨hk, hq⟩ | ⟨hk, hq⟩
    · simp only [kLine, qLine] at hk hq
      change 6 * c.1 - 4 * S1 = 6 at hk
      change c.1 ^ 2 - 4 * S2 = 1 at hq
      have h2 : 2 * S1 = 3 * (c.1 - 1) := by linarith
      have h3 : (2 * S1) ^ 2 = (3 * (c.1 - 1)) ^ 2 := by rw [h2]
      push_cast at hcs
      nlinarith
    · simp only [kLine, qLine] at hk hq
      change 6 * c.1 - 4 * S1 = 2 at hk
      change c.1 ^ 2 - 4 * S2 = -3 at hq
      have hge : -4 ≤ c.1 := by
        have h2 : 2 * S1 = 3 * c.1 - 1 := by linarith
        have h3 : (2 * S1) ^ 2 = (3 * c.1 - 1) ^ 2 := by rw [h2]
        push_cast at hcs
        nlinarith
      by_contra hlt
      push_neg at hlt
      have hle : c.1 ≤ 0 := by omega
      have h1 : -S2 ≤ S1 ∧ S1 ≤ S2 := abs_le.mp hS1_le_S2
      interval_cases c.1 <;> omega
    · simp only [kLine, qLine] at hk hq
      change 4 * c.1 - 2 * S1 = 4 at hk
      change c.1 ^ 2 - 2 * S2 = 1 at hq
      have h2 : S1 = 2 * (c.1 - 1) := by linarith
      have h3 : S1 ^ 2 = (2 * (c.1 - 1)) ^ 2 := by rw [h2]
      push_cast at hcs
      nlinarith
    · simp only [kLine, qLine] at hk hq
      change 4 * c.1 - 2 * S1 = 2 at hk
      change c.1 ^ 2 - 2 * S2 = -1 at hq
      have hge : 0 ≤ c.1 := by
        have h2 : S1 = 2 * c.1 - 1 := by linarith
        have h3 : S1 ^ 2 = (2 * c.1 - 1) ^ 2 := by rw [h2]
        push_cast at hcs
        nlinarith
      by_contra hlt
      push_neg at hlt
      have hc0 : c.1 = 0 := by omega
      rw [hc0] at hq
      omega
  refine ⟨hd, ?_⟩
  have hS2_bound : S2 ≤ c.1 ^ 2 := by
    rcases hns with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hkq with ⟨_, hq⟩ | ⟨_, hq⟩ <;>
      (simp only [qLine] at hq; push_cast at hq
       change c.1 ^ 2 - _ * S2 = _ at hq; nlinarith)
  have hcs_abs : (∑ i : Fin s, |c.2 i|) ^ 2 ≤ (s : ℤ) * ∑ i : Fin s, |c.2 i| ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin s))) (f := fun i => |c.2 i|))
  have hsq_abs : (∑ i : Fin s, |c.2 i| ^ 2) = S2 := by
    simp [S2, sq_abs]
  rw [hsq_abs] at hcs_abs
  have hs9 : (s : ℤ) ≤ 9 := by
    rcases hns with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hsum_nonneg : 0 ≤ ∑ i : Fin s, |c.2 i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsq_le : (∑ i : Fin s, |c.2 i|) ^ 2 ≤ (3 * c.1) ^ 2 := by
    nlinarith
  nlinarith

/-! ## Part 2: Rational approximation -/

lemma approx_rational {n s : ℕ} (hns : (n = 5 ∧ s = 9) ∨ (n = 3 ∧ s = 8))
    {d : ℝ} {m : Fin s → ℝ}
    (hF : 0 ≤ pairing d m ((n : ℤ) + 1, fun _ => 1))
    (hW : ∀ c : CurveClass s, IsWeylLine n s c → 0 ≤ pairing d m c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N a : ℕ) (b : Fin s → ℤ), 0 < N ∧
      |(a : ℝ) / N - d| < ε ∧ (∀ i, |(b i : ℝ) / N - m i| < ε) ∧
      (∑ i, b i ≤ ((n : ℤ) + 1) * (a : ℤ)) ∧
      (∀ c : CurveClass s, IsWeylLine n s c → ∑ i, b i * c.2 i ≤ (a : ℤ) * c.1) := by
  have hd0 : 0 ≤ d := by
    have hline := hW _ IsWeylLine.line
    simpa [pairing] using hline
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 12)
  set N : ℕ := N₀ + 1
  have hNpos : 0 < N := Nat.succ_pos N₀
  have hNreal : (0 : ℝ) < N := by positivity
  have h1N : 1 / (N : ℝ) < ε / 12 := by simpa [N] using hN₀
  set a : ℕ := Nat.ceil ((N : ℝ) * (d + ε / 2))
  set b : Fin s → ℤ := fun i => Int.floor ((N : ℝ) * m i)
  have ha_ge : d + ε / 2 ≤ (a : ℝ) / N := by
    rw [le_div_iff₀ hNreal, mul_comm]
    exact Nat.le_ceil _
  have ha_lt : (a : ℝ) / N < d + ε / 2 + 1 / N := by
    rw [div_lt_iff₀ hNreal]
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) * (d + ε / 2))
    linarith [mul_one_div_cancel hNreal.ne']
  have ha_diff : |(a : ℝ) / N - d| < ε := by
    rw [abs_lt]
    constructor <;> linarith
  have hb_diff : ∀ i, |(b i : ℝ) / N - m i| < ε / 12 := by
    intro i
    have hfl1 : (b i : ℝ) ≤ (N : ℝ) * m i := Int.floor_le _
    have hfl2 : (N : ℝ) * m i - 1 < (b i : ℝ) := Int.sub_one_lt_floor _
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNreal]
      have h1 : (N : ℝ) * (m i - ε / 12) < (N : ℝ) * m i - 1 := by
        have := mul_lt_mul_of_pos_left h1N hNreal
        rw [mul_one_div_cancel hNreal.ne'] at this
        linarith
      linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNreal]
      nlinarith [mul_pos hε hNreal]
  have hF_int : ∑ i, b i ≤ ((n : ℤ) + 1) * (a : ℤ) := by
    suffices hR : (∑ i : Fin s, (b i : ℝ)) ≤ ((n : ℝ) + 1) * (a : ℝ) by exact_mod_cast hR
    have hpair : 0 ≤ pairing ((a : ℝ) / N) (fun i => (b i : ℝ) / N) ((n : ℤ) + 1, fun _ => 1) := by
      have hsub : pairing ((a : ℝ) / N) (fun i => (b i : ℝ) / N) ((n : ℤ) + 1, fun _ => 1) =
          pairing d m ((n : ℤ) + 1, fun _ => 1) + ((a : ℝ) / N - d) * ((n : ℝ) + 1) -
            ∑ i : Fin s, ((b i : ℝ) / N - m i) := by
        simp only [pairing]
        push_cast
        simp only [Finset.sum_sub_distrib, mul_one]
        ring
      rw [hsub]
      have hsum_le : ∑ i : Fin s, ((b i : ℝ) / N - m i) ≤ ∑ _i : Fin s, (ε / 12) := by
        apply Finset.sum_le_sum
        intro i _
        exact (abs_lt.mp (hb_diff i)).2.le
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
        rcases hns with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
      have hs9 : (s : ℝ) ≤ 9 := by
        rcases hns with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
      nlinarith
    simp only [pairing] at hpair
    push_cast at hpair
    simp only [mul_one, ← Finset.sum_div, div_mul_eq_mul_div, ← sub_div] at hpair
    have hnum : 0 ≤ (a : ℝ) * ((n : ℝ) + 1) - ∑ i : Fin s, (b i : ℝ) := by
      rwa [le_div_iff₀ hNreal, zero_mul] at hpair
    linarith
  have hW_int : ∀ c : CurveClass s, IsWeylLine n s c → ∑ i, b i * c.2 i ≤ (a : ℤ) * c.1 := by
    intro c hc
    suffices hR : (∑ i : Fin s, (b i : ℝ) * (c.2 i : ℝ)) ≤ (a : ℝ) * (c.1 : ℝ) by
      exact_mod_cast hR
    obtain ⟨hc1, hc_sum⟩ := weylLine_bounds hns hc
    have hc1R : (1 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast hc1
    have hcsumR : (∑ i : Fin s, |(c.2 i : ℝ)|) ≤ 3 * (c.1 : ℝ) := by exact_mod_cast hc_sum
    have hpair : 0 ≤ pairing ((a : ℝ) / N) (fun i => (b i : ℝ) / N) c := by
      have hsub : pairing ((a : ℝ) / N) (fun i => (b i : ℝ) / N) c =
          pairing d m c + ((a : ℝ) / N - d) * (c.1 : ℝ) -
            ∑ i : Fin s, ((b i : ℝ) / N - m i) * (c.2 i : ℝ) := by
        simp only [pairing, Finset.sum_sub_distrib, sub_mul]
        ring
      rw [hsub]
      have hsum_le : ∑ i : Fin s, ((b i : ℝ) / N - m i) * (c.2 i : ℝ) ≤
          ∑ i : Fin s, (ε / 12) * |(c.2 i : ℝ)| := by
        apply Finset.sum_le_sum
        intro i _
        calc ((b i : ℝ) / N - m i) * (c.2 i : ℝ)
            ≤ |((b i : ℝ) / N - m i) * (c.2 i : ℝ)| := le_abs_self _
          _ = |(b i : ℝ) / N - m i| * |(c.2 i : ℝ)| := abs_mul _ _
          _ ≤ (ε / 12) * |(c.2 i : ℝ)| := mul_le_mul_of_nonneg_right (hb_diff i).le (abs_nonneg _)
      rw [← Finset.mul_sum] at hsum_le
      have hW_c := hW c hc
      nlinarith
    simp only [pairing] at hpair
    have hpair' : 0 ≤ ((a : ℝ) * (c.1 : ℝ) - ∑ i : Fin s, (b i : ℝ) * (c.2 i : ℝ)) / N := by
      convert hpair using 1
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, sub_div]
    have hnum : 0 ≤ (a : ℝ) * (c.1 : ℝ) - ∑ i : Fin s, (b i : ℝ) * (c.2 i : ℝ) := by
      rwa [le_div_iff₀ hNreal, zero_mul] at hpair'
    linarith
  exact ⟨N, a, b, hNpos, ha_diff, fun i => (hb_diff i).trans (by linarith), hF_int, hW_int⟩

/-! ## Part 3: Vanishing order and basic IsEffective properties -/

def VanishesToOrder {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) (k : ℕ) : Prop :=
  ∀ e : σ →₀ ℕ, (∑ i, e i) < k → coeff e P = 0

lemma vanishesToOrder_zero {σ : Type*} [Fintype σ] (k : ℕ) :
    VanishesToOrder (0 : MvPolynomial σ ℂ) k := by
  intro e _; simp

lemma vanishesToOrder_add {σ : Type*} [Fintype σ] {P Q : MvPolynomial σ ℂ} {k : ℕ}
    (hP : VanishesToOrder P k) (hQ : VanishesToOrder Q k) : VanishesToOrder (P + Q) k := by
  intro e he
  simp [hP e he, hQ e he]

lemma vanishesToOrder_C_mul {σ : Type*} [Fintype σ] (c : ℂ) {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : VanishesToOrder P k) : VanishesToOrder (C c * P) k := by
  intro e he
  rw [coeff_C_mul, hP e he, mul_zero]

lemma vanishesToOrder_sum {σ ι : Type*} [Fintype σ] {s : Finset ι} {f : ι → MvPolynomial σ ℂ}
    {k : ℕ} (hf : ∀ x ∈ s, VanishesToOrder (f x) k) : VanishesToOrder (∑ x ∈ s, f x) k := by
  intro e he
  rw [coeff_sum, Finset.sum_eq_zero]
  intro x hx
  exact hf x hx e he

lemma vanishesToOrder_mono {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (hP : VanishesToOrder P k₂) : VanishesToOrder P k₁ :=
  fun e he => hP e (lt_of_lt_of_le he h)

lemma vanishesToOrder_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P Q : MvPolynomial σ ℂ} {k₁ k₂ : ℕ}
    (hP : VanishesToOrder P k₁) (hQ : VanishesToOrder Q k₂) :
    VanishesToOrder (P * Q) (k₁ + k₂) := by
  intro e he
  rw [coeff_mul, Finset.sum_eq_zero]
  intro uv huv
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
  have hsum : (∑ i, uv.1 i) + (∑ i, uv.2 i) = ∑ i, e i := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext i; simp [← huv]
  by_cases h1 : (∑ i, uv.1 i) < k₁
  · simp [hP uv.1 h1]
  · have h2 : (∑ i, uv.2 i) < k₂ := by omega
    simp [hQ uv.2 h2]

lemma vanishesToOrder_prod {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    (s : Finset ι) (f : ι → MvPolynomial σ ℂ) (k : ι → ℕ)
    (hf : ∀ x ∈ s, VanishesToOrder (f x) (k x)) :
    VanishesToOrder (∏ x ∈ s, f x) (∑ x ∈ s, k x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [VanishesToOrder]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact vanishesToOrder_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma vanishesToOrder_pow {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ ℂ} {k : ℕ} (hP : VanishesToOrder P k) (m : ℕ) :
    VanishesToOrder (P ^ m) (m * k) := by
  induction m with
  | zero => simp [VanishesToOrder]
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact vanishesToOrder_mul ih hP

lemma vanishesToOrder_zero_order {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) :
    VanishesToOrder P 0 := fun _ h => absurd h (Nat.not_lt_zero _)

lemma sum_eq_of_isHomogeneous {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) {e : σ →₀ ℕ} (he : e ∈ P.support) : ∑ i, e i = d := by
  have hd := hP (mem_support_iff.mp he)
  have h2 : Finsupp.degree e = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hd
  rwa [Finsupp.degree_eq_sum] at h2

lemma vanishesToOrder_of_isHomogeneous {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℂ} {d k : ℕ} (hP : P.IsHomogeneous d) (hk : k ≤ d) :
    VanishesToOrder P k := by
  intro e he
  by_contra hne
  have hsum := sum_eq_of_isHomogeneous hP (mem_support_iff.mpr hne)
  omega

lemma vanishesToOrder_aeval {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    {Q : MvPolynomial σ ℂ} {k : ℕ} (hQ : VanishesToOrder Q k)
    {g : σ → MvPolynomial τ ℂ} (hg : ∀ i, VanishesToOrder (g i) 1) :
    VanishesToOrder (aeval g Q) k := by
  rw [← Q.support_sum_monomial_coeff, map_sum]
  apply vanishesToOrder_sum
  intro e he
  rw [mem_support_iff] at he
  have he_ge : k ≤ ∑ i, e i := by
    by_contra hlt
    push_neg at hlt
    exact he (hQ e hlt)
  rw [monomial_eq, map_mul, aeval_C, algebraMap_eq]
  apply vanishesToOrder_C_mul
  rw [map_finsuppProd]
  apply vanishesToOrder_mono he_ge
  have hprod := vanishesToOrder_prod Finset.univ (fun i => g i ^ e i) (fun i => e i) (fun i _ => by
    simpa using vanishesToOrder_pow (hg i) (e i))
  simpa [Finsupp.prod_fintype] using hprod

lemma vanishesToOrder_mul_left_cancel {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U R : MvPolynomial σ ℂ} {k : ℕ} (hU : coeff 0 U ≠ 0)
    (hUR : VanishesToOrder (U * R) k) : VanishesToOrder R k := by
  intro e he
  suffices h : ∀ d : ℕ, d < k → ∀ e' : σ →₀ ℕ, (∑ i, e' i) = d → coeff e' R = 0 from
    h (∑ i, e i) he e rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd e' he'
    have hcoeff : coeff e' (U * R) = 0 := hUR e' (he'.symm ▸ hd)
    rw [coeff_mul] at hcoeff
    have hsplit : ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal e', coeff uv.1 U * coeff uv.2 R =
        coeff 0 U * coeff e' R := by
      refine Finset.sum_eq_single (0, e') ?_ ?_
      · intro uv huv hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        have hsum : (∑ i, uv.1 i) + (∑ i, uv.2 i) = d := by
          rw [← he', ← Finset.sum_add_distrib]
          congr 1; ext i; simp [← huv]
        have hu0 : uv.1 ≠ 0 := by
          intro hu
          rw [hu, zero_add] at huv
          exact hne (Prod.ext hu huv)
        have hu_pos : 0 < ∑ i, uv.1 i := by
          by_contra h0
          have h0' : ∑ i, uv.1 i = 0 := by omega
          apply hu0
          ext i
          have := Finset.sum_eq_zero_iff.mp h0' i (Finset.mem_univ i)
          simpa using this
        have hv_lt : ∑ i, uv.2 i < d := by omega
        rw [ih _ hv_lt (lt_trans hv_lt hd) uv.2 rfl, mul_zero]
      · intro hnot
        exfalso
        apply hnot
        simp [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [hsplit] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left hU

lemma coeff_zero_eq_eval_zero {σ : Type*} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℂ) :
    coeff 0 P = eval 0 P := by
  rw [← P.support_sum_monomial_coeff, map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [coeff_monomial, if_neg hd, eval_monomial]
    obtain ⟨t, ht⟩ := Finsupp.ne_iff.mp hd
    have ht' : d t ≠ 0 := by simpa using ht
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp),
      Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht']), mul_zero]

lemma isEffective_zero {n s : ℕ} (p : Fin s → Fin (n + 1) → ℂ) (b : Fin s → ℤ)
    (hb : ∀ i, b i ≤ 0) : IsEffective p 0 b := by
  refine ⟨1, one_ne_zero, isHomogeneous_one _ _, ?_⟩
  intro i e he
  exfalso
  have := hb i
  omega

lemma isEffective_add {n s : ℕ} {p : Fin s → Fin (n + 1) → ℂ}
    {a₁ a₂ : ℕ} {b₁ b₂ : Fin s → ℤ}
    (h1 : IsEffective p a₁ b₁) (h2 : IsEffective p a₂ b₂) :
    IsEffective p (a₁ + a₂) (fun i => b₁ i + b₂ i) := by
  rcases h1 with ⟨P₁, hP₁0, hP₁deg, hP₁van⟩
  rcases h2 with ⟨P₂, hP₂0, hP₂deg, hP₂van⟩
  refine ⟨P₁ * P₂, mul_ne_zero hP₁0 hP₂0, hP₁deg.mul hP₂deg, ?_⟩
  intro i e he
  dsimp only at he
  rw [map_mul, coeff_mul, Finset.sum_eq_zero]
  intro uv huv
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
  have hsum : (∑ j, uv.1 j) + (∑ j, uv.2 j) = ∑ j, e j := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext j; simp [← huv]
  by_cases hlt1 : ((∑ j, uv.1 j : ℕ) : ℤ) < b₁ i
  · rw [hP₁van i uv.1 hlt1, zero_mul]
  · have hlt2 : ((∑ j, uv.2 j : ℕ) : ℤ) < b₂ i := by omega
    rw [hP₂van i uv.2 hlt2, mul_zero]

lemma isEffective_mono {n s : ℕ} {p : Fin s → Fin (n + 1) → ℂ}
    {a : ℕ} {b b' : Fin s → ℤ} (hle : ∀ i, b' i ≤ b i)
    (h : IsEffective p a b) : IsEffective p a b' := by
  rcases h with ⟨P, hP0, hPdeg, hPvan⟩
  exact ⟨P, hP0, hPdeg, fun i e he => hPvan i e (lt_of_lt_of_le he (hle i))⟩

lemma isEffective_nsmul {n s : ℕ} {p : Fin s → Fin (n + 1) → ℂ}
    {a : ℕ} {b : Fin s → ℤ} (k : ℕ) (h : IsEffective p a b) :
    IsEffective p (k * a) (fun i => (k : ℤ) * b i) := by
  induction k with
  | zero =>
    simpa using isEffective_zero p (fun _ => 0) (fun _ => le_rfl)
  | succ k ih =>
    rw [Nat.succ_mul]
    have hk : ∀ i, ((k + 1 : ℕ) : ℤ) * b i = (k : ℤ) * b i + b i := fun i => by push_cast; ring
    simp_rw [hk]
    exact isEffective_add ih h

/-! ## Part 4: Algebraic independence & Cremona invariance -/

def IsRayEffective (n s : ℕ) (a : ℕ) (b : Fin s → ℤ) : Prop :=
  ∀ p : Fin s → Fin (n + 1) → ℂ,
    AlgebraicIndependent ℚ (fun z : Fin s × Fin (n + 1) => p z.1 z.2) →
    IsEffective p a b

lemma isRayEffective_zero (n s : ℕ) (b : Fin s → ℤ) (hb : ∀ i, b i ≤ 0) :
    IsRayEffective n s 0 b := fun p _ => isEffective_zero p b hb

lemma isRayEffective_add {n s : ℕ} {a₁ a₂ : ℕ} {b₁ b₂ : Fin s → ℤ}
    (h1 : IsRayEffective n s a₁ b₁) (h2 : IsRayEffective n s a₂ b₂) :
    IsRayEffective n s (a₁ + a₂) (fun i => b₁ i + b₂ i) :=
  fun p hp => isEffective_add (h1 p hp) (h2 p hp)

lemma isRayEffective_mono {n s : ℕ} {a : ℕ} {b b' : Fin s → ℤ}
    (hle : ∀ i, b' i ≤ b i) (h : IsRayEffective n s a b) :
    IsRayEffective n s a b' := fun p hp => isEffective_mono hle (h p hp)

lemma isRayEffective_nsmul {n s : ℕ} {a : ℕ} {b : Fin s → ℤ} (k : ℕ)
    (h : IsRayEffective n s a b) : IsRayEffective n s (k * a) (fun i => (k : ℤ) * b i) :=
  fun p hp => isEffective_nsmul k (h p hp)

lemma isRayEffective_perm {n s : ℕ} (σ : Equiv.Perm (Fin s)) {a : ℕ} {b : Fin s → ℤ}
    (h : IsRayEffective n s a (fun i => b (σ i))) : IsRayEffective n s a b := by
  intro p hp
  have hp' : AlgebraicIndependent ℚ (fun z : Fin s × Fin (n + 1) => p (σ z.1) z.2) := by
    let e : Fin s × Fin (n + 1) ≃ Fin s × Fin (n + 1) := Equiv.prodCongr σ (Equiv.refl _)
    exact hp.comp e e.injective
  obtain ⟨P, hP0, hPdeg, hPvan⟩ := h (fun i => p (σ i)) hp'
  refine ⟨P, hP0, hPdeg, ?_⟩
  intro i e he
  have hi := hPvan (σ.symm i) e (by simpa using he)
  simpa using hi

noncomputable def linSubst {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval (fun i => ∑ j : Fin m, C (A i j) * X j)

lemma linSubst_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (P : MvPolynomial (Fin m) ℂ) :
    linSubst B (linSubst A P) = linSubst (A * B) P := by
  have h : (linSubst B).comp (linSubst A) = linSubst (A * B) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, linSubst, aeval_X, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  exact DFunLike.congr_fun h P

lemma linSubst_one {m : ℕ} (P : MvPolynomial (Fin m) ℂ) : linSubst 1 P = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [linSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    simp [linSubst, Matrix.one_apply]

lemma isHomogeneous_linSubst {m d : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous d) :
    (linSubst A P).IsHomogeneous d := by
  have h : (linSubst A P).IsHomogeneous (1 * d) :=
    hP.aeval (n := 1) (fun i => ∑ j : Fin m, C (A i j) * X j) (fun i => by
      apply IsHomogeneous.sum
      intro j _
      exact isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at h

lemma linSubst_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsUnit A.det)
    {P : MvPolynomial (Fin m) ℂ} (hP : P ≠ 0) : linSubst A P ≠ 0 := by
  intro h0
  apply hP
  calc P = linSubst 1 P := (linSubst_one P).symm
    _ = linSubst (A * A⁻¹) P := by rw [Matrix.mul_nonsing_inv A hA]
    _ = linSubst A⁻¹ (linSubst A P) := (linSubst_mul A A⁻¹ P).symm
    _ = 0 := by rw [h0, map_zero]

lemma aeval_shift_linSubst {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (q : Fin m → ℂ)
    (P : MvPolynomial (Fin m) ℂ) :
    aeval (fun j => X j + C (q j)) (linSubst A P) =
      linSubst A (aeval (fun i => X i + C ((A *ᵥ q) i)) P) := by
  let s1 : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ := aeval (fun j => X j + C (q j))
  let s2 : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    aeval (fun i => X i + C ((A *ᵥ q) i))
  have h : s1.comp (linSubst A) = (linSubst A).comp s2 := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [s1, s2, AlgHom.comp_apply, linSubst, aeval_X, map_sum, map_mul, map_add, aeval_C,
      algebraMap_eq, mul_add, Finset.sum_add_distrib, Matrix.mulVec, dotProduct]
  exact DFunLike.congr_fun h P

lemma vanishesToOrder_linSubst {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    {P : MvPolynomial (Fin m) ℂ} (hP : VanishesToOrder P k) :
    VanishesToOrder (linSubst A P) k := by
  apply vanishesToOrder_aeval hP
  intro i e he
  have h1 : (∑ j, e j) = 0 := by omega
  have he0 : e = 0 := by
    ext j
    have := Finset.sum_eq_zero_iff.mp h1 j (Finset.mem_univ j)
    simpa using this
  subst he0
  simp [linSubst, coeff_sum, coeff_C_mul]

lemma isEffective_linSubst {n s : ℕ} {p : Fin s → Fin (n + 1) → ℂ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : IsUnit A.det)
    {a : ℕ} {b : Fin s → ℤ}
    (h : IsEffective (fun i => A *ᵥ p i) a b) :
    IsEffective p a b := by
  rcases h with ⟨P, hP0, hPdeg, hPvan⟩
  refine ⟨linSubst A P, linSubst_ne_zero hA hP0, isHomogeneous_linSubst A hPdeg, ?_⟩
  intro i e he
  rw [aeval_shift_linSubst A (p i) P]
  refine vanishesToOrder_linSubst (k := (b i).toNat) A ?_ e (by omega)
  intro e' he'
  exact hPvan i e' (by omega)

lemma aeval_detX {k : ℕ} {S : Type*} [CommRing S] [Algebra ℚ S] (v : Fin k × Fin k → S) :
    aeval v ((Matrix.of (fun r j : Fin k => (X (j, r) : MvPolynomial (Fin k × Fin k) ℚ))).det) =
      (Matrix.of (fun r j : Fin k => v (j, r))).det := by
  rw [AlgHom.map_det]
  refine congrArg Matrix.det ?_
  ext r j
  simp

lemma det_ne_zero_of_algInd {n s : ℕ} {p : Fin s → Fin (n + 1) → ℂ}
    (hp : AlgebraicIndependent ℚ (fun z : Fin s × Fin (n + 1) => p z.1 z.2))
    {f : Fin (n + 1) → Fin s} (hf : Function.Injective f) :
    (Matrix.of (fun r j : Fin (n + 1) => p (f j) r)).det ≠ 0 := by
  have hind : AlgebraicIndependent ℚ (fun jr : Fin (n + 1) × Fin (n + 1) => p (f jr.1) jr.2) := by
    refine hp.comp (fun jr : Fin (n + 1) × Fin (n + 1) => (f jr.1, jr.2)) ?_
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    exact Prod.ext (hf h1) h2
  intro h0
  have h1 := (algebraicIndependent_iff.mp hind) _
    ((aeval_detX (fun jr : Fin (n + 1) × Fin (n + 1) => p (f jr.1) jr.2)).trans h0)
  have h2 : aeval (fun jr : Fin (n + 1) × Fin (n + 1) => if jr.1 = jr.2 then (1 : ℚ) else 0)
      ((Matrix.of (fun r j : Fin (n + 1) =>
        (X (j, r) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℚ))).det) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ).det := by
    rw [aeval_detX]
    refine congrArg Matrix.det ?_
    ext r j
    by_cases h : j = r
    · subst h; simp
    · simp [Matrix.one_apply, h, Ne.symm h]
  rw [h1, map_zero, Matrix.det_one] at h2
  exact zero_ne_one h2

lemma inv_mulVec_ne_zero_of_algInd {n s : ℕ} {p : Fin s → Fin (n + 1) → ℂ}
    (hp : AlgebraicIndependent ℚ (fun z : Fin s × Fin (n + 1) => p z.1 z.2))
    {I : Finset (Fin s)} (eI : Fin (n + 1) ≃ I) {j : Fin s} (hj : j ∉ I)
    (t : Fin (n + 1)) :
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun r u => p (eI u).1 r)
    (A⁻¹ *ᵥ p j) t ≠ 0 := by
  intro A
  let f : Fin (n + 1) → Fin s := fun u => if u = t then j else (eI u).1
  have hf : Function.Injective f := by
    intro u₁ u₂ hu
    by_cases h1 : u₁ = t <;> by_cases h2 : u₂ = t
    · exact h1.trans h2.symm
    · exfalso; simp [f, h1, h2] at hu; exact hj (hu ▸ (eI u₂).2)
    · exfalso; simp [f, h1, h2] at hu; exact hj (hu.symm ▸ (eI u₁).2)
    · simp only [f, h1, ↓reduceIte, h2] at hu
      exact eI.injective (Subtype.ext hu)
  have hdetA : A.det ≠ 0 := det_ne_zero_of_algInd hp (fun u₁ u₂ h => eI.injective (Subtype.ext h))
  have hdetB : (Matrix.of (fun r u => p (f u) r)).det ≠ 0 := det_ne_zero_of_algInd hp hf
  intro hzero
  have hcr : A.det * (A⁻¹ *ᵥ p j) t = (A.adjugate *ᵥ p j) t := by
    have hmul : A.det • (A⁻¹ *ᵥ p j) = A.adjugate *ᵥ p j := by
      have h1 : A *ᵥ (A⁻¹ *ᵥ p j) = p j := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA),
          Matrix.one_mulVec]
      have h2 : (A.adjugate * A) *ᵥ (A⁻¹ *ᵥ p j) = A.det • (A⁻¹ *ᵥ p j) := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← h2, ← Matrix.mulVec_mulVec, h1]
    have ht := congr_fun hmul t
    simpa using ht
  rw [hzero, mul_zero] at hcr
  have hupdate : (Matrix.of (fun r u => p (f u) r)) = A.updateCol t (p j) := by
    ext r u
    by_cases hu : u = t <;> simp [A, f, hu, Matrix.updateCol_apply]
  rw [hupdate, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec] at hdetB
  exact hdetB hcr.symm

lemma coeff_shift_single_monomial {m : ℕ} (r : Fin m) (u d : Fin m →₀ ℕ) (c : ℂ)
    (hdr : d r = 0) :
    coeff d (aeval (fun t => X t + C (Pi.single r (1 : ℂ) t)) (monomial u c)) =
      if (∀ t ≠ r, u t = d t) then c else 0 := by
  rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, map_finsuppProd,
    Finsupp.prod_fintype _ _ (fun _ => by simp)]
  have hprod : (∏ t : Fin m, aeval (fun j => X j + C (Pi.single r (1 : ℂ) j))
      (X t ^ u t : MvPolynomial (Fin m) ℂ)) =
      (X r + 1) ^ u r * ∏ t ∈ Finset.univ.erase r, (X t : MvPolynomial (Fin m) ℂ) ^ u t := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    simp only [map_pow, aeval_X, Pi.single_eq_same, map_one]
    refine congrArg _ (Finset.prod_congr rfl ?_)
    intro t ht
    rw [Finset.mem_erase] at ht
    simp [ht.1]
  rw [hprod]
  let u₀ : Fin m →₀ ℕ := Finsupp.ofSupportFinite (fun t => if t = r then 0 else u t) (Set.toFinite _)
  have hu₀ : ∀ t, u₀ t = if t = r then 0 else u t := fun _ => rfl
  have hprod2 : (∏ t ∈ Finset.univ.erase r, (X t : MvPolynomial (Fin m) ℂ) ^ u t) = monomial u₀ 1 := by
    rw [monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => by simp),
      ← Finset.mul_prod_erase _ (fun t => (X t : MvPolynomial (Fin m) ℂ) ^ u₀ t) (Finset.mem_univ r)]
    simp only [hu₀, ↓reduceIte, pow_zero, one_mul]
    apply Finset.prod_congr rfl
    intro t ht
    rw [Finset.mem_erase] at ht
    simp [ht.1]
  rw [hprod2, add_pow, Finset.sum_mul]
  simp only [one_pow, mul_one, coeff_sum]
  have hterm : ∀ k ∈ Finset.range (u r + 1),
      coeff d ((X r ^ k * ((Nat.choose (u r) k : ℕ) : MvPolynomial (Fin m) ℂ)) *
        monomial u₀ (1 : ℂ)) =
        if k = 0 ∧ (∀ t ≠ r, u t = d t) then 1 else 0 := by
    intro k _
    have hpow : (X r ^ k * ((Nat.choose (u r) k : ℕ) : MvPolynomial (Fin m) ℂ)) *
        monomial u₀ (1 : ℂ) =
        monomial (Finsupp.single r k + u₀) (Nat.choose (u r) k : ℂ) := by
      have hc : ((Nat.choose (u r) k : ℕ) : MvPolynomial (Fin m) ℂ) =
          C (Nat.choose (u r) k : ℂ) := (map_natCast C _).symm
      rw [hc, X_pow_eq_monomial, mul_comm (monomial _ _) (C _), C_mul_monomial, mul_one,
        monomial_mul, mul_one]
    rw [hpow, coeff_monomial]
    by_cases heq : Finsupp.single r k + u₀ = d
    · have hk0 : k = 0 := by
        have := DFunLike.congr_fun heq r
        simpa [hu₀, hdr] using this
      have hut : ∀ t ≠ r, u t = d t := by
        intro t ht
        have := DFunLike.congr_fun heq t
        simpa [hu₀, ht, Finsupp.single_apply, Ne.symm ht] using this
      rw [if_pos heq, if_pos ⟨hk0, hut⟩, hk0]
      simp
    · have hnot : ¬ (k = 0 ∧ ∀ t ≠ r, u t = d t) := by
        rintro ⟨rfl, hut⟩
        apply heq
        ext t
        by_cases ht : t = r
        · subst ht; simp [hu₀, hdr]
        · simp [hu₀, ht, hut t ht]
      rw [if_neg heq, if_neg hnot]
  rw [Finset.sum_congr rfl hterm]
  by_cases h : ∀ t ≠ r, u t = d t
  · rw [if_pos h, Finset.sum_eq_single 0]
    · rw [if_pos ⟨rfl, h⟩, mul_one]
    · intro k _ hk0
      exact if_neg (fun hh => hk0 hh.1)
    · intro h0; exfalso; apply h0; simp
  · rw [if_neg h, Finset.sum_eq_zero (fun k _ => if_neg (fun hh => h hh.2)), mul_zero]

lemma coeff_shift_single_eq {m a' : ℕ} (r : Fin m) {P : MvPolynomial (Fin m) ℂ}
    (hPdeg : P.IsHomogeneous a') (d : Fin m →₀ ℕ) (hd_deg : ∑ t, d t = a') :
    let d₀ : Fin m →₀ ℕ := Finsupp.ofSupportFinite (fun t => if t = r then 0 else d t) (Set.toFinite _)
    coeff d₀ (aeval (fun t => X t + C (Pi.single r (1 : ℂ) t)) P) = coeff d P := by
  intro d₀
  have hd₀r : d₀ r = 0 := by simp [d₀, Finsupp.ofSupportFinite_coe]
  conv_lhs => rw [← P.support_sum_monomial_coeff, map_sum, coeff_sum]
  simp_rw [coeff_shift_single_monomial r _ d₀ _ hd₀r]
  rw [Finset.sum_congr rfl (fun u hu => by
    have hu_deg : ∑ t, u t = a' := sum_eq_of_isHomogeneous hPdeg hu
    have hiff : (∀ t ≠ r, u t = d₀ t) ↔ u = d := by
      constructor
      · intro hut
        have hut' : ∀ t ≠ r, u t = d t := fun t ht => by simpa [d₀, ht, Finsupp.ofSupportFinite_coe] using hut t ht
        ext t
        by_cases ht : t = r
        · subst ht
          have h1 : (∑ t' ∈ Finset.univ.erase t, u t') + u t = a' := by
            rw [Finset.sum_erase_add _ _ (Finset.mem_univ t)]; exact hu_deg
          have h2 : (∑ t' ∈ Finset.univ.erase t, d t') + d t = a' := by
            rw [Finset.sum_erase_add _ _ (Finset.mem_univ t)]; exact hd_deg
          have h3 : ∑ t' ∈ Finset.univ.erase t, u t' = ∑ t' ∈ Finset.univ.erase t, d t' :=
            Finset.sum_congr rfl (fun t' ht' => hut' t' (Finset.ne_of_mem_erase ht'))
          omega
        · exact hut' t ht
      · rintro rfl t ht; simp [d₀, ht, Finsupp.ofSupportFinite_coe]
    rw [if_congr hiff rfl rfl])]
  by_cases hd_mem : d ∈ P.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro u _ hud; simp [hud]
    · intro hnot; exfalso; exact hnot hd_mem
  · rw [Finset.sum_eq_zero]
    · exact (notMem_support_iff.mp hd_mem).symm
    · intro u hu; simp [show u ≠ d from fun h => hd_mem (h ▸ hu)]

set_option maxHeartbeats 2000000 in
lemma isEffective_cremona_std {n s : ℕ} (hn : 2 ≤ n) (p q : Fin s → Fin (n + 1) → ℂ)
    (I : Finset (Fin s)) (hI : I.card = n + 1) (eI : Fin (n + 1) ≃ I)
    (hpI : ∀ r, p (eI r).1 = Pi.single r 1)
    (hqI : ∀ r, q (eI r).1 = Pi.single r 1)
    (hpq_out : ∀ j ∉ I, (∀ t, p j t ≠ 0) ∧
      q j = fun r => ∏ t ∈ Finset.univ.erase r, p j t)
    (a' : ℕ) (b' : Fin s → ℤ)
    (ha_nonneg : 0 ≤ ((n : ℤ) * a' - ∑ i ∈ I, b' i))
    (hq : IsEffective q a' b') :
    IsEffective p ((n : ℤ) * a' - ∑ i ∈ I, b' i).toNat
      (fun i => if i ∈ I then b' i + (((n : ℤ) - 1) * a' - ∑ k ∈ I, b' k) else b' i) := by
  rcases hq with ⟨P', hP'0, hP'deg, hP'van⟩
  have hP'_exp : ∀ e ∈ P'.support, ∀ r : Fin (n + 1),
      b' (eI r).1 ≤ (∑ t ∈ Finset.univ.erase r, e t : ℕ) := by
    intro e he r
    have he_deg : ∑ t, e t = a' := sum_eq_of_isHomogeneous hP'deg he
    by_contra hlt
    push_neg at hlt
    let e₀ : Fin (n + 1) →₀ ℕ :=
      Finsupp.ofSupportFinite (fun t => if t = r then 0 else e t) (Set.toFinite _)
    have he₀_sum : ((∑ t, e₀ t : ℕ) : ℤ) < b' (eI r).1 := by
      have hs : ∑ t, e₀ t = ∑ t ∈ Finset.univ.erase r, e t := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        simp only [e₀, Finsupp.ofSupportFinite_coe, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl
        intro t ht; simp [(Finset.mem_erase.mp ht).1]
      omega
    have h0 := hP'van (eI r).1 e₀ he₀_sum
    rw [hqI r] at h0
    have heq : coeff e₀ (aeval (fun t => X t + C (Pi.single r (1 : ℂ) t)) P') = coeff e P' :=
      coeff_shift_single_eq r hP'deg e he_deg
    rw [h0] at heq
    exact (mem_support_iff.mp he) heq.symm
  let cremExp : (Fin (n + 1) →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := fun e =>
    Finsupp.ofSupportFinite (fun r => ((∑ t ∈ Finset.univ.erase r, e t : ℤ) - b' (eI r).1).toNat)
      (Set.toFinite _)
  have hcremExp_apply : ∀ e ∈ P'.support, ∀ r,
      (cremExp e r : ℤ) = (∑ t ∈ Finset.univ.erase r, e t : ℤ) - b' (eI r).1 := by
    intro e he r
    have hle := hP'_exp e he r
    simp only [cremExp, Finsupp.ofSupportFinite_coe]
    push_cast at hle
    omega
  have hcremExp_inj : Set.InjOn cremExp P'.support := by
    intro e₁ he₁ e₂ he₂ heq
    have hsum_er : ∀ r, ∑ t ∈ Finset.univ.erase r, e₁ t = ∑ t ∈ Finset.univ.erase r, e₂ t := by
      intro r
      have h1 := hcremExp_apply e₁ he₁ r
      have h2 := hcremExp_apply e₂ he₂ r
      have h3 : (cremExp e₁ r : ℤ) = cremExp e₂ r := congrArg (fun f : Fin (n + 1) →₀ ℕ => (f r : ℤ)) heq
      have h4 : (∑ t ∈ Finset.univ.erase r, (e₁ t : ℤ)) = ∑ t ∈ Finset.univ.erase r, (e₂ t : ℤ) := by
        linarith
      exact_mod_cast h4
    have htot : ∑ t, e₁ t = ∑ t, e₂ t := by
      have h1 : ∑ r : Fin (n + 1), ∑ t ∈ Finset.univ.erase r, e₁ t =
          ∑ r : Fin (n + 1), ∑ t ∈ Finset.univ.erase r, e₂ t :=
        Finset.sum_congr rfl (fun r _ => hsum_er r)
      have hsum_eq : ∀ f : Fin (n + 1) → ℕ,
          ∑ r : Fin (n + 1), ∑ t ∈ Finset.univ.erase r, f t = n * ∑ t, f t := by
        intro f
        have ha : ∀ r, (∑ t ∈ Finset.univ.erase r, f t) + f r = ∑ t, f t :=
          fun r => Finset.sum_erase_add _ _ (Finset.mem_univ r)
        have hadd : (∑ r : Fin (n + 1), ∑ t ∈ Finset.univ.erase r, f t) + ∑ r, f r =
            (n + 1) * ∑ t, f t := by
          rw [← Finset.sum_add_distrib]
          simp_rw [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [add_mul, one_mul] at hadd
        omega
      rw [hsum_eq, hsum_eq] at h1
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    ext r
    have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1))) e₁ (Finset.mem_univ r)
    have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1))) e₂ (Finset.mem_univ r)
    have := hsum_er r
    omega
  let a : ℕ := ((n : ℤ) * a' - ∑ i ∈ I, b' i).toNat
  let R : MvPolynomial (Fin (n + 1)) ℂ :=
    ∑ e ∈ P'.support, monomial (cremExp e) (coeff e P')
  have hsum_bI : ∑ r : Fin (n + 1), b' (eI r).1 = ∑ i ∈ I, b' i := by
    rw [← Finset.sum_coe_sort I]
    exact Fintype.sum_equiv eI _ _ (fun _ => rfl)
  have hR0 : R ≠ 0 := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP'0
    intro h0
    have hc : coeff (cremExp e) R = 0 := by rw [h0, coeff_zero]
    change coeff (cremExp e) (∑ e ∈ P'.support, monomial (cremExp e) (coeff e P')) = 0 at hc
    rw [coeff_sum] at hc
    rw [Finset.sum_eq_single e] at hc
    · rw [coeff_monomial, if_pos rfl] at hc
      exact (mem_support_iff.mp he) hc
    · intro u hu hue
      rw [coeff_monomial, if_neg (fun h => hue (hcremExp_inj hu he h))]
    · intro hnot; exfalso; exact hnot he
  have hRdeg : R.IsHomogeneous a := by
    apply IsHomogeneous.sum
    intro e he
    apply isHomogeneous_monomial
    have he_deg : ∑ t, e t = a' := sum_eq_of_isHomogeneous hP'deg he
    have hdeg_z : (∑ r : Fin (n + 1), (cremExp e r : ℤ)) = (n : ℤ) * a' - ∑ i ∈ I, b' i := by
      simp_rw [hcremExp_apply e he]
      have her : ∀ r, (∑ t ∈ Finset.univ.erase r, e t : ℤ) = (a' : ℤ) - e r := by
        intro r
        have := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1))) e (Finset.mem_univ r)
        rw [he_deg] at this
        have h' : (∑ t ∈ Finset.univ.erase r, (e t : ℤ)) + e r = a' := by exact_mod_cast this
        linarith
      simp_rw [her, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsum_bI]
      have hsum_e : ∑ r : Fin (n + 1), (e r : ℤ) = a' := by exact_mod_cast he_deg
      rw [hsum_e]
      push_cast
      ring
    have haz : (a : ℤ) = (n : ℤ) * a' - ∑ i ∈ I, b' i := Int.toNat_of_nonneg ha_nonneg
    rw [Finsupp.degree_eq_sum]
    exact_mod_cast hdeg_z.trans haz.symm
  refine ⟨R, hR0, hRdeg, ?_⟩
  intro i e he
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte] at he
    set r : Fin (n + 1) := eI.symm ⟨i, hi⟩
    have hir : (eI r).1 = i := by simp [r]
    rw [← hir, hpI r]
    suffices hvan : VanishesToOrder (aeval (fun t => X t + C (Pi.single r (1 : ℂ) t)) R)
        (b' i + (((n : ℤ) - 1) * a' - ∑ k ∈ I, b' k)).toNat by
      apply hvan e
      omega
    rw [map_sum]
    apply vanishesToOrder_sum
    intro u hu
    rw [monomial_eq, map_mul, aeval_C, algebraMap_eq]
    apply vanishesToOrder_C_mul
    rw [map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp)]
    have hprod : (∏ t : Fin (n + 1), aeval (fun j => X j + C (Pi.single r (1 : ℂ) j))
        (X t ^ cremExp u t : MvPolynomial (Fin (n + 1)) ℂ)) =
        (X r + 1) ^ (cremExp u r) *
          ∏ t ∈ Finset.univ.erase r, (X t : MvPolynomial (Fin (n + 1)) ℂ) ^ cremExp u t := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      simp only [map_pow, aeval_X, Pi.single_eq_same, map_one]
      refine congrArg _ (Finset.prod_congr rfl ?_)
      intro t ht
      simp [(Finset.mem_erase.mp ht).1]
    rw [hprod]
    have hvan_prod : VanishesToOrder (∏ t ∈ Finset.univ.erase r,
        (X t : MvPolynomial (Fin (n + 1)) ℂ) ^ cremExp u t)
        (∑ t ∈ Finset.univ.erase r, cremExp u t) := by
      apply vanishesToOrder_prod
      intro t _
      have hX : VanishesToOrder (X t : MvPolynomial (Fin (n + 1)) ℂ) 1 := by
        intro e' he'
        have h0 : ∑ j, e' j = 0 := by omega
        have h1 : e' = 0 := by
          ext j
          exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
        subst h1
        simp
      simpa using vanishesToOrder_pow hX (cremExp u t)
    have hord_ge : (b' i + (((n : ℤ) - 1) * a' - ∑ k ∈ I, b' k)).toNat ≤
        ∑ t ∈ Finset.univ.erase r, cremExp u t := by
      have hu_deg : ∑ t, u t = a' := sum_eq_of_isHomogeneous hP'deg hu
      have htot_R : ∑ t, (cremExp u t : ℤ) = (n : ℤ) * a' - ∑ k ∈ I, b' k := by
        simp_rw [hcremExp_apply u hu]
        have her : ∀ t, (∑ j ∈ Finset.univ.erase t, u j : ℤ) = (a' : ℤ) - u t := by
          intro t
          have := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1))) u (Finset.mem_univ t)
          rw [hu_deg] at this
          have h' : (∑ j ∈ Finset.univ.erase t, (u j : ℤ)) + u t = a' := by exact_mod_cast this
          linarith
        simp_rw [her, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hsum_bI]
        have : ∑ t : Fin (n + 1), (u t : ℤ) = a' := by exact_mod_cast hu_deg
        rw [this]
        push_cast; ring
      have h1 : (∑ t ∈ Finset.univ.erase r, (cremExp u t : ℤ)) =
          ((n : ℤ) * a' - ∑ k ∈ I, b' k) - (cremExp u r : ℤ) := by
        have := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1)))
          (fun t => (cremExp u t : ℤ)) (Finset.mem_univ r)
        rw [htot_R] at this
        linarith
      have h2 := hcremExp_apply u hu r
      have h3 : (∑ t ∈ Finset.univ.erase r, (u t : ℤ)) = (a' : ℤ) - u r := by
        have := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1)))
          (fun t => (u t : ℤ)) (Finset.mem_univ r)
        have h' : ∑ t : Fin (n + 1), (u t : ℤ) = a' := by exact_mod_cast hu_deg
        rw [h'] at this
        linarith
      rw [hir] at h2
      have hlin : (∑ t ∈ Finset.univ.erase r, (cremExp u t : ℤ)) =
          b' i + (((n : ℤ) - 1) * a' - ∑ k ∈ I, b' k) + u r := by
        rw [h1, h2, h3]
        ring
      have hc : ((∑ t ∈ Finset.univ.erase r, cremExp u t : ℕ) : ℤ) =
          ∑ t ∈ Finset.univ.erase r, (cremExp u t : ℤ) := Nat.cast_sum _ _
      rw [Int.toNat_le, hc, hlin]
      have : (0 : ℤ) ≤ u r := Int.natCast_nonneg _
      linarith
    have hfin := vanishesToOrder_mul
      (vanishesToOrder_zero_order ((X r + 1 : MvPolynomial (Fin (n + 1)) ℂ) ^ (cremExp u r))) hvan_prod
    rw [zero_add] at hfin
    exact vanishesToOrder_mono hord_ge hfin
  · simp only [hi, ↓reduceIte] at he
    obtain ⟨hpj, hqj⟩ := hpq_out i hi
    let u₀ : Fin (n + 1) → ℕ := fun r => (b' (eI r).1).toNat
    let v₀ : Fin (n + 1) → ℕ := fun r => (-b' (eI r).1).toNat
    let Q : MvPolynomial (Fin (n + 1)) ℂ := aeval (fun r => ∏ t ∈ Finset.univ.erase r, X t) P'
    have hVQ_UR : (∏ r : Fin (n + 1), X r ^ v₀ r) * Q = (∏ r : Fin (n + 1), X r ^ u₀ r) * R := by
      have hQ_sum : Q = ∑ d ∈ P'.support,
          monomial (Finsupp.ofSupportFinite (fun r => ∑ t ∈ Finset.univ.erase r, d t)
            (Set.toFinite _)) (coeff d P') := by
        simp only [Q]
        conv_lhs => rw [← P'.support_sum_monomial_coeff, map_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, map_finsuppProd,
          Finsupp.prod_fintype _ _ (fun _ => by simp)]
        simp only [map_pow, aeval_X]
        have hprod_d : (∏ x : Fin (n + 1),
            (∏ t ∈ Finset.univ.erase x, (X t : MvPolynomial (Fin (n + 1)) ℂ)) ^ d x) =
            monomial (Finsupp.ofSupportFinite (fun r => ∑ t ∈ Finset.univ.erase r, d t)
              (Set.toFinite _)) (1 : ℂ) := by
          have h1 : ∀ x : Fin (n + 1), (∏ t ∈ Finset.univ.erase x, (X t : MvPolynomial (Fin (n + 1)) ℂ)) ^ d x =
              ∏ t : Fin (n + 1), X t ^ (if t = x then 0 else d x) := by
            intro x
            rw [← Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
            simp only [↓reduceIte, pow_zero, one_mul]
            apply Finset.prod_congr rfl
            intro t ht
            simp [(Finset.mem_erase.mp ht).1]
          simp_rw [h1]
          rw [Finset.prod_comm]
          simp_rw [Finset.prod_pow_eq_pow_sum]
          rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp)]
          apply Finset.prod_congr rfl
          intro r _
          congr 1
          simp only [Finsupp.ofSupportFinite_coe]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          simp only [↓reduceIte, zero_add]
          apply Finset.sum_congr rfl
          intro t ht
          simp [Ne.symm (Finset.mem_erase.mp ht).1]
        rw [hprod_d, C_mul_monomial, mul_one]
      rw [hQ_sum, Finset.mul_sum]
      simp only [R, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hXprod : ∀ (f : Fin (n + 1) → ℕ) (g : Fin (n + 1) →₀ ℕ) (c : ℂ),
          (∏ r : Fin (n + 1), X r ^ f r) * monomial g c =
            monomial (Finsupp.ofSupportFinite f (Set.toFinite _) + g) c := by
        intro f g c
        have h1 : (∏ r : Fin (n + 1), (X r : MvPolynomial (Fin (n + 1)) ℂ) ^ f r) =
            monomial (Finsupp.ofSupportFinite f (Set.toFinite _)) 1 := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp)]
          exact Finset.prod_congr rfl (fun _ _ => rfl)
        rw [h1, monomial_mul, one_mul]
      rw [hXprod, hXprod]
      refine congrArg (fun m => monomial m (coeff d P')) ?_
      ext r
      have h1 := hcremExp_apply d hd r
      have h2 : ((∑ t ∈ Finset.univ.erase r, d t : ℕ) : ℤ) =
          ∑ t ∈ Finset.univ.erase r, (d t : ℤ) := Nat.cast_sum _ _
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.ofSupportFinite_coe, u₀, v₀]
      omega
    have haev := congr_arg (aeval (fun t => (X t + C (p i t) : MvPolynomial (Fin (n + 1)) ℂ)) :
      MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) hVQ_UR
    simp only [map_mul, map_prod, map_pow, aeval_X] at haev
    set U : MvPolynomial (Fin (n + 1)) ℂ := ∏ r : Fin (n + 1), (X r + C (p i r)) ^ u₀ r
    set V : MvPolynomial (Fin (n + 1)) ℂ := ∏ r : Fin (n + 1), (X r + C (p i r)) ^ v₀ r
    have hU0 : coeff 0 U ≠ 0 := by
      have hU_ev : coeff 0 U = ∏ r : Fin (n + 1), (p i r) ^ u₀ r := by
        rw [coeff_zero_eq_eval_zero]
        simp [U, map_prod, map_pow]
      rw [hU_ev]
      exact Finset.prod_ne_zero_iff.mpr (fun r _ => pow_ne_zero _ (hpj r))
    have hQ_van : VanishesToOrder (aeval (fun t => X t + C (p i t)) Q) (b' i).toNat := by
      have hQ_comp : aeval (fun t => X t + C (p i t)) Q =
          aeval (fun r => (∏ t ∈ Finset.univ.erase r, (X t + C (p i t))) - C (q i r))
            (aeval (fun r => X r + C (q i r)) P') := by
        simp only [Q]
        rw [comp_aeval_apply, comp_aeval_apply]
        refine congrArg (fun f => aeval f P') (funext fun r => ?_)
        simp [map_prod, aeval_X]
      rw [hQ_comp]
      apply vanishesToOrder_aeval
      · intro e' he'
        exact hP'van i e' (by omega)
      · intro r e' he'
        have he'0 : e' = 0 := by
          have h1 : ∑ t, e' t = 0 := by omega
          ext t
          have := Finset.sum_eq_zero_iff.mp h1 t (Finset.mem_univ t)
          simpa using this
        subst he'0
        rw [coeff_zero_eq_eval_zero, map_sub, map_prod]
        simp [hqj, sub_self]
    have hVQ_van : VanishesToOrder (V * aeval (fun t => X t + C (p i t)) Q) (b' i).toNat := by
      simpa using vanishesToOrder_mul (vanishesToOrder_zero_order V) hQ_van
    rw [haev] at hVQ_van
    have hR_van := vanishesToOrder_mul_left_cancel hU0 hVQ_van
    exact hR_van e (by omega)

lemma algInd_matrix_mulVec {ι m : ℕ} {K : Type*} [Field K] [Algebra K ℂ]
    {y : Fin ι → Fin m → ℂ} (hy : AlgebraicIndependent K (fun z : Fin ι × Fin m => y z.1 z.2))
    {M : Matrix (Fin m) (Fin m) K} (hM : IsUnit M.det) :
    AlgebraicIndependent K (fun z : Fin ι × Fin m => (M.map (algebraMap K ℂ) *ᵥ y z.1) z.2) := by
  rw [algebraicIndependent_iff_injective_aeval]
  let φ : MvPolynomial (Fin ι × Fin m) K →ₐ[K] MvPolynomial (Fin ι × Fin m) K :=
    aeval (fun z => ∑ j : Fin m, C (M z.2 j) * X (z.1, j))
  let ψ : MvPolynomial (Fin ι × Fin m) K →ₐ[K] MvPolynomial (Fin ι × Fin m) K :=
    aeval (fun z => ∑ j : Fin m, C (M⁻¹ z.2 j) * X (z.1, j))
  have hMM : ∀ r k, (∑ x : Fin m, M r x * M⁻¹ x k) = if r = k then 1 else 0 := by
    intro r k
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
    have := congr_fun (congr_fun hmul r) k
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have hψφ' : ψ.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, r⟩
    simp only [φ, ψ, AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, algebraMap_eq,
      Finset.mul_sum, AlgHom.id_apply]
    rw [Finset.sum_comm]
    have hk : ∀ k : Fin m, (∑ j : Fin m, C (M r j) * (C (M⁻¹ j k) * X (i, k))) =
        (C (if r = k then (1 : K) else 0) * X (i, k) : MvPolynomial (Fin ι × Fin m) K) := by
      intro k
      rw [← hMM r k, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, mul_assoc]
    rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_eq_single r]
    · simp
    · intro k _ hkr
      simp [Ne.symm hkr]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hψφ : ∀ P, ψ (φ P) = P := fun P => DFunLike.congr_fun hψφ' P
  have hφ_inj : Function.Injective φ := fun a b h => by
    have := congr_arg ψ h
    rwa [hψφ, hψφ] at this
  have hcomp : aeval (fun z : Fin ι × Fin m => (M.map (algebraMap K ℂ) *ᵥ y z.1) z.2) =
      (aeval (fun z : Fin ι × Fin m => y z.1 z.2)).comp φ := by
    ext ⟨i, r⟩
    simp [φ, Matrix.mulVec, dotProduct, map_sum]
  rw [hcomp]
  exact (algebraicIndependent_iff_injective_aeval.mp hy).comp hφ_inj

lemma algInd_cremona_monom {ι n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] [Algebra K ℂ]
    {q : Fin ι → Fin (n + 1) → ℂ}
    (hq : AlgebraicIndependent K (fun z : Fin ι × Fin (n + 1) => q z.1 z.2)) :
    AlgebraicIndependent K
      (fun z : Fin ι × Fin (n + 1) => ∏ t ∈ Finset.univ.erase z.2, q z.1 t) := by
  rw [algebraicIndependent_iff_injective_aeval]
  let expMap : (Fin ι × Fin (n + 1) →₀ ℕ) → (Fin ι × Fin (n + 1) →₀ ℕ) := fun e =>
    Finsupp.ofSupportFinite (fun z => ∑ r ∈ Finset.univ.erase z.2, e (z.1, r)) (Set.toFinite _)
  have hexpMap_inj : Function.Injective expMap := by
    intro e₁ e₂ heq
    have hsum_er : ∀ i t, ∑ r ∈ Finset.univ.erase t, e₁ (i, r) =
        ∑ r ∈ Finset.univ.erase t, e₂ (i, r) := by
      intro i t
      have := congr_fun (congr_arg DFunLike.coe heq) (i, t)
      simpa [expMap, Finsupp.ofSupportFinite_coe] using this
    have htot : ∀ i, ∑ r : Fin (n + 1), e₁ (i, r) = ∑ r : Fin (n + 1), e₂ (i, r) := by
      intro i
      have h1 : ∑ t : Fin (n + 1), ∑ r ∈ Finset.univ.erase t, e₁ (i, r) =
          ∑ t : Fin (n + 1), ∑ r ∈ Finset.univ.erase t, e₂ (i, r) :=
        Finset.sum_congr rfl (fun t _ => hsum_er i t)
      have hsum_eq : ∀ f : Fin (n + 1) → ℕ,
          ∑ t : Fin (n + 1), ∑ r ∈ Finset.univ.erase t, f r = n * ∑ r, f r := by
        intro f
        have ha : ∀ t, (∑ r ∈ Finset.univ.erase t, f r) + f t = ∑ r, f r :=
          fun t => Finset.sum_erase_add _ _ (Finset.mem_univ t)
        have hadd : (∑ t : Fin (n + 1), ∑ r ∈ Finset.univ.erase t, f r) + ∑ t, f t =
            (n + 1) * ∑ r, f r := by
          rw [← Finset.sum_add_distrib]
          simp_rw [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [add_mul, one_mul] at hadd
        omega
      rw [hsum_eq, hsum_eq] at h1
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    ext ⟨i, t⟩
    have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1))) (fun r => e₁ (i, r)) (Finset.mem_univ t)
    have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1))) (fun r => e₂ (i, r)) (Finset.mem_univ t)
    have := hsum_er i t
    have := htot i
    omega
  let φ : MvPolynomial (Fin ι × Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin ι × Fin (n + 1)) K :=
    aeval (fun z => ∏ t ∈ Finset.univ.erase z.2, X (z.1, t))
  have hφ_mon : ∀ e c, φ (monomial e c) = monomial (expMap e) c := by
    intro e c
    rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp only [φ, map_pow, aeval_X]
    have h1 : (∏ x : Fin ι × Fin (n + 1), (∏ t ∈ Finset.univ.erase x.2,
        (X (x.1, t) : MvPolynomial (Fin ι × Fin (n + 1)) K)) ^ e x) =
        ∏ z : Fin ι × Fin (n + 1), X z ^ expMap e z := by
      have hterm : ∀ x : Fin ι × Fin (n + 1),
          (∏ t ∈ Finset.univ.erase x.2,
            (X (x.1, t) : MvPolynomial (Fin ι × Fin (n + 1)) K)) ^ e x =
          ∏ z : Fin ι × Fin (n + 1),
            X z ^ (if z.1 = x.1 ∧ z.2 ≠ x.2 then e x else 0) := by
        rintro ⟨i, r⟩
        dsimp only
        rw [← Finset.prod_pow]
        have heq : (∏ z : Fin ι × Fin (n + 1),
            (X z : MvPolynomial (Fin ι × Fin (n + 1)) K) ^
              (if z.1 = i ∧ z.2 ≠ r then e (i, r) else 0)) =
            ∏ x_i : Fin ι, ∏ x_t : Fin (n + 1),
              X (x_i, x_t) ^ (if x_i = i ∧ x_t ≠ r then e (i, r) else 0) :=
          Fintype.prod_prod_type _
        rw [heq, Finset.prod_eq_single i]
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
          simp only [↓reduceIte, ne_eq, not_true_eq_false, and_false, pow_zero, one_mul]
          apply Finset.prod_congr rfl
          intro t ht
          simp [(Finset.mem_erase.mp ht).1]
        · intro i' _ hi'
          apply Finset.prod_eq_one
          intro t _; simp [hi']
        · intro hnot; exfalso; exact hnot (Finset.mem_univ i)
      simp_rw [hterm]
      rw [Finset.prod_comm]
      simp_rw [Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      rintro ⟨i, t⟩ _
      congr 1
      simp only [expMap, Finsupp.ofSupportFinite_coe]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl
        intro r hr
        simp [Ne.symm (Finset.mem_erase.mp hr).1]
      · intro i' _ hi'
        apply Finset.sum_eq_zero
        intro r _; simp [hi'.symm]
      · intro hnot; exfalso; exact hnot (Finset.mem_univ i)
    rw [h1, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp)]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    ext e
    have hcoeff : coeff (expMap e) (φ P) = 0 := by rw [hP, coeff_zero]
    rw [← P.support_sum_monomial_coeff, map_sum, coeff_sum] at hcoeff
    simp_rw [hφ_mon, coeff_monomial] at hcoeff
    rw [coeff_zero]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e] at hcoeff
      · simpa using hcoeff
      · intro u _ hue
        rw [if_neg (fun h => hue (hexpMap_inj h))]
      · intro hnot; exfalso; exact hnot he
    · exact notMem_support_iff.mp he
  have hcomp : aeval (fun z : Fin ι × Fin (n + 1) => ∏ t ∈ Finset.univ.erase z.2, q z.1 t) =
      (aeval (fun z : Fin ι × Fin (n + 1) => q z.1 z.2)).comp φ := by
    ext z
    simp [φ, map_prod]
  rw [hcomp]
  exact (algebraicIndependent_iff_injective_aeval.mp hq).comp hφ_inj

lemma matMap_inv {m : ℕ} {K : Type*} [Field K] [Algebra K ℂ] {M : Matrix (Fin m) (Fin m) K}
    (hM : IsUnit M.det) : (M⁻¹).map (algebraMap K ℂ) = (M.map (algebraMap K ℂ))⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← Matrix.map_mul (f := algebraMap K ℂ), Matrix.nonsing_inv_mul M hM,
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma algInd_cremona_core {ι n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] [Algebra K ℂ]
    {y : Fin ι → Fin (n + 1) → ℂ}
    (hy : AlgebraicIndependent K (fun z : Fin ι × Fin (n + 1) => y z.1 z.2))
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hMA : M.map (algebraMap K ℂ) = A) (hA : A.det ≠ 0) :
    AlgebraicIndependent K (fun z : Fin ι × Fin (n + 1) =>
      (A *ᵥ (fun r => ∏ t ∈ Finset.univ.erase r, (A⁻¹ *ᵥ y z.1) t)) z.2) := by
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hA
    have h1 : algebraMap K ℂ M.det = A.det := by rw [← hMA, RingHom.map_det]; rfl
    rw [← h1, h0, map_zero]
  have hinv : (M⁻¹).map (algebraMap K ℂ) = A⁻¹ := by rw [matMap_inv hM, hMA]
  have hdet : IsUnit (M⁻¹).det :=
    Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv M hM)
  have h1 := algInd_matrix_mulVec hy hdet
  rw [hinv] at h1
  have h2 := algInd_cremona_monom hn (q := fun i => A⁻¹ *ᵥ y i) h1
  have h3 := algInd_matrix_mulVec
    (y := fun i r => ∏ t ∈ Finset.univ.erase r, (A⁻¹ *ᵥ y i) t) h2 hM
  rw [hMA] at h3
  exact h3

set_option maxHeartbeats 1000000 in
lemma cremona_algInd {n s : ℕ} (hn : 2 ≤ n) (I : Finset (Fin s))
    {p : Fin s → Fin (n + 1) → ℂ}
    (hp : AlgebraicIndependent ℚ (fun z : Fin s × Fin (n + 1) => p z.1 z.2))
    (eI : Fin (n + 1) ≃ I)
    (hdetA : (Matrix.of (fun r u => p (eI u).1 r)).det ≠ 0)
    (q' : Fin s → Fin (n + 1) → ℂ)
    (hq'_I : ∀ r, q' (eI r).1 = Pi.single r 1)
    (hq_out : ∀ j ∉ I, q' j = fun r =>
      ∏ t ∈ Finset.univ.erase r, ((Matrix.of (fun r u => p (eI u).1 r))⁻¹ *ᵥ p j) t) :
    AlgebraicIndependent ℚ
      (fun z : Fin s × Fin (n + 1) => ((Matrix.of (fun r u => p (eI u).1 r)) *ᵥ q' z.1) z.2) := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun r u => p (eI u).1 r)
  let q : Fin s → Fin (n + 1) → ℂ := fun i => A⁻¹ *ᵥ p i
  let p_new : Fin s → Fin (n + 1) → ℂ := fun i => A *ᵥ q' i
  let ι := Fintype.card {i : Fin s // i ∉ I}
  let eOut : Fin ι ≃ {i : Fin s // i ∉ I} := (Fintype.equivFin {i : Fin s // i ∉ I}).symm
  let eSplit : (Fin ι × Fin (n + 1)) ⊕ (I × Fin (n + 1)) ≃ Fin s × Fin (n + 1) :=
    { toFun := Sum.elim (fun z => ((eOut z.1).1, z.2)) (fun z => (z.1.1, z.2))
      invFun := fun z => if h : z.1 ∈ I then Sum.inr (⟨z.1, h⟩, z.2)
        else Sum.inl (eOut.symm ⟨z.1, h⟩, z.2)
      left_inv := by
        rintro (⟨a, b⟩ | ⟨⟨a, ha⟩, b⟩)
        · simp [(eOut a).2]
        · simp [ha]
      right_inv := by
        rintro ⟨a, b⟩
        by_cases ha : a ∈ I <;> simp [ha] }
  have hp_split : AlgebraicIndependent ℚ
      (Sum.elim (fun z : Fin ι × Fin (n + 1) => p (eOut z.1).1 z.2)
                (fun z : I × Fin (n + 1) => p z.1.1 z.2)) :=
    (algebraicIndependent_equiv' eSplit (by ext (_ | _) <;> rfl)).mpr hp
  obtain ⟨hpI_ind, hpOut_adj⟩ := AlgebraicIndependent.sumElim_iff.mp hp_split
  let K := IntermediateField.adjoin ℚ (Set.range (fun z : I × Fin (n + 1) => p z.1.1 z.2))
  have hpOut_K : AlgebraicIndependent K (fun z : Fin ι × Fin (n + 1) => p (eOut z.1).1 z.2) :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr hpOut_adj
  let A_K : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of (fun r u =>
    ⟨p (eI u).1 r, IntermediateField.subset_adjoin _ _ (Set.mem_range.mpr ⟨(eI u, r), rfl⟩)⟩)
  have hA_K_map : A_K.map (algebraMap K ℂ) = A := by ext r u; rfl
  have hcore := algInd_cremona_core hn (y := fun i => p (eOut i).1) hpOut_K A hA_K_map hdetA
  have hp_new_K : AlgebraicIndependent K (fun z : Fin ι × Fin (n + 1) => p_new (eOut z.1).1 z.2) := by
    have hfun : (fun z : Fin ι × Fin (n + 1) => p_new (eOut z.1).1 z.2) =
        (fun z : Fin ι × Fin (n + 1) =>
          (A *ᵥ (fun r => ∏ t ∈ Finset.univ.erase r, (A⁻¹ *ᵥ p (eOut z.1).1) t)) z.2) := by
      funext z
      have h1 := hq_out (eOut z.1).1 (eOut z.1).2
      simp only [p_new, h1]
      rfl
    rw [hfun]
    exact hcore
  have hp_new_split : AlgebraicIndependent ℚ
      (Sum.elim (fun z : Fin ι × Fin (n + 1) => p_new (eOut z.1).1 z.2)
                (fun z : I × Fin (n + 1) => p z.1.1 z.2)) :=
    AlgebraicIndependent.sumElim_iff.mpr
      ⟨hpI_ind, IntermediateField.algebraicIndependent_adjoin_iff.mp hp_new_K⟩
  have hp_new_I : ∀ (z : I × Fin (n + 1)), p_new z.1.1 z.2 = p z.1.1 z.2 := by
    intro ⟨⟨i, hi⟩, t⟩
    have h1 : p_new i = A *ᵥ q' i := rfl
    have h2 : q' i = Pi.single (eI.symm ⟨i, hi⟩) 1 := by
      simpa using hq'_I (eI.symm ⟨i, hi⟩)
    rw [h1, h2]
    have h3 : A *ᵥ Pi.single (eI.symm ⟨i, hi⟩) (1 : ℂ) = p i := by
      ext r; simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h3]
  exact (algebraicIndependent_equiv' (f := fun z : Fin s × Fin (n + 1) => p_new z.1 z.2) eSplit
    (by
      funext z
      rcases z with z | z
      · rfl
      · exact hp_new_I z)).mp hp_new_split

lemma cremona_isRayEffective {n s : ℕ} (hn : 2 ≤ n) (I : Finset (Fin s)) (hI : I.card = n + 1)
    {a' : ℕ} {b' : Fin s → ℤ}
    (ha_nonneg : 0 ≤ ((n : ℤ) * a' - ∑ i ∈ I, b' i))
    (h : IsRayEffective n s a' b') :
    IsRayEffective n s ((n : ℤ) * a' - ∑ i ∈ I, b' i).toNat
      (fun i => if i ∈ I then b' i + (((n : ℤ) - 1) * a' - ∑ k ∈ I, b' k) else b' i) := by
  intro p hp
  have heI_card : Fintype.card I = n + 1 := by simpa using hI
  let eI : Fin (n + 1) ≃ I := (Fintype.equivFinOfCardEq heI_card).symm
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun r u => p (eI u).1 r)
  have hdetA : A.det ≠ 0 := det_ne_zero_of_algInd hp (fun u₁ u₂ h => eI.injective (Subtype.ext h))
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetA
  let q : Fin s → Fin (n + 1) → ℂ := fun i => A⁻¹ *ᵥ p i
  have hqI : ∀ r, q (eI r).1 = Pi.single r 1 := by
    intro r
    have hmul : A *ᵥ Pi.single r (1 : ℂ) = p (eI r).1 := by
      ext t; simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
    show A⁻¹ *ᵥ p (eI r).1 = _
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec]
  let q' : Fin s → Fin (n + 1) → ℂ := fun i =>
    if hi : i ∈ I then Pi.single (eI.symm ⟨i, hi⟩) 1
    else fun r => ∏ t ∈ Finset.univ.erase r, q i t
  have hq'_I : ∀ r, q' (eI r).1 = Pi.single r 1 := by
    intro r
    simp [q', (eI r).2]
  have hq_out : ∀ j ∉ I, (∀ t, q j t ≠ 0) ∧ q' j = fun r => ∏ t ∈ Finset.univ.erase r, q j t := by
    intro j hj
    exact ⟨fun t => inv_mulVec_ne_zero_of_algInd hp eI hj t, by simp [q', hj]⟩
  let p_new : Fin s → Fin (n + 1) → ℂ := fun i => A *ᵥ q' i
  have hp_new_alg : AlgebraicIndependent ℚ (fun z : Fin s × Fin (n + 1) => p_new z.1 z.2) :=
    cremona_algInd hn I hp eI hdetA q' hq'_I (fun j hj => (hq_out j hj).2)
  have h_eff_p_new : IsEffective p_new a' b' := h p_new hp_new_alg
  have h_eff_q' : IsEffective q' a' b' := isEffective_linSubst hA_unit h_eff_p_new
  have h_eff_q : IsEffective q ((n : ℤ) * a' - ∑ i ∈ I, b' i).toNat
      (fun i => if i ∈ I then b' i + (((n : ℤ) - 1) * a' - ∑ k ∈ I, b' k) else b' i) :=
    isEffective_cremona_std hn q q' I hI eI hqI hq'_I hq_out a' b' ha_nonneg h_eff_q'
  have hA_inv_unit : IsUnit (A⁻¹).det := Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv A hA_unit)
  have hp_eq : (fun i => A⁻¹ *ᵥ p i) = q := rfl
  rw [← hp_eq] at h_eff_q
  exact isEffective_linSubst hA_inv_unit h_eff_q

/-! ## Part 5: Dimension counting for fundamental chamber rays -/

lemma exists_linearForms_vanishing {n s k : ℕ} (hk : k ≤ n) (hns : n + 1 ≤ s)
    (p : Fin s → Fin (n + 1) → ℂ)
    (hp : AlgebraicIndependent ℚ (fun z : Fin s × Fin (n + 1) => p z.1 z.2)) :
    ∃ ℓ : Fin (n + 1 - k) → (Fin (n + 1) → ℂ),
      LinearIndependent ℂ ℓ ∧
      (∀ t (i : Fin s), i.1 < k → ∑ j, ℓ t j * p i j = 0) ∧
      (∀ i : Fin s, k ≤ i.1 → ∃ t, ∑ j, ℓ t j * p i j ≠ 0) := by
  let evK : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun f t => ∑ j, f j * p ⟨t.1, by omega⟩ j
      map_add' := fun f g => by ext t; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by ext t; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hfin_ker : n + 1 - k ≤ Module.finrank ℂ (LinearMap.ker evK) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker evK
    have h2 : Module.finrank ℂ (LinearMap.range evK) ≤ k := by
      calc Module.finrank ℂ (LinearMap.range evK)
          ≤ Module.finrank ℂ (Fin k → ℂ) := Submodule.finrank_le _
        _ = k := Module.finrank_fin_fun ℂ
    have h3 : Module.finrank ℂ (Fin (n + 1) → ℂ) = n + 1 := Module.finrank_fin_fun ℂ
    omega
  obtain ⟨S, hS_card, hS_ind⟩ :=
    exists_finset_linearIndependent_of_le_finrank hfin_ker
  let eS : Fin (n + 1 - k) ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS_card)).symm
  let ℓ : Fin (n + 1 - k) → (Fin (n + 1) → ℂ) := fun t => (eS t).1.1
  have hℓ_ind : LinearIndependent ℂ ℓ := by
    have h1 : LinearIndependent ℂ (fun x : S => (x.1 : Fin (n + 1) → ℂ)) :=
      (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective (LinearMap.ker evK)) |> fun hker =>
        hS_ind.map' (LinearMap.ker evK).subtype hker)
    exact h1.comp eS eS.injective
  have hℓ_van : ∀ t (i : Fin s), i.1 < k → ∑ j, ℓ t j * p i j = 0 := by
    intro t i hi
    have hmem := (eS t).1.2
    rw [LinearMap.mem_ker] at hmem
    have ht := congr_fun hmem ⟨i.1, hi⟩
    exact ht
  refine ⟨ℓ, hℓ_ind, hℓ_van, ?_⟩
  intro i hi
  by_contra hnone
  push_neg at hnone
  let idx : Fin (k + 1) → Fin s := fun t => if h : t.1 < k then ⟨t.1, by omega⟩ else i
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · simp only [idx, ha, hb, ↓reduceDIte, Fin.ext_iff] at hab
      exact Fin.ext hab
    · exfalso
      simp only [idx, ha, hb, ↓reduceDIte, Fin.ext_iff] at hab
      omega
    · exfalso
      simp only [idx, ha, hb, ↓reduceDIte, Fin.ext_iff] at hab
      omega
    · ext; omega
  let Sidx : Finset (Fin s) := Finset.univ.image idx
  have hSidx_card : Sidx.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  have hcompl_ge : n + 1 - (k + 1) ≤ (Finset.univ \ Sidx).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSidx_card]
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcompl_ge
  let eT : Fin (n + 1 - (k + 1)) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT_card)).symm
  let f : Fin (n + 1) → Fin s := fun t =>
    if ht : t.1 < k + 1 then idx ⟨t.1, ht⟩ else (eT ⟨t.1 - (k + 1), by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.1 < k + 1 <;> by_cases hb : b.1 < k + 1
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (Fin.mk.inj (hidx_inj hab))
    · exfalso
      simp only [f, ha, hb, ↓reduceDIte] at hab
      have hmem1 : idx ⟨a.1, ha⟩ ∈ Sidx := Finset.mem_image_of_mem idx (Finset.mem_univ _)
      have hmem2 : (eT ⟨b.1 - (k + 1), by omega⟩).1 ∈ Finset.univ \ Sidx :=
        hT_sub (eT _).2
      rw [hab] at hmem1
      exact (Finset.mem_sdiff.mp hmem2).2 hmem1
    · exfalso
      simp only [f, ha, hb, ↓reduceDIte] at hab
      have hmem1 : idx ⟨b.1, hb⟩ ∈ Sidx := Finset.mem_image_of_mem idx (Finset.mem_univ _)
      have hmem2 : (eT ⟨a.1 - (k + 1), by omega⟩).1 ∈ Finset.univ \ Sidx :=
        hT_sub (eT _).2
      rw [← hab] at hmem1
      exact (Finset.mem_sdiff.mp hmem2).2 hmem1
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have heq := Fin.mk.inj (eT.injective (Subtype.ext hab))
      ext; omega
  have hdet := det_ne_zero_of_algInd hp hf_inj
  let evKi : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) :=
    { toFun := fun v t => ∑ j, v j * p (idx t) j
      map_add' := fun u v => by ext t; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by ext t; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hevKi_surj : Function.Surjective evKi := by
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun r j => p (f r) j)
    have hM_det : M.det ≠ 0 := by
      have hMT : M = (Matrix.of (fun j r => p (f r) j))ᵀ := rfl
      rw [hMT, Matrix.det_transpose]
      exact hdet
    intro y
    let y' : Fin (n + 1) → ℂ := fun t => if ht : t.1 < k + 1 then y ⟨t.1, ht⟩ else 0
    refine ⟨M⁻¹ *ᵥ y', ?_⟩
    ext t
    have hmul : M *ᵥ (M⁻¹ *ᵥ y') = y' := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det),
        Matrix.one_mulVec]
    have hf_eq : f ⟨t.1, by omega⟩ = idx t := by
      dsimp only [f]
      rw [dif_pos t.2]
    have h1 : (∑ j, (M⁻¹ *ᵥ y') j * p (idx t) j) = (M *ᵥ (M⁻¹ *ᵥ y')) ⟨t.1, by omega⟩ := by
      change (∑ j, (M⁻¹ *ᵥ y') j * p (idx t) j) = ∑ j, p (f ⟨t.1, by omega⟩) j * (M⁻¹ *ᵥ y') j
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hf_eq, mul_comm]
    simp only [evKi, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1, hmul]
    dsimp only [y']
    exact dif_pos t.2
  have hfin_keri : Module.finrank ℂ (LinearMap.ker evKi) = n - k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker evKi
    have h2 : LinearMap.range evKi = ⊤ := LinearMap.range_eq_top.mpr hevKi_surj
    rw [h2, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    omega
  have hℓ_mem : ∀ t, ℓ t ∈ LinearMap.ker evKi := by
    intro t
    rw [LinearMap.mem_ker]
    ext a
    simp only [evKi, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    by_cases ha : a.1 < k
    · simp only [idx, ha, ↓reduceDIte]
      exact hℓ_van t ⟨a.1, by omega⟩ ha
    · simp only [idx, ha, ↓reduceDIte]
      exact hnone t
  have hℓ_sub_ind : LinearIndependent ℂ (fun t : Fin (n + 1 - k) =>
      (⟨ℓ t, hℓ_mem t⟩ : LinearMap.ker evKi)) :=
    LinearIndependent.of_comp (LinearMap.ker evKi).subtype hℓ_ind
  have hle := hℓ_sub_ind.fintype_card_le_finrank
  rw [Fintype.card_fin, hfin_keri] at hle
  omega

lemma linearForms_algHom_injective {r m : ℕ} (ℓ : Fin r → (Fin m → ℂ))
    (hℓ : LinearIndependent ℂ ℓ) :
    Function.Injective (aeval (fun t : Fin r => ∑ j : Fin m, C (ℓ t j) * X j) :
      MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) := by
  let L : (Fin r → ℂ) →ₗ[ℂ] (Fin m → ℂ) := Fintype.linearCombination ℂ ℓ
  have hL_ker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact hℓ.fintypeLinearCombination_injective
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective hL_ker
  let ψ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    aeval (fun j : Fin m => ∑ u : Fin r, C (g (Pi.single j 1) u) * X u)
  let φ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    aeval (fun t : Fin r => ∑ j : Fin m, C (ℓ t j) * X j)
  have hψφ : ∀ P, ψ (φ P) = P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [φ, ψ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p t hp =>
      simp only [map_mul, hp]
      refine congrArg (p * ·) ?_
      simp only [φ, ψ, aeval_X, map_sum, map_mul, aeval_C, algebraMap_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ u, (∑ j : Fin m, ℓ t j * g (Pi.single j 1) u) = if u = t then 1 else 0 := by
        intro u
        have hvec : (∑ j : Fin m, ℓ t j • Pi.single j (1 : ℂ)) = ℓ t := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hgℓ : g (ℓ t) = Pi.single t 1 := by
          have hcomp := congr_arg (fun f : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) => f (Pi.single t 1)) hg
          simpa [L, Fintype.linearCombination_apply] using hcomp
        have hgℓ' : (∑ j : Fin m, ℓ t j • g (Pi.single j 1)) = Pi.single t 1 := by
          rw [← hvec, map_sum] at hgℓ
          simpa only [map_smul] using hgℓ
        have h1 : (∑ j : Fin m, ℓ t j * g (Pi.single j 1) u) =
            (Pi.single t (1 : ℂ) : Fin r → ℂ) u := by
          simpa [Finset.sum_apply, smul_eq_mul] using congr_fun hgℓ' u
        rw [h1, Pi.single_apply]
      have hsum_term : ∀ u : Fin r, (∑ j : Fin m, C (ℓ t j) * (C (g (Pi.single j 1) u) * X u)) =
          (if u = t then 1 else 0) * X u := by
        intro u
        have h1 : (∑ j : Fin m, C (ℓ t j) * (C (g (Pi.single j 1) u) * X u)) =
            C (∑ j : Fin m, ℓ t j * g (Pi.single j 1) u) * X u := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_mul, mul_assoc]
        rw [h1, hcoord u]
        split_ifs <;> simp
      simp_rw [hsum_term]
      simp
  intro a b h
  have h' := congr_arg ψ h
  change ψ (φ a) = ψ (φ b) at h'
  rwa [hψφ, hψφ] at h'

lemma vanishes_of_affine_slice {r d m : ℕ} (t₀ : Fin r) (q : Fin r → ℂ) (hq0 : q t₀ ≠ 0)
    {Q : MvPolynomial (Fin r) ℂ} (hQdeg : Q.IsHomogeneous d)
    (hslice : ∀ u : ℕ, u < m → ∀ s : Sym {t : Fin r // t ≠ t₀} u,
      coeff (Multiset.toFinsupp (s.val.map Subtype.val))
        (aeval (fun t => if t = t₀ then C (q t₀) else X t + C (q t)) Q) = 0) :
    VanishesToOrder (aeval (fun t => X t + C (q t)) Q) m := by
  let T : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    aeval (fun t => if t = t₀ then C (q t₀) * X t₀ else C (q t) * X t₀ + X t)
  have hTQ_deg : (T Q).IsHomogeneous d := by
    have h : (T Q).IsHomogeneous (1 * d) :=
      hQdeg.aeval (n := 1) (fun t => if t = t₀ then C (q t₀) * X t₀ else C (q t) * X t₀ + X t)
        (fun t => by
          split_ifs
          · exact isHomogeneous_C_mul_X _ _
          · exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_X _ _))
    rwa [one_mul] at h
  let π : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    aeval (fun t => if t = t₀ then 1 else X t)
  have hπT : π (T Q) = aeval (fun t => if t = t₀ then C (q t₀) else X t + C (q t)) Q := by
    simp only [T, π]
    rw [comp_aeval_apply]
    refine congrArg (fun f => aeval f Q) (funext fun t => ?_)
    by_cases ht : t = t₀
    · simp only [ht, ↓reduceIte, map_mul, aeval_C, algebraMap_eq, aeval_X, mul_one]
    · simp only [ht, ↓reduceIte, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, mul_one, add_comm]
  have hTQ_van : ∀ e ∈ (T Q).support, m ≤ ∑ t ∈ Finset.univ.erase t₀, e t := by
    intro e he
    by_contra hlt
    push_neg at hlt
    set u : ℕ := ∑ t ∈ Finset.univ.erase t₀, e t
    let e₀ : Fin r →₀ ℕ := Finsupp.ofSupportFinite (fun t => if t = t₀ then 0 else e t) (Set.toFinite _)
    have he₀_t₀ : e₀ t₀ = 0 := by simp [e₀, Finsupp.ofSupportFinite_coe]
    have hcoeff_eq : coeff e₀ (π (T Q)) = coeff e (T Q) := by
      have he_deg : ∑ t, e t = d := sum_eq_of_isHomogeneous hTQ_deg he
      rw [← (T Q).support_sum_monomial_coeff, map_sum, coeff_sum]
      have hterm : ∀ v ∈ (T Q).support, coeff e₀ (π (monomial v (coeff v (T Q)))) =
          if v = e then coeff v (T Q) else 0 := by
        intro v hv
        have hv_deg : ∑ t, v t = d := sum_eq_of_isHomogeneous hTQ_deg hv
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, map_finsuppProd,
          Finsupp.prod_fintype _ _ (fun _ => by simp)]
        have hprod : (∏ t : Fin r, π (X t ^ v t)) = monomial
            (Finsupp.ofSupportFinite (fun t => if t = t₀ then 0 else v t) (Set.toFinite _)) (1 : ℂ) := by
          rw [monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => by simp),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
          simp only [π, map_pow, aeval_X, ↓reduceIte, one_pow, one_mul,
            Finsupp.ofSupportFinite_coe, pow_zero]
          apply Finset.prod_congr rfl
          intro t ht; simp [(Finset.mem_erase.mp ht).1]
        rw [hprod, coeff_monomial]
        have hiff : (Finsupp.ofSupportFinite (fun t => if t = t₀ then 0 else v t) (Set.toFinite _) = e₀) ↔ v = e := by
          constructor
          · intro hve
            have hvt : ∀ t ≠ t₀, v t = e t := fun t ht => by
              have := congr_fun (congr_arg DFunLike.coe hve) t
              simpa [e₀, ht, Finsupp.ofSupportFinite_coe] using this
            ext t
            by_cases ht : t = t₀
            · subst ht
              have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin r)) v (Finset.mem_univ t)
              have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin r)) e (Finset.mem_univ t)
              have h3 : ∑ t' ∈ Finset.univ.erase t, v t' = ∑ t' ∈ Finset.univ.erase t, e t' :=
                Finset.sum_congr rfl (fun t' ht' => hvt t' (Finset.ne_of_mem_erase ht'))
              omega
            · exact hvt t ht
          · rintro rfl; rfl
        rw [if_congr hiff rfl rfl]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single e]
      · simp
      · intro v _ hve; simp [hve]
      · intro hnot; exfalso; exact hnot he
    let ms : Multiset {t : Fin r // t ≠ t₀} :=
      ∑ t : {t : Fin r // t ≠ t₀}, Multiset.replicate (e t.1) t
    have hms_card : ms.card = u := by
      simp only [ms, Multiset.card_sum, Multiset.card_replicate]
      exact (Finset.sum_subtype (p := fun t : Fin r => t ≠ t₀)
        (Finset.univ.erase t₀) (fun x => by simp) (fun x => e x)).symm
    let s : Sym {t : Fin r // t ≠ t₀} u := ⟨ms, hms_card⟩
    have he₀_eq : Multiset.toFinsupp (s.val.map Subtype.val) = e₀ := by
      ext t
      rw [Multiset.toFinsupp_apply]
      change (ms.map Subtype.val).count t = e₀ t
      simp only [e₀, Finsupp.ofSupportFinite_coe]
      by_cases ht : t = t₀
      · subst ht
        simp only [↓reduceIte, Multiset.count_eq_zero, Multiset.mem_map]
        rintro ⟨x, -, hx⟩
        exact x.2 hx
      · simp only [ht, ↓reduceIte]
        have hcnt := Multiset.count_map_eq_count' Subtype.val ms Subtype.val_injective ⟨t, ht⟩
        dsimp only at hcnt
        rw [hcnt]
        simp only [ms, Multiset.count_sum', Multiset.count_replicate]
        rw [Finset.sum_eq_single (⟨t, ht⟩ : {x : Fin r // x ≠ t₀})]
        · simp
        · intro x _ hx
          simp [hx, hx.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h0 := hslice u hlt s
    rw [he₀_eq, ← hπT, hcoeff_eq] at h0
    exact (mem_support_iff.mp he) h0
  let g : Fin r → MvPolynomial (Fin r) ℂ := fun t =>
    if t = t₀ then C ((q t₀)⁻¹) * X t₀ + 1 else X t - C (q t * (q t₀)⁻¹) * X t₀
  have hcomp : aeval (fun t => X t + C (q t)) Q = aeval g (T Q) := by
    simp only [T]
    rw [comp_aeval_apply]
    refine congrArg (fun f => aeval f Q) (funext fun t => ?_)
    by_cases ht : t = t₀
    · simp only [ht, ↓reduceIte, g, map_mul, aeval_C, algebraMap_eq, aeval_X]
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq0, map_one, one_mul, add_comm]
    · simp only [ht, ↓reduceIte, g, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X]
      ring
  rw [hcomp, ← (T Q).support_sum_monomial_coeff, map_sum]
  apply vanishesToOrder_sum
  intro e he
  rw [monomial_eq, map_mul, aeval_C, algebraMap_eq]
  apply vanishesToOrder_C_mul
  simp only [map_finsuppProd, map_pow, aeval_X]
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
  have hprod_van : VanishesToOrder (∏ t ∈ Finset.univ.erase t₀, g t ^ e t)
      (∑ t ∈ Finset.univ.erase t₀, e t) := by
    apply vanishesToOrder_prod
    intro t ht
    have hgt : t ≠ t₀ := (Finset.mem_erase.mp ht).1
    have hg1 : VanishesToOrder (g t) 1 := by
      intro e' he'
      have hsum0 : ∑ i, e' i = 0 := by omega
      have he'0 : e' = 0 := by
        ext i; exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
      subst he'0
      rw [coeff_zero_eq_eval_zero]
      simp [g, hgt]
    simpa using vanishesToOrder_pow hg1 (e t)
  have hord : m ≤ ∑ t ∈ Finset.univ.erase t₀, e t := hTQ_van e he
  exact vanishesToOrder_mono hord (by
    simpa using vanishesToOrder_mul (vanishesToOrder_zero_order (g t₀ ^ e t₀)) hprod_van)

lemma exists_poly_vanishing_slice {n k d s : ℕ} (hk : k ≤ n) (ord : Fin s → ℕ)
    (q : Fin s → Fin (n + 1 - k) → ℂ)
    (t₀_of : {i : Fin s // k ≤ i.1} → Fin (n + 1 - k))
    (hdim : (∑ i ∈ Finset.univ.filter (fun i : Fin s => k ≤ i.1),
      ∑ u : Fin (ord i), Nat.choose ((n - k) + u.1 - 1) u.1) <
      Nat.choose ((n + 1 - k) + d - 1) d) :
    ∃ Q : MvPolynomial (Fin (n + 1 - k)) ℂ,
      Q ≠ 0 ∧ Q.IsHomogeneous d ∧
      ∀ i : {i : Fin s // k ≤ i.1}, ∀ u : ℕ, u < ord i.1 →
        ∀ sv : Sym {t : Fin (n + 1 - k) // t ≠ t₀_of i} u,
          coeff (Multiset.toFinsupp (sv.1.map Subtype.val))
            (aeval (fun t => if t = t₀_of i then C (q i.1 (t₀_of i)) else X t + C (q i.1 t)) Q) = 0 := by
  let toPoly : (Sym (Fin (n + 1 - k)) d → ℂ) →ₗ[ℂ] MvPolynomial (Fin (n + 1 - k)) ℂ :=
    { toFun := fun c => ∑ sv : Sym (Fin (n + 1 - k)) d, monomial (Multiset.toFinsupp sv.1) (c sv)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply]
        simp_rw [(monomial _).map_add, Finset.sum_add_distrib]
      map_smul' := fun α c => by
        simp only [Pi.smul_apply, RingHom.id_apply]
        simp_rw [Finset.smul_sum, smul_monomial] }
  have htoPoly_inj : Function.Injective toPoly := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext sv
    have hcoeff : coeff (Multiset.toFinsupp sv.1) (toPoly c) = 0 := by rw [hc, coeff_zero]
    change coeff (Multiset.toFinsupp sv.1)
      (∑ sv' : Sym (Fin (n + 1 - k)) d, monomial (Multiset.toFinsupp sv'.1) (c sv')) = 0 at hcoeff
    rw [coeff_sum] at hcoeff
    simp_rw [coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single sv] at hcoeff
    · simpa using hcoeff
    · intro sv' _ hne
      rw [if_neg]
      intro heq
      apply hne
      ext1
      exact Multiset.toFinsupp.injective heq
    · intro hnot; exfalso; exact hnot (Finset.mem_univ sv)
  have htoPoly_hom : ∀ c, (toPoly c).IsHomogeneous d := by
    intro c
    apply IsHomogeneous.sum
    intro sv _
    apply isHomogeneous_monomial
    have hdeg : (Multiset.toFinsupp sv.1).degree = sv.1.card := by
      change (Multiset.toFinsupp sv.1).sum (fun _ => id) = sv.1.card
      exact Multiset.toFinsupp_sum_eq sv.1
    rw [hdeg, sv.2]
  let sliceMap (i : {i : Fin s // k ≤ i.1}) :
      MvPolynomial (Fin (n + 1 - k)) ℂ →ₗ[ℂ]
        ((Σ u : Fin (ord i.1), Sym {t : Fin (n + 1 - k) // t ≠ t₀_of i} u.1) → ℂ) :=
    { toFun := fun Q us => coeff (Multiset.toFinsupp (us.2.1.map Subtype.val))
        (aeval (fun t => if t = t₀_of i then C (q i.1 (t₀_of i)) else X t + C (q i.1 t)) Q)
      map_add' := fun Q₁ Q₂ => by ext us; simp
      map_smul' := fun α Q => by ext us; simp [Algebra.smul_def] }
  let T : (Sym (Fin (n + 1 - k)) d → ℂ) →ₗ[ℂ]
      (Π i : {i : Fin s // k ≤ i.1},
        ((Σ u : Fin (ord i.1), Sym {t : Fin (n + 1 - k) // t ≠ t₀_of i} u.1) → ℂ)) :=
    { toFun := fun c i => sliceMap i (toPoly c)
      map_add' := fun c₁ c₂ => by ext i us; simp [map_add]
      map_smul' := fun α c => by ext i us; simp [map_smul] }
  have hfin_dom : Module.finrank ℂ (Sym (Fin (n + 1 - k)) d → ℂ) =
      Nat.choose ((n + 1 - k) + d - 1) d := by
    rw [Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  have hfin_cod : Module.finrank ℂ (Π i : {i : Fin s // k ≤ i.1},
        ((Σ u : Fin (ord i.1), Sym {t : Fin (n + 1 - k) // t ≠ t₀_of i} u.1) → ℂ)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s => k ≤ i.1),
        ∑ u : Fin (ord i), Nat.choose ((n - k) + u.1 - 1) u.1 := by
    rw [Module.finrank_pi_fintype]
    simp_rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Sym.card_sym_eq_choose]
    have hcard_sub : ∀ i : {i : Fin s // k ≤ i.1},
        Fintype.card {t : Fin (n + 1 - k) // t ≠ t₀_of i} = n - k := by
      intro i
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      omega
    simp_rw [hcard_sub]
    exact (Finset.sum_subtype (p := fun i : Fin s => k ≤ i.1)
      (Finset.univ.filter (fun i : Fin s => k ≤ i.1))
      (fun x => by simp)
      (fun i => ∑ u : Fin (ord i), Nat.choose ((n - k) + u.1 - 1) u.1)).symm
  have hfin_lt : Module.finrank ℂ (Π i : {i : Fin s // k ≤ i.1},
        ((Σ u : Fin (ord i.1), Sym {t : Fin (n + 1 - k) // t ≠ t₀_of i} u.1) → ℂ)) <
      Module.finrank ℂ (Sym (Fin (n + 1 - k)) d → ℂ) := by
    rw [hfin_dom, hfin_cod]
    exact hdim
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : Module.finrank ℂ (LinearMap.range T) ≤
        Module.finrank ℂ (Π i : {i : Fin s // k ≤ i.1},
          ((Σ u : Fin (ord i.1), Sym {t : Fin (n + 1 - k) // t ≠ t₀_of i} u.1) → ℂ)) :=
      Submodule.finrank_le _
    omega
  obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hc0 : c ≠ 0 := fun h => hc_ne (Subtype.ext h)
  let Q : MvPolynomial (Fin (n + 1 - k)) ℂ := toPoly c
  have hQ0 : Q ≠ 0 := fun h => hc0 (htoPoly_inj (by simpa [Q] using h))
  have hQdeg : Q.IsHomogeneous d := htoPoly_hom c
  refine ⟨Q, hQ0, hQdeg, fun i u hu sv => ?_⟩
  rw [LinearMap.mem_ker] at hc_ker
  have hc_i := congr_fun (congr_fun hc_ker i)
    (⟨⟨u, hu⟩, sv⟩ : Σ u : Fin (ord i.1), Sym {t : Fin (n + 1 - k) // t ≠ t₀_of i} u.1)
  dsimp only [T, sliceMap, Q, LinearMap.coe_mk, AddHom.coe_mk] at hc_i
  exact hc_i

lemma isEffective_by_dim {n s : ℕ} (hn_pos : n + 1 ≤ s)
    (p : Fin s → Fin (n + 1) → ℂ)
    (hp : AlgebraicIndependent ℚ (fun z : Fin s × Fin (n + 1) => p z.1 z.2))
    (k : ℕ) (hk : k ≤ n) (d : ℕ) (ord : Fin s → ℕ)
    (hord_k : ∀ i : Fin s, i.1 < k → ord i ≤ d)
    (hdim : (∑ i ∈ Finset.univ.filter (fun i : Fin s => k ≤ i.1),
      ∑ u : Fin (ord i), Nat.choose ((n - k) + u.1 - 1) u.1) <
      Nat.choose ((n + 1 - k) + d - 1) d) :
    IsEffective p d (fun i => (ord i : ℤ)) := by
  obtain ⟨ℓ, hℓ_ind, hℓ_van, hℓ_nvan⟩ := exists_linearForms_vanishing hk hn_pos p hp
  let q : Fin s → Fin (n + 1 - k) → ℂ := fun i t => ∑ j, ℓ t j * p i j
  let t₀_of : {i : Fin s // k ≤ i.1} → Fin (n + 1 - k) := fun i => (hℓ_nvan i.1 i.2).choose
  have ht₀_spec : ∀ i : {i : Fin s // k ≤ i.1}, q i.1 (t₀_of i) ≠ 0 :=
    fun i => by simpa [q] using (hℓ_nvan i.1 i.2).choose_spec
  obtain ⟨Q, hQ0, hQdeg, hslice⟩ := exists_poly_vanishing_slice hk ord q t₀_of hdim
  let φ : MvPolynomial (Fin (n + 1 - k)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
    aeval (fun t : Fin (n + 1 - k) => ∑ j : Fin (n + 1), C (ℓ t j) * X j)
  have hφ_inj := linearForms_algHom_injective ℓ hℓ_ind
  refine ⟨φ Q, fun h0 => hQ0 (hφ_inj (h0.trans (map_zero φ).symm)), ?_, ?_⟩
  · have hφQ : (φ Q).IsHomogeneous (1 * d) :=
      hQdeg.aeval (n := 1) (fun t : Fin (n + 1 - k) => ∑ j : Fin (n + 1), C (ℓ t j) * X j)
        (fun t => by
          apply IsHomogeneous.sum
          intro j _
          exact isHomogeneous_C_mul_X _ _)
    rwa [one_mul] at hφQ
  · intro i e he
    dsimp only at he
    have hφ_shift : aeval (fun j => X j + C (p i j)) (φ Q) =
        aeval (fun t => ∑ j, C (ℓ t j) * X j) (aeval (fun t => X t + C (q i t)) Q) := by
      simp only [φ]
      rw [comp_aeval_apply, comp_aeval_apply]
      refine congrArg (fun f => aeval f Q) (funext fun t => ?_)
      rw [map_sum, map_add, aeval_X, aeval_C, algebraMap_eq]
      have hlhs : ∀ j : Fin (n + 1), aeval (fun j => X j + C (p i j)) (C (ℓ t j) * X j) =
          C (ℓ t j) * X j + C (ℓ t j * p i j) := by
        intro j
        rw [map_mul, aeval_C, algebraMap_eq, aeval_X, mul_add, map_mul]
      simp_rw [hlhs, Finset.sum_add_distrib, ← map_sum]
      rfl
    rw [hφ_shift]
    have hℓ_hom : ∀ t : Fin (n + 1 - k),
        VanishesToOrder (∑ j : Fin (n + 1), C (ℓ t j) * X j) 1 := by
      intro t e' he'
      have hsum0 : ∑ j, e' j = 0 := by omega
      have he'0 : e' = 0 := by ext j; exact Finset.sum_eq_zero_iff.mp hsum0 j (Finset.mem_univ j)
      subst he'0
      rw [coeff_zero_eq_eval_zero, map_sum]
      exact Finset.sum_eq_zero (fun j _ => by rw [map_mul, eval_X, Pi.zero_apply, mul_zero])
    by_cases hik : i.1 < k
    · have hQshift_eq : aeval (fun t : Fin (n + 1 - k) => X t + C (q i t)) Q = Q := by
        have hfn : (fun t : Fin (n + 1 - k) => X t + C (q i t)) =
            (X : Fin (n + 1 - k) → MvPolynomial (Fin (n + 1 - k)) ℂ) := by
          ext t
          have ht : q i t = 0 := hℓ_van t i hik
          rw [ht, map_zero, add_zero]
        rw [hfn]
        have hid : (aeval (X : Fin (n + 1 - k) → MvPolynomial (Fin (n + 1 - k)) ℂ) :
            MvPolynomial (Fin (n + 1 - k)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1 - k)) ℂ) =
            AlgHom.id ℂ _ := by
          ext t; simp
        rw [hid, AlgHom.id_apply]
      have hQvan : VanishesToOrder (aeval (fun t => X t + C (q i t)) Q) (ord i) := by
        rw [hQshift_eq]
        exact vanishesToOrder_of_isHomogeneous hQdeg (hord_k i hik)
      exact vanishesToOrder_aeval hQvan hℓ_hom e (by omega)
    · have hik' : k ≤ i.1 := by omega
      have hQvan : VanishesToOrder (aeval (fun t => X t + C (q i t)) Q) (ord i) :=
        vanishes_of_affine_slice (t₀_of ⟨i, hik'⟩) (q i) (ht₀_spec ⟨i, hik'⟩) hQdeg (hslice ⟨i, hik'⟩)
      exact vanishesToOrder_aeval hQvan hℓ_hom e (by omega)

/-! ## Part 6: Concrete rays and fundamental chamber decomposition -/

-- Effective rays for n = 3, s = 8
lemma rays_effective_3_8 :
    IsRayEffective 3 8 1 ![1, 1, 0, 0, 0, 0, 0, 0] ∧
    IsRayEffective 3 8 1 ![1, 1, 1, -1, -1, -1, -1, -1] ∧
    IsRayEffective 3 8 2 ![1, 1, 1, 1, 1, 1, 1, 1] ∧
    IsRayEffective 3 8 3 ![3, 1, 1, 1, 1, 1, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    convert isEffective_by_dim (by decide) p hp 0 (by decide) 1 ![1, 1, 0, 0, 0, 0, 0, 0]
      (fun i hi => by omega) (by decide) using 1
    ext i; fin_cases i <;> rfl
  · refine isRayEffective_mono (b := ![1, 1, 1, 0, 0, 0, 0, 0]) ?_ ?_
    · intro i; fin_cases i <;> decide
    · intro p hp
      convert isEffective_by_dim (by decide) p hp 0 (by decide) 1 ![1, 1, 1, 0, 0, 0, 0, 0]
        (fun i hi => by omega) (by decide) using 1
      ext i; fin_cases i <;> rfl
  · intro p hp
    convert isEffective_by_dim (by decide) p hp 0 (by decide) 2 ![1, 1, 1, 1, 1, 1, 1, 1]
      (fun i hi => by omega) (by decide) using 1
    ext i; fin_cases i <;> rfl
  · intro p hp
    convert isEffective_by_dim (by decide) p hp 1 (by decide) 3 ![3, 1, 1, 1, 1, 1, 1, 1]
      (fun i hi => by fin_cases i <;> simp at hi ⊢ <;> omega) (by decide) using 1
    ext i; fin_cases i <;> rfl

-- Effective rays for n = 5, s = 9
lemma rays_effective_5_9 :
    IsRayEffective 5 9 1 ![1, 1, 1, 1, 0, 0, 0, 0, 0] ∧
    IsRayEffective 5 9 1 ![1, 1, 1, 1, 1, -1, -1, -1, -1] ∧
    IsRayEffective 5 9 2 ![2, 2, 1, 1, 1, 1, 1, 1, 1] ∧
    IsRayEffective 5 9 3 ![2, 2, 2, 2, 2, 2, 2, 2, 2] ∧
    IsRayEffective 5 9 3 ![3, 3, 3, 1, 1, 1, 1, 1, 1] ∧
    IsRayEffective 5 9 5 ![5, 3, 3, 3, 3, 3, 3, 3, 3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    convert isEffective_by_dim (by decide) p hp 0 (by decide) 1 ![1, 1, 1, 1, 0, 0, 0, 0, 0]
      (fun i hi => by omega) (by decide) using 1
    ext i; fin_cases i <;> rfl
  · refine isRayEffective_mono (b := ![1, 1, 1, 1, 1, 0, 0, 0, 0]) ?_ ?_
    · intro i; fin_cases i <;> decide
    · intro p hp
      convert isEffective_by_dim (by decide) p hp 0 (by decide) 1 ![1, 1, 1, 1, 1, 0, 0, 0, 0]
        (fun i hi => by omega) (by decide) using 1
      ext i; fin_cases i <;> rfl
  · intro p hp
    convert isEffective_by_dim (by decide) p hp 0 (by decide) 2 ![2, 2, 1, 1, 1, 1, 1, 1, 1]
      (fun i hi => by omega) (by decide) using 1
    ext i; fin_cases i <;> rfl
  · intro p hp
    convert isEffective_by_dim (by decide) p hp 0 (by decide) 3 ![2, 2, 2, 2, 2, 2, 2, 2, 2]
      (fun i hi => by omega) (by decide) using 1
    ext i; fin_cases i <;> rfl
  · intro p hp
    convert isEffective_by_dim (by decide) p hp 3 (by decide) 3 ![3, 3, 3, 1, 1, 1, 1, 1, 1]
      (fun i hi => by fin_cases i <;> simp at hi ⊢ <;> omega) (by decide) using 1
    ext i; fin_cases i <;> rfl
  · intro p hp
    convert isEffective_by_dim (by decide) p hp 1 (by decide) 5 ![5, 3, 3, 3, 3, 3, 3, 3, 3]
      (fun i hi => by fin_cases i <;> simp at hi ⊢ <;> omega) (by decide) using 1
    ext i; fin_cases i <;> rfl

-- Helper to assemble a non-negative integer combination of rays
lemma rayEffective_combo_neg {s : ℕ} (n : ℕ) (k : Fin s) :
    IsRayEffective n s 0 (fun i : Fin s => if k.1 ≤ i.1 then (-1 : ℤ) else 0) :=
  isRayEffective_zero n s _ (fun i => by split_ifs <;> omega)

lemma isRayEffective_combine {n s : ℕ} {a : ℕ} {b : Fin s → ℤ}
    {m : ℕ} (c : Fin m → ℕ) (ra : Fin m → ℕ) (rb : Fin m → Fin s → ℤ)
    (hray : ∀ j, IsRayEffective n s (ra j) (rb j))
    (ha : a = ∑ j, c j * ra j)
    (hb : ∀ i, b i = ∑ j, (c j : ℤ) * rb j i) :
    IsRayEffective n s a b := by
  subst ha
  have h1 : ∀ t : Finset (Fin m), IsRayEffective n s (∑ j ∈ t, c j * ra j)
      (fun i => ∑ j ∈ t, (c j : ℤ) * rb j i) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      simpa using isRayEffective_zero n s (fun _ => 0) (fun _ => le_rfl)
    | insert j t hj ih =>
      rw [Finset.sum_insert hj]
      simp_rw [Finset.sum_insert hj]
      exact isRayEffective_add (isRayEffective_nsmul (c j) (hray j)) ih
  have h2 := h1 Finset.univ
  have hbeq : (fun i => ∑ j : Fin m, (c j : ℤ) * rb j i) = b := funext (fun i => (hb i).symm)
  rwa [hbeq] at h2

lemma forall_fin8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

lemma chamber_3_8 {a : ℤ} {b : Fin 8 → ℤ}
    (ha0 : 0 ≤ a) (hle : ∀ i, b i ≤ a)
    (hanti : ∀ i j : Fin 8, i ≤ j → b j ≤ b i)
    (hcrem : b 0 + b 1 + b 2 + b 3 ≤ 2 * a)
    (hF : ∑ i, b i ≤ 4 * a) :
    IsRayEffective 3 8 (12 * a.toNat) (fun i => 12 * b i) := by
  obtain ⟨hR0, hR1, hR2, hR3⟩ := rays_effective_3_8
  have hb01 : b 1 ≤ b 0 := hanti 0 1 (by decide)
  have hb12 : b 2 ≤ b 1 := hanti 1 2 (by decide)
  have hb23 : b 3 ≤ b 2 := hanti 2 3 (by decide)
  have hb34 : b 4 ≤ b 3 := hanti 3 4 (by decide)
  have hb45 : b 5 ≤ b 4 := hanti 4 5 (by decide)
  have hb56 : b 6 ≤ b 5 := hanti 5 6 (by decide)
  have hb67 : b 7 ≤ b 6 := hanti 6 7 (by decide)
  have hsum_eq : ∑ i : Fin 8, b i = b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 := by
    simp [Fin.sum_univ_succ]; ring
  rw [hsum_eq] at hF
  have ha_nat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
  let rb0 : Fin 8 → ℤ := fun i => if i.1 < 2 then 1 else 0
  let rb1 : Fin 8 → ℤ := fun i => if i.1 < 3 then 1 else -1
  let rb2 : Fin 8 → ℤ := fun _ => 1
  let rb3 : Fin 8 → ℤ := fun i => if i.1 = 0 then 3 else 1
  have hR0' : IsRayEffective 3 8 1 rb0 := by
    convert hR0 using 1; ext i; fin_cases i <;> rfl
  have hR1' : IsRayEffective 3 8 1 rb1 := by
    convert hR1 using 1; ext i; fin_cases i <;> rfl
  have hR2' : IsRayEffective 3 8 2 rb2 := by
    convert hR2 using 1; ext i; fin_cases i <;> rfl
  have hR3' : IsRayEffective 3 8 3 rb3 := by
    convert hR3 using 1; ext i; fin_cases i <;> rfl
  have hsolve : ∀ (c0 c1 c2 c3 : ℤ),
      0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 →
      12 * a = c0 + c1 + 2 * c2 + 3 * c3 →
      (∀ i : Fin 8, 12 * b i ≤ c0 * rb0 i + c1 * rb1 i + c2 * rb2 i + c3 * rb3 i) →
      IsRayEffective 3 8 (12 * a.toNat) (fun i => 12 * b i) := by
    intro c0 c1 c2 c3 h0 h1 h2 h3 ha_eq hb_le
    refine isRayEffective_mono hb_le ?_
    have ha_nat_eq : 12 * a.toNat =
        c0.toNat * 1 + (c1.toNat * 1 + (c2.toNat * 2 + c3.toNat * 3)) := by
      zify
      rw [ha_nat, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
        Int.toNat_of_nonneg h3]
      linarith [ha_eq]
    have hb_fn_eq : (fun i : Fin 8 => c0 * rb0 i + c1 * rb1 i + c2 * rb2 i + c3 * rb3 i) =
        fun i : Fin 8 => (c0.toNat : ℤ) * rb0 i + ((c1.toNat : ℤ) * rb1 i +
          ((c2.toNat : ℤ) * rb2 i + (c3.toNat : ℤ) * rb3 i)) := by
      ext i
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
        Int.toNat_of_nonneg h3]
      ring
    rw [ha_nat_eq, hb_fn_eq]
    exact isRayEffective_add (isRayEffective_nsmul c0.toNat hR0')
      (isRayEffective_add (isRayEffective_nsmul c1.toNat hR1')
        (isRayEffective_add (isRayEffective_nsmul c2.toNat hR2')
          (isRayEffective_nsmul c3.toNat hR3')))
  have hb0_le := hle 0
  by_cases hc_s0 : 2 * a ≤ b 2 - b 3
  · refine hsolve 0 (12 * a) 0 0
      (by omega) (by omega) (by omega) (by omega) (by ring)
      (by apply forall_fin8 <;> (dsimp only [rb0, rb1, rb2, rb3]; norm_num; omega))
  · by_cases hc_s1 : 4 * b 0 ≤ 2 * a + b 2 - b 3
    · refine hsolve 0 (6 * b 2 - 6 * b 3) (6 * a - 3 * b 2 + 3 * b 3) 0
        (by omega) (by omega) (by omega) (by omega) (by ring)
        (by apply forall_fin8 <;> (dsimp only [rb0, rb1, rb2, rb3]; norm_num; omega))
    · by_cases hc_s2 : b 0 + 3 * b 1 ≤ 2 * a + b 2 - b 3
      · refine hsolve 0 (6 * b 2 - 6 * b 3) (12 * a - 12 * b 0)
          (-4 * a + 8 * b 0 - 2 * b 2 + 2 * b 3)
          (by omega) (by omega) (by omega) (by omega) (by ring)
          (by apply forall_fin8 <;> (dsimp only [rb0, rb1, rb2, rb3]; norm_num; omega))
      · refine hsolve (-12 * a + 6 * b 0 + 18 * b 1 - 6 * b 2 + 6 * b 3) (6 * b 2 - 6 * b 3)
          (12 * a - 12 * b 0) (6 * b 0 - 6 * b 1)
          (by omega) (by omega) (by omega) (by omega) (by ring)
          (by apply forall_fin8 <;> (dsimp only [rb0, rb1, rb2, rb3]; norm_num; omega))

lemma forall_fin9 {P : Fin 9 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

lemma chamber_5_9 {a : ℤ} {b : Fin 9 → ℤ}
    (ha0 : 0 ≤ a) (hle : ∀ i, b i ≤ a)
    (hanti : ∀ i j : Fin 9, i ≤ j → b j ≤ b i)
    (hcrem : b 0 + b 1 + b 2 + b 3 + b 4 + b 5 ≤ 4 * a)
    (hF : ∑ i, b i ≤ 6 * a) :
    IsRayEffective 5 9 (60 * a.toNat) (fun i => 60 * b i) := by
  obtain ⟨hR0, hR1, hR2, hR3, hR4, hR5⟩ := rays_effective_5_9
  have hb01 : b 1 ≤ b 0 := hanti 0 1 (by decide)
  have hb12 : b 2 ≤ b 1 := hanti 1 2 (by decide)
  have hb23 : b 3 ≤ b 2 := hanti 2 3 (by decide)
  have hb34 : b 4 ≤ b 3 := hanti 3 4 (by decide)
  have hb45 : b 5 ≤ b 4 := hanti 4 5 (by decide)
  have hb56 : b 6 ≤ b 5 := hanti 5 6 (by decide)
  have hb67 : b 7 ≤ b 6 := hanti 6 7 (by decide)
  have hb78 : b 8 ≤ b 7 := hanti 7 8 (by decide)
  have hsum_eq : ∑ i : Fin 9, b i = b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 + b 8 := by
    simp [Fin.sum_univ_succ]; ring
  rw [hsum_eq] at hF
  have ha_nat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
  let rb0 : Fin 9 → ℤ := fun i => if i.1 < 4 then 1 else 0
  let rb1 : Fin 9 → ℤ := fun i => if i.1 < 5 then 1 else -1
  let rb2 : Fin 9 → ℤ := fun i => if i.1 < 2 then 2 else 1
  let rb3 : Fin 9 → ℤ := fun _ => 2
  let rb4 : Fin 9 → ℤ := fun i => if i.1 < 3 then 3 else 1
  let rb5 : Fin 9 → ℤ := fun i => if i.1 = 0 then 5 else 3
  have hR0' : IsRayEffective 5 9 1 rb0 := by
    convert hR0 using 1; ext i; fin_cases i <;> rfl
  have hR1' : IsRayEffective 5 9 1 rb1 := by
    convert hR1 using 1; ext i; fin_cases i <;> rfl
  have hR2' : IsRayEffective 5 9 2 rb2 := by
    convert hR2 using 1; ext i; fin_cases i <;> rfl
  have hR3' : IsRayEffective 5 9 3 rb3 := by
    convert hR3 using 1; ext i; fin_cases i <;> rfl
  have hR4' : IsRayEffective 5 9 3 rb4 := by
    convert hR4 using 1; ext i; fin_cases i <;> rfl
  have hR5' : IsRayEffective 5 9 5 rb5 := by
    convert hR5 using 1; ext i; fin_cases i <;> rfl
  have hsolve : ∀ (c0 c1 c2 c3 c4 c5 : ℤ),
      0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 → 0 ≤ c4 → 0 ≤ c5 →
      60 * a = c0 + c1 + 2 * c2 + 3 * c3 + 3 * c4 + 5 * c5 →
      (∀ i : Fin 9, 60 * b i ≤
        c0 * rb0 i + c1 * rb1 i + c2 * rb2 i + c3 * rb3 i + c4 * rb4 i + c5 * rb5 i) →
      IsRayEffective 5 9 (60 * a.toNat) (fun i => 60 * b i) := by
    intro c0 c1 c2 c3 c4 c5 h0 h1 h2 h3 h4 h5 ha_eq hb_le
    refine isRayEffective_mono hb_le ?_
    have ha_nat_eq : 60 * a.toNat =
        c0.toNat * 1 + (c1.toNat * 1 + (c2.toNat * 2 + (c3.toNat * 3 + (c4.toNat * 3 + c5.toNat * 5)))) := by
      zify
      rw [ha_nat, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
        Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h4, Int.toNat_of_nonneg h5]
      linarith [ha_eq]
    have hb_fn_eq : (fun i : Fin 9 =>
        c0 * rb0 i + c1 * rb1 i + c2 * rb2 i + c3 * rb3 i + c4 * rb4 i + c5 * rb5 i) =
        fun i : Fin 9 =>
          (c0.toNat : ℤ) * rb0 i + ((c1.toNat : ℤ) * rb1 i + ((c2.toNat : ℤ) * rb2 i +
            ((c3.toNat : ℤ) * rb3 i + ((c4.toNat : ℤ) * rb4 i + (c5.toNat : ℤ) * rb5 i)))) := by
      ext i
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
        Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h4, Int.toNat_of_nonneg h5]
      ring
    rw [ha_nat_eq, hb_fn_eq]
    exact isRayEffective_add (isRayEffective_nsmul c0.toNat hR0')
      (isRayEffective_add (isRayEffective_nsmul c1.toNat hR1')
        (isRayEffective_add (isRayEffective_nsmul c2.toNat hR2')
          (isRayEffective_add (isRayEffective_nsmul c3.toNat hR3')
            (isRayEffective_add (isRayEffective_nsmul c4.toNat hR4')
              (isRayEffective_nsmul c5.toNat hR5')))))
  have hb0_le := hle 0
  by_cases hs0 : 2 * a ≤ b 4 - b 5
  · refine hsolve 0 (60 * a) 0 0 0 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)
      (by apply forall_fin9 <;> (dsimp only [rb0, rb1, rb2, rb3, rb4, rb5]; norm_num; omega))
  · by_cases hs1 : 2 * a + b 4 + b 5 ≤ 2 * b 3
    · refine hsolve (60 * a - 30 * b 4 + 30 * b 5) (30 * b 4 - 30 * b 5) 0 0 0 0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)
        (by apply forall_fin9 <;> (dsimp only [rb0, rb1, rb2, rb3, rb4, rb5]; norm_num; omega))
    · by_cases hs2 : 2 * a + b 3 + b 4 + b 5 ≤ 3 * b 2
      · refine hsolve (60 * b 3 - 60 * b 4) (30 * b 4 - 30 * b 5) 0 0
          (20 * a - 20 * b 3 + 10 * b 4 + 10 * b 5) 0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)
          (by apply forall_fin9 <;> (dsimp only [rb0, rb1, rb2, rb3, rb4, rb5]; norm_num; omega))
      · by_cases hs3 : 2 * a + b 2 + b 3 + b 4 + b 5 ≤ 4 * b 1
        · refine hsolve (60 * b 3 - 60 * b 4) (30 * b 4 - 30 * b 5)
            (30 * a - 45 * b 2 + 15 * b 3 + 15 * b 4 + 15 * b 5) 0 (30 * b 2 - 30 * b 3) 0
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)
            (by apply forall_fin9 <;> (dsimp only [rb0, rb1, rb2, rb3, rb4, rb5]; norm_num; omega))
        · by_cases hs4 : 2 * a + b 1 + b 2 + b 3 + b 4 + b 5 ≤ 5 * b 0
          · refine hsolve (60 * b 3 - 60 * b 4) (30 * b 4 - 30 * b 5) (60 * b 1 - 60 * b 2) 0
              (30 * b 2 - 30 * b 3) (12 * a - 24 * b 1 + 6 * b 2 + 6 * b 3 + 6 * b 4 + 6 * b 5)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)
              (by apply forall_fin9 <;> (dsimp only [rb0, rb1, rb2, rb3, rb4, rb5]; norm_num; omega))
          · refine hsolve (60 * b 3 - 60 * b 4) (30 * b 4 - 30 * b 5) (60 * b 1 - 60 * b 2)
              (20 * a - 50 * b 0 + 10 * b 1 + 10 * b 2 + 10 * b 3 + 10 * b 4 + 10 * b 5)
              (30 * b 2 - 30 * b 3) (30 * b 0 - 30 * b 1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)
              (by apply forall_fin9 <;> (dsimp only [rb0, rb1, rb2, rb3, rb4, rb5]; norm_num; omega))

/-! ## Part 7: Cremona reduction & Main theorem -/

def cremonaDiv {s : ℕ} (n : ℕ) (I : Finset (Fin s)) (x : ℤ × (Fin s → ℤ)) :
    ℤ × (Fin s → ℤ) :=
  let α := ((n : ℤ) - 1) * x.1 - ∑ i ∈ I, x.2 i
  (x.1 + α, fun i => if i ∈ I then x.2 i + α else x.2 i)

def zpairing {s : ℕ} (x c : ℤ × (Fin s → ℤ)) : ℤ :=
  x.1 * c.1 - ∑ i, x.2 i * c.2 i

lemma zpairing_cremonaDiv {s : ℕ} (n : ℕ) (I : Finset (Fin s)) (x c : ℤ × (Fin s → ℤ)) :
    zpairing (cremonaDiv n I x) c = zpairing x (cremona n I c) := by
  unfold zpairing cremonaDiv cremona
  dsimp only
  set α : ℤ := ((n : ℤ) - 1) * x.1 - ∑ i ∈ I, x.2 i
  set β : ℤ := c.1 - ∑ i ∈ I, c.2 i
  have h1 : (∑ i : Fin s, (if i ∈ I then x.2 i + α else x.2 i) * c.2 i) =
      (∑ i, x.2 i * c.2 i) + α * ∑ i ∈ I, c.2 i := by
    have hsplit : ∀ i : Fin s, (if i ∈ I then x.2 i + α else x.2 i) * c.2 i =
        x.2 i * c.2 i + if i ∈ I then α * c.2 i else 0 := by
      intro i; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum]
  have h2 : (∑ i : Fin s, x.2 i * (if i ∈ I then c.2 i + β else c.2 i)) =
      (∑ i, x.2 i * c.2 i) + β * ∑ i ∈ I, x.2 i := by
    have hsplit : ∀ i : Fin s, x.2 i * (if i ∈ I then c.2 i + β else c.2 i) =
        x.2 i * c.2 i + if i ∈ I then x.2 i * β else 0 := by
      intro i; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_mul]
    ring
  rw [h1, h2]
  have hα : ∑ i ∈ I, x.2 i = ((n : ℤ) - 1) * x.1 - α := by ring
  have hβ : ∑ i ∈ I, c.2 i = c.1 - β := by ring
  rw [hα, hβ]
  ring

lemma zpairing_cremonaDiv_F {s : ℕ} (n : ℕ) (I : Finset (Fin s)) (hI : I.card = n + 1)
    (x : ℤ × (Fin s → ℤ)) :
    zpairing (cremonaDiv n I x) ((n : ℤ) + 1, fun _ => 1) =
      zpairing x ((n : ℤ) + 1, fun _ => 1) := by
  rw [zpairing_cremonaDiv]
  have hF : cremona n I ((n : ℤ) + 1, fun _ => 1) = ((n : ℤ) + 1, fun _ => 1) := by
    unfold cremona
    dsimp only
    have hsum : (∑ i ∈ I, (1 : ℤ)) = (n : ℤ) + 1 := by
      simp [Finset.sum_const, hI]
    rw [hsum]
    simp
  rw [hF]

lemma cremonaDiv_invol {s : ℕ} (n : ℕ) (I : Finset (Fin s)) (hI : I.card = n + 1)
    (x : ℤ × (Fin s → ℤ)) : cremonaDiv n I (cremonaDiv n I x) = x := by
  unfold cremonaDiv
  dsimp only
  set α : ℤ := ((n : ℤ) - 1) * x.1 - ∑ i ∈ I, x.2 i
  have hsum : (∑ i ∈ I, (if i ∈ I then x.2 i + α else x.2 i)) = (∑ i ∈ I, x.2 i) + ((n : ℤ) + 1) * α := by
    have h1 : (∑ i ∈ I, (if i ∈ I then x.2 i + α else x.2 i)) = ∑ i ∈ I, (x.2 i + α) :=
      Finset.sum_congr rfl (fun i hi => if_pos hi)
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hI]
    push_cast; ring
  rw [hsum]
  have hα' : ((n : ℤ) - 1) * (x.1 + α) - ((∑ i ∈ I, x.2 i) + ((n : ℤ) + 1) * α) = -α := by
    simp only [α]; ring
  ext1
  · dsimp only; rw [hα']; ring
  · ext i; dsimp only; by_cases hi : i ∈ I <;> simp [hi, hα']

lemma cremonaDiv_smul {s : ℕ} (n : ℕ) (I : Finset (Fin s)) (M : ℕ) (x : ℤ × (Fin s → ℤ)) :
    cremonaDiv n I ((M : ℤ) * x.1, fun i => (M : ℤ) * x.2 i) =
      ((M : ℤ) * (cremonaDiv n I x).1, fun i => (M : ℤ) * (cremonaDiv n I x).2 i) := by
  unfold cremonaDiv
  dsimp only
  have hsum : (∑ i ∈ I, (M : ℤ) * x.2 i) = (M : ℤ) * ∑ i ∈ I, x.2 i := (Finset.mul_sum _ _ _).symm
  ext1
  · dsimp only; rw [hsum]; ring
  · ext i; dsimp only; by_cases hi : i ∈ I <;> simp [hi, hsum] <;> ring

lemma reduction_rayEffective {n s : ℕ} (hns : (n = 5 ∧ s = 9) ∨ (n = 3 ∧ s = 8)) :
    ∀ (k : ℕ) (x : ℤ × (Fin s → ℤ)), x.1.toNat = k →
      0 ≤ zpairing x ((n : ℤ) + 1, fun _ => 1) →
      (∀ c : CurveClass s, IsWeylLine n s c → 0 ≤ zpairing x c) →
      ∃ M : ℕ, 0 < M ∧ IsRayEffective n s (M * k) (fun i => (M : ℤ) * x.2 i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hxk hF hW
    have hx0 : 0 ≤ x.1 := by
      have := hW _ IsWeylLine.line
      simpa [zpairing] using this
    have hn2 : 2 ≤ n := by rcases hns with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    by_cases hred : ∃ I : Finset (Fin s), I.card = n + 1 ∧ ((n : ℤ) - 1) * x.1 < ∑ i ∈ I, x.2 i
    · obtain ⟨I, hI, hlt⟩ := hred
      let x' := cremonaDiv n I x
      have hx'F : 0 ≤ zpairing x' ((n : ℤ) + 1, fun _ => 1) := by
        simpa [x', zpairing_cremonaDiv_F n I hI] using hF
      have hx'W : ∀ c : CurveClass s, IsWeylLine n s c → 0 ≤ zpairing x' c := by
        intro c hc
        simpa [x', zpairing_cremonaDiv] using hW (cremona n I c) (IsWeylLine.step I c hI hc)
      have hx'0 : 0 ≤ x'.1 := by
        have := hx'W _ IsWeylLine.line
        simpa [zpairing] using this
      have hx'_lt : x'.1 < x.1 := by
        dsimp only [x', cremonaDiv]
        omega
      have hk'_lt : x'.1.toNat < k := by omega
      obtain ⟨M, hMpos, hMeff⟩ := ih x'.1.toNat hk'_lt x' rfl hx'F hx'W
      refine ⟨M, hMpos, ?_⟩
      have hMx : ((M : ℤ) * x.1, fun i => (M : ℤ) * x.2 i) =
          cremonaDiv n I ((M : ℤ) * x'.1, fun i => (M : ℤ) * x'.2 i) := by
        rw [← cremonaDiv_smul, cremonaDiv_invol n I hI]
      have hsum_eq : (M : ℤ) * x.1 = (n : ℤ) * ↑(M * x'.1.toNat) - ∑ i ∈ I, (M : ℤ) * x'.2 i := by
        have hfirst := congr_arg Prod.fst hMx
        simp only [cremonaDiv] at hfirst
        have hx'nat : (x'.1.toNat : ℤ) = x'.1 := Int.toNat_of_nonneg hx'0
        push_cast
        rw [hx'nat, hfirst]
        ring
      have hcrem_eff := cremona_isRayEffective hn2 I hI
        (a' := M * x'.1.toNat) (b' := fun i => (M : ℤ) * x'.2 i) ?_ hMeff
      · have heq1 : ((n : ℤ) * ↑(M * x'.1.toNat) - ∑ i ∈ I, (M : ℤ) * x'.2 i).toNat = M * k := by
          have hxnat : (x.1.toNat : ℤ) = x.1 := Int.toNat_of_nonneg hx0
          rw [← hsum_eq]
          rw [show (M : ℤ) * x.1 = ((M * k : ℕ) : ℤ) by push_cast; rw [← hxk, hxnat]]
          exact Int.toNat_natCast (M * k)
        have heq2 : (fun i => if i ∈ I then (M : ℤ) * x'.2 i +
              (((n : ℤ) - 1) * ↑(M * x'.1.toNat) - ∑ j ∈ I, (M : ℤ) * x'.2 j)
            else (M : ℤ) * x'.2 i) = fun i => (M : ℤ) * x.2 i := by
          ext i
          have hsec := congr_fun (congr_arg Prod.snd hMx) i
          simp only [cremonaDiv] at hsec
          have hx'nat : (x'.1.toNat : ℤ) = x'.1 := Int.toNat_of_nonneg hx'0
          push_cast; rw [hx'nat]; exact hsec.symm
        rwa [heq1, heq2] at hcrem_eff
      · rw [← hsum_eq]
        exact mul_nonneg (Int.natCast_nonneg M) hx0
    · push_neg at hred
      have hle : ∀ i, x.2 i ≤ x.1 := by
        intro i
        have := hW _ (IsWeylLine.lineThrough i)
        simpa [zpairing] using this
      have hF_le : ∑ i, x.2 i ≤ ((n : ℤ) + 1) * x.1 := by
        simp only [zpairing, mul_one] at hF
        linarith
      let σ : Equiv.Perm (Fin s) := Tuple.sort (fun i => -x.2 i)
      have hanti : ∀ i j : Fin s, i ≤ j → x.2 (σ j) ≤ x.2 (σ i) := by
        intro i j hij
        have := Tuple.monotone_sort (fun i => -x.2 i) hij
        simpa [σ] using this
      have hF_perm : ∑ i, x.2 (σ i) ≤ ((n : ℤ) + 1) * x.1 := by
        rwa [Equiv.sum_comp σ (fun i => x.2 i)]
      have hcrem_perm : ∀ I : Finset (Fin s), I.card = n + 1 →
          ∑ i ∈ I, x.2 (σ i) ≤ ((n : ℤ) - 1) * x.1 := by
        intro I hI
        have hImap : (I.map σ.toEmbedding).card = n + 1 := by simp [hI]
        have := hred (I.map σ.toEmbedding) hImap
        simpa [Finset.sum_map] using this
      rcases hns with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hcrem5 : x.2 (σ 0) + x.2 (σ 1) + x.2 (σ 2) + x.2 (σ 3) + x.2 (σ 4) + x.2 (σ 5) ≤
            4 * x.1 := by
          let I6 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
          have hI6 : I6.card = 6 := by decide
          have h1 := hcrem_perm I6 hI6
          dsimp only [I6] at h1
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton] at h1
          norm_num at h1
          linarith
        have hch := chamber_5_9 hx0 (fun i => hle (σ i)) hanti hcrem5
          (by norm_num at hF_perm; exact hF_perm)
        refine ⟨60, by decide, ?_⟩
        rw [← hxk]
        exact isRayEffective_perm σ hch
      · have hcrem3 : x.2 (σ 0) + x.2 (σ 1) + x.2 (σ 2) + x.2 (σ 3) ≤ 2 * x.1 := by
          let I4 : Finset (Fin 8) := {0, 1, 2, 3}
          have hI4 : I4.card = 4 := by decide
          have h1 := hcrem_perm I4 hI4
          dsimp only [I4] at h1
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton] at h1
          norm_num at h1
          linarith
        have hch := chamber_3_8 hx0 (fun i => hle (σ i)) hanti hcrem3
          (by norm_num at hF_perm; exact hF_perm)
        refine ⟨12, by decide, ?_⟩
        rw [← hxk]
        exact isRayEffective_perm σ hch

end

end OMA.P_arxiv_2410_18008_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18008_c2.main := by
  intro n s hns p hp d m hF hW ε hε
  obtain ⟨N₀, a₀, b₀, hN₀_pos, ha₀_diff, hb₀_diff, hF_int, hW_int⟩ :=
    OMA.P_arxiv_2410_18008_c2.approx_rational hns hF hW hε
  have hF_z : 0 ≤ OMA.P_arxiv_2410_18008_c2.zpairing ((a₀ : ℤ), b₀) ((n : ℤ) + 1, fun _ => 1) := by
    simp only [OMA.P_arxiv_2410_18008_c2.zpairing, mul_one]
    rw [mul_comm]
    linarith
  have hW_z : ∀ c : CurveClass s, IsWeylLine n s c →
      0 ≤ OMA.P_arxiv_2410_18008_c2.zpairing ((a₀ : ℤ), b₀) c := by
    intro c hc
    simp only [OMA.P_arxiv_2410_18008_c2.zpairing]
    linarith [hW_int c hc]
  obtain ⟨M, hMpos, hMeff⟩ :=
    OMA.P_arxiv_2410_18008_c2.reduction_rayEffective hns a₀ ((a₀ : ℤ), b₀) rfl hF_z hW_z
  refine ⟨M * N₀, M * a₀, fun i => (M : ℤ) * b₀ i, Nat.mul_pos hMpos hN₀_pos, hMeff p hp, ?_, ?_⟩
  · have hMreal : (M : ℝ) ≠ 0 := by positivity
    have hN₀real : (N₀ : ℝ) ≠ 0 := by positivity
    rw [show ((M * a₀ : ℕ) : ℝ) / (M * N₀ : ℕ) = (a₀ : ℝ) / N₀ by
      push_cast; field_simp [hMreal, hN₀real]]
    exact ha₀_diff
  · intro i
    dsimp only
    have hMreal : (M : ℝ) ≠ 0 := by positivity
    have hN₀real : (N₀ : ℝ) ≠ 0 := by positivity
    rw [show (((M : ℤ) * b₀ i : ℤ) : ℝ) / ((M * N₀ : ℕ) : ℝ) = (b₀ i : ℝ) / (N₀ : ℝ) by
      push_cast; field_simp [hMreal, hN₀real]]
    exact hb₀_diff i
