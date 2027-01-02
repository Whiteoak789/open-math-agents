import OMAStatements.S_arxiv_2607_25760_c2
import Mathlib

open OMA.S_arxiv_2607_25760_c2

namespace OMA.P_arxiv_2607_25760_c2
open Polynomial Finset

noncomputable def mu (a b : ℝ) (n : ℕ) : ℂ :=
  ∏ s ∈ range n, (((a : ℂ) + 1 + s) / ((a : ℂ) + b + 2 + s))

lemma ne_of_pos_cast {x : ℂ} (r : ℝ) (h : x = (r : ℂ)) (hr : 0 < r) : x ≠ 0 := by
  rw [h]; exact_mod_cast hr.ne'

lemma mu_zero (a b : ℝ) : mu a b 0 = 1 := by simp [mu]

lemma den_ne {a b : ℝ} (h : 0 < a + b + 2) (n : ℕ) : (a : ℂ) + b + 2 + n ≠ 0 :=
  ne_of_pos_cast (a + b + 2 + n) (by push_cast; ring) (by positivity)

lemma mu_succ {a b : ℝ} (h : 0 < a + b + 2) (n : ℕ) :
    ((a : ℂ) + b + 2 + n) * mu a b (n + 1) = ((a : ℂ) + 1 + n) * mu a b n := by
  have := den_ne h n
  rw [mu, prod_range_succ, ← mu]
  field_simp

noncomputable def Lf (a b : ℝ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun n => (mu a b n) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))

lemma Lf_monomial (a b : ℝ) (n : ℕ) (c : ℂ) : Lf a b (monomial n c) = c * mu a b n := by
  simp [Lf, Polynomial.lsum_apply, Polynomial.sum_monomial_index, mul_comm]

noncomputable def delta (a b : ℝ) (q : ℂ[X]) : ℂ[X] :=
  X * (1 - X) * derivative q + (C ((a : ℂ) + 1) - C ((a : ℂ) + b + 2) * X) * q

lemma Lf_delta {a b : ℝ} (h : 0 < a + b + 2) (q : ℂ[X]) : Lf a b (delta a b q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    have : delta a b (p + q) = delta a b p + delta a b q := by simp only [delta, derivative_add]; ring
    rw [this, map_add, hp, hq, add_zero]
  | monomial n c =>
    have e : delta a b (monomial n c) = monomial n (c * (a + 1 + n)) -
        monomial (n + 1) (c * (a + b + 2 + n)) := by
      rcases n with _ | n
      · simp only [delta, ← C_mul_X_pow_eq_monomial, derivative_C_mul, derivative_X_pow]
        simp only [map_add, map_mul, Nat.cast_zero, C_0]
        simp; ring
      · simp only [delta, ← C_mul_X_pow_eq_monomial, derivative_C_mul, derivative_X_pow]
        simp only [map_add, map_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        ring
    rw [e, map_sub, Lf_monomial, Lf_monomial]
    linear_combination (-c) * mu_succ h n

noncomputable def Dj (a b : ℝ) (q : ℂ[X]) : ℂ[X] := delta a b (derivative q)

lemma Lf_parts {a b : ℝ} (h : 0 < a + b + 2) (f g : ℂ[X]) :
    Lf a b (f * delta a b g) = - Lf a b (X * (1 - X) * (derivative f * g)) := by
  have := Lf_delta h (f * g)
  have e : delta a b (f * g) = f * delta a b g + X * (1 - X) * (derivative f * g) := by
    simp only [delta, derivative_mul]; ring
  rw [e, map_add] at this
  linear_combination this

lemma Lf_symm {a b : ℝ} (h : 0 < a + b + 2) (f g : ℂ[X]) :
    Lf a b (f * Dj a b g) = Lf a b (Dj a b f * g) := by
  rw [Dj, Lf_parts h, mul_comm (Dj a b f) g, Dj, Lf_parts h, mul_comm (derivative f)]

noncomputable def jac (a b : ℝ) (n : ℕ) : ℂ[X] :=
  ∑ i ∈ range (n + 1), monomial i (jacobiCoeff n a b i : ℂ)

lemma jac_coeff (a b : ℝ) (n i : ℕ) : (jac a b n).coeff i = (jacobiCoeff n a b i : ℂ) := by
  simp only [jac, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · simp [jacobiCoeff, Nat.choose_eq_zero_of_lt (by omega : n < i)]

lemma jac_natDegree (a b : ℝ) (n : ℕ) : (jac a b n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [jac_coeff]
  simp [jacobiCoeff, Nat.choose_eq_zero_of_lt hi]

lemma jac_lead {a b : ℝ} (ha : -1 < a) (h : 0 < a + b + 2) (n : ℕ) : (jac a b n).coeff n ≠ 0 := by
  rw [jac_coeff]
  norm_cast
  simp only [jacobiCoeff, Nat.choose_self, Nat.cast_one, mul_one]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.2 fun s hs => ?_)
  have hs' := mem_range.1 hs
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  exact div_ne_zero (by linarith) (by linarith)

lemma jacobiCoeff_succ {a b : ℝ} (ha : -1 < a) (n i : ℕ) :
    ((i : ℝ) + 1) * (i + a + 1) * jacobiCoeff n a b (i + 1) =
      -((n : ℝ) - i) * (n + a + b + 1 + i) * jacobiCoeff n a b i := by
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h3 : a + 1 + i ≠ 0 := by linarith
  have hc : ((i : ℝ) + 1) * (n.choose (i + 1) : ℝ) = ((n : ℝ) - i) * n.choose i := by
    rcases le_or_gt i n with hi | hi
    · have := Nat.choose_succ_right_eq n i
      have h' : ((n.choose (i + 1) : ℝ)) * (i + 1) = n.choose i * ((n - i : ℕ) : ℝ) := by
        exact_mod_cast this
      rw [Nat.cast_sub hi] at h'
      linarith
    · simp [Nat.choose_eq_zero_of_lt hi, Nat.choose_eq_zero_of_lt (by omega : n < i + 1)]
  simp only [jacobiCoeff, prod_range_succ, pow_succ]
  generalize ∏ s ∈ range i, (((n : ℝ) + a + b + 1 + s) / (a + 1 + s)) = P
  have e : (i + a + 1) * (((n : ℝ) + a + b + 1 + i) / (a + 1 + i)) = n + a + b + 1 + i := by
    field_simp; ring
  linear_combination (-(-1) ^ i * P * (i + a + 1) * (((n : ℝ) + a + b + 1 + i) / (a + 1 + i))) * hc
    + (-(-1) ^ i * P * ((n : ℝ) - i) * n.choose i) * e

lemma coeff_Dj (a b : ℝ) (q : ℂ[X]) (i : ℕ) : (Dj a b q).coeff i =
    ((i : ℂ) + 1) * (i + a + 1) * q.coeff (i + 1) - i * (i + a + b + 1) * q.coeff i := by
  have e : Dj a b q = X * derivative (derivative q) - X * (X * derivative (derivative q)) +
      C ((a : ℂ) + 1) * derivative q - C ((a : ℂ) + b + 2) * (X * derivative q) := by
    simp only [Dj, delta]; ring
  rw [e]
  rcases i with _ | _ | i
  · simp [coeff_derivative]
  · simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_X_mul_zero, coeff_C_mul, coeff_derivative]
    push_cast; ring
  · simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative]
    push_cast; ring

lemma Dj_jac {a b : ℝ} (ha : -1 < a) (n : ℕ) :
    Dj a b (jac a b n) = C (-((n : ℂ) * (n + a + b + 1))) * jac a b n := by
  ext i
  rw [coeff_Dj, coeff_C_mul, jac_coeff, jac_coeff]
  have := congrArg (fun x : ℝ => (x : ℂ)) (jacobiCoeff_succ (b := b) ha n i)
  push_cast at this
  linear_combination this

lemma jac_orth {a b : ℝ} (ha : -1 < a) (h : 0 < a + b + 2) {n l : ℕ} (hnl : n ≠ l) :
    Lf a b (jac a b n * jac a b l) = 0 := by
  have := Lf_symm h (jac a b n) (jac a b l)
  rw [Dj_jac ha, Dj_jac ha] at this
  have e1 : jac a b n * (C (-((l : ℂ) * (l + a + b + 1))) * jac a b l) =
    (-((l : ℂ) * (l + a + b + 1))) • (jac a b n * jac a b l) := by rw [smul_eq_C_mul]; ring
  have e2 : (C (-((n : ℂ) * (n + a + b + 1))) * jac a b n) * jac a b l =
    (-((n : ℂ) * (n + a + b + 1))) • (jac a b n * jac a b l) := by rw [smul_eq_C_mul]; ring
  rw [e1, e2, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
  have h1 : ((n : ℂ) - l) * ((n : ℂ) + l + a + b + 1) * Lf a b (jac a b n * jac a b l) = 0 := by
    linear_combination this
  have h2 : ((n : ℂ) - l) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hnl)
  have h4 : (1 : ℝ) ≤ n + l := by exact_mod_cast (by omega : 1 ≤ n + l)
  have h3 : ((n : ℂ) + l + a + b + 1) ≠ 0 :=
    ne_of_pos_cast (n + l + a + b + 1) (by push_cast; ring) (by linarith)
  simpa [h2, h3] using h1

lemma Lf_shift {a b : ℝ} (h : 0 < a + b + 2) (g : ℂ[X]) : Lf a b (X * (1 - X) * g) =
    (((a : ℂ) + 1) * (b + 1) / ((a + b + 2) * (a + b + 3))) * Lf (a + 1) (b + 1) g := by
  have h0 : (a : ℂ) + b + 2 ≠ 0 := by simpa using den_ne h 0
  have h1 : (a : ℂ) + b + 3 ≠ 0 := by
    have := den_ne h 1
    intro h'; apply this; push_cast; linear_combination h'
  have hm : ∀ n : ℕ, mu a b (n + 1) * (((a : ℂ) + b + 2) * (a + b + 3)) =
      ((a : ℂ) + 1) * (a + b + 3 + n) * mu (a + 1) (b + 1) n := by
    intro n
    induction n with
    | zero =>
      have e1 := mu_succ h 0
      rw [mu_zero] at e1
      rw [mu_zero]
      push_cast at e1 ⊢
      linear_combination ((a : ℂ) + b + 3) * e1
    | succ n ih =>
      have e1 := mu_succ h (n + 1)
      have e2 := mu_succ (a := a + 1) (b := b + 1) (by linarith) n
      have h3 := den_ne h (n + 1)
      push_cast at e1 e2 h3 ⊢
      refine mul_left_cancel₀ h3 ?_
      linear_combination (((a : ℂ) + b + 2) * (a + b + 3)) * e1 + ((a : ℂ) + 1 + (n + 1)) * ih
        - ((a : ℂ) + b + 2 + (n + 1)) * (a + 1) * e2
  have key : ∀ n, mu a b (n + 1) - mu a b (n + 2) =
      (((a : ℂ) + 1) * (b + 1) / ((a + b + 2) * (a + b + 3))) * mu (a + 1) (b + 1) n := by
    intro n
    have e1 := mu_succ h (n + 1)
    have h3 := den_ne h (n + 1)
    have e2 := hm n
    push_cast at e1 h3
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h0 h1)]
    refine mul_left_cancel₀ h3 ?_
    linear_combination (-((a : ℂ) + b + 2) * (a + b + 3)) * e1 + ((b : ℂ) + 1) * e2
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]; ring
  | monomial n c =>
    have e : X * (1 - X) * monomial n c = monomial (n + 1) c - monomial (n + 2) c := by
      simp only [← C_mul_X_pow_eq_monomial]; ring
    rw [e, map_sub, Lf_monomial, Lf_monomial, Lf_monomial]
    linear_combination c * key n

lemma rodrigues (n : ℕ) : ∀ a b : ℝ, -1 < a → -1 < b → ∃ q : ℂ[X], ∃ c : ℂ, c ≠ 0 ∧
    q.natDegree ≤ n ∧ ∀ f, Lf a b (q * f) = c * Lf (a + n) (b + n) (derivative^[n] f) := by
  induction n with
  | zero => intro a b _ _; exact ⟨1, 1, one_ne_zero, by simp, by simp⟩
  | succ n ih =>
    intro a b ha hb
    obtain ⟨q, c, hc, hq, hf⟩ := ih (a + 1) (b + 1) (by linarith) (by linarith)
    have h : 0 < a + b + 2 := by linarith
    refine ⟨delta a b q, -(((a : ℂ) + 1) * (b + 1) / ((a + b + 2) * (a + b + 3))) * c, ?_, ?_, ?_⟩
    · refine mul_ne_zero (neg_ne_zero.2 (div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_))) hc
      · exact ne_of_pos_cast (a + 1) (by push_cast; ring) (by linarith)
      · exact ne_of_pos_cast (b + 1) (by push_cast; ring) (by linarith)
      · exact ne_of_pos_cast (a + b + 2) (by push_cast; ring) (by linarith)
      · exact ne_of_pos_cast (a + b + 3) (by push_cast; ring) (by linarith)
    · rw [delta]
      refine natDegree_add_le_of_degree_le ?_ ?_
      · rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
        · rw [eq_C_of_natDegree_eq_zero h0]; simp
        · have h1 : (derivative q).natDegree ≤ n - 1 := (natDegree_derivative_le q).trans (by omega)
          have h2 : (X * (1 - X) : ℂ[X]).natDegree ≤ 2 := by compute_degree
          refine natDegree_mul_le.trans ?_
          omega
      · have h2 : (C ((a : ℂ) + 1) - C ((a : ℂ) + b + 2) * X : ℂ[X]).natDegree ≤ 1 := by compute_degree
        refine natDegree_mul_le.trans ?_
        omega
    · intro f
      rw [mul_comm, Lf_parts h, Lf_shift h, mul_comm (derivative f), hf, Function.iterate_succ_apply]
      push_cast
      rw [show a + 1 + n = a + ((n : ℝ) + 1) by ring, show b + 1 + n = b + ((n : ℝ) + 1) by ring]
      ring

lemma perp_low {a b : ℝ} (ha : -1 < a) (h : 0 < a + b + 2) (g : ℂ[X]) (n : ℕ)
    (hg : ∀ l < n, Lf a b (g * jac a b l) = 0) :
    ∀ d ≤ n, ∀ f : ℂ[X], f.degree < d → Lf a b (g * f) = 0 := by
  intro d
  induction d with
  | zero => intro _ f hf; simp at hf; simp [hf]
  | succ d ih =>
    intro hd f hf
    have hl := jac_lead ha h d
    set t := f.coeff d / (jac a b d).coeff d with ht
    have h1 : (f - C t * jac a b d).degree < d := by
      rw [degree_lt_iff_coeff_zero]
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hi'
      · simp [ht, hl]
      · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((jac_natDegree a b d).trans_lt hi'),
          (degree_lt_iff_coeff_zero _ _).1 hf i (by omega)]; simp
    have h2 := ih (by omega) _ h1
    have e : g * f = g * (f - C t * jac a b d) + t • (g * jac a b d) := by
      rw [smul_eq_C_mul]; ring
    rw [e, map_add, h2, map_smul, hg d (by omega)]; simp

lemma jac_norm {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    Lf a b (jac a b n * jac a b n) ≠ 0 := by
  intro h0
  have h : 0 < a + b + 2 := by linarith
  obtain ⟨q, c, hc, hq, hf⟩ := rodrigues n a b ha hb
  have h1 : Lf a b (jac a b n * q) = 0 := by
    refine perp_low ha h _ (n + 1) ?_ (n + 1) le_rfl q ?_
    · intro l hl
      by_cases hln : n = l
      · subst hln; exact h0
      · exact jac_orth ha h hln
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hq)
  rw [mul_comm, hf] at h1
  have e : derivative^[n] (jac a b n) = C ((jac a b n).coeff n * (n.factorial : ℂ)) := by
    ext i
    rw [coeff_iterate_derivative]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [Nat.descFactorial_self, mul_comm]
    · rw [coeff_eq_zero_of_natDegree_lt ((jac_natDegree a b n).trans_lt (by omega)), coeff_C_ne_zero (by omega)]
      simp
  rw [e, ← monomial_zero_left, Lf_monomial, mu_zero] at h1
  have := jac_lead ha h n
  simp [hc, this, Nat.factorial_ne_zero] at h1

end OMA.P_arxiv_2607_25760_c2

namespace OMA.P_arxiv_2607_25760_c2
open Polynomial Finset

noncomputable def psi {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (c : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun i => (if m ≤ i + c + 1 then completeSymm M (i + c + 1 - m) else 0) •
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ))

lemma psi_monomial {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (c i : ℕ) (x : ℂ) :
    psi M c (monomial i x) =
      x * (if m ≤ i + c + 1 then completeSymm M (i + c + 1 - m) else 0) := by
  rw [psi, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm]
  · simp

lemma rev_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : M.charpolyRev.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]

lemma completeSymm_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : completeSymm M 0 = 1 := by
  rw [completeSymm, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    Polynomial.constantCoeff_coe, rev_zero, inv_one]

lemma psi_charpoly {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (c l : ℕ) :
    psi M c (X ^ l * M.charpoly) = 0 := by
  set N := l + c + 1 with hN
  have h1 : (M.charpolyRev : PowerSeries ℂ) * (M.charpolyRev : PowerSeries ℂ)⁻¹ = 1 := by
    refine PowerSeries.mul_inv_cancel _ ?_
    rw [Polynomial.constantCoeff_coe, rev_zero]; exact one_ne_zero
  have h2 := congrArg (PowerSeries.coeff N) h1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  have hdeg : M.charpoly.natDegree = m := by simp
  have hrev : ∀ s, M.charpolyRev.coeff s = if s ≤ m then M.charpoly.coeff (m - s) else 0 := by
    intro s
    rw [← Matrix.reverse_charpoly, coeff_reverse, hdeg]
    split_ifs with h
    · rw [revAt_le h]
    · rw [revAt_eq_self_of_lt (by omega)]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  have e : X ^ l * M.charpoly = ∑ i ∈ range (m + 1), monomial (l + i) (M.charpoly.coeff i) := by
    conv_lhs => rw [M.charpoly.as_sum_range, hdeg, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [X_pow_mul_monomial, add_comm]
  rw [e, map_sum]
  simp only [psi_monomial]
  rw [← sum_range_reflect]
  have A : ∑ j ∈ range (m + 1), M.charpoly.coeff (m + 1 - 1 - j) *
      (if m ≤ l + (m + 1 - 1 - j) + c + 1 then completeSymm M (l + (m + 1 - 1 - j) + c + 1 - m) else 0)
      = ∑ s ∈ range (m + N + 1), M.charpolyRev.coeff s *
        (if s ≤ N then completeSymm M (N - s) else 0) := by
    refine (sum_congr rfl fun s hs => ?_).trans (sum_subset (range_mono (by omega)) fun s _ hs => ?_)
    · have hs' := mem_range.1 hs
      rw [hrev, if_pos (show s ≤ m by omega), show m + 1 - 1 - s = m - s by omega]
      by_cases h : s ≤ N
      · rw [if_pos (show m ≤ l + (m - s) + c + 1 by omega), if_pos h,
          show l + (m - s) + c + 1 - m = N - s by omega]
      · rw [if_neg (show ¬ m ≤ l + (m - s) + c + 1 by omega), if_neg h]
    · rw [hrev, if_neg (show ¬ s ≤ m by simp at hs; omega), zero_mul]
  have B : ∑ k ∈ range N.succ, (PowerSeries.coeff k) (M.charpolyRev : PowerSeries ℂ) *
      (PowerSeries.coeff (N - k)) (M.charpolyRev : PowerSeries ℂ)⁻¹
      = ∑ s ∈ range (m + N + 1), M.charpolyRev.coeff s *
        (if s ≤ N then completeSymm M (N - s) else 0) := by
    refine (sum_congr rfl fun s hs => ?_).trans (sum_subset (range_mono (by omega)) fun s _ hs => ?_)
    · have hs' := mem_range.1 hs
      rw [if_pos (show s ≤ N by omega), Polynomial.coeff_coe, completeSymm]
    · rw [if_neg (show ¬ s ≤ N by simp at hs; omega), mul_zero]
  exact A.trans (B.symm.trans h2)

lemma pairing {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (ε : ι ≃ Fin N)
    (f : ι → (ℂ[X] →ₗ[ℂ] ℂ)) (v : ι → ℂ[X]) (hv : ∀ y, (v y).natDegree < N) :
    (Matrix.of fun x y => f x (v y)).det =
      (Matrix.of fun x z => f x (X ^ (ε z : ℕ))).det *
        (Matrix.of fun y z => (v y).coeff (ε z : ℕ)).det := by
  rw [← Matrix.det_transpose (Matrix.of fun y z => (v y).coeff (ε z : ℕ)), ← Matrix.det_mul]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  conv_lhs => rw [(v y).as_sum_range' N (hv y), map_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => f x (monomial i ((v y).coeff i))), ← ε.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

theorem key_det {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {m n : ℕ}
    (e : Fin m ⊕ Fin n ≃ Fin (m + n)) : ∃ K : ℂ, ∀ M : Matrix (Fin m) (Fin m) ℂ,
    (Matrix.of fun l c : Fin m => psi M c (jac a b (e (Sum.inl l)))).det =
      K * (Matrix.of fun i l : Fin n =>
        Lf a b (jac a b (e (Sum.inr i)) * (X ^ (l : ℕ) * M.charpoly))).det := by
  have h : 0 < a + b + 2 := by linarith
  set ε : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  set V1 := (Matrix.of fun (y z : Fin m ⊕ Fin n) => (jac a b (e y)).coeff (ε z : ℕ)).det
  set P : Matrix (Fin m) (Fin m) ℂ := (1 : Matrix (Fin m) (Fin m) ℂ).submatrix Fin.revPerm id with hP
  have hP0 : P.det ≠ 0 := by
    rw [hP, Matrix.det_permute]
    simp
  set NN := ∏ i : Fin n, Lf a b (jac a b (e (Sum.inr i)) * jac a b (e (Sum.inr i)))
  have hN0 : NN ≠ 0 := prod_ne_zero_iff.2 fun i _ => jac_norm ha hb _
  refine ⟨V1 / (P.det * NN), fun M => ?_⟩
  have hχ : M.charpoly.natDegree = m := by simp
  have hχm : M.charpoly.Monic := M.charpoly_monic
  set f : Fin m ⊕ Fin n → (ℂ[X] →ₗ[ℂ] ℂ) := Sum.elim (fun c => psi M c)
    (fun i => (Lf a b).comp (LinearMap.mulLeft ℂ (jac a b (e (Sum.inr i))))) with hf
  have E1 := pairing ε f (fun y => jac a b (e y))
    (fun y => (jac_natDegree a b _).trans_lt (e y).2)
  set v2 : Fin m ⊕ Fin n → ℂ[X] := Sum.elim (fun i => X ^ (m - 1 - (i : ℕ)))
    (fun l => X ^ (l : ℕ) * M.charpoly) with hv2
  have E2 := pairing ε f v2 (by
    rintro (i | l)
    · simp only [hv2, Sum.elim_inl, natDegree_X_pow]; have := i.2; omega
    · simp only [hv2, Sum.elim_inr]
      rw [natDegree_X_pow_mul _ hχm.ne_zero, hχ]; have := l.2; omega)
  have D1 : (Matrix.of fun x y => f x (jac a b (e y))).det =
      (Matrix.of fun l c : Fin m => psi M c (jac a b (e (Sum.inl l)))).det * NN := by
    have : (Matrix.of fun x y => f x (jac a b (e y))) = Matrix.fromBlocks
        (Matrix.of fun l c : Fin m => psi M c (jac a b (e (Sum.inl l)))).transpose
        (Matrix.of fun c i => psi M c (jac a b (e (Sum.inr i)))) 0
        (Matrix.diagonal fun i : Fin n => Lf a b (jac a b (e (Sum.inr i)) * jac a b (e (Sum.inr i)))) := by
      ext x y
      rcases x with x | x <;> rcases y with y | y
      · rfl
      · rfl
      · simp only [hf, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          LinearMap.comp_apply, LinearMap.mulLeft_apply]
        refine jac_orth ha h fun h' => ?_
        have := e.injective (Fin.ext h'); simp at this
      · simp only [hf, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
          LinearMap.comp_apply, LinearMap.mulLeft_apply]
        split_ifs with hxy
        · rw [hxy]
        · refine jac_orth ha h fun h' => hxy ?_
          have := e.injective (Fin.ext h'); simpa using this
    rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, Matrix.det_diagonal]
  have D2 : (Matrix.of fun x y => f x (v2 y)).det = (Matrix.of fun i l : Fin n =>
        Lf a b (jac a b (e (Sum.inr i)) * (X ^ (l : ℕ) * M.charpoly))).det := by
    have : (Matrix.of fun x y => f x (v2 y)) = Matrix.fromBlocks
        (Matrix.of fun c i : Fin m => psi M c (X ^ (m - 1 - (i : ℕ)))) 0
        (Matrix.of fun (i : Fin n) (l : Fin m) => Lf a b (jac a b (e (Sum.inr i)) * X ^ (m - 1 - (l : ℕ))))
        (Matrix.of fun i l : Fin n =>
          Lf a b (jac a b (e (Sum.inr i)) * (X ^ (l : ℕ) * M.charpoly))) := by
      ext x y
      rcases x with x | x <;> rcases y with y | y
      · rfl
      · simp only [hf, hv2, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        exact psi_charpoly M _ _
      · rfl
      · rfl
    rw [this, Matrix.det_fromBlocks_zero₁₂]
    have hT : (Matrix.of fun c i : Fin m => psi M c (X ^ (m - 1 - (i : ℕ)))).det = 1 := by
      have hT' : ∀ c i : Fin m, psi M c (X ^ (m - 1 - (i : ℕ))) =
          if (i : ℕ) ≤ c then completeSymm M (c - i) else 0 := by
        intro c i
        have := i.2
        rw [X_pow_eq_monomial, psi_monomial, one_mul]
        by_cases hh : (i : ℕ) ≤ c
        · rw [if_pos (by omega), if_pos hh]; congr 1; omega
        · rw [if_neg (by omega), if_neg hh]
      rw [Matrix.det_of_isLowerTriangular]
      · refine prod_eq_one fun i _ => ?_
        rw [Matrix.of_apply, hT']; simp [completeSymm_zero]
      · intro c i hci
        rw [Matrix.of_apply, hT', if_neg]
        have : c < i := hci
        exact not_le.2 this
    rw [hT, one_mul]
  have D3 : (Matrix.of fun y z => (v2 y).coeff (ε z : ℕ)).det = P.det := by
    have : (Matrix.of fun y z => (v2 y).coeff (ε z : ℕ)) = Matrix.fromBlocks P 0
        (Matrix.of fun (l : Fin n) (z : Fin m) => (X ^ (l : ℕ) * M.charpoly).coeff z)
        (Matrix.of fun (l z : Fin n) => (X ^ (l : ℕ) * M.charpoly).coeff (m + z)) := by
      ext x y
      rcases x with x | x <;> rcases y with y | y
      · simp only [hv2, hP, ε, Matrix.of_apply, Sum.elim_inl, finSumFinEquiv_apply_left,
          Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, Matrix.one_apply, coeff_X_pow,
          Fin.val_castAdd, id, Fin.revPerm_apply]
        congr 1
        rw [Fin.ext_iff, Fin.val_rev, eq_iff_iff]
        have := x.2; omega
      · simp only [hv2, ε, Matrix.of_apply, Sum.elim_inl, finSumFinEquiv_apply_right,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, coeff_X_pow, Fin.val_natAdd]
        have := x.2
        rw [if_neg (by omega)]
      · rfl
      · rfl
    rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_of_isLowerTriangular (Matrix.of fun (l z : Fin n) => _)]
    · rw [prod_eq_one, mul_one]
      intro i _
      rw [Matrix.of_apply, add_comm, coeff_X_pow_mul']
      have h1 := hχm.coeff_natDegree
      rw [hχ] at h1
      simp [h1]
    · intro l z hlz
      have hlz' : (l : ℕ) < z := hlz
      rw [Matrix.of_apply]
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_X_pow_mul _ hχm.ne_zero, hχ]; omega
  rw [D1] at E1
  rw [D2, D3] at E2
  rw [E2, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hP0 hN0)]
  linear_combination P.det * E1

lemma herm_eq {m : ℕ} (a b : ℝ) (t : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) ℂ) :
    hermitianJacobi a b t M = (Matrix.of fun l c : Fin m =>
      psi M c (jac (a - m / 2) (b - m / 2) (t l + (m - 1 - l)))).det := by
  rw [hermitianJacobi]
  congr 1
  ext l c
  simp only [Matrix.of_apply, jac, map_sum, psi_monomial, mul_ite, mul_zero]

lemma exists_e {m : ℕ} [NeZero m] (t : Fin m → ℕ) (ht : Antitone t) :
    ∃ e : Fin m ⊕ Fin (t 0) ≃ Fin (m + t 0), ∀ l, (e (Sum.inl l) : ℕ) = t l + (m - 1 - l) := by
  have hb : ∀ l : Fin m, t l + (m - 1 - l) < m + t 0 := fun l => by
    have h1 := ht (Fin.zero_le l)
    have := l.2
    omega
  set d : Fin m → Fin (m + t 0) := fun l => ⟨t l + (m - 1 - l), hb l⟩ with hd
  have hinj : Function.Injective d := by
    intro x y hxy
    have hxy' : t x + (m - 1 - x) = t y + (m - 1 - y) := by simpa [hd] using hxy
    have hx := x.2
    have hy := y.2
    rcases lt_trichotomy x y with h | h | h
    · have := ht h.le; have h' : (x : ℕ) < y := h; omega
    · exact h
    · have := ht h.le; have h' : (y : ℕ) < x := h; omega
  classical
  have hc : Fintype.card ((Set.range d)ᶜ : Set (Fin (m + t 0))) = t 0 := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective hinj]; simp
  refine ⟨((Equiv.ofInjective d hinj).sumCongr (Fintype.equivFinOfCardEq hc).symm).trans
    (Equiv.Set.sumCompl (Set.range d)), fun l => ?_⟩
  simp [hd]

lemma exists_e_rect {m n : ℕ} :
    ∃ e : Fin m ⊕ Fin n ≃ Fin (m + n), (∀ l, (e (Sum.inl l) : ℕ) = n + (m - 1 - l)) ∧
      ∀ i, (e (Sum.inr i) : ℕ) = i := by
  refine ⟨((Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans
    finSumFinEquiv)).trans (finCongr (add_comm n m)), fun l => ?_, fun i => ?_⟩
  · simp [Fin.val_rev]; omega
  · simp

/-- det (X R - L) -/
noncomputable def chi {m : ℕ} (R L : Matrix (Fin m) (Fin m) ℂ) : ℂ[X] :=
  ((X : ℂ[X]) • R.map C + (-L).map C).det

lemma chi_natDegree {m : ℕ} (R L : Matrix (Fin m) (Fin m) ℂ) : (chi R L).natDegree ≤ m := by
  exact (Polynomial.natDegree_det_X_add_C_le R (-L)).trans (by simp)

lemma chi_eq {m : ℕ} (R L : Matrix (Fin m) (Fin m) ℂ) (h : R.det ≠ 0) :
    chi R L = C R.det * (R⁻¹ * L).charpoly := by
  have h1 : R * (R⁻¹ * L) = L := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.one_mul]
  have h2 : (X : ℂ[X]) • R.map C + (-L).map C = R.map C * (R⁻¹ * L).charmatrix := by
    rw [Matrix.charmatrix, mul_sub]
    have : R.map C * (C.mapMatrix (R⁻¹ * L)) = L.map (C : ℂ →+* ℂ[X]) := by
      conv_rhs => rw [← h1]
      rw [Matrix.map_mul]; rfl
    rw [this]
    ext i j
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.neg_apply,
      map_neg, smul_eq_mul]
    ring
  rw [chi, h2, Matrix.det_mul, Matrix.charpoly]
  congr 1
  exact (RingHom.map_det C R).symm

/-- representation of one factor -/
theorem factor_rep {m n : ℕ} {a b : ℝ} (ha : -1 < a - m / 2) (hb : -1 < b - m / 2) (t : Fin m → ℕ)
    (e : Fin m ⊕ Fin n ≃ Fin (m + n)) (he : ∀ l, (e (Sum.inl l) : ℕ) = t l + (m - 1 - l)) :
    ∃ K : ℂ, ∀ R L : Matrix (Fin m) (Fin m) ℂ, R.det ≠ 0 →
      R.det ^ n * hermitianJacobi a b t (R⁻¹ * L) = K * (Matrix.of fun i l : Fin n =>
        Lf (a - m / 2) (b - m / 2) (jac (a - m / 2) (b - m / 2) (e (Sum.inr i)) *
          (X ^ (l : ℕ) * chi R L))).det := by
  obtain ⟨K, hK⟩ := key_det ha hb e
  refine ⟨K, fun R L hR => ?_⟩
  rw [herm_eq]
  simp only [← he]
  rw [hK, mul_left_comm]
  congr 1
  rw [chi_eq R L hR]
  have := Matrix.det_smul (Matrix.of fun i l : Fin n => Lf (a - m / 2) (b - m / 2)
    (jac (a - m / 2) (b - m / 2) (e (Sum.inr i)) * (X ^ (l : ℕ) * (R⁻¹ * L).charpoly))) R.det
  rw [Fintype.card_fin] at this
  rw [← this]
  congr 1
  ext i l
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← smul_eq_mul, ← map_smul, smul_eq_C_mul]
  congr 1; ring

end OMA.P_arxiv_2607_25760_c2

namespace OMA.P_arxiv_2607_25760_c2
open Polynomial Finset

lemma exists_weights (ν : ℕ → ℂ) (D : ℕ) (ξ : Fin D → ℂ) (hξ : Function.Injective ξ) :
    ∃ w : Fin D → ℂ, ∀ n < D, ∑ x, w x * ξ x ^ n = ν n := by
  have hV : IsUnit (Matrix.vandermonde ξ).det :=
    isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hξ)
  refine ⟨Matrix.vecMul (fun n : Fin D => ν n) (Matrix.vandermonde ξ)⁻¹, fun n hn => ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul (fun n : Fin D => ν n) (Matrix.vandermonde ξ)⁻¹)
      (Matrix.vandermonde ξ) = fun n : Fin D => ν n := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hV, Matrix.vecMul_one]
  have := congrFun h ⟨n, hn⟩
  simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] using this

lemma quad {a b : ℝ} {D : ℕ} {ξ w : Fin D → ℂ} (h : ∀ n < D, ∑ x, w x * ξ x ^ n = mu a b n)
    (q : ℂ[X]) (hq : q.natDegree < D) : ∑ x, w x * q.eval (ξ x) = Lf a b q := by
  conv_rhs => rw [q.as_sum_range' D hq, map_sum]
  simp only [eval_eq_sum_range' hq, mul_sum, Lf_monomial]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← h n (mem_range.1 hn), mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma exists_nodes (I : Type) [Fintype I] (D : ℕ) (B : Set ℂ) (hB : B.Finite) :
    ∃ ξ : I → Fin D → ℂ, (∀ i x, ξ i x ∉ B) ∧
      ∀ i x j y, ξ i x = ξ j y → i = j ∧ x = y := by
  classical
  haveI : Infinite (Bᶜ : Set ℂ) := hB.infinite_compl.to_subtype
  let g : ℕ ↪ (Bᶜ : Set ℂ) := Infinite.natEmbedding _
  let h := Fintype.equivFin (I × Fin D)
  refine ⟨fun i x => (g (h (i, x)) : ℂ), fun i x => (g (h (i, x))).2, fun i x j y hxy => ?_⟩
  have h1 := h.injective (Fin.ext (g.injective (Subtype.ext hxy)))
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

lemma sum_prod_pi {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ} (f : I → Fin D → ℂ) :
    ∑ s : I → Fin D, ∏ i, f i (s i) = ∏ i, ∑ x, f i x := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

lemma andreief {n D : ℕ} (w ξ : Fin n → Fin D → ℂ) (L : ℂ[X] →ₗ[ℂ] ℂ)
    (hq : ∀ l, ∀ q : ℂ[X], q.natDegree < D → ∑ x, w l x * q.eval (ξ l x) = L q)
    (p : Fin n → ℂ[X]) (χ : ℂ[X]) (hdeg : ∀ i l : Fin n, (p i * (X ^ (l : ℕ) * χ)).natDegree < D) :
    ∑ s : Fin n → Fin D, (∏ l, w l (s l)) *
      ((Matrix.of fun i l : Fin n => (p i).eval (ξ l (s l))).det *
        (Matrix.of fun i l : Fin n => (ξ l (s l)) ^ (i : ℕ)).det * ∏ l, χ.eval (ξ l (s l))) =
    (n.factorial : ℂ) * (Matrix.of fun i l : Fin n => L (p i * (X ^ (l : ℕ) * χ))).det := by
  set N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l : Fin n => L (p i * (X ^ (l : ℕ) * χ)) with hN
  have h1 : ∀ σ τ : Equiv.Perm (Fin n), ∑ s : Fin n → Fin D, ∏ l, (w l (s l) *
      ((p (σ l)).eval (ξ l (s l)) * (ξ l (s l)) ^ (τ l : ℕ) * χ.eval (ξ l (s l)))) =
      ∏ l, N (σ l) (τ l) := by
    intro σ τ
    rw [sum_prod_pi (fun l x => w l x *
      ((p (σ l)).eval (ξ l x) * (ξ l x) ^ (τ l : ℕ) * χ.eval (ξ l x)))]
    refine prod_congr rfl fun l _ => ?_
    rw [hN, Matrix.of_apply, ← hq l _ (hdeg _ _)]
    refine sum_congr rfl fun x _ => ?_
    simp only [eval_mul, eval_pow, eval_X]; ring
  have h2 : ∀ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ l, N (σ l) (τ l) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * N.det := by
    intro σ
    rw [← Matrix.det_permute, ← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have h3 : ∀ s : Fin n → Fin D, (∏ l, w l (s l)) *
      ((Matrix.of fun i l : Fin n => (p i).eval (ξ l (s l))).det *
        (Matrix.of fun i l : Fin n => (ξ l (s l)) ^ (i : ℕ)).det * ∏ l, χ.eval (ξ l (s l))) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ l, (w l (s l) *
      ((p (σ l)).eval (ξ l (s l)) * (ξ l (s l)) ^ (τ l : ℕ) * χ.eval (ξ l (s l))))) := by
    intro s
    rw [Matrix.det_apply', Matrix.det_apply', sum_mul_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply, prod_mul_distrib]
    ring
  rw [sum_congr rfl fun s _ => h3 s, sum_comm]
  have h4 : ∀ σ : Equiv.Perm (Fin n), ∑ s : Fin n → Fin D, ∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ l, (w l (s l) *
      ((p (σ l)).eval (ξ l (s l)) * (ξ l (s l)) ^ (τ l : ℕ) * χ.eval (ξ l (s l))))) = N.det := by
    intro σ
    rw [sum_comm]
    simp only [← mul_sum, h1]
    rw [h2, ← mul_assoc]
    have : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      norm_cast; exact Int.units_mul_self _ |> congrArg Units.val
    rw [this, one_mul]
  rw [sum_congr rfl fun σ _ => h4 σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

lemma sum_sigma_pi {k : ℕ} (nn : Fin k → ℕ) {D : ℕ} (G : ∀ j : Fin k, (Fin (nn j) → Fin D) → ℂ) :
    ∑ s : (Σ j : Fin k, Fin (nn j)) → Fin D, ∏ j, G j (fun l => s ⟨j, l⟩) =
      ∏ j, ∑ t : Fin (nn j) → Fin D, G j t := by
  classical
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv (Equiv.piCurry (fun (j : Fin k) (_ : Fin (nn j)) => Fin D)) _ _
    (fun s => rfl)

lemma sum_zero_coord {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ} (w : I → Fin D → ℂ)
    (f : (I → Fin D) → ℂ) (α : I)
    (h : ∀ s, ∑ x, w α x * f (Function.update s α x) = 0) :
    ∑ s : I → Fin D, (∏ i, w i (s i)) * f s = 0 := by
  rw [← (Equiv.funSplitAt α (Fin D)).symm.sum_comp, Fintype.sum_prod_type_right]
  refine sum_eq_zero fun r _ => ?_
  rcases isEmpty_or_nonempty (Fin D) with hD | ⟨⟨x0⟩⟩
  · exact Fintype.sum_empty _
  set s0 := (Equiv.funSplitAt α (Fin D)).symm (x0, r) with hs0
  have e : ∀ x, (Equiv.funSplitAt α (Fin D)).symm (x, r) = Function.update s0 α x := by
    intro x
    ext i
    by_cases hi : i = α
    · subst hi; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, hi, hs0]
  have e2 : ∀ x, ∏ i, w i (Function.update s0 α x i) = w α x * ∏ i ∈ univ.erase α, w i (s0 i) := by
    intro x
    rw [← mul_prod_erase univ _ (mem_univ α), Function.update_self]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  have := h s0
  calc _ = ∑ x, (∏ i ∈ univ.erase α, w i (s0 i)) * (w α x * f (Function.update s0 α x)) := by
        refine sum_congr rfl fun x _ => ?_
        rw [e, e2]; ring
    _ = 0 := by rw [← mul_sum, this, mul_zero]

end OMA.P_arxiv_2607_25760_c2

namespace OMA.P_arxiv_2607_25760_c2
open Finset Topology

lemma det_add_single {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m) (x : ℂ) :
    (M + Matrix.single a b x).det = M.det + x * M.adjugate b a := by
  have h : M + Matrix.single a b x = M.updateRow a (M a + x • Pi.single b 1) := by
    ext i j
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = b
      · subst hj; simp
      · simp [Matrix.single_apply, hj, Ne.symm hj]
    · simp [Matrix.updateRow_ne hi, Matrix.single_apply, Ne.symm hi]
  rw [h, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    Matrix.adjugate_apply]

lemma adj_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (h : M.det ≠ 0) (a b : Fin m) :
    M.adjugate a b = M.det * M⁻¹ a b := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  field_simp

lemma hasDeriv_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (h : M.det ≠ 0) (a b : Fin m) (e : ℂ) :
    HasDerivAt (fun z : ℂ => (M + Matrix.single a b (e * z)).det) (M.det * (e * M⁻¹ b a)) 0 := by
  simp only [det_add_single, adj_eq M h]
  have := (((hasDerivAt_id (0 : ℂ)).const_mul e).mul_const (M.det * M⁻¹ b a)).const_add M.det
  refine this.congr_deriv ?_
  ring

lemma hasDeriv_inv {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (h : M.det ≠ 0) (a b c d : Fin m) (e : ℂ) :
    HasDerivAt (fun z : ℂ => (M + Matrix.single a b (e * z))⁻¹ d c)
      (-(e * (M⁻¹ d a * M⁻¹ b c))) 0 := by
  have hc : ContinuousAt (fun z : ℂ => 1 + e * z * M⁻¹ b a) 0 := by fun_prop
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + e * z * M⁻¹ b a ≠ 0 := hc.eventually_ne (by simp)
  have hM : IsUnit M.det := isUnit_iff_ne_zero.2 h
  have key : ∀ᶠ z in 𝓝 (0 : ℂ), (M + Matrix.single a b (e * z))⁻¹ d c =
      M⁻¹ d c - e * z * (M⁻¹ d a * M⁻¹ b c) / (1 + e * z * M⁻¹ b a) := by
    filter_upwards [h1] with z hz
    have hd : IsUnit (M + Matrix.single a b (e * z)).det := by
      rw [isUnit_iff_ne_zero, det_add_single, adj_eq M h]
      have : M.det + e * z * (M.det * M⁻¹ b a) = M.det * (1 + e * z * M⁻¹ b a) := by ring
      rw [this]; exact mul_ne_zero h hz
    set N := (M + Matrix.single a b (e * z))⁻¹ with hN
    have h2 : N = M⁻¹ - M⁻¹ * Matrix.single a b (e * z) * N := by
      have : M⁻¹ * (M + Matrix.single a b (e * z)) * N = M⁻¹ := by
        rw [Matrix.mul_assoc, hN, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
      rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ hM, Matrix.add_mul, Matrix.one_mul] at this
      exact eq_sub_of_add_eq this
    have h3 : ∀ i, N i c = M⁻¹ i c - M⁻¹ i a * (e * z) * N b c := by
      intro i
      have := congrFun (congrFun h2 i) c
      rw [Matrix.sub_apply, Matrix.mul_apply] at this
      rw [this]
      congr 1
      rw [sum_eq_single b]
      · rw [Matrix.mul_single_apply_same]
      · intro j _ hj; rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
      · simp
    have h4 := h3 b
    have h5 : N b c = M⁻¹ b c / (1 + e * z * M⁻¹ b a) := by
      rw [eq_div_iff hz]; linear_combination h4
    rw [h3 d, h5]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ key
  have h6 : HasDerivAt (fun z : ℂ => e * z * (M⁻¹ d a * M⁻¹ b c)) (e * (M⁻¹ d a * M⁻¹ b c)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul e).mul_const (M⁻¹ d a * M⁻¹ b c)
  have h7 : HasDerivAt (fun z : ℂ => 1 + e * z * M⁻¹ b a) (e * M⁻¹ b a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul e).mul_const (M⁻¹ b a)).const_add 1
  have := (h6.div h7 (by simp)).const_sub (M⁻¹ d c)
  refine this.congr_deriv ?_
  simp

lemma hasDeriv_prod {I : Type*} (T : Finset I) (f : I → ℂ → ℂ) (g : I → ℂ)
    (h : ∀ i ∈ T, HasDerivAt (f i) (f i 0 * g i) 0) :
    HasDerivAt (fun z => ∏ i ∈ T, f i z) ((∏ i ∈ T, f i 0) * ∑ i ∈ T, g i) 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | insert i T hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    have := (h i (mem_insert_self i T)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
    refine this.congr_deriv ?_
    ring

/-- affine matrices -/
noncomputable def Aff {k m : ℕ} (x : ℂ) (e : Fin k → ℂ) (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ := x • (1 : Matrix (Fin m) (Fin m) ℂ) + ∑ v, e v • Λ v

lemma Aff_update {k m : ℕ} (x : ℂ) (e : Fin k → ℂ) (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ)
    (j : Fin k) (a b : Fin m) (z : ℂ) :
    Aff x e (Function.update Λ j (Λ j + Matrix.single a b z)) =
      Aff x e Λ + Matrix.single a b (e j * z) := by
  rw [Aff, Aff, add_assoc]
  congr 1
  rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ (fun v => e v • Λ v) (mem_univ j),
    Function.update_self, smul_add, Matrix.smul_single, smul_eq_mul]
  have : ∑ v ∈ univ.erase j, e v • Function.update Λ j (Λ j + Matrix.single a b z) v =
      ∑ v ∈ univ.erase j, e v • Λ v :=
    sum_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
  rw [this]; abel

lemma Aff_cont {k m : ℕ} (x : ℂ) (e : Fin k → ℂ) :
    Continuous (fun Λ : Fin k → Matrix (Fin m) (Fin m) ℂ => (Aff x e Λ).det) := by
  unfold Aff
  exact Continuous.matrix_det (by fun_prop)

lemma line_cont {k m : ℕ} (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) (j : Fin k) (a b : Fin m) :
    Filter.Tendsto (fun z : ℂ => Function.update Λ j (Λ j + Matrix.single a b z)) (𝓝 0) (𝓝 Λ) := by
  have h : Continuous (fun z : ℂ => Function.update Λ j (Λ j + Matrix.single a b z)) := by
    refine continuous_const.update j (continuous_const.add ?_)
    refine continuous_matrix fun p q => ?_
    simp only [Matrix.single_apply]
    split_ifs <;> fun_prop
  have := h.tendsto 0
  simpa using this

section
variable {k m : ℕ} {I S : Type} [Fintype I] [Fintype S]
  (x : S → I → ℂ) (e : S → I → Fin k → ℂ) (v : S → ℂ)
  (F : (Fin k → Matrix (Fin m) (Fin m) ℂ) → ℂ)

noncomputable def Psi (x : I → ℂ) (e : I → Fin k → ℂ) (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∏ α, (Aff (x α) (e α) Λ).det

lemma Psi_deriv (x : I → ℂ) (e : I → Fin k → ℂ) (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ α, (Aff (x α) (e α) Λ).det ≠ 0) (j : Fin k) (a b : Fin m) :
    HasDerivAt (fun z : ℂ => Psi x e (Function.update Λ j (Λ j + Matrix.single a b z)))
      (Psi x e Λ * ∑ α, e α j * (Aff (x α) (e α) Λ)⁻¹ b a) 0 := by
  simp only [Psi, Aff_update]
  have := hasDeriv_prod univ (fun α z => (Aff (x α) (e α) Λ + Matrix.single a b (e α j * z)).det)
    (fun α => e α j * (Aff (x α) (e α) Λ)⁻¹ b a) (fun α _ => by
      simpa using hasDeriv_det _ (h α) a b (e α j))
  simpa using this

lemma first_deriv (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ)
    (hF : ∀ᶠ Λ' in 𝓝 Λ, F Λ' = ∑ s, v s * Psi (x s) (e s) Λ')
    (h : ∀ s α, (Aff (x s α) (e s α) Λ).det ≠ 0) (j : Fin k) (a b : Fin m) :
    partialDeriv j a b F Λ =
      ∑ s, v s * (Psi (x s) (e s) Λ * ∑ α, e s α j * (Aff (x s α) (e s α) Λ)⁻¹ b a) := by
  rw [partialDeriv]
  refine HasDerivAt.deriv ?_
  refine HasDerivAt.congr_of_eventuallyEq ?_ ((line_cont Λ j a b).eventually hF)
  exact HasDerivAt.fun_sum fun s _ => (Psi_deriv (x s) (e s) Λ (h s) j a b).const_mul (v s)

lemma second_deriv (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ)
    (hF : ∀ᶠ Λ' in 𝓝 Λ, F Λ' = ∑ s, v s * Psi (x s) (e s) Λ')
    (h : ∀ s α, (Aff (x s α) (e s α) Λ).det ≠ 0) (j l : Fin k) (a b c d : Fin m) :
    partialDeriv j a b (partialDeriv l c d F) Λ =
      ∑ s, v s * (Psi (x s) (e s) Λ *
        ((∑ α, e s α j * (Aff (x s α) (e s α) Λ)⁻¹ b a) *
            (∑ α, e s α l * (Aff (x s α) (e s α) Λ)⁻¹ d c) -
          ∑ α, e s α j * e s α l *
            ((Aff (x s α) (e s α) Λ)⁻¹ d a * (Aff (x s α) (e s α) Λ)⁻¹ b c))) := by
  have h' : ∀ᶠ Λ' in 𝓝 Λ, ∀ s α, (Aff (x s α) (e s α) Λ').det ≠ 0 := by
    rw [Filter.eventually_all]; intro s
    rw [Filter.eventually_all]; intro α
    exact (Aff_cont _ _).continuousAt.eventually_ne (h s α)
  have h1 : ∀ᶠ Λ' in 𝓝 Λ, partialDeriv l c d F Λ' =
      ∑ s, v s * (Psi (x s) (e s) Λ' * ∑ α, e s α l * (Aff (x s α) (e s α) Λ')⁻¹ d c) := by
    filter_upwards [hF.eventually_nhds, h'] with Λ' h2 h3
    exact first_deriv x e v F Λ' h2 h3 l c d
  rw [partialDeriv]
  refine HasDerivAt.deriv ?_
  refine HasDerivAt.congr_of_eventuallyEq ?_ ((line_cont Λ j a b).eventually h1)
  refine HasDerivAt.fun_sum fun s _ => HasDerivAt.const_mul (v s) ?_
  have h4 : HasDerivAt (fun z : ℂ => ∑ α, e s α l *
      (Aff (x s α) (e s α) (Function.update Λ j (Λ j + Matrix.single a b z)))⁻¹ d c)
      (∑ α, e s α l * (-(e s α j * ((Aff (x s α) (e s α) Λ)⁻¹ d a * (Aff (x s α) (e s α) Λ)⁻¹ b c)))) 0 := by
    simp only [Aff_update]
    exact HasDerivAt.fun_sum fun α _ => (hasDeriv_inv _ (h s α) a b c d (e s α j)).const_mul _
  have := (Psi_deriv (x s) (e s) Λ (h s) j a b).mul h4
  refine this.congr_deriv ?_
  simp only [Matrix.single_zero, add_zero, Function.update_eq_self]
  rw [mul_sub, sub_eq_add_neg, mul_assoc, ← mul_neg, ← sum_neg_distrib]
  congr 2
  exact sum_congr rfl fun α _ => by ring
end

end OMA.P_arxiv_2607_25760_c2

namespace OMA.P_arxiv_2607_25760_c2
open Finset Matrix

lemma quadsum {m : ℕ} (F : Fin m → Fin m → Fin m → Fin m → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d =
      ∑ p : Fin m × Fin m × Fin m × Fin m, F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [Fintype.sum_prod_type]

lemma tr4 {m : ℕ} (P Q U V : Matrix (Fin m) (Fin m) ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, P a d * Q c b * (U b a * V d c) = trace (U * P * V * Q) := by
  simp only [trace, diag_apply, mul_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun a _ => by ring

lemma tr22 {m : ℕ} (P Q U V : Matrix (Fin m) (Fin m) ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, P a d * Q c b * (U d a * V b c) = trace (U * P) * trace (V * Q) := by
  have h1 : trace (U * P) = ∑ a, ∑ d, P a d * U d a := by
    simp only [trace, diag_apply, mul_apply]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : trace (V * Q) = ∑ b, ∑ c, Q c b * V b c := by
    simp only [trace, diag_apply, mul_apply]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun d _ => by ring

section
variable {k m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (e : I → Fin k → ℂ)
  (G : I → Matrix (Fin m) (Fin m) ℂ)

noncomputable def SS (j l : Fin k) (a b c d : Fin m) : ℂ :=
  (∑ α, e α j * G α b a) * (∑ α, e α l * G α d c) -
    ∑ α, e α j * e α l * (G α d a * G α b c)

noncomputable def Tr (P Q : Matrix (Fin m) (Fin m) ℂ) (j l : Fin k) : ℂ :=
  ∑ α, ∑ β, e α j * e β l * trace (G α * P * G β * Q) -
    ∑ α, e α j * e α l * (trace (G α * P) * trace (G α * Q))

lemma contr (P Q : Matrix (Fin m) (Fin m) ℂ) (j l : Fin k) :
    ∑ a, ∑ b, ∑ c, ∑ d, P a d * Q c b * SS e G j l a b c d = Tr e G P Q j l := by
  simp only [Tr, ← tr4, ← tr22, quadsum, mul_sum]
  have hS : ∀ a b c d, SS e G j l a b c d = ∑ α, ∑ β, (e α j * G α b a) * (e β l * G β d c) -
      ∑ α, e α j * e α l * (G α d a * G α b c) := fun _ _ _ _ => by rw [SS, sum_mul_sum]
  simp only [hS, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun β _ => sum_congr rfl fun p _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun β _ => sum_congr rfl fun p _ => by ring

lemma Tr_sub (P P' Q : Matrix (Fin m) (Fin m) ℂ) (j l : Fin k) :
    Tr e G (P - P') Q j l = Tr e G P Q j l - Tr e G P' Q j l := by
  simp only [Tr, Matrix.mul_sub, Matrix.sub_mul, trace_sub, mul_sub, sub_mul, sum_sub_distrib]
  ring

lemma second_part (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) :
    (∑ j : Fin k, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (1 - Λ j) a d * Λ j c b * SS e G j j a b c d) -
    (1 / 2) * (∑ j : Fin k, ∑ l : Fin k, if j = l then 0 else
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (Λ j a d * Λ l c b + Λ j c b * Λ l a d) * SS e G j l a b c d) =
    ∑ j, Tr e G 1 (Λ j) j j - (1 / 2) * (∑ j, ∑ l, Tr e G (Λ j) (Λ l) j l +
      ∑ j, ∑ l, Tr e G (Λ l) (Λ j) j l) := by
  have h1 : ∀ j l, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (Λ j a d * Λ l c b + Λ j c b * Λ l a d) * SS e G j l a b c d =
      Tr e G (Λ j) (Λ l) j l + Tr e G (Λ l) (Λ j) j l := by
    intro j l
    rw [← contr, ← contr]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => by ring
  simp only [contr, h1, Tr_sub, sum_sub_distrib]
  have h2 : ∀ f : Fin k → Fin k → ℂ, (∑ j, ∑ l, if j = l then 0 else f j l) =
      ∑ j, ∑ l, f j l - ∑ j, f j j := by
    intro f
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have : f j j = ∑ l, if j = l then f j l else 0 := by simp
    rw [this, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by split_ifs <;> simp
  rw [h2]
  simp only [sum_add_distrib]
  ring

lemma Tr_sum1 (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) :
    ∑ j, ∑ l, Tr e G (Λ j) (Λ l) j l =
      ∑ α, ∑ β, trace (G α * (∑ j, e α j • Λ j) * G β * (∑ l, e β l • Λ l)) -
      ∑ α, trace (G α * ∑ j, e α j • Λ j) * trace (G α * ∑ j, e α j • Λ j) := by
  simp only [Tr, sum_sub_distrib, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, smul_eq_mul, sum_mul_sum]
  congr 1
  · calc _ = ∑ j, ∑ α, ∑ β, ∑ l, e α j * e β l * trace (G α * Λ j * G β * Λ l) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun α _ => ?_
          rw [sum_comm]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun α _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun β _ => ?_
          refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
  · calc _ = ∑ j, ∑ α, ∑ l, e α j * e α l * (trace (G α * Λ j) * trace (G α * Λ l)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun α _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

lemma Tr_sum2 (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) :
    ∑ j, ∑ l, Tr e G (Λ l) (Λ j) j l =
      ∑ α, ∑ β, trace (G α * (∑ l, e β l • Λ l) * G β * (∑ j, e α j • Λ j)) -
      ∑ α, trace (G α * ∑ j, e α j • Λ j) * trace (G α * ∑ j, e α j • Λ j) := by
  simp only [Tr, sum_sub_distrib, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, smul_eq_mul, sum_mul_sum]
  congr 1
  · calc _ = ∑ j, ∑ α, ∑ β, ∑ l, e α j * e β l * trace (G α * Λ l * G β * Λ j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun α _ => ?_
          rw [sum_comm]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun α _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun β _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
  · calc _ = ∑ j, ∑ α, ∑ l, e α j * e α l * (trace (G α * Λ l) * trace (G α * Λ j)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun α _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

lemma Tr_sum3 (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) :
    ∑ j, Tr e G 1 (Λ j) j j =
      ∑ α, ∑ β, trace (G α * G β * (∑ j, (e α j * e β j) • Λ j)) -
      ∑ α, trace (G α) * trace (G α * ∑ j, (e α j * e α j) • Λ j) := by
  simp only [Tr, sum_sub_distrib, Matrix.mul_sum, trace_sum, Matrix.mul_smul, Matrix.mul_one,
    trace_smul, smul_eq_mul, mul_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_comm]
  · rw [sum_comm]
    exact sum_congr rfl fun α _ => sum_congr rfl fun j _ => by ring
end

section
variable {k m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (lev : I → Fin k) (u : I → ℂ)
  (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ)

noncomputable def eC (α : I) (v : Fin k) : ℂ :=
  if v < lev α then - u α else if v = lev α then -1 else 0

lemma sumlev (c d : ℂ) (j : Fin k) :
    ∑ v, (if v < j then c else if v = j then d else 0) • Λ v =
      c • (1 - remainder Λ j) + d • Λ j := by
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) - remainder Λ j = ∑ v, if v < j then Λ v else 0 := by
    rw [remainder, sub_sub_cancel, sum_filter]
  have h2 : Λ j = ∑ v, if v = j then Λ v else 0 := by simp
  rw [h1]
  conv_rhs => rw [h2]
  rw [smul_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v < j
  · simp [h, h.ne]
  · by_cases h' : v = j <;> simp [h, h']

lemma E_lt {α β : I} (h : lev α < lev β) : ∑ j, (eC lev u α j * eC lev u β j) • Λ j =
    (u α * u β) • (1 - remainder Λ (lev α)) + u β • Λ (lev α) := by
  rw [← sumlev]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  simp only [eC]
  by_cases h1 : v < lev α
  · simp [h1, h1.trans h]
  · by_cases h2 : v = lev α
    · subst h2; simp [h]
    · simp [h1, h2]

lemma E_same {α β : I} (h : lev α = lev β) : ∑ j, (eC lev u α j * eC lev u β j) • Λ j =
    (u α * u β) • (1 - remainder Λ (lev α)) + (1 : ℂ) • Λ (lev α) := by
  rw [← sumlev]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  simp only [eC, ← h]
  by_cases h1 : v < lev α
  · simp [h1]
  · by_cases h2 : v = lev α
    · subst h2; simp
    · simp [h1, h2]

noncomputable def fc (α β : I) : ℂ :=
  if β = α then 0 else if lev β < lev α then 0 else if lev α < lev β then u α
    else - (u α * (1 - u α) / (u α - u β))

variable (A G : I → Matrix (Fin m) (Fin m) ℂ)
  (hA : ∀ α, A α = u α • remainder Λ (lev α) - Λ (lev α))
  (hGA : ∀ α, G α * A α = 1) (hAG : ∀ α, A α * G α = 1)

include hA in
lemma M_eq (α : I) : ∑ j, eC lev u α j • Λ j = A α - u α • 1 := by
  simp only [eC]
  rw [sumlev, hA]
  module

lemma trNN (x y : ℂ) (P Q : Matrix (Fin m) (Fin m) ℂ) :
    trace ((1 - x • P) * (1 - y • Q)) = m - x * trace P - y * trace Q + x * y * trace (P * Q) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, trace_sub,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin]
  ring

include hA hGA hAG in
lemma hh_lt {α β : I} (h : lev α < lev β) :
    trace (G α * G β * (∑ j, (eC lev u α j * eC lev u β j) • Λ j)) -
      trace ((1 - u α • G α) * (1 - u β • G β)) = u α * trace (G α) - m := by
  have h1 : Λ (lev α) = u α • remainder Λ (lev α) - A α := by rw [hA]; module
  have h2 : (u α * u β) • (1 - remainder Λ (lev α)) + u β • Λ (lev α) =
      (u α * u β) • (1 : Matrix (Fin m) (Fin m) ℂ) - u β • A α := by rw [hA]; module
  have h3 : trace (G α * G β * A α) = trace (G β) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hAG, Matrix.one_mul]
  rw [E_lt lev u Λ h, h2, trNN]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, h3]
  ring

include hA hGA hAG in
lemma hh_gt {α β : I} (h : lev α < lev β) :
    trace (G β * G α * (∑ j, (eC lev u β j * eC lev u α j) • Λ j)) -
      trace ((1 - u β • G β) * (1 - u α • G α)) = u α * trace (G α) - m := by
  have h0 : ∑ j, (eC lev u β j * eC lev u α j) • Λ j = ∑ j, (eC lev u α j * eC lev u β j) • Λ j :=
    sum_congr rfl fun j _ => by rw [mul_comm]
  have h2 : (u α * u β) • (1 - remainder Λ (lev α)) + u β • Λ (lev α) =
      (u α * u β) • (1 : Matrix (Fin m) (Fin m) ℂ) - u β • A α := by rw [hA]; module
  have h3 : trace (G β * G α * A α) = trace (G β) := by
    rw [Matrix.mul_assoc, hGA, Matrix.mul_one]
  rw [h0, E_lt lev u Λ h, h2, trNN]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, h3]
  ring

include hA hGA hAG in
lemma hh_same {α β : I} (h : lev α = lev β) (hne : u α ≠ u β) :
    trace (G α * G β * (∑ j, (eC lev u α j * eC lev u β j) • Λ j)) -
      trace ((1 - u α • G α) * (1 - u β • G β)) =
      - (u α * (1 - u α) / (u α - u β)) * trace (G α) +
      - (u β * (1 - u β) / (u β - u α)) * trace (G β) - m := by
  have h2 : (u α * u β) • (1 - remainder Λ (lev α)) + (1 : ℂ) • Λ (lev α) =
      (u α * u β) • (1 : Matrix (Fin m) (Fin m) ℂ) + (u α - u α * u β) • remainder Λ (lev α) - A α := by
    rw [hA]; module
  have h3 : trace (G α * G β * A α) = trace (G β) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hAG, Matrix.one_mul]
  have h4 : trace (G α * G β * A β) = trace (G α) := by
    rw [Matrix.mul_assoc, hGA, Matrix.mul_one]
  have h5 : (u α - u β) • remainder Λ (lev α) = A α - A β := by
    rw [hA, hA, ← h]; module
  have h6 : (u α - u β) * trace (G α * G β * remainder Λ (lev α)) = trace (G β) - trace (G α) := by
    rw [← smul_eq_mul, ← trace_smul, ← Matrix.mul_smul, h5, Matrix.mul_sub, trace_sub, h3, h4]
  have h7 : u α - u β ≠ 0 := sub_ne_zero.2 hne
  have h8 : u β - u α ≠ 0 := sub_ne_zero.2 hne.symm
  have h9 : trace (G α * G β * remainder Λ (lev α)) = (trace (G β) - trace (G α)) / (u α - u β) := by
    rw [eq_div_iff h7, mul_comm, h6]
  rw [E_same lev u Λ h, h2, trNN]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add,
    trace_smul, smul_eq_mul, h3, h9]
  rw [show u β - u α = -(u α - u β) by ring]
  field_simp
  ring

include hA hGA hAG in
lemma hh_off (hu : ∀ α β, α ≠ β → u α ≠ u β) {α β : I} (hαβ : β ≠ α) :
    trace (G α * G β * (∑ j, (eC lev u α j * eC lev u β j) • Λ j)) -
      trace ((1 - u α • G α) * (1 - u β • G β)) =
      fc lev u α β * trace (G α) + fc lev u β α * trace (G β) - m := by
  rcases lt_trichotomy (lev α) (lev β) with h | h | h
  · rw [hh_lt lev u Λ A G hA hGA hAG h]
    simp [fc, h, h.not_gt, hαβ, hαβ.symm]
  · rw [hh_same lev u Λ A G hA hGA hAG h (hu _ _ hαβ.symm)]
    simp [fc, h, hαβ, hαβ.symm]
  · rw [hh_gt lev u Λ A G hA hGA hAG h]
    simp [fc, h, h.not_gt, hαβ, hαβ.symm]

include hA hGA hAG in
lemma hh_diag (α : I) :
    trace (G α * G α * (∑ j, (eC lev u α j * eC lev u α j) • Λ j)) -
      trace ((1 - u α • G α) * (1 - u α • G α)) -
      (trace (G α) * trace (G α * (∑ j, (eC lev u α j * eC lev u α j) • Λ j)) -
        trace (1 - u α • G α) * trace (1 - u α • G α)) =
      u α * (1 - u α) * (trace (G α * remainder Λ (lev α) * G α) -
        trace (G α * remainder Λ (lev α)) * trace (G α)) +
      ((m : ℂ) - 1) * (1 - 2 * u α) * trace (G α) + m ^ 2 - m := by
  have h2 : (u α * u α) • (1 - remainder Λ (lev α)) + (1 : ℂ) • Λ (lev α) =
      (u α * u α) • (1 : Matrix (Fin m) (Fin m) ℂ) + (u α - u α * u α) • remainder Λ (lev α) - A α := by
    rw [hA]; module
  have h3 : trace (G α * G α * A α) = trace (G α) := by
    rw [Matrix.mul_assoc, hGA, Matrix.mul_one]
  have h4 : trace (G α * remainder Λ (lev α) * G α) = trace (G α * G α * remainder Λ (lev α)) := by
    rw [trace_mul_comm, Matrix.mul_assoc]
  rw [E_same lev u Λ rfl, h2, trNN, h4]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add,
    trace_smul, smul_eq_mul, h3, hGA, trace_one, Fintype.card_fin]
  ring

include hA hGA hAG in
theorem node_alg (hu : ∀ α β, α ≠ β → u α ≠ u β) (kk : Fin k → ℂ) (KK : ℂ) :
    (∑ j : Fin k, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (1 - Λ j) a d * Λ j c b * SS (eC lev u) G j j a b c d) -
    (1 / 2) * (∑ j : Fin k, ∑ l : Fin k, if j = l then 0 else
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (Λ j a d * Λ l c b + Λ j c b * Λ l a d) * SS (eC lev u) G j l a b c d) +
    ∑ j : Fin k, ∑ a : Fin m, ∑ b : Fin m, ((if a = b then kk j else 0) - KK * Λ j a b) *
      (∑ α, eC lev u α j * G α b a) =
    (Fintype.card I * ((m : ℂ) ^ 2 - m) - m * (Fintype.card I * Fintype.card I - Fintype.card I)
      - KK * m * Fintype.card I) +
    ∑ α, (u α * (1 - u α) * (trace (G α * remainder Λ (lev α) * G α) -
        trace (G α * remainder Λ (lev α)) * trace (G α)) +
      (((m : ℂ) - 1) * (1 - 2 * u α) + 2 * ∑ β, fc lev u α β + ∑ j, eC lev u α j * kk j + KK * u α) *
        trace (G α)) := by
  have hGM : ∀ α, G α * (∑ j, eC lev u α j • Λ j) = 1 - u α • G α := by
    intro α
    rw [M_eq lev u Λ A hA, Matrix.mul_sub, hGA, Matrix.mul_smul, Matrix.mul_one]
  have hMG : ∀ α, (∑ j, eC lev u α j • Λ j) * G α = 1 - u α • G α := by
    intro α
    rw [M_eq lev u Λ A hA, Matrix.sub_mul, hAG, Matrix.smul_mul, Matrix.one_mul]
  have e1 : ∀ α β, trace (G α * (∑ j, eC lev u α j • Λ j) * G β * (∑ l, eC lev u β l • Λ l)) =
      trace ((1 - u α • G α) * (1 - u β • G β)) := by
    intro α β; rw [Matrix.mul_assoc, hGM, hGM]
  have e2 : ∀ α β, trace (G α * (∑ l, eC lev u β l • Λ l) * G β * (∑ j, eC lev u α j • Λ j)) =
      trace ((1 - u α • G α) * (1 - u β • G β)) := by
    intro α β
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMG, Matrix.mul_assoc, hMG]
  rw [second_part, Tr_sum1, Tr_sum2, Tr_sum3]
  simp only [e1, e2]
  simp only [hGM]
  have F1 : ∑ j : Fin k, ∑ a : Fin m, ∑ b : Fin m, ((if a = b then kk j else 0) - KK * Λ j a b) *
      (∑ α, eC lev u α j * G α b a) =
      ∑ α, ((∑ j, eC lev u α j * kk j) * trace (G α) - KK * (m - u α * trace (G α))) := by
    have g1 : ∀ α, KK * (m - u α * trace (G α)) = ∑ j, KK * (eC lev u α j * trace (G α * Λ j)) := by
      intro α
      have := congrArg trace (hGM α)
      simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul, trace_sub,
        trace_one, Fintype.card_fin] at this
      rw [← this, mul_sum]
    simp only [g1, sum_mul, ← sum_sub_distrib]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have g2 : ∀ a b, ((if a = b then kk j else 0) - KK * Λ j a b) * (∑ α, eC lev u α j * G α b a) =
      ∑ α, (eC lev u α j * ((if a = b then kk j else 0) * G α b a) -
        KK * (eC lev u α j * (G α b a * Λ j a b))) := by
      intro a b
      rw [mul_sum]
      exact sum_congr rfl fun α _ => by ring
    simp only [g2]
    have g4 : ∀ f : Fin m → Fin m → I → ℂ, ∑ a, ∑ b, ∑ α, f a b α = ∑ α, ∑ a, ∑ b, f a b α := by
      intro f
      calc _ = ∑ a, ∑ α, ∑ b, f a b α := sum_congr rfl fun a _ => sum_comm
        _ = _ := sum_comm
    rw [g4]
    refine sum_congr rfl fun α _ => ?_
    simp only [sum_sub_distrib, ← mul_sum]
    congr 1
    · rw [mul_assoc]; congr 1
      simp [trace, mul_sum]
    · congr 2
      simp only [trace, diag_apply, mul_apply]
      rw [sum_comm]
  rw [F1]
  have F2 : ∑ α, ∑ β, trace (G α * G β * (∑ j, (eC lev u α j * eC lev u β j) • Λ j)) -
      ∑ α, ∑ β, trace ((1 - u α • G α) * (1 - u β • G β)) =
      ∑ α, (trace (G α * G α * (∑ j, (eC lev u α j * eC lev u α j) • Λ j)) -
        trace ((1 - u α • G α) * (1 - u α • G α))) +
      (2 * ∑ α, (∑ β, fc lev u α β) * trace (G α) -
        m * (Fintype.card I * Fintype.card I - Fintype.card I)) := by
    have g : ∀ α β, trace (G α * G β * (∑ j, (eC lev u α j * eC lev u β j) • Λ j)) -
      trace ((1 - u α • G α) * (1 - u β • G β)) =
      (if β = α then (trace (G α * G α * (∑ j, (eC lev u α j * eC lev u α j) • Λ j)) -
        trace ((1 - u α • G α) * (1 - u α • G α))) + m else 0) +
      (fc lev u α β * trace (G α) + fc lev u β α * trace (G β) - m) := by
      intro α β
      by_cases h : β = α
      · subst h; simp [fc]
      · rw [if_neg h, zero_add, hh_off lev u Λ A G hA hGA hAG hu h]
    rw [← sum_sub_distrib, sum_congr rfl fun α _ => (sum_sub_distrib (s := univ) _ _).symm,
      sum_congr rfl fun α _ => sum_congr rfl fun β _ => g α β]
    simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
      card_univ, nsmul_eq_mul]
    have g3 : ∑ α, ∑ β, fc lev u β α * trace (G β) = ∑ α, ∑ β, fc lev u α β * trace (G α) := sum_comm
    rw [g3]
    simp only [sum_mul]
    ring
  have F3 := fun α => hh_diag lev u Λ A G hA hGA hAG α
  have F4 : ∑ α, (trace (G α * G α * (∑ j, (eC lev u α j * eC lev u α j) • Λ j)) -
      trace ((1 - u α • G α) * (1 - u α • G α))) =
      ∑ α, (trace (G α) * trace (G α * (∑ j, (eC lev u α j * eC lev u α j) • Λ j))) -
      ∑ α, trace (1 - u α • G α) * trace (1 - u α • G α) +
      ∑ α, (u α * (1 - u α) * (trace (G α * remainder Λ (lev α) * G α) -
        trace (G α * remainder Λ (lev α)) * trace (G α)) +
      ((m : ℂ) - 1) * (1 - 2 * u α) * trace (G α)) + Fintype.card I * ((m : ℂ) ^ 2 - m) := by
    have : (Fintype.card I : ℂ) * ((m : ℂ) ^ 2 - m) = ∑ _α : I, ((m : ℂ) ^ 2 - m) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [this, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun α _ => by linear_combination F3 α
  have F5 : ∑ α, ((∑ j, eC lev u α j * kk j) * trace (G α) - KK * (m - u α * trace (G α))) =
      ∑ α, (∑ j, eC lev u α j * kk j + KK * u α) * trace (G α) - KK * m * Fintype.card I := by
    have : KK * m * (Fintype.card I : ℂ) = ∑ _α : I, KK * m := by simp [card_univ]; ring
    rw [this, ← sum_sub_distrib]
    exact sum_congr rfl fun α _ => by ring
  have F6 : ∑ α, (u α * (1 - u α) * (trace (G α * remainder Λ (lev α) * G α) -
        trace (G α * remainder Λ (lev α)) * trace (G α)) +
      (((m : ℂ) - 1) * (1 - 2 * u α) + 2 * ∑ β, fc lev u α β + ∑ j, eC lev u α j * kk j + KK * u α) *
        trace (G α)) = ∑ α, (u α * (1 - u α) * (trace (G α * remainder Λ (lev α) * G α) -
        trace (G α * remainder Λ (lev α)) * trace (G α)) +
      ((m : ℂ) - 1) * (1 - 2 * u α) * trace (G α)) + 2 * ∑ α, (∑ β, fc lev u α β) * trace (G α) +
      ∑ α, (∑ j, eC lev u α j * kk j + KK * u α) * trace (G α) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun α _ => by ring
  rw [F5, F6]
  linear_combination F2 + F4
end

end OMA.P_arxiv_2607_25760_c2

namespace OMA.P_arxiv_2607_25760_c2
open Finset

section
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev K (I : Type) := MvPolynomial I ℂ

/-- a one variable polynomial in the variable i -/
noncomputable def V (i : I) (q : Polynomial ℂ) : K I := Polynomial.aeval (MvPolynomial.X i : K I) q

lemma V_mul (i : I) (p q : Polynomial ℂ) : V i (p * q) = V i p * V i q := map_mul _ _ _
lemma V_add (i : I) (p q : Polynomial ℂ) : V i (p + q) = V i p + V i q := map_add _ _ _
lemma V_X (i : I) : V i Polynomial.X = MvPolynomial.X i := Polynomial.aeval_X _
lemma V_C (i : I) (c : ℂ) : V i (Polynomial.C c) = MvPolynomial.C c := Polynomial.aeval_C _ _

lemma ev_V (u : I → ℂ) (i : I) (q : Polynomial ℂ) : MvPolynomial.eval u (V i q) = q.eval (u i) := by
  rw [V, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]

lemma pderiv_V (i j : I) (q : Polynomial ℂ) : MvPolynomial.pderiv i (V j q) =
    if i = j then V j q.derivative else 0 := by
  rw [V, Derivation.map_aeval, MvPolynomial.pderiv_X]
  split_ifs with h
  · subst h; simp [V]
  · simp [Pi.single_apply, Ne.symm h, h]

noncomputable def pd (i : I) (a b : ℝ) (f : K I) : K I :=
  MvPolynomial.X i * (1 - MvPolynomial.X i) * MvPolynomial.pderiv i f +
    (MvPolynomial.C ((a : ℂ) + 1) - MvPolynomial.C ((a : ℂ) + b + 2) * MvPolynomial.X i) * f

noncomputable def D2 (i : I) (a b : ℝ) (f : K I) : K I := pd i a b (MvPolynomial.pderiv i f)

noncomputable def slice (u : I → ℂ) (i : I) : K I →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun j => if j = i then Polynomial.X else Polynomial.C (u j))

lemma slice_eval (u : I → ℂ) (i : I) (x : ℂ) (f : K I) :
    (slice u i f).eval x = MvPolynomial.eval (Function.update u i x) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [slice]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    congr 1
    by_cases h : j = i
    · subst h; simp [slice]
    · simp [slice, h]

lemma slice_deriv (u : I → ℂ) (i : I) (f : K I) :
    (slice u i f).derivative = slice u i (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [slice]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X]
    by_cases h : j = i
    · subst h; simp [slice]; ring
    · simp [slice, h, Ne.symm h]; ring

lemma slice_pd (u : I → ℂ) (i : I) (a b : ℝ) (f : K I) :
    slice u i (pd i a b f) = delta a b (slice u i f) := by
  rw [pd, delta, slice_deriv]
  simp [slice]

lemma slice_deg (u : I → ℂ) (i : I) (f : K I) : (slice u i f).natDegree ≤ f.totalDegree := by
  have := MvPolynomial.aeval_natDegree_le (m := f.totalDegree) (n := 1) f le_rfl
    (fun j => if j = i then Polynomial.X else Polynomial.C (u j)) (fun j => by
      split_ifs
      · exact Polynomial.natDegree_X_le
      · simp)
  simpa [slice] using this

lemma delta_deg (a b : ℝ) (q : Polynomial ℂ) : (delta a b q).natDegree ≤ q.natDegree + 1 := by
  rw [delta]
  refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
  · rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp
    · have h1 := Polynomial.natDegree_derivative_le q
      have h2 : (Polynomial.X * (1 - Polynomial.X) : Polynomial ℂ).natDegree ≤ 2 := by compute_degree
      refine Polynomial.natDegree_mul_le.trans ?_
      omega
  · have h2 : (Polynomial.C ((a : ℂ) + 1) - Polynomial.C ((a : ℂ) + b + 2) * Polynomial.X :
        Polynomial ℂ).natDegree ≤ 1 := by compute_degree
    refine Polynomial.natDegree_mul_le.trans ?_
    omega

lemma pd_zero {D : ℕ} (w ξ : I → Fin D → ℂ) (i : I) {a b : ℝ} (hab : 0 < a + b + 2)
    (hq : ∀ q : Polynomial ℂ, q.natDegree < D → ∑ x, w i x * q.eval (ξ i x) = Lf a b q)
    (f : K I) (hf : f.totalDegree + 1 < D) :
    ∑ s : I → Fin D, (∏ j, w j (s j)) * MvPolynomial.eval (fun j => ξ j (s j)) (pd i a b f) = 0 := by
  refine sum_zero_coord w (fun s => MvPolynomial.eval (fun j => ξ j (s j)) (pd i a b f)) i fun s => ?_
  have h1 : ∀ x, MvPolynomial.eval (fun j => ξ j (Function.update s i x j)) (pd i a b f) =
      (delta a b (slice (fun j => ξ j (s j)) i f)).eval (ξ i x) := by
    intro x
    rw [← slice_pd, slice_eval]
    congr 2
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [h1]
  rw [hq, Lf_delta hab]
  have := slice_deg (fun j => ξ j (s j)) i f
  have := delta_deg a b (slice (fun j => ξ j (s j)) i f)
  omega

lemma pderiv_prod_zero {T : Type*} (s : Finset T) (f : T → K I) (i : I)
    (h : ∀ t ∈ s, MvPolynomial.pderiv i (f t) = 0) : MvPolynomial.pderiv i (∏ t ∈ s, f t) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [prod_insert ht, Derivation.leibniz, h t (mem_insert_self t s),
      ih fun x hx => h x (mem_insert_of_mem hx)]
    simp

lemma logder {T : Type*} (s : Finset T) (f : T → K I) (g : T → ℂ) (i : I) (u : I → ℂ)
    (h : ∀ t ∈ s, MvPolynomial.eval u (MvPolynomial.pderiv i (f t)) = MvPolynomial.eval u (f t) * g t) :
    MvPolynomial.eval u (MvPolynomial.pderiv i (∏ t ∈ s, f t)) =
      MvPolynomial.eval u (∏ t ∈ s, f t) * ∑ t ∈ s, g t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [prod_insert ht, sum_insert ht, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    rw [h t (mem_insert_self t s), ih fun x hx => h x (mem_insert_of_mem hx)]
    ring

variable {n : ℕ} (ι : Fin n → I)

noncomputable def W (p : Fin n → Polynomial ℂ) : K I := (Matrix.of fun i l => V (ι l) (p i)).det

lemma ev_W (u : I → ℂ) (p : Fin n → Polynomial ℂ) : MvPolynomial.eval u (W ι p) =
    (Matrix.of fun i l => (p i).eval (u (ι l))).det := by
  rw [W, RingHom.map_det]
  congr 1
  ext i l
  simp [ev_V]

lemma W_pd_zero (p : Fin n → Polynomial ℂ) (i : I) (h : ∀ l, ι l ≠ i) :
    MvPolynomial.pderiv i (W ι p) = 0 := by
  rw [W, Matrix.det_apply', map_sum]
  refine sum_eq_zero fun σ _ => ?_
  rw [Derivation.leibniz, Derivation.map_intCast, pderiv_prod_zero]
  · simp
  · intro l _
    rw [Matrix.of_apply, pderiv_V, if_neg (h l).symm]

lemma D2_mul (i : I) (a b : ℝ) (f r : K I) (h : MvPolynomial.pderiv i r = 0) :
    D2 i a b (r * f) = r * D2 i a b f := by
  have h1 : ∀ g, MvPolynomial.pderiv i (r * g) = r * MvPolynomial.pderiv i g := by
    intro g; rw [Derivation.leibniz, h]; simp
  rw [D2, D2, pd, pd, h1, h1]; ring

lemma D2_V (i : I) (a b : ℝ) (q : Polynomial ℂ) : D2 i a b (V i q) = V i (Dj a b q) := by
  rw [D2, pd, pderiv_V, if_pos rfl, pderiv_V, if_pos rfl, Dj, delta]
  simp [V]

lemma D2_sum {T : Type*} (s : Finset T) (f : T → K I) (i : I) (a b : ℝ) :
    D2 i a b (∑ t ∈ s, f t) = ∑ t ∈ s, D2 i a b (f t) := by
  simp only [D2, pd, map_sum, mul_sum, sum_add_distrib]

lemma W_eig (hι : Function.Injective ι) (p : Fin n → Polynomial ℂ) (a b : ℝ) (lam : Fin n → ℂ)
    (hp : ∀ i, Dj a b (p i) = Polynomial.C (lam i) * p i) :
    ∑ l, D2 (ι l) a b (W ι p) = MvPolynomial.C (∑ i, lam i) * W ι p := by
  rw [W, Matrix.det_apply', mul_sum]
  simp only [D2_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have h1 : ∀ l, D2 (ι l) a b (((Equiv.Perm.sign σ : ℤ) : K I) *
      ∏ i, (Matrix.of fun i l => V (ι l) (p i)) (σ i) i) =
      MvPolynomial.C (lam (σ l)) * (((Equiv.Perm.sign σ : ℤ) : K I) *
        ∏ i, (Matrix.of fun i l => V (ι l) (p i)) (σ i) i) := by
    intro l
    rw [D2_mul _ _ _ _ _ (Derivation.map_intCast _ _), ← mul_prod_erase univ _ (mem_univ l), mul_comm (_ : K I) (∏ i ∈ univ.erase l, _),
      D2_mul, Matrix.of_apply, D2_V, hp, V_mul, V_C]
    · ring
    · refine pderiv_prod_zero _ _ _ fun t ht => ?_
      rw [Matrix.of_apply, pderiv_V, if_neg fun h => ne_of_mem_erase ht (hι h).symm]
  rw [sum_congr rfl fun l _ => h1 l, ← sum_mul, ← map_sum, Equiv.sum_comp σ lam]

noncomputable def mon (n : ℕ) : Fin n → Polynomial ℂ := fun i => Polynomial.X ^ (i : ℕ)

lemma W_lin (p : Fin n → Polynomial ℂ) (hp : ∀ i, (p i).natDegree < n) :
    W ι p = MvPolynomial.C (Matrix.of fun i l : Fin n => (p i).coeff l).det * W ι (mon n) := by
  rw [W, W, RingHom.map_det, ← Matrix.det_mul]
  congr 1
  ext1 i l
  rw [Matrix.mul_apply, Matrix.of_apply]
  conv_lhs => rw [(p i).as_sum_range' n (hp i)]
  rw [V, map_sum, ← Fin.sum_univ_eq_sum_range
    (fun t => (Polynomial.aeval (MvPolynomial.X (ι l) : K I)) (Polynomial.monomial t ((p i).coeff t)))]
  refine sum_congr rfl fun t _ => ?_
  simp [V, mon, Polynomial.aeval_monomial]

lemma W_mon_pd (hι : Function.Injective ι) (u : I → ℂ) (hu : ∀ i l, i ≠ l → u (ι i) ≠ u (ι l))
    (l : Fin n) : MvPolynomial.eval u (MvPolynomial.pderiv (ι l) (W ι (mon n))) =
      MvPolynomial.eval u (W ι (mon n)) * ∑ i, if i = l then 0 else 1 / (u (ι l) - u (ι i)) := by
  have h0 : W ι (mon n) = ∏ i : Fin n, ∏ j ∈ Ioi i,
      ((MvPolynomial.X (ι j) : K I) - MvPolynomial.X (ι i)) := by
    rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, W]
    congr 1
    ext1 i j
    simp [V, mon, Matrix.vandermonde_apply]
  rw [h0, logder univ _ (fun i => ∑ j ∈ Ioi i,
    ((if j = l then 1 else 0) - (if i = l then 1 else 0)) / (u (ι j) - u (ι i)))]
  · congr 1
    have e1 : ∀ i : Fin n, ∑ j ∈ Ioi i,
        ((if j = l then (1 : ℂ) else 0) - (if i = l then 1 else 0)) / (u (ι j) - u (ι i)) =
        ∑ j, ((if i < l then (if j = l then 1 / (u (ι l) - u (ι i)) else 0) else 0) -
          (if i = l then (if l < j then 1 / (u (ι j) - u (ι l)) else 0) else 0)) := by
      intro i
      have : Ioi i = univ.filter (fun j => i < j) := by ext; simp
      rw [this, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : j = l
      · subst h1
        by_cases h2 : i < j
        · simp [h2, h2.ne]
        · by_cases h3 : i = j <;> simp [h2, h3]
      · by_cases h2 : i = l
        · subst h2
          by_cases h3 : i < j
          · simp [h1, h3, neg_div]
          · simp [h1, h3]
        · simp [h1, h2]
    rw [sum_congr rfl fun i _ => e1 i]
    simp only [sum_sub_distrib]
    have e2 : ∑ i : Fin n, ∑ j : Fin n, (if i = l then (if l < j then 1 / (u (ι j) - u (ι l)) else 0) else 0)
        = ∑ j, if l < j then 1 / (u (ι j) - u (ι l)) else 0 := by
      rw [sum_comm]; simp
    have e3 : ∑ i : Fin n, ∑ j : Fin n, (if i < l then (if j = l then 1 / (u (ι l) - u (ι i)) else 0) else 0)
        = ∑ i, if i < l then 1 / (u (ι l) - u (ι i)) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i < l <;> simp [h]
    rw [e2, e3, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i l with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp only [h, h.ne', h.not_gt, if_true, if_false, zero_sub]
      rw [← neg_sub (u (ι i)) (u (ι l)), one_div, one_div, inv_neg]
  · intro i _
    refine logder _ _ _ _ _ fun j hj => ?_
    have hij : i < j := mem_Ioi.1 hj
    have h1 : u (ι j) - u (ι i) ≠ 0 := sub_ne_zero.2 (hu _ _ hij.ne')
    simp only [map_sub, MvPolynomial.pderiv_X, MvPolynomial.eval_X]
    rw [mul_div_cancel₀ _ h1]
    simp only [Pi.single_apply, hι.eq_iff, eq_comm]
    split_ifs <;> simp
end

end OMA.P_arxiv_2607_25760_c2

namespace OMA.P_arxiv_2607_25760_c2
open Polynomial Finset

section
variable {m : ℕ} (R L : Matrix (Fin m) (Fin m) ℂ)

noncomputable def BB : Matrix (Fin m) (Fin m) ℂ[X] := (X : ℂ[X]) • R.map C + (-L).map C

noncomputable def gam : ℂ[X] := (BB R L).adjugate.trace

lemma BB_eval (x : ℂ) : (evalRingHom x).mapMatrix (BB R L) = x • R - L := by
  ext i j
  simp [BB, sub_eq_add_neg]
  ring

lemma chi_eval (x : ℂ) : (chi R L).eval x = (x • R - L).det := by
  rw [← BB_eval, ← RingHom.map_det]; rfl

lemma adj_eval (x : ℂ) (i j : Fin m) :
    ((BB R L).adjugate i j).eval x = (x • R - L).adjugate i j := by
  rw [← BB_eval, ← RingHom.map_adjugate]; rfl

lemma gam_eval (x : ℂ) (h : (x • R - L).det ≠ 0) :
    (gam R L).eval x = (x • R - L).det * (x • R - L)⁻¹.trace := by
  rw [gam, Matrix.trace, eval_finsetSum, Matrix.trace, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, adj_eval, adj_eq _ h, Matrix.diag_apply]

lemma chi_deriv (x : ℂ) (h : (x • R - L).det ≠ 0) :
    (derivative (chi R L)).eval x = (x • R - L).det * ((x • R - L)⁻¹ * R).trace := by
  set M := x • R - L with hM
  have h1 : (chi R L).comp (X + C x) =
      C M.det * (1 + (X : ℂ[X]) • (M⁻¹ * R).map C).det := by
    refine Polynomial.funext fun z => ?_
    have e1 : (evalRingHom z).mapMatrix (1 + (X : ℂ[X]) • (M⁻¹ * R).map C) = 1 + z • (M⁻¹ * R) := by
      rw [map_add, map_one]
      congr 1
      generalize M⁻¹ * R = Z
      ext i j
      simp
      ring
    have e2 : ((1 + (X : ℂ[X]) • (M⁻¹ * R).map C).det).eval z = (1 + z • (M⁻¹ * R)).det := by
      rw [← e1, ← RingHom.map_det]; rfl
    rw [eval_comp, chi_eval, eval_mul, eval_C, e2, ← Matrix.det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.one_mul, hM]
    simp only [eval_add, eval_X, eval_C, add_smul]
    abel
  have h2 := congrArg (fun p => (derivative p).eval 0) h1
  simp only [derivative_comp, derivative_C_mul, eval_mul, eval_C, eval_comp,
    Matrix.derivative_det_one_add_X_smul] at h2
  simpa using h2

lemma gam_deriv (x : ℂ) (h : (x • R - L).det ≠ 0) :
    (derivative (gam R L)).eval x = (x • R - L).det *
      (((x • R - L)⁻¹ * R).trace * (x • R - L)⁻¹.trace -
        ((x • R - L)⁻¹ * R * (x • R - L)⁻¹).trace) := by
  have hc := chi_deriv R L x h
  set M := x • R - L with hM
  set a' : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => (derivative ((BB R L).adjugate i j)).eval x with ha'
  have h1 : R * M.adjugate + M * a' = ((derivative (chi R L)).eval x) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    have e0 : ((BB R L) * (BB R L).adjugate) i j = (chi R L • (1 : Matrix (Fin m) (Fin m) ℂ[X])) i j := by
      rw [Matrix.mul_adjugate]; rfl
    have e1 := congrArg (fun p => (derivative p).eval x) e0
    simp only [Matrix.mul_apply, derivative_sum, eval_finsetSum, derivative_mul, eval_add, eval_mul] at e1
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
    have e2 : ∀ l, (derivative (BB R L i l)).eval x = R i l := by
      intro l; simp [BB]
    have e3 : ∀ l, (BB R L i l).eval x = M i l := by
      intro l; rw [hM, ← BB_eval]; rfl
    simp only [e2, e3, adj_eval] at e1
    refine e1.trans ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 h
  have h2 : M.adjugate = M.det • M⁻¹ := by
    ext i j; rw [adj_eq M h, Matrix.smul_apply, smul_eq_mul]
  have h3 : a' = ((derivative (chi R L)).eval x) • M⁻¹ - M.det • (M⁻¹ * R * M⁻¹) := by
    have := congrArg (fun Z => M⁻¹ * Z) h1
    simp only [Matrix.mul_add, h2, Matrix.mul_smul, Matrix.mul_one] at this
    rw [← Matrix.mul_assoc M⁻¹ M, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, ← Matrix.mul_assoc] at this
    rw [← this]; abel
  have h4 : (derivative (gam R L)).eval x = a'.trace := by
    rw [gam, Matrix.trace, derivative_sum, eval_finsetSum]; rfl
  rw [h4, h3, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hc, smul_eq_mul, smul_eq_mul]
  ring

lemma chi_ne (h : R.det ≠ 0) : chi R L ≠ 0 := by
  rw [chi_eq R L h]
  exact mul_ne_zero (C_ne_zero.2 h) (Matrix.charpoly_monic _).ne_zero

lemma chi_gam : derivative (chi 1 L) = gam 1 L := by
  have h1 : chi 1 L ≠ 0 := chi_ne 1 L (by simp)
  refine eq_of_infinite_eval_eq _ _ ?_
  refine Set.Infinite.mono ?_ ((chi 1 L).roots.toFinset.finite_toSet.infinite_compl)
  intro x hx
  have hx' : (x • (1 : Matrix (Fin m) (Fin m) ℂ) - L).det ≠ 0 := by
    intro h0
    apply hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h1, IsRoot.def, chi_eval, h0]
  rw [Set.mem_ofPred_eq, chi_deriv _ _ _ hx', gam_eval _ _ _ hx', Matrix.mul_one]
end

section
variable {k m : ℕ}

lemma Aff_eq {I : Type} (lev : I → Fin k) (u : I → ℂ) (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) (α : I) :
    Aff (u α) (eC lev u α) Λ = u α • remainder Λ (lev α) - Λ (lev α) := by
  rw [Aff]
  simp only [eC]
  rw [sumlev]
  module

/-- the operator as a linear map in the derivatives -/
noncomputable def OP (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) (kk : Fin k → ℂ) (KK : ℂ)
    (S2 : Fin k → Fin k → Fin m → Fin m → Fin m → Fin m → ℂ) (S1 : Fin k → Fin m → Fin m → ℂ) : ℂ :=
  (∑ j : Fin k, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (1 - Λ j) a d * Λ j c b * S2 j j a b c d) -
    (1 / 2) * (∑ j : Fin k, ∑ l : Fin k, if j = l then 0 else
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (Λ j a d * Λ l c b + Λ j c b * Λ l a d) * S2 j l a b c d) +
    ∑ j : Fin k, ∑ a : Fin m, ∑ b : Fin m, ((if a = b then kk j else 0) - KK * Λ j a b) * S1 j a b

lemma OP_add (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) (kk : Fin k → ℂ) (KK : ℂ)
    (S2 S2' : Fin k → Fin k → Fin m → Fin m → Fin m → Fin m → ℂ) (S1 S1' : Fin k → Fin m → Fin m → ℂ) :
    OP Λ kk KK (fun j l a b c d => S2 j l a b c d + S2' j l a b c d) (fun j a b => S1 j a b + S1' j a b) =
      OP Λ kk KK S2 S1 + OP Λ kk KK S2' S1' := by
  have h : ∀ (p : Prop) [Decidable p] (x y : ℂ), (if p then 0 else x + y) =
      (if p then 0 else x) + (if p then 0 else y) := by intro p _ x y; split_ifs <;> simp
  simp only [OP, mul_add, sum_add_distrib, h]
  ring

lemma OP_smul (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) (kk : Fin k → ℂ) (KK : ℂ) (x : ℂ)
    (S2 : Fin k → Fin k → Fin m → Fin m → Fin m → Fin m → ℂ) (S1 : Fin k → Fin m → Fin m → ℂ) :
    OP Λ kk KK (fun j l a b c d => x * S2 j l a b c d) (fun j a b => x * S1 j a b) =
      x * OP Λ kk KK S2 S1 := by
  have h : ∀ (p : Prop) [Decidable p] (y : ℂ), (if p then 0 else x * y) =
      x * (if p then 0 else y) := by intro p _ y; split_ifs <;> simp
  simp only [OP, mul_left_comm _ x, ← mul_sum, h]
  ring

lemma OP_sum {S : Type} (T : Finset S) (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) (kk : Fin k → ℂ) (KK : ℂ)
    (x : S → ℂ) (S2 : S → Fin k → Fin k → Fin m → Fin m → Fin m → Fin m → ℂ)
    (S1 : S → Fin k → Fin m → Fin m → ℂ) :
    OP Λ kk KK (fun j l a b c d => ∑ s ∈ T, x s * S2 s j l a b c d)
      (fun j a b => ∑ s ∈ T, x s * S1 s j a b) = ∑ s ∈ T, x s * OP Λ kk KK (S2 s) (S1 s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [OP]
  | insert s T hs ih => simp only [sum_insert hs, OP_add, OP_smul, ih]

lemma op_eq (κ : Fin (k + 1) → ℝ) (f : (Fin k → Matrix (Fin m) (Fin m) ℂ) → ℂ)
    (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) : jacobiOperator κ f Λ =
    OP Λ (fun j => ((κ j.castSucc + m / 2 : ℝ) : ℂ)) (((∑ i, κ i) + (k + 1) * m / 2 : ℝ) : ℂ)
      (fun j l a b c d => partialDeriv j a b (partialDeriv l c d f) Λ)
      (fun j a b => partialDeriv j a b f Λ) := rfl

/-- the coefficient computation -/
lemma coef (κ : Fin (k + 1) → ℝ) [NeZero m] (τ : Fin k → Fin m → ℕ)
    (u : (Σ j : Fin k, Fin (τ j 0)) → ℂ) (j : Fin k) (l : Fin (τ j 0)) :
    ((m : ℂ) - 1) * (1 - 2 * u ⟨j, l⟩) + 2 * ∑ β, fc Sigma.fst u ⟨j, l⟩ β +
      ∑ v, eC Sigma.fst u ⟨j, l⟩ v * ((κ v.castSucc + m / 2 : ℝ) : ℂ) +
      (((∑ i, κ i) + (k + 1) * m / 2 : ℝ) : ℂ) * u ⟨j, l⟩ =
    -((((κ j.castSucc - m / 2 : ℝ) : ℂ) + 1) -
      (((κ j.castSucc - m / 2 : ℝ) : ℂ) + ((secondIndex κ τ j - m / 2 : ℝ) : ℂ) + 2) * u ⟨j, l⟩) -
      2 * (u ⟨j, l⟩ * (1 - u ⟨j, l⟩)) *
        ∑ i : Fin (τ j 0), if i = l then 0 else 1 / (u ⟨j, l⟩ - u ⟨j, i⟩) := by
  set x := u ⟨j, l⟩ with hx
  have h1 : ∑ β, fc Sigma.fst u ⟨j, l⟩ β = x * ∑ v : Fin k, (if j < v then (τ v 0 : ℂ) else 0) -
      (x * (1 - x)) * ∑ i : Fin (τ j 0), if i = l then 0 else 1 / (x - u ⟨j, i⟩) := by
    rw [Fintype.sum_sigma, mul_sum, mul_sum]
    have e : ∑ i : Fin (τ j 0), x * (1 - x) * (if i = l then 0 else 1 / (x - u ⟨j, i⟩)) =
        ∑ v : Fin k, if v = j then ∑ i : Fin (τ j 0), x * (1 - x) *
          (if i = l then 0 else 1 / (x - u ⟨j, i⟩)) else 0 := by simp
    rw [e, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rcases lt_trichotomy v j with h | h | h
    · rw [if_neg h.not_gt, if_neg h.ne, mul_zero, sub_zero]
      refine sum_eq_zero fun i _ => ?_
      have : (⟨v, i⟩ : Σ j : Fin k, Fin (τ j 0)) ≠ ⟨j, l⟩ := fun h' => h.ne (congrArg Sigma.fst h')
      simp [fc, this, h]
    · subst h
      rw [if_neg (lt_irrefl _), if_pos rfl, mul_zero, zero_sub, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i = l
      · subst h; simp [fc]
      · simp [fc, h, hx]; ring
    · rw [if_pos h, if_neg h.ne', sub_zero]
      have : ∀ i, (⟨v, i⟩ : Σ j : Fin k, Fin (τ j 0)) ≠ ⟨j, l⟩ :=
        fun i h' => h.ne' (congrArg Sigma.fst h')
      simp [fc, this, h, h.not_gt, hx, mul_comm]
  have h2 : ∑ v, eC Sigma.fst u ⟨j, l⟩ v * ((κ v.castSucc + m / 2 : ℝ) : ℂ) =
      -x * ∑ v : Fin k, (if v < j then (κ v.castSucc : ℂ) else 0) - x * (j.val * (m / 2)) -
        ((κ j.castSucc : ℂ) + m / 2) := by
    have e1 : ((κ j.castSucc : ℂ) + m / 2) = ∑ v : Fin k, if v = j then ((κ v.castSucc : ℂ) + m / 2) else 0 := by
      simp
    have e2 : (j.val : ℂ) * (m / 2) = ∑ v : Fin k, if v < j then ((m : ℂ) / 2) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 2
      rw [show univ.filter (fun v : Fin k => v < j) = Iio j by ext; simp, Fin.card_Iio]
    rw [e1, e2, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [eC]
    push_cast
    by_cases h : v < j
    · simp [h, h.ne, hx]; ring
    · by_cases h' : v = j
      · subst h'; simp <;> ring
      · simp [h, h']
  have h3 : ((∑ i, κ i : ℝ) : ℂ) = ∑ v : Fin k, (if v < j then (κ v.castSucc : ℂ) else 0) +
      κ j.castSucc + ∑ v : Fin k, (if j < v then (κ v.castSucc : ℂ) else 0) + κ (Fin.last k) := by
    have e1 : (κ j.castSucc : ℂ) = ∑ v : Fin k, if v = j then (κ v.castSucc : ℂ) else 0 := by simp
    rw [Fin.sum_univ_castSucc]
    push_cast
    rw [e1, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rcases lt_trichotomy v j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h4 : ((secondIndex κ τ j : ℝ) : ℂ) = 2 * ∑ v : Fin k, (if j < v then (τ v 0 : ℂ) else 0) +
      (∑ v : Fin k, (if j < v then (κ v.castSucc : ℂ) else 0) + κ (Fin.last k)) +
      ((k : ℂ) - 1 - j.val) * m / 2 := by
    rw [secondIndex, sum_filter, sum_filter, Fin.sum_univ_castSucc]
    have : j.castSucc < Fin.last k := Fin.castSucc_lt_last j
    rw [if_pos this]
    push_cast
    simp only [Fin.castSucc_lt_castSucc_iff, apply_ite Complex.ofReal, Complex.ofReal_zero,
      Complex.ofReal_natCast]
  rw [h1, h2]
  push_cast at h3 ⊢
  rw [h3, h4]
  ring

lemma bb_gt (κ : Fin (k + 1) → ℝ) [NeZero m] (τ : Fin k → Fin m → ℕ)
    (hκ : ∀ i, (m : ℝ) / 2 - 1 < κ i) (j : Fin k) : -1 < secondIndex κ τ j - m / 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  have h1 : (0 : ℝ) ≤ ∑ l ∈ univ.filter (fun l : Fin k => j < l), (τ l 0 : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h2 : ((k : ℝ) - j.val) * ((m : ℝ) / 2 - 1) <
      ∑ l ∈ univ.filter (fun l : Fin (k + 1) => j.castSucc < l), κ l := by
    have hc : ((univ.filter (fun l : Fin (k + 1) => j.castSucc < l)).card : ℝ) = (k : ℝ) - j.val := by
      rw [show univ.filter (fun l : Fin (k + 1) => j.castSucc < l) = Ioi j.castSucc by ext; simp,
        Fin.card_Ioi]
      have := j.2
      rw [Fin.val_castSucc, show k + 1 - 1 - j.val = k - j.val by omega, Nat.cast_sub (by omega)]
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    refine sum_lt_sum_of_nonempty ⟨Fin.last k, ?_⟩ fun i _ => hκ i
    simp [Fin.castSucc_lt_last]
  have h3 : (1 : ℝ) ≤ (k : ℝ) - j.val := by
    have := j.2
    have : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  rw [secondIndex]
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hm)]
end

end OMA.P_arxiv_2607_25760_c2

namespace OMA.P_arxiv_2607_25760_c2
open Finset

section
variable {k m : ℕ} (nn : Fin k → ℕ)

abbrev Ix := Σ j : Fin k, Fin (nn j)

def iot (j : Fin k) : Fin (nn j) → Ix nn := fun l => ⟨j, l⟩

lemma iot_inj (j : Fin k) : Function.Injective (iot nn j) := by
  intro a b h
  simpa [iot] using h

noncomputable def AA (p : ∀ j, Fin (nn j) → Polynomial ℂ) : K (Ix nn) := ∏ j, W (iot nn j) (p j)

lemma AA_split (p : ∀ j, Fin (nn j) → Polynomial ℂ) (j : Fin k) :
    ∃ r : K (Ix nn), (∀ l, MvPolynomial.pderiv (iot nn j l) r = 0) ∧
      AA nn p = r * W (iot nn j) (p j) := by
  refine ⟨∏ i ∈ univ.erase j, W (iot nn i) (p i), fun l => ?_, ?_⟩
  · refine pderiv_prod_zero _ _ _ fun i hi => W_pd_zero _ _ _ fun l' h => ?_
    exact ne_of_mem_erase hi (congrArg Sigma.fst h)
  · rw [AA, mul_comm]
    exact (mul_prod_erase univ (fun j => W (iot nn j) (p j)) (mem_univ j)).symm

noncomputable def MM : ∀ j, Fin (nn j) → Polynomial ℂ := fun j => mon (nn j)

lemma pderiv_mul_const (i : Ix nn) (r f : K (Ix nn)) (h : MvPolynomial.pderiv i r = 0) :
    MvPolynomial.pderiv i (r * f) = r * MvPolynomial.pderiv i f := by
  rw [Derivation.leibniz, h]; simp

/-- the boundary factor -/
noncomputable def EE (p : ∀ j, Fin (nn j) → Polynomial ℂ) (i : Ix nn) : K (Ix nn) :=
  MvPolynomial.pderiv i (AA nn p) * AA nn (MM nn) - AA nn p * MvPolynomial.pderiv i (AA nn (MM nn))

lemma EE_rect (p : ∀ j, Fin (nn j) → Polynomial ℂ) (j : Fin k) (c : ℂ)
    (hc : W (iot nn j) (p j) = MvPolynomial.C c * W (iot nn j) (mon (nn j))) (l : Fin (nn j)) :
    EE nn p (iot nn j l) = 0 := by
  obtain ⟨r, hr, hA⟩ := AA_split nn p j
  obtain ⟨r', hr', hD⟩ := AA_split nn (MM nn) j
  rw [EE, hA, hD, pderiv_mul_const nn _ _ _ (hr l), pderiv_mul_const nn _ _ _ (hr' l), MM, hc,
    pderiv_mul_const nn _ _ _ (MvPolynomial.pderiv_C)]
  ring

lemma AA_eig (p : ∀ j, Fin (nn j) → Polynomial ℂ) (j : Fin k) (a b : ℝ) (lam : ℂ)
    (h : ∑ l, D2 (iot nn j l) a b (W (iot nn j) (p j)) = MvPolynomial.C lam * W (iot nn j) (p j)) :
    ∑ l, D2 (iot nn j l) a b (AA nn p) = MvPolynomial.C lam * AA nn p := by
  obtain ⟨r, hr, hA⟩ := AA_split nn p j
  rw [hA]
  simp only [fun l => D2_mul (iot nn j l) a b (W (iot nn j) (p j)) r (hr l)]
  rw [← mul_sum, h]; ring

lemma lead_det_ne {n : ℕ} {a b : ℝ} (ha : -1 < a) (h : 0 < a + b + 2) :
    (Matrix.of fun i l : Fin n => (jac a b i).coeff l).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular]
  · exact prod_ne_zero_iff.2 fun i _ => jac_lead ha h i
  · intro i l hil
    have hil' : (i : ℕ) < l := hil
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((jac_natDegree a b i).trans_lt hil')

lemma jac_W {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ι : Fin n → I) (a b : ℝ) :
    W ι (fun i => jac a b i) =
      MvPolynomial.C (Matrix.of fun i l : Fin n => (jac a b i).coeff l).det * W ι (mon n) :=
  W_lin ι _ fun i => (jac_natDegree a b i).trans_lt i.2

lemma mon_eig {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ι : Fin n → I)
    (hι : Function.Injective ι) {a b : ℝ} (ha : -1 < a) (h : 0 < a + b + 2) :
    ∃ lam : ℂ, ∑ l, D2 (ι l) a b (W ι (mon n)) = MvPolynomial.C lam * W ι (mon n) := by
  have h1 := W_eig ι hι (fun i => jac a b i) a b _ (fun i => Dj_jac ha i)
  have hc := lead_det_ne (n := n) ha h
  rw [jac_W] at h1
  simp only [fun l => D2_mul (ι l) a b (W ι (mon n)) _ (MvPolynomial.pderiv_C (R := ℂ) (i := ι l)
    (a := (Matrix.of fun i l : Fin n => (jac a b i).coeff l).det))] at h1
  rw [← mul_sum, mul_left_comm] at h1
  refine ⟨_, mul_left_cancel₀ ?_ h1⟩
  rwa [Ne, MvPolynomial.C_eq_zero]

variable (R L : Fin k → Matrix (Fin m) (Fin m) ℂ)

noncomputable def PP : K (Ix nn) := ∏ i : Ix nn, V i (chi (R i.1) (L i.1))

noncomputable def HH (i : Ix nn) : K (Ix nn) :=
  V i (gam (R i.1) (L i.1)) * ∏ i' ∈ univ.erase i, V i' (chi (R i'.1) (L i'.1))

lemma rest_zero (i : Ix nn) :
    MvPolynomial.pderiv i (∏ i' ∈ univ.erase i, V i' (chi (R i'.1) (L i'.1))) = 0 :=
  pderiv_prod_zero _ _ _ fun t ht => by rw [pderiv_V, if_neg (ne_of_mem_erase ht).symm]

lemma HH_eq (i : Ix nn) (h : R i.1 = 1) : HH nn R L i = MvPolynomial.pderiv i (PP nn R L) := by
  rw [HH, PP, ← mul_prod_erase univ _ (mem_univ i), mul_comm (V i (chi _ _)),
    pderiv_mul_const nn _ _ _ (rest_zero nn R L i), pderiv_V, if_pos rfl, h, chi_gam, mul_comm]

section node
variable (u : Ix nn → ℂ) (hu : ∀ i : Ix nn, (u i • R i.1 - L i.1).det ≠ 0)

lemma ev_PP : MvPolynomial.eval u (PP nn R L) = ∏ i : Ix nn, (u i • R i.1 - L i.1).det := by
  rw [PP, map_prod]
  exact prod_congr rfl fun i _ => by rw [ev_V, chi_eval]

include hu in
lemma ev_HH (i : Ix nn) : MvPolynomial.eval u (HH nn R L i) =
    (∏ i : Ix nn, (u i • R i.1 - L i.1).det) * (u i • R i.1 - L i.1)⁻¹.trace := by
  rw [HH, map_mul, map_prod, ev_V, gam_eval _ _ _ (hu i), ← mul_prod_erase univ _ (mem_univ i)]
  simp only [ev_V, chi_eval]; ring

include hu in
lemma ev_dHH (i : Ix nn) : MvPolynomial.eval u (MvPolynomial.pderiv i (HH nn R L i)) =
    (∏ i : Ix nn, (u i • R i.1 - L i.1).det) *
      (((u i • R i.1 - L i.1)⁻¹ * R i.1).trace * (u i • R i.1 - L i.1)⁻¹.trace -
        ((u i • R i.1 - L i.1)⁻¹ * R i.1 * (u i • R i.1 - L i.1)⁻¹).trace) := by
  rw [HH, mul_comm, pderiv_mul_const nn _ _ _ (rest_zero nn R L i), pderiv_V, if_pos rfl, map_mul,
    map_prod, ev_V, gam_deriv _ _ _ (hu i), ← mul_prod_erase univ _ (mem_univ i)]
  simp only [ev_V, chi_eval]; ring

lemma ev_dDD (hinj : Function.Injective u) (j : Fin k) (l : Fin (nn j)) :
    MvPolynomial.eval u (MvPolynomial.pderiv ⟨j, l⟩ (AA nn (MM nn))) =
      MvPolynomial.eval u (AA nn (MM nn)) *
        ∑ i : Fin (nn j), if i = l then 0 else 1 / (u ⟨j, l⟩ - u ⟨j, i⟩) := by
  obtain ⟨r, hr, hD⟩ := AA_split nn (MM nn) j
  have h1 := W_mon_pd (iot nn j) (iot_inj nn j) u (fun i l hil h => hil (iot_inj nn j (hinj h))) l
  have h2 := hr l
  change MvPolynomial.eval u (MvPolynomial.pderiv (iot nn j l) (AA nn (MM nn))) = _
  rw [hD, pderiv_mul_const nn _ _ _ h2, map_mul, map_mul, MM, h1]
  simp only [iot]; ring

include hu in
/-- pointwise identity at a node -/
lemma node_point (p : ∀ j, Fin (nn j) → Polynomial ℂ) (hinj : Function.Injective u) (a b : ℝ)
    (j : Fin k) (l : Fin (nn j)) :
    MvPolynomial.eval u (AA nn p * AA nn (MM nn)) * (∏ i : Ix nn, (u i • R i.1 - L i.1).det) *
      (u ⟨j, l⟩ * (1 - u ⟨j, l⟩) *
        (((u ⟨j, l⟩ • R j - L j)⁻¹ * R j * (u ⟨j, l⟩ • R j - L j)⁻¹).trace -
          ((u ⟨j, l⟩ • R j - L j)⁻¹ * R j).trace * (u ⟨j, l⟩ • R j - L j)⁻¹.trace) +
        (-(((a : ℂ) + 1) - ((a : ℂ) + b + 2) * u ⟨j, l⟩) - 2 * (u ⟨j, l⟩ * (1 - u ⟨j, l⟩)) *
          ∑ i : Fin (nn j), if i = l then 0 else 1 / (u ⟨j, l⟩ - u ⟨j, i⟩)) *
          (u ⟨j, l⟩ • R j - L j)⁻¹.trace) =
    MvPolynomial.eval u (MvPolynomial.X ⟨j, l⟩ * (1 - MvPolynomial.X ⟨j, l⟩) * EE nn p ⟨j, l⟩ *
        HH nn R L ⟨j, l⟩) -
      MvPolynomial.eval u (pd ⟨j, l⟩ a b (AA nn p * AA nn (MM nn) * HH nn R L ⟨j, l⟩)) := by
  have h1 := ev_HH nn R L u hu ⟨j, l⟩
  have h2 := ev_dHH nn R L u hu ⟨j, l⟩
  have h3 := ev_dDD nn u hinj j l
  simp only [pd, EE, Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_mul, map_one,
    MvPolynomial.eval_X, MvPolynomial.eval_C, h1, h2, h3]
  ring
end node

/-- the boundary terms of the first level -/
lemma bound_poly (p : ∀ j, Fin (nn j) → Polynomial ℂ) (j : Fin k) (a b : ℝ) (lA lD : ℂ)
    (hA : ∑ l, D2 (iot nn j l) a b (AA nn p) = MvPolynomial.C lA * AA nn p)
    (hD : ∑ l, D2 (iot nn j l) a b (AA nn (MM nn)) = MvPolynomial.C lD * AA nn (MM nn))
    (hR : R j = 1) :
    ∑ l : Fin (nn j), MvPolynomial.X ⟨j, l⟩ * (1 - MvPolynomial.X ⟨j, l⟩) * EE nn p ⟨j, l⟩ *
        HH nn R L ⟨j, l⟩ =
      ∑ l : Fin (nn j), pd ⟨j, l⟩ a b (EE nn p ⟨j, l⟩ * PP nn R L) -
        MvPolynomial.C (lA - lD) * (AA nn p * AA nn (MM nn) * PP nn R L) := by
  have h1 : ∀ l : Fin (nn j), MvPolynomial.X ⟨j, l⟩ * (1 - MvPolynomial.X ⟨j, l⟩) * EE nn p ⟨j, l⟩ *
        HH nn R L ⟨j, l⟩ = pd ⟨j, l⟩ a b (EE nn p ⟨j, l⟩ * PP nn R L) -
      (D2 (iot nn j l) a b (AA nn p) * (AA nn (MM nn) * PP nn R L) -
        D2 (iot nn j l) a b (AA nn (MM nn)) * (AA nn p * PP nn R L)) := by
    intro l
    rw [HH_eq nn R L ⟨j, l⟩ hR]
    simp only [pd, D2, EE, iot, Derivation.leibniz, smul_eq_mul, map_sub]
    ring
  rw [sum_congr rfl fun l _ => h1 l, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hA, hD,
    MvPolynomial.C_sub]
  ring
end

end OMA.P_arxiv_2607_25760_c2

namespace OMA.P_arxiv_2607_25760_c2
open Finset Topology

section
variable {k m : ℕ} (nn : Fin k → ℕ)

lemma exists_quad (a b : Fin k → ℝ) (R L : Fin k → Matrix (Fin m) (Fin m) ℂ)
    (hR : ∀ j, (R j).det ≠ 0) (D : ℕ) :
    ∃ ξ w : Ix nn → Fin D → ℂ, (∀ i x j y, ξ i x = ξ j y → i = j ∧ x = y) ∧
      (∀ i x j, (ξ i x • R j - L j).det ≠ 0) ∧
      ∀ i, ∀ q : Polynomial ℂ, q.natDegree < D →
        ∑ x, w i x * q.eval (ξ i x) = Lf (a i.1) (b i.1) q := by
  obtain ⟨ξ, h1, h2⟩ := exists_nodes (Ix nn) D (⋃ j, ((chi (R j) (L j)).roots.toFinset : Set ℂ))
    (Set.finite_iUnion fun j => Finset.finite_toSet _)
  have h3 : ∀ i, ∃ w : Fin D → ℂ, ∀ n < D, ∑ x, w x * ξ i x ^ n = mu (a i.1) (b i.1) n :=
    fun i => exists_weights _ D (ξ i) fun x y hxy => (h2 i x i y hxy).2
  choose w hw using h3
  refine ⟨ξ, w, h2, fun i x j h0 => h1 i x ?_, fun i q hq => quad (hw i) q hq⟩
  refine Set.mem_iUnion.2 ⟨j, ?_⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (chi_ne _ _ (hR j)),
    Polynomial.IsRoot.def, chi_eval, h0]

lemma prod_rep {D : ℕ} (a b : Fin k → ℝ) (Kj : Fin k → ℂ) (p : ∀ j, Fin (nn j) → Polynomial ℂ)
    (ξ w : Ix nn → Fin D → ℂ)
    (hq : ∀ i, ∀ q : Polynomial ℂ, q.natDegree < D →
        ∑ x, w i x * q.eval (ξ i x) = Lf (a i.1) (b i.1) q)
    (hp : ∀ j i, (p j i).natDegree ≤ m + nn j) (hD : ∀ j, 2 * m + 2 * nn j < D)
    (R L : Fin k → Matrix (Fin m) (Fin m) ℂ) :
    ∏ j, Kj j * (Matrix.of fun i l : Fin (nn j) =>
        Lf (a j) (b j) (p j i * (Polynomial.X ^ (l : ℕ) * chi (R j) (L j)))).det =
      ∑ s : Ix nn → Fin D, ((∏ j, Kj j / ((nn j).factorial : ℂ)) * ((∏ i, w i (s i)) *
        MvPolynomial.eval (fun i => ξ i (s i)) (AA nn p * AA nn (MM nn)))) *
        ∏ i : Ix nn, (ξ i (s i) • R i.1 - L i.1).det := by
  set G : ∀ j : Fin k, (Fin (nn j) → Fin D) → ℂ := fun j t => (∏ l, w (iot nn j l) (t l)) *
      ((Matrix.of fun i l : Fin (nn j) => (p j i).eval (ξ (iot nn j l) (t l))).det *
        (Matrix.of fun i l : Fin (nn j) => (ξ (iot nn j l) (t l)) ^ (i : ℕ)).det *
          ∏ l, (chi (R j) (L j)).eval (ξ (iot nn j l) (t l))) with hG
  have h1 : ∀ j, Kj j * (Matrix.of fun i l : Fin (nn j) =>
        Lf (a j) (b j) (p j i * (Polynomial.X ^ (l : ℕ) * chi (R j) (L j)))).det =
        (Kj j / ((nn j).factorial : ℂ)) * ∑ t, G j t := by
    intro j
    have := andreief (fun l => w (iot nn j l)) (fun l => ξ (iot nn j l)) (Lf (a j) (b j))
      (fun l q hqd => hq (iot nn j l) q hqd) (p j) (chi (R j) (L j)) (fun i l => by
        have h1 := hp j i
        have h2 := chi_natDegree (R j) (L j)
        have h3 := hD j
        have h4 := l.2
        have h5 : (Polynomial.X ^ (l : ℕ) * chi (R j) (L j)).natDegree ≤ l + m :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_pow]; omega)
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        omega)
    rw [hG, this]
    have hf : ((nn j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  rw [prod_congr rfl fun j _ => h1 j, prod_mul_distrib, ← sum_sigma_pi nn G, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_assoc]
  congr 1
  have g1 : ∏ j, ∏ l, w (iot nn j l) (s ⟨j, l⟩) = ∏ i, w i (s i) :=
    (Fintype.prod_sigma (fun i : Ix nn => w i (s i))).symm
  have g2 : ∏ j, ∏ l, (chi (R j) (L j)).eval (ξ (iot nn j l) (s ⟨j, l⟩)) =
      ∏ i : Ix nn, (ξ i (s i) • R i.1 - L i.1).det := by
    rw [Fintype.prod_sigma]
    exact prod_congr rfl fun j _ => prod_congr rfl fun l _ => by rw [chi_eval]; rfl
  have g3 : ∏ j, (Matrix.of fun i l : Fin (nn j) => (p j i).eval (ξ (iot nn j l) (s ⟨j, l⟩))).det =
      MvPolynomial.eval (fun i => ξ i (s i)) (AA nn p) := by
    rw [AA, map_prod]
    exact prod_congr rfl fun j _ => by rw [ev_W]; rfl
  have g4 : ∏ j, (Matrix.of fun i l : Fin (nn j) => (ξ (iot nn j l) (s ⟨j, l⟩)) ^ (i : ℕ)).det =
      MvPolynomial.eval (fun i => ξ i (s i)) (AA nn (MM nn)) := by
    rw [AA, map_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [ev_W]
    congr 1
    ext i l
    simp [MM, mon, iot]
  rw [map_mul, ← g1, ← g2, ← g3, ← g4, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by simp only [hG]; ring

lemma pd_sub (i : Ix nn) (a b : ℝ) (f g : K (Ix nn)) : pd i a b (f - g) = pd i a b f - pd i a b g := by
  simp only [pd, map_sub]; ring

lemma pd_0 (i : Ix nn) (a b : ℝ) : pd i a b (0 : K (Ix nn)) = 0 := by
  simp [pd]

noncomputable def ZZ (R L : Fin k → Matrix (Fin m) (Fin m) ℂ) (p : ∀ j, Fin (nn j) → Polynomial ℂ)
    (i : Ix nn) : K (Ix nn) :=
  (if i.1.val = 0 then EE nn p i * PP nn R L else 0) - AA nn p * AA nn (MM nn) * HH nn R L i

lemma bound_total (R L : Fin k → Matrix (Fin m) (Fin m) ℂ) (p : ∀ j, Fin (nn j) → Polynomial ℂ)
    (a b : Fin k → ℝ) (lA lD c : Fin k → ℂ)
    (hA : ∀ j, ∑ l, D2 (iot nn j l) (a j) (b j) (AA nn p) = MvPolynomial.C (lA j) * AA nn p)
    (hD : ∀ j, ∑ l, D2 (iot nn j l) (a j) (b j) (AA nn (MM nn)) =
      MvPolynomial.C (lD j) * AA nn (MM nn))
    (hR : ∀ j : Fin k, j.val = 0 → R j = 1)
    (hc : ∀ j : Fin k, 0 < j.val →
      W (iot nn j) (p j) = MvPolynomial.C (c j) * W (iot nn j) (mon (nn j))) :
    ∑ i : Ix nn, MvPolynomial.X i * (1 - MvPolynomial.X i) * EE nn p i * HH nn R L i =
      ∑ i : Ix nn, pd i (a i.1) (b i.1) (if i.1.val = 0 then EE nn p i * PP nn R L else 0) -
        MvPolynomial.C (∑ j, if j.val = 0 then lA j - lD j else 0) *
          (AA nn p * AA nn (MM nn) * PP nn R L) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, map_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j.val = 0
  · simp only [hj, if_true]
    exact bound_poly nn R L p j (a j) (b j) (lA j) (lD j) (hA j) (hD j) (hR j hj)
  · simp only [hj, if_false, pd_0, sum_const_zero, MvPolynomial.C_0, zero_mul, sub_zero]
    refine sum_eq_zero fun l _ => ?_
    have := EE_rect nn p j (c j) (hc j (Nat.pos_of_ne_zero hj)) l
    rw [show EE nn p ⟨j, l⟩ = 0 from this]; simp
end

lemma rem_cont {k m : ℕ} (j : Fin k) :
    Continuous (fun Λ : Fin k → Matrix (Fin m) (Fin m) ℂ => (remainder Λ j).det) := by
  unfold remainder
  exact Continuous.matrix_det (by fun_prop)

lemma rem_zero {k m : ℕ} (Λ : Fin k → Matrix (Fin m) (Fin m) ℂ) (j : Fin k) (hj : j.val = 0) :
    remainder Λ j = 1 := by
  rw [remainder, filter_false_of_mem, sum_empty, sub_zero]
  intro u _ h
  have : u.val < j.val := h
  omega

set_option maxHeartbeats 1600000 in
theorem main_proof (k m : ℕ) [NeZero m] (κ : Fin (k + 1) → ℝ) (τ : Fin k → Fin m → ℕ)
    (hκ : ∀ i, (m : ℝ) / 2 - 1 < κ i) (hτ : ∀ j, Antitone (τ j))
    (hrect : ∀ j : Fin k, 0 < j.val → ∀ i, τ j i = τ j 0) :
    ∃ c : ℂ, ∀ Λ : Fin k → Matrix (Fin m) (Fin m) ℂ,
      (∀ j, (remainder Λ j).det ≠ 0) →
      jacobiOperator κ (productJacobi κ τ) Λ = c * productJacobi κ τ Λ := by
  set nn : Fin k → ℕ := fun j => τ j 0 with hnn
  set a : Fin k → ℝ := fun j => κ j.castSucc - m / 2 with ha'
  set b : Fin k → ℝ := fun j => secondIndex κ τ j - m / 2 with hb'
  have ha : ∀ j, -1 < a j := fun j => by have := hκ j.castSucc; simp only [ha']; linarith
  have hb : ∀ j, -1 < b j := fun j => bb_gt κ τ hκ j
  have hab : ∀ j, 0 < a j + b j + 2 := fun j => by linarith [ha j, hb j]
  have he : ∀ j, ∃ e : Fin m ⊕ Fin (nn j) ≃ Fin (m + nn j),
      (∀ l, (e (Sum.inl l) : ℕ) = τ j l + (m - 1 - l)) ∧
        (0 < j.val → ∀ i, (e (Sum.inr i) : ℕ) = i) := by
    intro j
    by_cases hj : 0 < j.val
    · obtain ⟨e, h1, h2⟩ := exists_e_rect (m := m) (n := nn j)
      exact ⟨e, fun l => by rw [h1, hrect j hj l], fun _ => h2⟩
    · obtain ⟨e, h1⟩ := exists_e (τ j) (hτ j)
      exact ⟨e, h1, fun h => absurd h hj⟩
  choose e he1 he2 using he
  have hK := fun j => factor_rep (a := κ j.castSucc) (b := secondIndex κ τ j) (ha j) (hb j) (τ j)
    (e j) (he1 j)
  choose Kj hKj using hK
  set p : ∀ j, Fin (nn j) → Polynomial ℂ := fun j i => jac (a j) (b j) (e j (Sum.inr i)) with hp
  have hpdeg : ∀ j i, (p j i).natDegree ≤ m + nn j := fun j i =>
    (jac_natDegree _ _ _).trans (e j (Sum.inr i)).2.le
  have hlA : ∀ j, ∃ lA : ℂ, ∑ l, D2 (iot nn j l) (a j) (b j) (AA nn p) =
      MvPolynomial.C lA * AA nn p := fun j =>
    ⟨_, AA_eig nn p j _ _ _ (W_eig (iot nn j) (iot_inj nn j) (p j) (a j) (b j) _
      (fun i => Dj_jac (ha j) _))⟩
  have hlD : ∀ j, ∃ lD : ℂ, ∑ l, D2 (iot nn j l) (a j) (b j) (AA nn (MM nn)) =
      MvPolynomial.C lD * AA nn (MM nn) := fun j => by
    obtain ⟨lam, h⟩ := mon_eig (iot nn j) (iot_inj nn j) (ha j) (hab j)
    exact ⟨lam, AA_eig nn (MM nn) j _ _ _ h⟩
  choose lA hlA using hlA
  choose lD hlD using hlD
  have hc : ∀ j : Fin k, ∃ c : ℂ, 0 < j.val →
      W (iot nn j) (p j) = MvPolynomial.C c * W (iot nn j) (mon (nn j)) := fun j =>
    ⟨(Matrix.of fun i l : Fin (nn j) => (p j i).coeff l).det, fun hj => W_lin _ _ fun i => by
      have h1 := jac_natDegree (a j) (b j) (e j (Sum.inr i))
      have h2 := he2 j hj i
      have h3 := i.2
      simp only [hp]
      omega⟩
  choose c hc using hc
  set KK : ℂ := (((∑ i, κ i) + (k + 1) * m / 2 : ℝ) : ℂ) with hKK
  set kk : Fin k → ℂ := fun j => ((κ j.castSucc + m / 2 : ℝ) : ℂ) with hkk
  set NI : ℂ := (Fintype.card (Ix nn) : ℂ) with hNI
  set c0 : ℂ := NI * ((m : ℂ) ^ 2 - m) - m * (NI * NI - NI) - KK * m * NI with hc0
  set μ : ℂ := ∑ j : Fin k, if j.val = 0 then lA j - lD j else 0 with hμ
  refine ⟨c0 - μ, fun Λ hΛ => ?_⟩
  set R : Fin k → Matrix (Fin m) (Fin m) ℂ := remainder Λ with hR
  set D : ℕ := ∑ j, (2 * m + 2 * nn j) + ∑ i, (ZZ nn R Λ p i).totalDegree + 2 with hD
  have hD1 : ∀ j, 2 * m + 2 * nn j < D := fun j => by
    have := single_le_sum (f := fun j => 2 * m + 2 * nn j) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  have hD2 : ∀ i, (ZZ nn R Λ p i).totalDegree + 1 < D := fun i => by
    have := single_le_sum (f := fun i => (ZZ nn R Λ p i).totalDegree) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
    omega
  obtain ⟨ξ, w, hξ, hdet, hq⟩ := exists_quad nn a b R Λ hΛ D
  set us : (Ix nn → Fin D) → Ix nn → ℂ := fun s i => ξ i (s i) with hus
  have hinj : ∀ s, Function.Injective (us s) := fun s i j h => (hξ _ _ _ _ h).1
  set vv : (Ix nn → Fin D) → ℂ := fun s => (∏ j, Kj j / ((nn j).factorial : ℂ)) *
    ((∏ i, w i (s i)) * MvPolynomial.eval (us s) (AA nn p * AA nn (MM nn))) with hvv
  have hPsi : ∀ s (Λ' : Fin k → Matrix (Fin m) (Fin m) ℂ), Psi (us s) (eC Sigma.fst (us s)) Λ' =
      ∏ i : Ix nn, (us s i • remainder Λ' i.1 - Λ' i.1).det := fun s Λ' =>
    prod_congr rfl fun i _ => by rw [Aff_eq]
  have hF0 : ∀ Λ' : Fin k → Matrix (Fin m) (Fin m) ℂ, (∀ j, (remainder Λ' j).det ≠ 0) → productJacobi κ τ Λ' =
      ∑ s, vv s * Psi (us s) (eC Sigma.fst (us s)) Λ' := by
    intro Λ' h'
    rw [productJacobi, prod_congr rfl fun j _ => hKj j (remainder Λ' j) (Λ' j) (h' j)]
    refine (prod_rep nn a b Kj p ξ w hq hpdeg hD1 (remainder Λ') Λ').trans ?_
    exact sum_congr rfl fun s _ => by rw [hPsi]
  have hF : ∀ᶠ Λ' in 𝓝 Λ, productJacobi κ τ Λ' =
      ∑ s, vv s * Psi (us s) (eC Sigma.fst (us s)) Λ' := by
    have : ∀ᶠ Λ' in 𝓝 Λ, ∀ j, (remainder Λ' j).det ≠ 0 := by
      rw [Filter.eventually_all]; intro j
      exact (rem_cont j).continuousAt.eventually_ne (hΛ j)
    exact this.mono hF0
  have hdet' : ∀ s (i : Ix nn), (us s i • R i.1 - Λ i.1).det ≠ 0 := fun s i => hdet _ _ _
  have hAff : ∀ s i, (Aff (us s i) (eC Sigma.fst (us s) i) Λ).det ≠ 0 := fun s i => by
    rw [Aff_eq]; exact hdet' s i
  have hpoly := bound_total nn R Λ p a b lA lD c hlA hlD (fun j hj => rem_zero Λ j hj) hc
  have hnode : ∀ s, MvPolynomial.eval (us s) (AA nn p * AA nn (MM nn)) *
      Psi (us s) (eC Sigma.fst (us s)) Λ *
      OP Λ kk KK (fun j l a b c d => SS (eC Sigma.fst (us s))
          (fun i => (Aff (us s i) (eC Sigma.fst (us s) i) Λ)⁻¹) j l a b c d)
        (fun j a b => ∑ i, eC Sigma.fst (us s) i j * (Aff (us s i) (eC Sigma.fst (us s) i) Λ)⁻¹ b a) =
      (c0 - μ) * (MvPolynomial.eval (us s) (AA nn p * AA nn (MM nn)) *
        Psi (us s) (eC Sigma.fst (us s)) Λ) +
      ∑ i : Ix nn, MvPolynomial.eval (us s) (pd i (a i.1) (b i.1) (ZZ nn R Λ p i)) := by
    intro s
    have h1 := node_alg Sigma.fst (us s) Λ (fun i => us s i • R i.1 - Λ i.1)
      (fun i => (us s i • R i.1 - Λ i.1)⁻¹) (fun i => rfl)
      (fun i => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet' s i)))
      (fun i => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet' s i)))
      (fun i j hij h => hij (hinj s h)) kk KK
    simp only [Aff_eq]
    rw [OP]
    refine (congrArg (fun z => MvPolynomial.eval (us s) (AA nn p * AA nn (MM nn)) *
      Psi (us s) (eC Sigma.fst (us s)) Λ * z) h1).trans ?_
    rw [mul_add, mul_sum, hPsi]
    have h2 : ∀ i : Ix nn, MvPolynomial.eval (us s) (AA nn p * AA nn (MM nn)) *
        (∏ i : Ix nn, (us s i • remainder Λ i.1 - Λ i.1).det) *
        (us s i * (1 - us s i) *
          (((us s i • R i.1 - Λ i.1)⁻¹ * remainder Λ i.1 * (us s i • R i.1 - Λ i.1)⁻¹).trace -
          ((us s i • R i.1 - Λ i.1)⁻¹ * remainder Λ i.1).trace * (us s i • R i.1 - Λ i.1)⁻¹.trace) +
        (((m : ℂ) - 1) * (1 - 2 * us s i) + 2 * ∑ β, fc Sigma.fst (us s) i β +
          ∑ j, eC Sigma.fst (us s) i j * kk j + KK * us s i) * (us s i • R i.1 - Λ i.1)⁻¹.trace) =
        MvPolynomial.eval (us s) (MvPolynomial.X i * (1 - MvPolynomial.X i) * EE nn p i *
          HH nn R Λ i) -
        MvPolynomial.eval (us s) (pd i (a i.1) (b i.1) (AA nn p * AA nn (MM nn) * HH nn R Λ i)) := by
      rintro ⟨j, l⟩
      rw [← node_point nn R Λ (us s) (hdet' s) p (hinj s) (a j) (b j) j l]
      have h3 := coef κ τ (us s) j l
      simp only [hkk, hKK]
      rw [h3]
    rw [sum_congr rfl fun i _ => h2 i, sum_sub_distrib, ← map_sum, hpoly]
    have h4 : ∀ i : Ix nn, MvPolynomial.eval (us s) (pd i (a i.1) (b i.1) (ZZ nn R Λ p i)) =
        MvPolynomial.eval (us s) (pd i (a i.1) (b i.1)
          (if i.1.val = 0 then EE nn p i * PP nn R Λ else 0)) -
        MvPolynomial.eval (us s) (pd i (a i.1) (b i.1) (AA nn p * AA nn (MM nn) * HH nn R Λ i)) := by
      intro i; rw [ZZ, pd_sub, map_sub]
    rw [sum_congr rfl fun i _ => h4 i, sum_sub_distrib, map_sub, map_sum, map_mul (MvPolynomial.eval (us s)) (MvPolynomial.C _),
      map_mul (MvPolynomial.eval (us s)) (AA nn p * AA nn (MM nn)) (PP nn R Λ), ev_PP, MvPolynomial.eval_C]
    ring
  have hpd : ∑ s : Ix nn → Fin D, (∏ i, w i (s i)) *
      ∑ i : Ix nn, MvPolynomial.eval (us s) (pd i (a i.1) (b i.1) (ZZ nn R Λ p i)) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => pd_zero w ξ i (hab i.1) (hq i) _ (hD2 i)
  have hOP : jacobiOperator κ (productJacobi κ τ) Λ = ∑ s, (vv s * Psi (us s) (eC Sigma.fst (us s)) Λ) *
      OP Λ kk KK (fun j l a b c d => SS (eC Sigma.fst (us s))
          (fun i => (Aff (us s i) (eC Sigma.fst (us s) i) Λ)⁻¹) j l a b c d)
        (fun j a b => ∑ i, eC Sigma.fst (us s) i j *
          (Aff (us s i) (eC Sigma.fst (us s) i) Λ)⁻¹ b a) := by
    rw [op_eq, ← OP_sum]
    congr 1
    · funext j l a b c d
      rw [second_deriv us (fun s => eC Sigma.fst (us s)) vv _ Λ hF hAff]
      exact sum_congr rfl fun s _ => by rw [SS]; ring
    · funext j a b
      rw [first_deriv us (fun s => eC Sigma.fst (us s)) vv _ Λ hF hAff]
      exact sum_congr rfl fun s _ => by ring
  rw [hOP, hF0 Λ hΛ, mul_sum]
  have h5 : ∀ s, (vv s * Psi (us s) (eC Sigma.fst (us s)) Λ) *
      OP Λ kk KK (fun j l a b c d => SS (eC Sigma.fst (us s))
          (fun i => (Aff (us s i) (eC Sigma.fst (us s) i) Λ)⁻¹) j l a b c d)
        (fun j a b => ∑ i, eC Sigma.fst (us s) i j *
          (Aff (us s i) (eC Sigma.fst (us s) i) Λ)⁻¹ b a) =
      (c0 - μ) * (vv s * Psi (us s) (eC Sigma.fst (us s)) Λ) +
      (∏ j, Kj j / ((nn j).factorial : ℂ)) * ((∏ i, w i (s i)) *
        ∑ i : Ix nn, MvPolynomial.eval (us s) (pd i (a i.1) (b i.1) (ZZ nn R Λ p i))) := by
    intro s
    have := hnode s
    simp only [hvv]
    linear_combination ((∏ j, Kj j / ((nn j).factorial : ℂ)) * (∏ i, w i (s i))) * this
  rw [sum_congr rfl fun s _ => h5 s, sum_add_distrib, ← mul_sum (s := univ) (a := ∏ j, Kj j / ((nn j).factorial : ℂ)),
    hpd, mul_zero, add_zero]

end OMA.P_arxiv_2607_25760_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25760_c2.main := by
  intro k m _ κ τ hκ hτ hrect
  exact OMA.P_arxiv_2607_25760_c2.main_proof k m κ τ hκ hτ hrect
