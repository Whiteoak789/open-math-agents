import OMAStatements.S_arxiv_2304_08346_c2
import Mathlib

namespace TyrCubic

open Matrix OMA.S_arxiv_2304_08346_c2
open scoped MatrixOrder Matrix.Norms.L2Operator

lemma upper {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℝ) (h0 : ∑ i, k i = 0) (b : ℝ) (hb : 0 ≤ b)
    (h2 : ∑ i, k i ^ 2 = n * (n - 1) * b ^ 2) :
    (∑ i, (((n : ℝ) - 1) * b - k i) * (k i + b) ^ 2 = (n - 2) * b * (n * (n - 1) * b ^ 2) - ∑ i, k i ^ 3) ∧
    ∀ i, k i ≤ ((n : ℝ) - 1) * b := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have : ∀ i, (((n : ℝ) - 1) * b - k i) * (k i + b) ^ 2 =
        -(k i ^ 3) + ((n : ℝ) - 3) * b * k i ^ 2 + (2 * ((n : ℝ) - 1) - 1) * b ^ 2 * k i + ((n : ℝ) - 1) * b ^ 3 := by
      intro i; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      h0, h2]
    simp
    ring
  · intro i
    have hs : ∑ j ∈ Finset.univ.erase i, k j = - k i := by
      have := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i); linarith
    have hs2 : ∑ j ∈ Finset.univ.erase i, k j ^ 2 = n * (n - 1) * b ^ 2 - k i ^ 2 := by
      have := Finset.add_sum_erase Finset.univ (fun j => k j ^ 2) (Finset.mem_univ i)
      linarith
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := k)
    rw [hs, hs2, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)] at hc
    push_cast at hc
    have h3 : k i ^ 2 ≤ (((n : ℝ) - 1) * b) ^ 2 := by
      have : (n : ℝ) * k i ^ 2 ≤ n * (((n : ℝ) - 1) * b) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    exact (abs_le_of_sq_le_sq' h3 (by apply mul_nonneg <;> linarith)).2

lemma bound {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℝ) (h0 : ∑ i, k i = 0) (b : ℝ) (hb : 0 ≤ b)
    (h2 : ∑ i, k i ^ 2 = n * (n - 1) * b ^ 2) :
    ∑ i, k i ^ 3 ≤ (n - 2) * b * (n * (n - 1) * b ^ 2) ∧
    (∑ i, k i ^ 3 = (n - 2) * b * (n * (n - 1) * b ^ 2) → ∃ c : ℝ, ∃ i, ∀ j, j ≠ i → k j = c) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, hle⟩ := upper hn k h0 b hb h2
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (((n : ℝ) - 1) * b - k i) * (k i + b) ^ 2 := fun i _ =>
    mul_nonneg (by linarith [hle i]) (sq_nonneg _)
  refine ⟨by linarith [Finset.sum_nonneg hnn], fun he => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith)
  have hd : ∀ i, k i = ((n : ℝ) - 1) * b ∨ k i = -b := by
    intro i
    rcases mul_eq_zero.1 (hz i (Finset.mem_univ i)) with h | h
    · left; linarith
    · right; have := pow_eq_zero_iff (two_ne_zero) |>.1 h; linarith
  by_cases hex : ∃ i, k i = ((n : ℝ) - 1) * b
  · obtain ⟨i, hi⟩ := hex
    refine ⟨-b, i, fun j hj => ?_⟩
    rcases hd j with h | h
    · have hsub : ∑ l ∈ ({i, j} : Finset (Fin n)), k l ^ 2 ≤ ∑ l, k l ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_pair hj.symm, hi, h, h2] at hsub
      have hb2 : b ^ 2 * (((n : ℝ) - 1) * (n - 2)) ≤ 0 := by nlinarith
      have hpos : 0 < ((n : ℝ) - 1) * (n - 2) := by apply mul_pos <;> linarith
      have : b ^ 2 ≤ 0 := by
        by_contra hh; push Not at hh; nlinarith [mul_pos hh hpos]
      have hb0 : b = 0 := by nlinarith [sq_nonneg b, pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg b))]
      rw [h, hb0]; simp
    · exact h
  · push Not at hex
    exact ⟨-b, ⟨0, by omega⟩, fun j _ => (hd j).resolve_left (hex j)⟩

lemma scalar {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℝ) (h0 : ∑ i, k i = 0) :
    (∑ i, k i ^ 3) ^ 2 - (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2) ^ 3 ≤ 0 ∧
    ((∑ i, k i ^ 3) ^ 2 - (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2) ^ 3 = 0 ↔
      ∃ c : ℝ, ∃ i, ∀ j, j ≠ i → k j = c) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : 0 < (n : ℝ) * (n - 1) := by apply mul_pos <;> linarith
  have hp : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set b := Real.sqrt ((∑ i, k i ^ 2) / (n * (n - 1))) with hbdef
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have h2 : ∑ i, k i ^ 2 = n * (n - 1) * b ^ 2 := by
    rw [hbdef, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hnn.ne']
  have h2' : ∑ i, (-k i) ^ 2 = n * (n - 1) * b ^ 2 := by simpa using h2
  have h0' : ∑ i, (-k i) = 0 := by simp [h0]
  have h3' : ∑ i, (-k i) ^ 3 = - ∑ i, k i ^ 3 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨u1, u2⟩ := bound hn k h0 b hb h2
  obtain ⟨v1, v2⟩ := bound hn _ h0' b hb h2'
  rw [h3'] at v1 v2
  set T := ((n : ℝ) - 2) * b * (n * (n - 1) * b ^ 2) with hT
  have hT2 : (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2) ^ 3 = T ^ 2 := by
    rw [h2, hT]; field_simp
  rw [hT2]
  refine ⟨by nlinarith, fun he => ?_, ?_⟩
  · have : (∑ i, k i ^ 3 - T) * (∑ i, k i ^ 3 + T) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact u2 (by linarith)
    · obtain ⟨c, i, hi⟩ := v2 (by linarith)
      exact ⟨-c, i, fun j hj => by have := hi j hj; linarith⟩
  · rintro ⟨c, i, hi⟩
    have key : ∀ m : ℕ, ∑ j, k j ^ m = k i ^ m + ((n : ℝ) - 1) * c ^ m := by
      intro m
      rw [← Finset.add_sum_erase Finset.univ (fun j => k j ^ m) (Finset.mem_univ i)]
      rw [Finset.sum_congr rfl (fun j hj => by rw [hi j (Finset.ne_of_mem_erase hj)])]
      simp [Finset.card_erase_of_mem, Nat.cast_sub (show 1 ≤ n by omega)]
    have k1 := key 1
    simp only [pow_one] at k1
    have hki : k i = -((n : ℝ) - 1) * c := by linarith
    rw [← hT2, key 2, key 3, hki]
    field_simp
    ring

lemma J_conj {n : ℕ} (P Q D : Matrix (Fin n) (Fin n) ℝ) (h : Q * P = 1) :
    (P * D * Q).trace = D.trace ∧ cubicInv (P * D * Q) = cubicInv D ∧
      ∀ c : ℝ, (P * D * Q - c • (1 : Matrix (Fin n) (Fin n) ℝ)).rank = (D - c • (1 : Matrix (Fin n) (Fin n) ℝ)).rank := by
  have h' : P * Q = 1 := mul_eq_one_comm.1 h
  have hpow : ∀ m : ℕ, (P * D * Q) ^ m = P * D ^ m * Q := by
    intro m
    induction m with
    | zero => simp [h']
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc P * D ^ m * Q * (P * D * Q) = P * D ^ m * (Q * P) * D * Q := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h]; simp only [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
  have htr : ∀ X : Matrix (Fin n) (Fin n) ℝ, (P * X * Q).trace = X.trace := by
    intro X; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
  refine ⟨htr D, by simp only [cubicInv, hpow, htr], fun c => ?_⟩
  have : P * D * Q - c • (1 : Matrix (Fin n) (Fin n) ℝ) = P * (D - c • (1 : Matrix (Fin n) (Fin n) ℝ)) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; simp [h']
  rw [this]
  have hP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ h')
  have hQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ h)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]

lemma diagCase {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℝ) (h0 : (diagonal k).trace = 0) :
    cubicInv (diagonal k) ≤ 0 ∧ (cubicInv (diagonal k) = 0 ↔ Umbilic1 (diagonal k)) := by
  rw [Matrix.trace_diagonal] at h0
  have := scalar hn k h0
  have hJ : cubicInv (diagonal k) = (∑ i, k i ^ 3) ^ 2 - (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2) ^ 3 := by
    simp [cubicInv, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rw [hJ]
  refine ⟨this.1, this.2.trans ?_⟩
  unfold Umbilic1
  refine exists_congr fun c => ?_
  have hd : diagonal k - c • (1 : Matrix (Fin n) (Fin n) ℝ) = diagonal (fun i => k i - c) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]; simp
  rw [hd, Matrix.rank_diagonal, Fintype.card_le_one_iff]
  constructor
  · rintro ⟨i, hi⟩ ⟨a, ha⟩ ⟨b, hb⟩
    have e : ∀ j, k j - c ≠ 0 → j = i := fun j hj => by
      by_contra h; exact hj (by rw [hi j h]; ring)
    exact Subtype.ext ((e a ha).trans (e b hb).symm)
  · intro h
    by_cases hex : ∃ i, k i - c ≠ 0
    · obtain ⟨i, hi⟩ := hex
      refine ⟨i, fun j hj => ?_⟩
      by_contra hh
      exact hj (congrArg Subtype.val (h ⟨j, sub_ne_zero.2 hh⟩ ⟨i, hi⟩))
    · push Not at hex
      exact ⟨⟨0, by omega⟩, fun j _ => by linarith [hex j]⟩

lemma forms {n : ℕ} (hn : 3 ≤ n) (g h : Matrix (Fin n) (Fin n) ℝ) (hg : g.PosDef) (hh : h.IsSymm)
    (h0 : (g⁻¹ * h).trace = 0) :
    cubicInv (g⁻¹ * h) ≤ 0 ∧ (cubicInv (g⁻¹ * h) = 0 ↔ Umbilic1 (g⁻¹ * h)) := by
  obtain ⟨B, hB, hgB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B ∧ g = Bᵀ * B := by
    have h1 := (Matrix.isStrictlyPositive_iff_posDef.2 hg)
    obtain ⟨B, hB, h2⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h1
    exact ⟨B, hB, by rw [h2, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).1 hB
  have b1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hBd
  have b2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hBd
  set T := B⁻¹ᵀ * h * B⁻¹ with hT
  have hTs : T.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hT]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hh.eq, Matrix.mul_assoc]
  have hS : g⁻¹ * h = B⁻¹ * T * B := by
    rw [hgB, Matrix.mul_inv_rev, hT, Matrix.transpose_nonsing_inv]
    simp only [Matrix.mul_assoc, b1, Matrix.mul_one]
  set V : Matrix (Fin n) (Fin n) ℝ := (hTs.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hsp : T = V * diagonal hTs.eigenvalues * star V := by
    have := hTs.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have hS' : g⁻¹ * h = (B⁻¹ * V) * diagonal hTs.eigenvalues * (star V * B) := by
    rw [hS]; conv_lhs => rw [hsp]
    simp only [Matrix.mul_assoc]
  have hQ : (star V * B) * (B⁻¹ * V) = 1 := by
    calc _ = star V * (B * B⁻¹) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [b2, Matrix.mul_one, hV]
  obtain ⟨c1, c2, c3⟩ := J_conj (B⁻¹ * V) (star V * B) (diagonal hTs.eigenvalues) hQ
  rw [hS'] at h0 ⊢
  rw [c1] at h0
  have := diagCase hn _ h0
  rw [c2]
  refine ⟨this.1, this.2.trans ?_⟩
  unfold Umbilic1
  simp only [c3]

lemma first_pd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : (firstForm f x).PosDef := by
  have : firstForm f x = 1 + vecMulVec (fun i => pd i f x) (star fun i => pd i f x) := by
    ext i j; simp [firstForm, vecMulVec]
  rw [this]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star _)

lemma second_symm {n : ℕ} (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : Fin n → ℝ) (hx : x ∈ U) : (secondForm f x).IsSymm := by
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ f x := hfx.isSymmSndFDerivAt (by simp)
  have e : ∀ i j : Fin n, pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have : pd j f = fun y => fderiv ℝ f y (Pi.single j 1) := rfl
    rw [this, pd, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  ext i j
  simp only [secondForm, Matrix.transpose_apply, Matrix.of_apply, e]
  rw [hs.eq]

end TyrCubic

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346_c2.main := by
  intro n hn
  refine ⟨fun g h hg hh h0 => TyrCubic.forms hn g h hg hh h0, fun U f hU hf hm => ?_⟩
  have key := fun x hx => TyrCubic.forms hn _ _ (TyrCubic.first_pd f x) (TyrCubic.second_symm U f hU hf x hx) (hm x hx)
  exact ⟨fun x hx => (key x hx).1, forall₂_congr fun x hx => (key x hx).2⟩
