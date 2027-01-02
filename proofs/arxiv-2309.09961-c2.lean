import OMAStatements.S_arxiv_2309_09961_c2

/-!
Grimmer、Shu、Wang 的猜想 3.1（arXiv:2309.09961）。
借鉴步长拼接的思路（arXiv:2410.16249），对原题指定的两半分别归纳。

把函数除以 2L，步长就可以直接使用未减半的列表。插值不等式中的额外
梯度差平方允许在 Block、Left 和 Right 中引入任意测试向量 r。
设 C = μ k - 1，G 是中心步前的归一化梯度，B 是左半段的实际位移
减去 ((C - 1) / 2) • G。Left 控制 B 的大小，Proj 另给出 B 在 G
方向上的单侧估计。后者只损失一个 C 因子，使 closeGap 的配方能在
初始误差为 D² / (10000 C²) 的范围内成立。
-/

open OMA.S_arxiv_2309_09961_c2
open scoped RealInnerProductSpace

namespace LongSteps
noncomputable section

variable {n : ℕ} {L : ℝ} {f : E n → ℝ}

private lemma lineDeriv (hf : Differentiable ℝ f) (x d : E n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (s • d + x)) ⟪gradient f (t • d + x), d⟫ t := by
  have h : HasDerivAt (fun s : ℝ => s • d + x) d t := by
    simpa using (((hasDerivAt_id' t).smul_const d).add_const x)
  rw [inner_gradient_left]
  exact (hf _).hasFDerivAt.comp_hasDerivAt t h

private lemma tangent (hf : IsSmoothConvex L f) (x y : E n) :
    ⟪gradient f x, y - x⟫ ≤ f y - f x := by
  have hc := hf.1.comp_affineMap (AffineMap.lineMap (k := ℝ) x y)
  have hd : HasDerivAt (f ∘ (AffineMap.lineMap (k := ℝ) x y))
      ⟪gradient f x, y - x⟫ 0 := by
    simpa [Function.comp_def, AffineMap.lineMap_apply_module'] using
      lineDeriv hf.2.1 x (y - x) 0
  simpa [slope_def_field] using
    hc.le_slope_of_hasDerivAt (by simp) (by simp) zero_lt_one hd

private lemma smoothUpper (hf : IsSmoothConvex L f) (x d : E n) :
    f (d + x) - f x ≤ ⟪gradient f x, d⟫ + L * ‖d‖ ^ 2 / 2 := by
  let u := fun t : ℝ => f (t • d + x) - t * ⟪gradient f x, d⟫ -
    t ^ 2 * (L * ‖d‖ ^ 2 / 2)
  let v := fun t : ℝ => ⟪gradient f (t • d + x), d⟫ - ⟪gradient f x, d⟫ -
    2 * t * (L * ‖d‖ ^ 2 / 2)
  have hd (t : ℝ) : HasDerivAt u (v t) t := by
    simpa [u, v, Pi.sub_def] using! ((lineDeriv hf.2.1 x d t).sub
      ((hasDerivAt_id' t).mul_const ⟪gradient f x, d⟫)).sub
        (((hasDerivAt_id' t).pow 2).mul_const (L * ‖d‖ ^ 2 / 2))
  have ha : AntitoneOn u (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have h := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸
      norm_inner_le_norm (𝕜 := ℝ) (gradient f (t • d + x) - gradient f x) d :
        |⟪gradient f (t • d + x) - gradient f x, d⟫| ≤ _).trans
      (mul_le_mul_of_nonneg_right (hf.2.2 _ _) (norm_nonneg d)))
    rw [inner_sub_left, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at h
    dsimp [v]
    linarith
  have h := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp [u] at h
  rw [inner_gradient_left]
  linarith

private def OrigInterp (F : E n → ℝ) (g : E n → E n) : Prop :=
  ∀ x y, 2 * (F x - F y) + ‖g x - g y‖ ^ 2 ≤ 2 * ⟪g x, x - y⟫

private lemma interpolation (hf : IsSmoothConvex L f) (hL : 0 < L) :
    OrigInterp (fun x => f x / L) (fun x => L⁻¹ • gradient f x) := by
  intro x y
  let g := fun x => L⁻¹ • gradient f x
  let d := g x - g y
  have hd : L • d = gradient f x - gradient f y := by
    simp [d, g, smul_sub, smul_smul, hL.ne']
  have hu := smoothUpper hf y d
  have ht := tangent hf x (d + y)
  have he : ⟪gradient f x, d⟫ - ⟪gradient f y, d⟫ = L * ‖d‖ ^ 2 := by
    rw [← inner_sub_left, ← hd, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [add_sub_assoc, inner_add_right, ← neg_sub x y, inner_neg_right] at ht
  change 2 * (f x / L - f y / L) + ‖g x - g y‖ ^ 2 ≤ 2 * ⟪L⁻¹ • gradient f x, x - y⟫
  rw [real_inner_smul_left]
  change 2 * (f x / L - f y / L) + ‖d‖ ^ 2 ≤ _
  field_simp
  linarith

private def ρ : ℝ := 1 + Real.sqrt 2

private lemma rho_sq : ρ ^ 2 = 2 * ρ + 1 := by
  unfold ρ
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma rho_lb : 12 / 5 ≤ ρ := by
  unfold ρ
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

variable {F : E n → ℝ} {g : E n → E n}

private def Interp (F : E n → ℝ) (g : E n → E n) : Prop :=
  ∀ x y, 2 * (F x - F y) + 2 * ‖g x - g y‖ ^ 2 ≤ 2 * ⟪g x, x - y⟫

private lemma scaled (hf : IsSmoothConvex L f) (hL : 0 < L) :
    Interp (fun x => f x / L / 2) (fun x => (2 : ℝ)⁻¹ • L⁻¹ • gradient f x) := by
  intro x y
  dsimp only
  rw [← smul_sub, norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linear_combination interpolation hf hL x y / 2

private def Block (F : E n → ℝ) (g : E n → E n) (A : ℝ) (x y : E n) : Prop :=
  ∀ z r : E n, 2 * (A - 1) * (F y - F z) + (A - 1) * A * ‖g y‖ ^ 2 + ‖x - y‖ ^ 2 +
    (A - 1) * ‖g z‖ ^ 2 + 2 * ⟪x - y - (A - 1) • g z, r⟫ ≤
    2 * ⟪x - y, x - z + g z⟫ + (A - 1) * ‖r‖ ^ 2

private def Left (F : E n → ℝ) (g : E n → E n) (C : ℝ) (x y : E n) : Prop :=
  ∀ r : E n, (C - 1) * ‖g y‖ ^ 2 + 2 * ⟪x - y - ((C - 1) / 2) • g y, r⟫ ≤
    2 * (F x - F y) + 4 * C ^ 2 * ‖r‖ ^ 2

private def Right (F : E n → ℝ) (g : E n → E n) (C : ℝ) (x y : E n) : Prop :=
  ∃ q : E n, ∀ z r : E n, 2 * (F y - F z) + C * ‖q‖ ^ 2 + ‖g z‖ ^ 2 +
    2 * ⟪q - g z, r⟫ ≤ 2 * ⟪q, x - z + g z⟫ + ‖r‖ ^ 2

set_option maxHeartbeats 3000000 in
private lemma single (hi : Interp F g) (x z r : E n) :
    2 * (F x - F z) + ‖g x‖ ^ 2 + ‖g z‖ ^ 2 + 2 * ⟪g x - g z, r⟫ ≤
    2 * ⟪g x, x - z + g z⟫ + ‖r‖ ^ 2 := by
  have h := hi x z
  have e := sq_nonneg ‖g x - g z - r‖
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_right,
    real_inner_comm] at h e ⊢
  linear_combination h + e

private lemma weakInterp (hi : Interp F g) (x y : E n) :
    2 * (F x - F y) + ‖g x - g y‖ ^ 2 ≤ 2 * ⟪g x, x - y⟫ := by
  linarith only [hi x y, sq_nonneg ‖g x - g y‖]

set_option maxHeartbeats 2000000 in
private lemma bridge (hi : Interp F g) {A t : ℝ} (ht : 0 ≤ t) {y v : E n}
    (hr : Block F g A (y - (1 + t) • g y) v) :
    2 * (A - t) * (F v - F y) + (2 * A ^ 2 - A + t) * ‖g v‖ ^ 2 +
      (A - t - 2 * t ^ 2) * ‖g y‖ ^ 2 ≤ 0 := by
  have h₁ := hr y 0
  have h₂ := hr v 0
  have h₃ := weakInterp hi y v
  have h₄ := weakInterp hi v y
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_right,
    inner_zero_right, real_inner_comm] at h₁ h₂ h₃ h₄ ⊢
  linear_combination h₁ + h₂ + t * h₃ + h₄

set_option maxHeartbeats 2000000 in
private lemma combine (hi : Interp F g) {A : ℝ} (hA : 0 ≤ A) {x y v : E n}
    (hl : Block F g A x y) (hr : Block F g A (y - (1 + (ρ - 2) * A) • g y) v) :
    Block F g (ρ * A) x v := by
  intro z r
  let t := (ρ - 2) * A
  have ht : 0 ≤ t := mul_nonneg (by linarith [rho_lb]) hA
  have hp : 0 ≤ ρ := by linarith [rho_lb]
  have hb := mul_le_mul_of_nonneg_left (bridge hi ht hr) hp
  have e₁ : ρ * (A - t) = (ρ - 1) * A := by
    unfold t
    linear_combination -A * rho_sq
  have e₂ : ρ * (2 * A ^ 2 - A + t) = (ρ * A - 1) * (ρ * A) - (A - 1) * A := by
    unfold t
    linear_combination (A - A ^ 2) * rho_sq
  have e₃ : ρ * (A - t - 2 * t ^ 2) = t + t ^ 2 - (A - 1) * A := by
    unfold t
    linear_combination ((3 - 2 * ρ) * A ^ 2 - A) * rho_sq
  have aux : 2 * ((ρ - 1) * A) * (F v - F y) +
      ((ρ * A - 1) * (ρ * A) - (A - 1) * A) * ‖g v‖ ^ 2 +
      (t + t ^ 2 - (A - 1) * A) * ‖g y‖ ^ 2 ≤ 0 := by
    rw [← e₁, ← e₂, ← e₃]
    linear_combination hb
  have h₁ := hl z r
  have h₂ := hr z r
  have h₃ : 2 * (F y - F z) + ‖g y - g z‖ ^ 2 + 2 * ⟪g y - g z, r⟫ ≤
      2 * ⟪g y, y - z⟫ + ‖r‖ ^ 2 := by
    have h := sq_nonneg ‖g y - g z - r‖
    rw [norm_sub_sq_real] at h
    linarith only [hi y z, h]
  have hj : 0 ≤ 1 + t := by positivity
  unfold t at aux hj
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_right,
    real_inner_comm] at h₁ h₂ h₃ aux ⊢
  linear_combination h₁ + h₂ + (1 + (ρ - 2) * A) * h₃ + aux

private lemma beta_eq (k : ℕ) : β k = 1 + (ρ - 2) * ρ ^ k := by
  have hr : 0 < ρ := by linarith [rho_lb]
  change 1 + ρ ^ ((k : ℤ) - 1) = _
  rw [zpow_sub₀ hr.ne', zpow_natCast, zpow_one]
  congr 1
  apply (div_eq_iff hr.ne').2
  linear_combination -ρ ^ k * rho_sq

private lemma beta_next (k : ℕ) : β (k + 1) - 1 = ρ ^ k := by
  change 1 + ρ ^ (((k + 1 : ℕ) : ℤ) - 1) - 1 = _
  simp

private lemma val_shift (k n : ℕ) (hn : 0 < n) (hlt : n < 2 ^ k) :
    padicValNat 2 (2 ^ k + n) = padicValNat 2 n := by
  have hl : padicValNat 2 n < k := by
    by_contra! he
    exact (not_le.mpr hlt) (Nat.le_of_dvd hn
      ((pow_dvd_pow 2 he).trans pow_padicValNat_dvd))
  have hs : 2 ^ k + n ≠ 0 := by omega
  apply le_antisymm
  · by_contra! he
    have hd : 2 ^ (padicValNat 2 n + 1) ∣ 2 ^ k + n :=
      (padicValNat_dvd_iff_le hs).mpr he
    exact pow_succ_padicValNat_not_dvd (p := 2) hn.ne'
      ((Nat.dvd_add_iff_right (pow_dvd_pow 2 hl)).mpr hd)
  · exact (padicValNat_dvd_iff_le hs).mp
      (dvd_add (pow_dvd_pow 2 hl.le) pow_padicValNat_dvd)

set_option maxHeartbeats 3000000 in
private lemma pi_rec (k : ℕ) :
    piBlock (k+1) = piBlock k ++ (1 + (ρ - 2) * ρ ^ k) :: piBlock k := by
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  have he : (2 : ℕ) ^ (k+1) - 1 = 2 ^ k + (2 ^ k - 1) := by rw [pow_succ]; omega
  let b := fun i : ℕ => β (padicValNat 2 (i + 1))
  have ht : ((List.range (2 ^ k - 1)).map (2 ^ k + ·)).map b = piBlock k := by
    rw [List.map_map]
    unfold piBlock
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    change β (padicValNat 2 (2 ^ k + i + 1)) = _
    rw [Nat.add_assoc, val_shift k (i+1) (by omega) (by omega)]
  have hh : List.range (2 ^ k) = List.range (2 ^ k - 1) ++ [2 ^ k - 1] := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hp] using (List.range_succ (n := 2 ^ k - 1))
  have hb : b (2 ^ k - 1) = 1 + (ρ - 2) * ρ ^ k := by
    unfold b
    rw [Nat.sub_add_cancel hp, padicValNat.prime_pow, beta_eq]
  change (List.range (2 ^ (k+1) - 1)).map b = _
  rw [he, List.range_add, List.map_append, ht, hh, List.map_append, List.append_assoc]
  simp only [List.map_cons, List.map_nil, hb, List.cons_append, List.nil_append]
  rfl

private lemma pi_rev (k : ℕ) : (piBlock k).reverse = piBlock k := by
  induction k with
  | zero => simp [piBlock]
  | succ k ih => simp [pi_rec, ih, List.append_assoc]

private lemma half_rec (α : ℕ → ℝ) (k : ℕ) :
    half α (k+1) = half α k ++ α k :: piBlock k := by
  unfold half
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma pi_sum (k : ℕ) : (piBlock k).sum = ρ ^ k - 1 := by
  induction k with
  | zero => simp [piBlock]
  | succ k ih =>
    rw [pi_rec, List.sum_append, List.sum_cons, ih, pow_succ]
    ring

private lemma pi_weight (k : ℕ) :
    ∑ l ∈ Finset.range k, (2 : ℝ) ^ (k-l-1) * β l = (piBlock k).sum := by
  induction k with
  | zero => simp [piBlock]
  | succ k ih =>
    rw [Finset.sum_range_succ, pi_rec, List.sum_append, List.sum_cons, ← beta_eq,
      show k + 1 - k - 1 = 0 by omega, pow_zero, one_mul]
    have h : ∑ l ∈ Finset.range k, (2 : ℝ) ^ (k+1-l-1) * β l =
        2 * (piBlock k).sum := by
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      rw [show k+1-l-1 = k-l-1+1 by omega, pow_succ', mul_assoc]
    rw [h]
    ring

private lemma mu_rec {α μ : ℕ → ℝ} (hh : IsAlphaMu α μ) (k : ℕ) :
    μ (k+1) = μ k + 2 * (α k + (piBlock k).sum) := by
  have h : ∑ l ∈ Finset.range k, 2 * ((2 : ℝ) ^ (k+1-l-1) - 1) * β l =
      (∑ l ∈ Finset.range k, 2 * ((2 : ℝ) ^ (k-l-1) - 1) * β l) +
      2 * (piBlock k).sum := by
    rw [← pi_weight, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    rw [show k+1-l-1 = k-l-1+1 by omega, pow_succ]
    ring
  rw [hh.1 (k+1), hh.1 k, Finset.sum_range_succ, Finset.sum_range_succ, h,
    show k+1-k-1 = 0 by omega, pow_zero]
  ring

set_option maxHeartbeats 3000000 in
private lemma parameters {α μ : ℕ → ℝ} (hh : IsAlphaMu α μ) (k : ℕ) :
    1 + 2 * (half α k).sum = μ k - 1 ∧ ρ ^ k ≤ μ k - 1 ∧ μ k - 1 ≤ 10 * ρ ^ k := by
  induction k with
  | zero => norm_num [half, hh.1 0]
  | succ k ih =>
    have hr : 0 < ρ := by linarith [rho_lb]
    have hp := pow_pos hr k
    have hμ := hp.trans_le ih.2.1
    obtain ⟨ha, hq⟩ := hh.2 k
    rw [beta_next] at hq
    have hu : α k - 1 ≤ ρ ^ k := by
      apply le_of_mul_le_mul_left _ hμ
      linarith only [hq, sq_nonneg (α k - 1)]
    rw [mu_rec hh k, half_rec, List.sum_append, List.sum_cons]
    refine ⟨by linarith only [ih.1], ?_⟩
    rw [pi_sum, pow_succ]
    have hr3 : ρ ≤ 3 := by nlinarith [rho_sq]
    constructor
    · linarith only [ha, ih.2.1, mul_le_mul_of_nonneg_left hr3 hp.le]
    · linarith only [hu, ih.2.2, hp, mul_le_mul_of_nonneg_left rho_lb hp.le]


set_option maxHeartbeats 4000000 in
private lemma leftJoin (hi : Interp F g) {A C t : ℝ}
    (ha : 1 ≤ A) (hc : A ≤ C) (hca : C ≤ 10 * A)
    (ht : 0 < t) (he : 2 * t ^ 2 + C * t = C * A)
    {x y v : E n} (hl : Left F g C x y)
    (hr : Block F g A (y - (1 + t) • g y) v) :
    Left F g (C + 2 * (A + t)) x v := by
  intro r
  have hA : 0 < A := by linarith
  have hC : 0 < C := by linarith
  have hd : 0 < A - t := by
    apply pos_of_mul_pos_right _ hC.le
    nlinarith [sq_pos_of_pos ht]
  have hhalf : A ≤ 2 * t := by
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left hh hC, mul_le_mul_of_nonneg_right hc ht.le]
  let b := (C - 1) / 2 + 1 + t
  have hcost : b ^ 2 + (A - 1) * (A - t) + 4 * C ^ 2 ≤
      4 * (C + 2 * (A + t)) ^ 2 := by
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have h₁ : b * b ≤ (7 * A) * (2 * C) :=
      mul_le_mul (by dsimp [b]; linarith) (by dsimp [b]; linarith) hb (by positivity)
    have h₂ : (A - 1) * (A - t) ≤ A * C :=
      mul_le_mul (by linarith) (by linarith) hd.le hA.le
    nlinarith only [h₁, h₂, mul_pos hA hC, mul_pos hC ht, sq_nonneg (A + t)]
  have hbudget := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcost (sq_nonneg ‖r‖)) hd.le
  have hs := mul_le_mul_of_nonneg_left
    (sq_nonneg ‖g y - g v - b • r‖) hd.le
  have hpad := mul_nonneg (show 0 ≤ 1 + t - (A - t) by linarith)
    (sq_nonneg ‖g y - g v‖)
  have h₁ := hr y 0
  have h₂ := hr v ((A - t) • r)
  have h₃ := mul_le_mul_of_nonneg_left (hi y v) ht.le
  have h₄ := hi v y
  have h₅ := mul_le_mul_of_nonneg_left (hl r) hd.le
  have heq := congrArg (fun u : ℝ => (‖g y‖ ^ 2 - ‖g v‖ ^ 2) * u) he
  apply le_of_mul_le_mul_left _ hd
  simp only [norm_zero, inner_zero_right, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_comm, b]
    at h₁ h₂ h₃ h₄ h₅ hs hpad hbudget heq ⊢
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅ + hs + hpad + hbudget + heq

private def Proj (F : E n → ℝ) (g : E n → E n) (C : ℝ) (x y : E n) : Prop :=
  -(100 * C) * (2 * (F x - F y) - (C - 1) * ‖g y‖ ^ 2) ≤
    ⟪x - y - ((C - 1) / 2) • g y, g y⟫

set_option maxHeartbeats 5000000 in
private lemma projJoin (hi : Interp F g) {A C t : ℝ}
    (ha : 1 ≤ A) (hc : A ≤ C) (hca : C ≤ 10 * A)
    (ht : 0 < t) (he : 2 * t ^ 2 + C * t = C * A)
    {x y v : E n} (hl : Left F g C x y) (hp : Proj F g C x y)
    (hr : Block F g A (y - (1 + t) • g y) v) :
    Proj F g (C + 2 * (A + t)) x v := by
  have hA : 0 < A := by linarith
  have hC : 0 < C := by linarith
  have hd : 0 < A - t := by
    apply pos_of_mul_pos_right _ hC.le
    nlinarith [sq_pos_of_pos ht]
  have hhalf : A ≤ 2 * t := by
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left hh hC, mul_le_mul_of_nonneg_right hc ht.le]
  let T := g y - g v
  let D := y - (1 + t) • g y - v - (A - 1) • g v
  let B := x - y - ((C - 1) / 2) • g y
  let b := (C - 1) / 2 + 1 + t
  let u := 2 * (F x - F y) - (C - 1) * ‖g y‖ ^ 2
  let e := 2 * (F y - F v) + (C - 1) * ‖g y‖ ^ 2 -
    (C + 2 * (A + t) - 1) * ‖g v‖ ^ 2
  have energy (r : E n) :
      (1 + t) * ‖T‖ ^ 2 + 2 * ⟪D,r⟫ ≤ (A - t) * e + (A - 1) * ‖r‖ ^ 2 := by
    have h₁ := hr y 0
    have h₂ := hr v r
    have h₃ := mul_le_mul_of_nonneg_left (hi y v) ht.le
    have h₄ := hi v y
    have heq := congrArg (fun w : ℝ => (‖g y‖ ^ 2 - ‖g v‖ ^ 2) * w) he
    simp only [D, T, e, norm_zero, inner_zero_right, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_comm] at h₁ h₂ h₃ h₄ heq ⊢
    linear_combination h₁ + h₂ + h₃ + h₄ + heq
  have hT : ‖T‖ ^ 2 ≤ e := by
    apply le_of_mul_le_mul_left _ hd
    have h := energy 0
    rw [inner_zero_right, norm_zero] at h
    linarith only [h, mul_nonneg (show 0 ≤ 1 + t - (A - t) by linarith) (sq_nonneg ‖T‖)]
  have hE := (sq_nonneg ‖T‖).trans hT
  have hDT : ⟪D,T⟫ ≤ A * e := by
    linarith only [energy T, mul_le_mul_of_nonneg_left hT hA.le,
      mul_nonneg ht.le hE, mul_nonneg ht.le (sq_nonneg ‖T‖), sq_nonneg ‖T‖]
  have hTV : -(3 * e) ≤ ⟪T,g v⟫ := by
    have hm : 0 ≤ (A + t) * ⟪T,g v⟫ + (1 + t) * ‖T‖ ^ 2 + ⟪D,T⟫ := by
      have h₁ := hi y v
      have h₂ := hi v y
      have h₃ := sq_nonneg ‖T‖
      simp only [T, D, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        real_inner_smul_right, real_inner_comm] at h₁ h₂ h₃ ⊢
      linear_combination h₁ / 2 + h₂ / 2 + 2 * h₃
    apply le_of_mul_le_mul_left _ (add_pos hA ht)
    linarith only [hm, hDT, hE, mul_le_mul_of_nonneg_left hT (show 0 ≤ 1 + t by positivity),
      mul_nonneg (show 0 ≤ A - 1 by linarith) hE, mul_nonneg ht.le hE]
  have hDV : -(A * e) ≤ ⟪D,g v⟫ := by
    have hv : -‖D‖ ^ 2 ≤ 2 * A * ⟪D,g v⟫ := by
      have h := hr v 0
      simp only [D, norm_zero, inner_zero_right, ← real_inner_self_eq_norm_sq,
        inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_comm] at h ⊢
      linear_combination h
    let q := A⁻¹ • D
    have hq : D = A • q := by simp [q, smul_smul, hA.ne']
    have hbound : ‖D‖ ^ 2 ≤ A ^ 2 * e := by
      have h := energy q
      rw [hq, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
      rw [hq, norm_smul, Real.norm_eq_abs, abs_of_pos hA, mul_pow]
      have hh : A * ‖q‖ ^ 2 ≤ A * e := by
        linarith only [h, sq_nonneg ‖q‖, mul_nonneg ht.le hE,
          mul_nonneg (show 0 ≤ 1 + t by positivity) (sq_nonneg ‖T‖)]
      linarith only [mul_le_mul_of_nonneg_left hh hA.le]
    apply le_of_mul_le_mul_left _ hA
    linarith only [hv, hbound, sq_nonneg ‖D‖]
  have hu : 0 ≤ u := by
    have h := hl 0
    rw [inner_zero_right, norm_zero] at h
    unfold u
    linarith only [h]
  have hBT : 2 * ⟪B,T⟫ ≤ C * u + 4 * C * e := by
    let q := C⁻¹ • T
    have hq : T = C • q := by simp [q, smul_smul, hC.ne']
    have h : 2 * ⟪B,q⟫ ≤ u + 4 * C ^ 2 * ‖q‖ ^ 2 := by
      dsimp only [B, u]
      linarith only [hl q]
    rw [hq, real_inner_smul_right]
    rw [hq, norm_smul, Real.norm_eq_abs, abs_of_pos hC, mul_pow] at hT
    linarith only [mul_le_mul_of_nonneg_left h hC.le, mul_le_mul_of_nonneg_left hT hC.le]
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hbt : -(6 * C * e) ≤ b * ⟪T,g v⟫ := by
    linarith only [mul_le_mul_of_nonneg_left hTV hb,
      mul_le_mul_of_nonneg_right (show b ≤ 2 * C by dsimp [b]; linarith) hE]
  have hid : ⟪x - v - ((C + 2 * (A + t) - 1) / 2) • g v, g v⟫ =
      ⟪B,g y⟫ - ⟪B,T⟫ + b * ⟪T,g v⟫ + ⟪D,g v⟫ := by
    simp only [B, T, b, D, inner_sub_left, inner_sub_right, real_inner_smul_left]
    ring
  change -(100 * C) * u ≤ ⟪B,g y⟫ at hp
  unfold Proj
  rw [hid, show 2 * (F x - F v) - (C + 2 * (A + t) - 1) * ‖g v‖ ^ 2 = u + e by
    dsimp [u, e]; ring]
  linarith only [hp, hBT, hbt, hDV, mul_le_mul_of_nonneg_right hca hu,
    mul_nonneg hA.le hu, mul_nonneg ht.le hu, mul_nonneg hC.le hE,
    mul_nonneg hA.le hE, mul_nonneg ht.le hE]

set_option maxHeartbeats 3000000 in
private lemma rightJoin (hi : Interp F g) {A C t : ℝ}
    (ha : 1 ≤ A) (hc : A ≤ C) (_hca : C ≤ 10 * A)
    (ht : 0 < t) (he : 2 * t ^ 2 + C * t = C * A)
    {x y v : E n} (hl : Block F g A x y)
    (hr : Right F g C (y - (1 + t) • g y) v) :
    Right F g (C + 2 * (A + t)) x v := by
  obtain ⟨q, hq⟩ := hr
  let T := C + 2 * (A + t)
  have hA : 0 < A := by linarith
  have hC : 0 < C := by linarith
  have hT : 0 < T := by unfold T; positivity
  let u := x - y + (A + 1) • g y + (C + 2 * t) • q
  let p := T⁻¹ • u
  have hpu : T • p = u := by simp [p, smul_smul, hT.ne']
  refine ⟨p, fun z r => ?_⟩
  have h₁ := hl z r
  have h₂ := mul_le_mul_of_nonneg_left (single hi y z r) (show 0 ≤ A + 1 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (hq z r) (show 0 ≤ C + 2 * t by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (hq y 0) (show 0 ≤ 2 * A by positivity)
  have aux : 2 * T * (F v - F z) + ‖u‖ ^ 2 + T * ‖g z‖ ^ 2 +
      2 * ⟪u - T • g z, r⟫ ≤ 2 * ⟪u, x - z + g z⟫ + T * ‖r‖ ^ 2 := by
    have heq := congrArg (fun a : ℝ => 2 * (‖q‖ ^ 2 - ⟪g y, q⟫) * a) he
    simp only [u, T, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_right,
      inner_zero_right, real_inner_comm] at h₁ h₂ h₃ h₄ heq ⊢
    linear_combination h₁ + h₂ + h₃ + h₄ + heq
  rw [← hpu, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hT,
    real_inner_smul_left, real_inner_smul_left] at aux
  change 2 * (F v - F z) + T * ‖p‖ ^ 2 + ‖g z‖ ^ 2 + 2 * ⟪p - g z, r⟫ ≤ _
  apply le_of_mul_le_mul_left _ hT
  linear_combination aux


private def run (g : E n → E n) : List ℝ → E n → E n
  | [], x => x
  | a :: l, x => run g l (x - a • g x)

private lemma run_append (g : E n → E n) (a b : List ℝ) (x : E n) :
    run g (a ++ b) x = run g b (run g a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, run, ih]

private lemma runPi (hi : Interp F g) (k : ℕ) (x : E n) :
    Block F g (ρ ^ k) x (run g (piBlock k) x) := by
  induction k generalizing x with
  | zero =>
    intro z r
    simp [piBlock, run]
  | succ k ih =>
    rw [pi_rec, run_append, run, pow_succ']
    exact combine hi (pow_nonneg (by linarith [rho_lb]) _) (ih x) (ih _)

set_option maxHeartbeats 3000000 in
private lemma halves (hi : Interp F g) {α μ : ℕ → ℝ} (hh : IsAlphaMu α μ)
    (k : ℕ) (x : E n) :
    Left F g (μ k - 1) x (run g (half α k) x) ∧
    Proj F g (μ k - 1) x (run g (half α k) x) ∧
    Right F g (μ k - 1) x (run g (half α k).reverse x) := by
  induction k generalizing x with
  | zero =>
    have hm : μ 0 - 1 = 1 := by norm_num [hh.1 0]
    rw [hm, show half α 0 = [] by simp [half], List.reverse_nil, run]
    refine ⟨?_, ?_, ?_⟩
    · intro r
      simp only [sub_self, zero_div, zero_smul, inner_zero_left, zero_mul, mul_zero,
        zero_add]
      positivity
    · simp [Proj]
    · refine ⟨g x, fun z r => ?_⟩
      simpa only [one_mul] using single hi x z r
  | succ k ih =>
    obtain ⟨_, hc, hca⟩ := parameters hh k
    have ha : 1 ≤ ρ ^ k := one_le_pow₀ (by linarith [rho_lb])
    obtain ⟨ht', he'⟩ := hh.2 k
    have ht : 0 < α k - 1 := sub_pos.mpr ht'
    rw [beta_next] at he'
    have he : 2 * (α k - 1) ^ 2 + (μ k - 1) * (α k - 1) = (μ k - 1) * ρ ^ k := by
      linarith only [he']
    have hm : μ (k+1) - 1 = (μ k - 1) + 2 * (ρ ^ k + (α k - 1)) := by
      rw [mu_rec hh k, pi_sum]
      ring
    have hs : 1 + (α k - 1) = α k := by ring
    rw [hm, half_rec]
    refine ⟨?_, ?_, ?_⟩
    · rw [run_append, run]
      refine leftJoin hi ha hc hca ht he (ih x).1 ?_
      rw [hs]
      exact runPi hi k _
    · rw [run_append, run]
      refine projJoin hi ha hc hca ht he (ih x).1 (ih x).2.1 ?_
      rw [hs]
      exact runPi hi k _
    · rw [List.reverse_append, List.reverse_cons, pi_rev, List.append_assoc,
        List.cons_append, List.nil_append, run_append, run]
      refine rightJoin hi ha hc hca ht he (runPi hi k x) ?_
      rw [hs]
      exact (ih _).2.2


-- 配权使两条最优点切线中的位移项能与下降界配成平方。
set_option maxHeartbeats 3000000 in
private lemma weights {C u : ℝ} (hc : 1 ≤ C) (hu : 0 ≤ u) (hs : 10000 * C ^ 2 * u ≤ 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 4 * C * u ∧ b - a = b * (C + 3) * u ∧
      a + b ≤ 1 ∧ 0 ≤ 1 / 2 - (a + b) - 200 * C * (a + b) ∧
      0 ≤ 1 - 3 * (b * (C + 3)) / 4 - 8 * C ^ 2 * b ^ 2 ∧
      0 ≤ C - b * (C + 3) / 4 := by
  have hc0 : 0 < C := by linarith
  have hcu : 10000 * C * u ≤ 1 := by
    nlinarith only [hs, mul_le_mul_of_nonneg_right (show C ≤ C ^ 2 by nlinarith) hu]
  have hsmall : (C + 3) * u ≤ 1 := by
    linarith only [hcu, mul_le_mul_of_nonneg_right hc hu, hu]
  have hden : 0 < 2 - (C + 3) * u := by linarith
  let b := 4 * C * u / (2 - (C + 3) * u)
  have hb : 0 ≤ b := by unfold b; positivity
  have he : b * (2 - (C + 3) * u) = 4 * C * u := div_mul_cancel₀ _ hden.ne'
  have hbu : b ≤ 4 * C * u := by
    linarith only [he, mul_le_mul_of_nonneg_left hsmall hb]
  have hbc : C * b ≤ 1 / 2500 := by
    linarith only [hs, mul_le_mul_of_nonneg_left hbu hc0.le]
  have hb3 : b * (C + 3) ≤ 1 / 625 := by
    linarith only [hbc, mul_le_mul_of_nonneg_right hc hb]
  refine ⟨4 * C * u - b, b, sub_nonneg.mpr hbu, hb, by ring, by linarith only [he],
    by linarith only [hcu], by linarith only [hs, hcu], ?_, by linarith only [hc, hb3]⟩
  linarith only [hb3, pow_le_pow_left₀ (mul_nonneg hc0.le hb) hbc 2]

-- G 是中心步的梯度，Q 来自右半段，R 是左半段下降界的余量。
-- 最终配方用到 G + Q - 2u X 和 Q - G 两个向量。
set_option maxHeartbeats 6000000 in
private lemma closeGap {C D d z v R : ℝ} {X G Q B : E n}
    (hc : 1 ≤ C) (hD : 0 < D) (hd : 0 ≤ d) (hu : 10000 * C ^ 2 * d ≤ D ^ 2)
    (hx : ‖X‖ ≤ D) (hf : z ≤ d) (hR : 0 ≤ R)
    (h₁ : C * ‖G + Q‖ ^ 2 + ‖Q - G‖ ^ 2 + R ≤ 2 * (z - v))
    (h₂ : 2 * z ≤ 2 * ⟪G, X⟫ + R - 2 * ‖G‖ ^ 2 - 2 * ⟪B, G⟫)
    (h₃ : 2 * v ≤ 2 * ⟪Q, X⟫ - (C+1) * ‖Q‖ ^ 2 - (3*C+1) * ⟪Q, G⟫ - 2 * ⟪B, Q⟫)
    (hp : -(100 * C) * R ≤ ⟪B, G⟫)
    (hl : ∀ r : E n, 2 * ⟪B, r⟫ ≤ R + 4 * C ^ 2 * ‖r‖ ^ 2) :
    v ≤ d - 2 * C * d ^ 2 / D ^ 2 := by
  let u := d / D ^ 2
  have hc0 : 0 < C := by linarith
  have hu0 : 0 ≤ u := by unfold u; positivity
  have heu : u * D ^ 2 = d := div_mul_cancel₀ _ (by positivity)
  have hs : 10000 * C ^ 2 * u ≤ 1 := by
    unfold u
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact hu
  obtain ⟨a,b,ha,hb,he₁,he₂,hab,hr,hw,hj⟩ := weights hc hu0 hs
  let J := G + Q - (2 * u) • X
  let W := Q - G
  have e₀ := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * (1 - a - b) by linarith)
  have e₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 - b by linarith)
  have e₂ := mul_le_mul_of_nonneg_left h₂ ha
  have e₃ := mul_le_mul_of_nonneg_left h₃ hb
  have ep := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * (a + b) by positivity)
  have el := hl ((-2 * b) • W)
  have er := mul_nonneg hr hR
  have ew := mul_nonneg hw (sq_nonneg ‖W‖)
  have ej := mul_nonneg hj (sq_nonneg ‖J‖)
  have es := mul_nonneg (show 0 ≤ b * (C + 3) / 4 by positivity) (sq_nonneg ‖W + J‖)
  have eg := mul_nonneg (show 0 ≤ 2 * (a + b) by positivity) (sq_nonneg ‖G‖)
  have ex := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (show 0 ≤ 4 * C * u ^ 2 by positivity)
  have eq₁ := congrArg (fun t : ℝ => (⟪G + Q, X⟫ - 2 * d) * t) he₁
  have eq₂ := congrArg (fun t : ℝ => ⟪Q - G, X⟫ * t) he₂
  have ans : 2 * v ≤ 2 * d - 4 * C * u * d := by
    simp only [W, J, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_right,
      real_inner_comm] at e₁ e₂ e₃ ep el ew ej es eg ex eq₁ eq₂
    linear_combination e₀ + e₁ + e₂ + e₃ + ep + el / 2 + er + ew + ej + es + eg + ex +
      eq₁ + eq₂ + 4 * C * u * heu
  rw [show 2 * C * d ^ 2 / D ^ 2 = 2 * C * u * d by unfold u; ring]
  linarith only [ans]

set_option maxHeartbeats 3000000 in
private lemma guarantee (hi : Interp F g) {C D d : ℝ}
    (hc : 1 ≤ C) (hD : 0 < D) (hd : 0 ≤ d) (hu : 10000 * C ^ 2 * d ≤ D ^ 2)
    {x y v s : E n} (hs : g s = 0) (hx : ‖x - s‖ ≤ D) (hf : F x - F s ≤ d)
    (hl : Left F g C x y) (hp : Proj F g C x y)
    (hr : Right F g C (y - (C + 1) • g y) v) :
    F v - F s ≤ d - 2 * C * d ^ 2 / D ^ 2 := by
  obtain ⟨q, hq⟩ := hr
  let R := 2 * (F x - F y) - (C - 1) * ‖g y‖ ^ 2
  let B := x - y - ((C - 1) / 2) • g y
  have hR : 0 ≤ R := by
    have h := hl 0
    simp only [inner_zero_right, norm_zero] at h
    unfold R
    linarith only [h]
  refine closeGap (G := g y) (Q := q) (B := B) hc hD hd hu hx hf hR ?_ ?_ ?_ hp ?_
  · have h := hq y (q - g y)
    simp only [R, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm] at h ⊢
    linear_combination h
  · have h := hi y s
    rw [hs, sub_zero] at h
    simp only [R, B, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_right, real_inner_comm] at h ⊢
    linear_combination h
  · have h := hq s q
    rw [hs, sub_zero, norm_zero, add_zero] at h
    simp only [B, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_right, real_inner_comm] at h ⊢
    linear_combination h
  · intro r
    unfold R B
    linear_combination hl r


private lemma run_scaled (f : E n → ℝ) (L : ℝ) (h : List ℝ) (x : E n) :
    descend f L (h.map fun a => a / 2) x =
    run (fun z => (2 : ℝ)⁻¹ • L⁻¹ • gradient f z) h x := by
  induction h generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, descend, run, ih]
    simp only [smul_smul, div_eq_mul_inv, mul_assoc]

private lemma sum_scaled (h : List ℝ) :
    (h.map fun a => a / 2).sum = h.sum / 2 := by
  induction h with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

set_option maxHeartbeats 3000000 in
private lemma small_delta {C D δ : ℝ} {k : ℕ} (hL : 0 < L)
    (hc : 1 ≤ C) (hc' : C ≤ 10 * ρ ^ k) (hd : 0 ≤ δ)
    (hu : δ ≤ L * D ^ 2 * (1 / 1000000 / ρ ^ (2 * k))) :
    10000 * C ^ 2 * (δ / L / 2) ≤ D ^ 2 := by
  have hr : 0 < ρ := by linarith [rho_lb]
  have h : 10000 * C ^ 2 ≤ 1000000 * ρ ^ (2 * k) := by
    rw [mul_comm 2 k, pow_mul]
    linarith only [pow_le_pow_left₀ (show 0 ≤ C by linarith) hc' 2]
  calc
    _ ≤ 1000000 * ρ ^ (2 * k) * (δ / L / 2) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ 1000000 * ρ ^ (2 * k) * (L * D ^ 2 * (1 / 1000000 / ρ ^ (2 * k)) / L / 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hu hL.le) (by norm_num))
        (by positivity)
    _ = D ^ 2 / 2 := by field_simp
    _ ≤ D ^ 2 := by linarith [sq_nonneg D]

set_option maxHeartbeats 3000000 in
private lemma finishProof : type_of% @OMA.S_arxiv_2309_09961_c2.main := by
  intro α μ hh
  refine ⟨1 / 1000000, by norm_num, ?_⟩
  intro k _ L D hL hD δ hδ n f x s hf hx hgap hs
  let g := fun z => (2 : ℝ)⁻¹ • L⁻¹ • gradient f z
  let y := run g (half α k) x
  let w := y - (μ k - 1 + 1) • g y
  obtain ⟨he, hc, hc'⟩ := parameters hh k
  have hc1 : 1 ≤ μ k - 1 := (one_le_pow₀ (by linarith [rho_lb] : 1 ≤ ρ)).trans hc
  have hd : 0 ≤ δ / L / 2 := div_nonneg (div_nonneg hδ.1 hL.le) (by norm_num)
  have hu := small_delta hL hc1 hc' hδ.1 hδ.2
  have hz : g s = 0 := by simp [g, hs]
  have hf' : f x / L / 2 - f s / L / 2 ≤ δ / L / 2 := by
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hgap hL.le) (by norm_num)
  have hi := scaled hf hL
  have ha := halves hi hh k x
  have hb := (halves hi hh k w).2.2
  have H := guarantee hi hc1 hD hd hu hz hx hf' ha.1 ha.2.1 hb
  have heq : (block α μ k).sum / 2 = μ k - 1 := by
    rw [block, List.sum_append, List.sum_cons, List.sum_reverse]
    linarith only [he]
  rw [run_scaled, sum_scaled, heq, block, run_append, run]
  change f (run g (half α k).reverse (y - μ k • g y)) - f s ≤ _
  have hw : w = y - μ k • g y := by simp [w]
  rw [← hw]
  change f (run g (half α k).reverse w) / L / 2 - f s / L / 2 ≤
    δ / L / 2 - 2 * (μ k - 1) * (δ / L / 2) ^ 2 / D ^ 2 at H
  field_simp at H ⊢
  linarith only [H]

end
end LongSteps

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961_c2.main :=
  LongSteps.finishProof
