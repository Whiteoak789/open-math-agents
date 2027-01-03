import OMAStatements.S_arxiv_2608_28770_c2

/-!
# A strictly convex Lipschitz graph with threshold at least 6/5

A negative answer to Question 7.5 of Iosevich, Li, Palsson, Taylor and
Yavicoli, https://arxiv.org/abs/2608.28770. The source's existence
result for a graph with threshold one is compatible with this example.

Use eight digits at binary positions 4n + floor(sqrt n)^2. Decoding two
streams onto the unit square is 3/5-Hölder. At the long gaps all points
of the compact product set are close to one common grid. For any segment
of rational slope, Steinhaus' theorem then forces the sum to have area zero.

Switch summably weighted absolute-value functions on or off. Finite sums
give null sumsets by the segment argument, and the area is upper
semicontinuous. Baire category gives a null sumset while retaining a
positive corner at every rational. This gives strict convexity.
-/

namespace SparseConvex

/-! ### A sparse compact set and its dimension -/

section
open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal Classical

abbrev Stream := ℕ → Fin 8

def slot (n : ℕ) := 4 * n + n.sqrt * n.sqrt

lemma slot_le (n : ℕ) : slot n ≤ 5 * n := by
  unfold slot
  have := Nat.sqrt_le n
  omega

lemma slot_lb (n : ℕ) : 4 * n ≤ slot n := by
  exact Nat.le_add_right _ _

lemma slot_add (n k : ℕ) : slot n + 4 * k ≤ slot (k + n) := by
  have h := Nat.sqrt_le_sqrt (Nat.le_add_left n k)
  have : n.sqrt * n.sqrt ≤ (k + n).sqrt * (k + n).sqrt := Nat.mul_le_mul h h
  unfold slot
  omega

lemma slot_mono : Monotone slot := by
  intro i j h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm i k]
  exact le_trans (Nat.le_add_right _ _) (slot_add i k)

lemma slot_gap (k : ℕ) : ∃ n, k ≤ slot n ∧ slot n + k + 3 ≤ slot (n + 1) := by
  let n := k * k + 2 * k
  have h₁ : n.sqrt ≤ k := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.sqrt_lt]
    unfold n
    nlinarith
  have h₂ : k + 1 ≤ (n + 1).sqrt := by
    rw [Nat.le_sqrt]
    unfold n
    nlinarith
  refine ⟨n, ?_, ?_⟩
  · apply le_trans _ (slot_lb n)
    unfold n
    omega
  · unfold slot
    have := Nat.mul_le_mul h₁ h₁
    have := Nat.mul_le_mul h₂ h₂
    nlinarith [Nat.mul_le_mul h₁ h₁]

noncomputable def wt (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ slot n

lemma wt_pos (n : ℕ) : 0 < wt n := by
  unfold wt
  positivity

lemma wt_le (n : ℕ) : wt n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma wt_add (n k : ℕ) : wt (k + n) ≤ wt n * (1 / 16 : ℝ) ^ k := by
  unfold wt
  have h := pow_le_pow_of_le_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num) (slot_add n k)
  rw [pow_add, pow_mul] at h
  norm_num at h ⊢
  exact h

noncomputable def piece (x : Stream) (n : ℕ) : ℝ := (x n).val * wt n

lemma piece_nonneg (x : Stream) (n : ℕ) : 0 ≤ piece x n := by
  exact mul_nonneg (by positivity) (wt_pos n).le

lemma piece_bound (x : Stream) (n k : ℕ) :
    piece x (k + n) ≤ 7 * wt n * (1 / 16 : ℝ) ^ k := by
  have h : ((x (k + n)).val : ℝ) ≤ 7 := by
    exact_mod_cast Nat.le_of_lt_succ (x (k + n)).isLt
  rw [mul_assoc]
  exact mul_le_mul h (wt_add n k) (wt_pos _).le (by norm_num)

lemma tail_summable (x : Stream) (n : ℕ) : Summable fun k => piece x (k + n) := by
  apply Summable.of_nonneg_of_le (fun k => piece_nonneg x (k + n)) (piece_bound x n)
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma piece_summable (x : Stream) : Summable (piece x) := by
  simpa only [Nat.add_zero] using tail_summable x 0

noncomputable def tail (x : Stream) (n : ℕ) : ℝ := ∑' k, piece x (k + n)

lemma tail_nonneg (x : Stream) (n : ℕ) : 0 ≤ tail x n := by
  exact tsum_nonneg (fun k => piece_nonneg x (k + n))

lemma tail_bound (x : Stream) (n : ℕ) : tail x n ≤ 8 * wt n := by
  have h := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 16 by norm_num) (by norm_num)
  have t := (tail_summable x n).tsum_le_tsum (piece_bound x n) (h.mul_left _)
  rw [h.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at t
  unfold tail
  linarith [wt_pos n]

lemma tail_half (x : Stream) (n : ℕ) : tail x (n + 1) ≤ wt n / 2 := by
  have h := wt_add n 1
  rw [add_comm 1 n, pow_one] at h
  linarith [tail_bound x (n + 1)]

noncomputable def code (x : Stream) : ℝ := ∑' n, piece x n

lemma code_split (x : Stream) (n : ℕ) :
    code x = ∑ i ∈ Finset.range n, piece x i + tail x n := by
  exact ((piece_summable x).sum_add_tsum_nat_add n).symm

lemma continuous_code : Continuous code := by
  have h := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 16 by norm_num) (by norm_num)
  refine continuous_tsum (f := fun n x => piece x n) ?_ (h.mul_left (7 * wt 0)) ?_
  · intro n
    exact ((continuous_of_discreteTopology (f := fun a : Fin 8 => (a.val : ℝ) * wt n)).comp (continuous_apply n))
  · intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (piece_nonneg _ _)]
    exact piece_bound x 0 n

lemma code_gap (x y : Stream) (n : ℕ) (h : ∀ i < n, x i = y i) (hxy : x n < y n) :
    wt n / 2 ≤ code y - code x := by
  rw [code_split x (n+1), code_split y (n+1), Finset.sum_range_succ, Finset.sum_range_succ]
  have heq : (∑ i ∈ Finset.range n, piece x i) = ∑ i ∈ Finset.range n, piece y i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    unfold piece
    rw [h i (Finset.mem_range.mp hi)]
  rw [heq]
  have hdiff : (x n).val + 1 ≤ (y n).val := hxy
  have hc : ((x n).val : ℝ) + 1 ≤ ((y n).val : ℝ) := by exact_mod_cast hdiff
  unfold piece
  linarith [mul_le_mul_of_nonneg_right hc (wt_pos n).le, tail_half x n, tail_nonneg y (n+1)]

lemma stream_sep {x y : Stream} (h : x ≠ y) :
    ∃ n, (∀ i < n, x i = y i) ∧ wt n / 2 ≤ |code x - code y| := by
  have hne : ∃ n, x n ≠ y n := Function.ne_iff.mp h
  let n := Nat.find hne
  have he : ∀ i < n, x i = y i := fun i hi => not_not.mp (Nat.find_min hne hi)
  refine ⟨n, he, ?_⟩
  rcases lt_or_gt_of_ne (show x n ≠ y n from Nat.find_spec hne) with hl | hl
  · rw [abs_sub_comm]
    exact (code_gap x y n he hl).trans (le_abs_self _)
  · exact (code_gap y x n (fun i hi => (he i hi).symm) hl).trans (le_abs_self _)

lemma code_injective : Function.Injective code := by
  intro x y heq
  by_contra hn
  obtain ⟨n, _, h⟩ := stream_sep hn
  rw [heq, sub_self, abs_zero] at h
  linarith [wt_pos n]

lemma digit_scale (n : ℕ) : ((8 : ℝ) ^ n)⁻¹ ≤ wt n ^ (3 / 5 : ℝ) := by
  have hw : ((1 / 2 : ℝ) ^ (5 * n)) ≤ wt n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (slot_le n)
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hw (by norm_num))
  rw [mul_comm, pow_mul, ← Real.rpow_natCast_mul (by positivity)]
  norm_num
  rw [← pow_mul, mul_comm n, pow_mul, ← inv_pow]
  norm_num

lemma digit_le (x y : Stream) :
    |Real.ofDigits x - Real.ofDigits y| ≤ 2 * |code x - code y| ^ (3 / 5 : ℝ) := by
  by_cases h : x = y
  · rw [h, sub_self, abs_zero]
    positivity
  obtain ⟨n, he, hd⟩ := stream_sep h
  have h₁ := Real.abs_ofDigits_sub_ofDigits_le he
  norm_num at h₁
  refine (h₁.trans (digit_scale n)).trans ?_
  have h₂ : wt n ≤ 2 * |code x - code y| := by linarith
  refine (Real.rpow_le_rpow (wt_pos n).le h₂ (by norm_num : (0:ℝ) ≤ 3 / 5)).trans ?_
  rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def embed (x : Fin 2 → Stream) : Plane :=
  WithLp.toLp 2 (fun i => code (x i))

noncomputable def dust : Set Plane := Set.range embed

lemma dust_compact : IsCompact dust := by
  apply isCompact_range
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  exact continuous_pi fun i => continuous_code.comp (continuous_apply i)

noncomputable def decode (z : Plane) (i : Fin 2) : ℝ :=
  Real.ofDigits (Function.invFun code (z i))

lemma decode_embed (x : Fin 2 → Stream) (i : Fin 2) :
    decode (embed x) i = Real.ofDigits (x i) := by
  exact congrArg Real.ofDigits (Function.leftInverse_invFun code_injective (x i))

lemma decode_le (x y : Fin 2 → Stream) :
    dist (decode (embed x)) (decode (embed y)) ≤
      2 * dist (embed x) (embed y) ^ (3/5 : ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [decode_embed, decode_embed, Real.dist_eq]
  refine (digit_le (x i) (y i)).trans ?_
  have h : dist (code (x i)) (code (y i)) ≤ dist (embed x) (embed y) :=
    PiLp.dist_apply_le (embed x) (embed y) i
  rw [Real.dist_eq] at h
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) h (by norm_num)) (by norm_num)

lemma decode_holder : HolderOnWith 2 (3/5) decode dust := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have h := ENNReal.ofReal_le_ofReal (decode_le x y)
  rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)] at h
  rw [edist_dist, edist_dist]
  norm_num at h ⊢
  exact h

lemma cube_covered : Set.pi (univ : Set (Fin 2)) (fun _ => Icc (0:ℝ) 1) ⊆ decode '' dust := by
  intro z hz
  have h : ∀ i, ∃ x : Stream, Real.ofDigits x = z i := by
    intro i
    have h₀ := Real.ofDigits_SurjOn (b:=8) (by norm_num) (mem_univ_pi.mp hz i)
    simpa only [Set.image_univ, Set.mem_range] using h₀
  choose x hx using h
  refine ⟨embed x, ⟨x, rfl⟩, ?_⟩
  ext i
  exact (decode_embed x i).trans (hx i)

lemma decode_dim : dimH (decode '' dust) = 2 := by
  have h : decode '' dust ∈ 𝓝 (fun _ : Fin 2 => (1/2:ℝ)) := by
    refine mem_of_superset ?_ cube_covered
    rw [nhds_pi]
    exact Filter.pi_mem_pi finite_univ (fun _ _ => Icc_mem_nhds (by norm_num) (by norm_num))
  rw [Real.dimH_of_mem_nhds h, Module.finrank_pi]
  norm_num

theorem dust_dim_bound : ((6/5 : ℝ≥0) : ℝ≥0∞) ≤ dimH dust := by
  have hd := decode_holder.dimH_image_le (by norm_num)
  rw [decode_dim] at hd
  have hb := (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.coe_ne_top)).mp hd
  exact le_trans (by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    norm_num : ((6/5 : ℝ≥0) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) * ((3/5 : ℝ≥0) : ℝ≥0∞)) hb

theorem dust_dim : 1 < dimH dust := by
  refine lt_of_lt_of_le ?_ dust_dim_bound
  exact ENNReal.coe_lt_coe.mpr (by norm_num : (1:ℝ≥0) < 6/5)

end

/-! ### Simultaneous integer approximation -/

section
open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal Classical

def prefixInt (x : Stream) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n+1), (x i).val * 2 ^ (slot n - slot i)

lemma prefix_eq (x : Stream) (n : ℕ) :
    (prefixInt x n : ℝ) = (2 : ℝ)^slot n * ∑ i ∈ Finset.range (n+1), piece x i := by
  unfold prefixInt
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : slot i ≤ slot n := slot_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_sub₀ (2:ℝ) (by norm_num) h]
  unfold piece wt
  rw [one_div, inv_pow]
  ring

lemma wt_cancel (n : ℕ) : (2:ℝ)^slot n * wt n = 1 := by
  unfold wt
  rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]

lemma grid_tail (x : Stream) (n k : ℕ) (hg : slot n + k + 3 ≤ slot (n+1)) :
    (2:ℝ)^slot n * tail x (n+1) ≤ (1/2:ℝ)^k := by
  have h : wt (n+1) ≤ wt n * (1/2:ℝ)^k * (1/2:ℝ)^3 := by
    unfold wt
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hg
  have hh : tail x (n+1) ≤ wt n * (1/2:ℝ)^k := by linarith [tail_bound x (n+1)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^slot n)).trans ?_
  rw [← mul_assoc, wt_cancel, one_mul]

lemma grid_approx (x : Stream) (n k : ℕ) (hg : slot n + k + 3 ≤ slot (n+1)) :
    |(2:ℝ)^slot n * code x - (prefixInt x n : ℝ)| ≤ (1/2:ℝ)^k := by
  rw [code_split x (n+1), prefix_eq, mul_add, add_sub_cancel_left]
  rw [abs_of_nonneg (mul_nonneg (by positivity) (tail_nonneg _ _))]
  exact grid_tail x n k hg

lemma simultaneous (k : ℕ) : ∃ D : ℝ, 2^k ≤ D ∧
    ∀ p ∈ dust, ∀ i : Fin 2, ∃ z : ℤ, |D * p i - z| ≤ (1/2:ℝ)^k := by
  obtain ⟨n, hl, hr⟩ := slot_gap k
  refine ⟨2^slot n, pow_le_pow_right₀ (by norm_num) hl, ?_⟩
  rintro _ ⟨x, rfl⟩ i
  refine ⟨(prefixInt (x i) n : ℤ), ?_⟩
  rw [Int.cast_natCast]
  exact grid_approx (x i) n k hr

end

/-! ### Rational slopes and the Steinhaus obstruction -/

section
open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal Classical

noncomputable def project (q : ℚ) (p : Plane) : ℝ := p 1 - (q:ℝ) * p 0

lemma project_grid (q : ℚ) (p : Plane) (D ε : ℝ)
    (h : ∀ i : Fin 2, ∃ z : ℤ, |D * p i - z| ≤ ε) :
    ∃ z : ℤ, |((q.den:ℝ) * D) * project q p - z| ≤
      ((q.den:ℝ) + |(q.num:ℝ)|) * ε := by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  have hq : (q.den : ℝ) * (q:ℝ) = q.num := by exact_mod_cast q.den_mul_eq_num
  have hden : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  refine ⟨(q.den : ℤ) * b - q.num * a, ?_⟩
  push_cast
  have he : q.den * D * project q p - ((q.den:ℝ) * b - q.num * a)
    = q.den * (D * p 1 - b) - q.num * (D * p 0 - a) := by
    unfold project
    linear_combination -(D * p 0) * hq
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hden, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb hden.le) (mul_le_mul_of_nonneg_left ha (abs_nonneg _))

lemma fine_grid (q : ℚ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ 1 / d < δ ∧
      ∀ p ∈ dust, ∃ z : ℤ, |d * project q p - z| ≤ 1/8 := by
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  let M : ℝ := q.den + |(q.num:ℝ)|
  have hM : 0 < M := by
    unfold M
    linarith [abs_nonneg (q.num:ℝ)]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (lt_min hδ (show 0 < (1/8) / M by positivity)) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨D, hD, h⟩ := simultaneous k
  have hd : (2:ℝ)^k ≤ (q.den:ℝ) * D :=
    hD.trans (le_mul_of_one_le_left ((by positivity : (0:ℝ) ≤ 2^k).trans hD) hden)
  refine ⟨q.den * D, lt_of_lt_of_le (by positivity : (0 : ℝ) < 2^k) hd, ?_, ?_⟩
  · have hk' := lt_of_lt_of_le hk (min_le_left _ _)
    rw [one_div, inv_pow] at hk'
    exact (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^k) hd).trans_lt (by simpa only [one_div] using hk')
  · intro p hp
    obtain ⟨z, hz⟩ := project_grid q p _ _ (h p hp)
    refine ⟨z, hz.trans ?_⟩
    rw [mul_comm]
    exact ((lt_div_iff₀ hM).mp (lt_of_lt_of_le hk (min_le_right _ _))).le

noncomputable def pt (x y : ℝ) : Plane := !₂[x,y]

lemma pt_cont {A : Type*} [TopologicalSpace A] {f g : A → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => pt (f a) (g a)) := by
  change Continuous (WithLp.toLp 2 ∘ fun a => ![f a, g a])
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

lemma pt_zero : pt 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

lemma proj_pt (q : ℚ) (x y : ℝ) : project q (pt x y) = y - (q:ℝ)*x := by
  rfl

lemma proj_add (q : ℚ) (p r : Plane) : project q (p + r) = project q p + project q r := by
  change p 1 + r 1 - q * (p 0 + r 0) = p 1 - q * p 0 + (r 1 - q * r 0)
  ring

lemma proj_sub (q : ℚ) (p r : Plane) : project q (p - r) = project q p - project q r := by
  change p 1 - r 1 - q * (p 0 - r 0) = p 1 - q * p 0 - (r 1 - q * r 0)
  ring

lemma half_obstruction {x y : ℝ} {a b : ℤ}
    (ha : |x - a| ≤ 1/8) (hb : |y - b| ≤ 1/8) : x - y ≠ 1/2 := by
  intro h
  rcases abs_le.mp ha with ⟨ha₁, ha₂⟩
  rcases abs_le.mp hb with ⟨hb₁, hb₂⟩
  rcases le_or_gt a b with h' | h'
  · have : (a:ℝ) ≤ b := by exact_mod_cast h'
    linarith
  · have : (b:ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a from h')
    linarith

lemma vertical {S : Set Plane} (hs : IsCompact S) (hp : 0 < volume S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → pt 0 x ∈ S - S := by
  have h := Measure.sub_mem_nhds_zero_of_addHaar_pos volume S hs.measurableSet hp
  have hf : Continuous (fun x : ℝ => pt 0 x) := pt_cont continuous_const continuous_id
  have h₀ : (fun x : ℝ => pt 0 x) ⁻¹' (S - S) ∈ 𝓝 (0:ℝ) := by
    apply (hf.tendsto 0)
    rwa [pt_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h₀
  refine ⟨δ, hδ, fun x hx hxδ => hball ?_⟩
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]

lemma null_slanted {S : Set Plane} (hs : IsCompact S) (q : ℚ) (c : ℝ)
    (hp : ∀ u ∈ S, project q u = c) : volume (dust + S) = 0 := by
  by_contra h
  obtain ⟨δ, hδ, hv⟩ := vertical (dust_compact.add hs) (pos_iff_ne_zero.mpr h)
  obtain ⟨d, hd, hl, hg⟩ := fine_grid q hδ
  have hl' : (1 / d) / 2 < δ := by linarith
  obtain ⟨z, hz, w, hw, he⟩ := Set.mem_sub.mp (hv _ (by positivity) hl')
  obtain ⟨x, hx, a, ha, rfl⟩ := Set.mem_add.mp hz
  obtain ⟨y, hy, b, hb, rfl⟩ := Set.mem_add.mp hw
  obtain ⟨i, hi⟩ := hg x hx
  obtain ⟨j, hj⟩ := hg y hy
  have hq := congrArg (project q) he
  rw [proj_sub, proj_add, proj_add, hp a ha, hp b hb, proj_pt, mul_zero, sub_zero] at hq
  apply half_obstruction hi hj
  rw [← mul_sub, ← add_sub_add_right_eq_sub (project q x) (project q y) c, hq]
  field_simp

end

/-! ### A summable series of corners -/

section
open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal Classical

abbrev Index := ℚ × ℕ

abbrev Flags := Index → Bool

noncomputable def weight (i : Index) : ℝ := (1/2 : ℝ) ^ Encodable.encode i

lemma weight_pos (i : Index) : 0 < weight i := by
  unfold weight
  positivity

lemma summable_weight : Summable weight := by
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp_injective
    (Encodable.encode_injective (α := Index))

noncomputable def slope (b : Flags) (i : Index) : ℝ :=
  if b i then weight i else 0

lemma slope_nonneg (b : Flags) (i : Index) : 0 ≤ slope b i := by
  unfold slope
  split
  · exact (weight_pos i).le
  · exact le_rfl

lemma slope_le (b : Flags) (i : Index) : slope b i ≤ weight i := by
  unfold slope
  split
  · exact le_rfl
  · exact (weight_pos i).le

noncomputable def knot (b : Flags) (x : ℝ) (i : Index) : ℝ :=
  slope b i * (|x - i.1| - |(i.1:ℝ)|)

lemma knot_bound (b : Flags) (x : ℝ) (i : Index) : ‖knot b x i‖ ≤ weight i * |x| := by
  rw [knot, Real.norm_eq_abs, abs_mul, abs_of_nonneg (slope_nonneg _ _)]
  apply mul_le_mul (slope_le _ _) _ (abs_nonneg _) (weight_pos _).le
  simpa only [abs_neg, sub_neg_eq_add, sub_add_cancel] using
    abs_abs_sub_abs_le_abs_sub (x - (i.1:ℝ)) (-(i.1:ℝ))

lemma knot_dif (b : Flags) (x y : ℝ) (i : Index) :
    ‖knot b x i - knot b y i‖ ≤ weight i * |x-y| := by
  rw [knot, knot, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (slope_nonneg _ _)]
  apply mul_le_mul (slope_le _ _) _ (abs_nonneg _) (weight_pos _).le
  simpa only [sub_sub_sub_cancel_right] using
    abs_abs_sub_abs_le_abs_sub (x - (i.1:ℝ)) (y - (i.1:ℝ))

lemma knot_summable (b : Flags) (x : ℝ) : Summable (knot b x) := by
  exact Summable.of_norm_bounded (summable_weight.mul_right _) (knot_bound b x)

noncomputable def curve (b : Flags) (x : ℝ) : ℝ := ∑' i, knot b x i

noncomputable def boundK : ℝ≥0 := ⟨∑' i, weight i, tsum_nonneg (fun i => (weight_pos i).le)⟩

lemma curve_lipschitz (b : Flags) : LipschitzWith boundK (curve b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, Real.dist_eq, curve, curve, ← (knot_summable b x).tsum_sub (knot_summable b y)]
  have h := ((knot_summable b x).sub (knot_summable b y)).norm
  refine (norm_tsum_le_tsum_norm h).trans ?_
  change _ ≤ (∑' i, weight i) * |x-y|
  rw [← summable_weight.tsum_mul_right]
  exact h.tsum_le_tsum (knot_dif b x y) (summable_weight.mul_right _)

lemma cusp_le (x y q a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    |a*x+b*y-q| ≤ a*|x-q| + b*|y-q| := by
  have h : a*x+b*y-q = a*(x-q)+b*(y-q) := by
    linear_combination q * hab
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]

lemma cusp_lt (x y q a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hx : x<q) (hy : q<y) : |a*x+b*y-q| < a*|x-q| + b*|y-q| := by
  rw [abs_of_neg (sub_neg.mpr hx), abs_of_pos (sub_pos.mpr hy), abs_lt]
  constructor
  · linarith [mul_lt_mul_of_pos_left hy hb, congrArg (fun c : ℝ => c*q) hab]
  · linarith [mul_lt_mul_of_pos_left hx ha, congrArg (fun c : ℝ => c*q) hab]

lemma knot_combo (c : Flags) (x y a b : ℝ) (i : Index) (hab : a+b=1) :
    a*knot c x i + b*knot c y i =
    slope c i * (a*|x-i.1| + b*|y-i.1| - |(i.1:ℝ)|) := by
  unfold knot
  linear_combination -slope c i * |(i.1:ℝ)| * hab

def Active (c : Flags) : Prop := ∀ q : ℚ, ∃ n : ℕ, c (q,n) = true

lemma curve_lt {c : Flags} (hc : Active c) (x y a b : ℝ) (hxy : x < y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    curve c (a * x + b * y) < a * curve c x + b * curve c y := by
  obtain ⟨q, hx, hy⟩ := exists_rat_btwn hxy
  obtain ⟨n, hn⟩ := hc q
  have h₀ := (knot_summable c x).mul_left a
  have h₁ := (knot_summable c y).mul_left b
  rw [curve, curve, curve, ← (knot_summable c x).tsum_mul_left, ← (knot_summable c y).tsum_mul_left,
    ← h₀.tsum_add h₁]
  refine (knot_summable c _).tsum_lt_tsum (i := (q,n)) ?_ ?_ (h₀.add h₁)
  · intro i
    dsimp only
    rw [knot_combo c x y a b i hab, knot]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (cusp_le x y _ a b ha hb hab) le_rfl) (slope_nonneg _ _)
  · rw [knot_combo c x y a b _ hab, knot]
    have hs : 0 < slope c (q,n) := by simpa [slope, hn] using weight_pos (q,n)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (cusp_lt x y q a b ha hb hab hx hy) _) hs

theorem curve_strict {c : Flags} (hc : Active c) :
    StrictConvexOn ℝ (Icc (0:ℝ) 1) (curve c) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hxy with h | h
  · exact curve_lt hc x y a b h ha hb hab
  · rw [add_comm (a * x), add_comm (a * curve c x)]
    exact curve_lt hc y x b a h hb ha ((add_comm b a).trans hab)

end

/-! ### Finite approximations -/

section
open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal Classical

lemma slope_rat (c : Flags) (i : Index) : ∃ a : ℚ, slope c i = (a:ℝ) := by
  unfold slope weight
  split
  · refine ⟨(1/2)^Encodable.encode i, ?_⟩
    norm_num
  · exact ⟨0, by simp⟩

lemma knot_rat (c : Flags) (x : ℝ) (i : Index) :
    ∃ a b : ℚ, knot c x i = (a:ℝ)*x + b := by
  obtain ⟨r, hr⟩ := slope_rat c i
  rw [knot, hr]
  rcases le_total (i.1:ℝ) x with h|h
  · refine ⟨r, r * (-i.1 - |i.1|), ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    push_cast
    ring
  · refine ⟨-r, r * (i.1 - |i.1|), ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    push_cast
    ring

def FinitelyOn (c : Flags) : Prop := ∃ s : Finset Index, ∀ i ∉ s, c i = false

lemma curve_rat {c : Flags} (hc : FinitelyOn c) (x : ℝ) :
    ∃ a b : ℚ, curve c x = (a:ℝ)*x + b := by
  obtain ⟨s, hs⟩ := hc
  have ht : ∀ i ∉ s, knot c x i = 0 := by
    intro i hi
    simp [knot, slope, hs i hi]
  choose a b h using knot_rat c x
  refine ⟨∑ i ∈ s, a i, ∑ i ∈ s, b i, ?_⟩
  rw [curve, tsum_eq_sum ht, Rat.cast_sum, Rat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => h i)

noncomputable def stroke (f : ℝ → ℝ) : Set Plane :=
  (fun x => pt x (f x)) '' Icc (0:ℝ) 1

lemma stroke_compact {f : ℝ → ℝ} (hf : Continuous f) : IsCompact (stroke f) := by
  exact isCompact_Icc.image (pt_cont continuous_id hf)

noncomputable def segmentAt (q c : ℚ) : Set Plane := stroke (fun x => (q:ℝ) * x + c)

lemma segment_null (q c : ℚ) : volume (dust + segmentAt q c) = 0 := by
  apply null_slanted (stroke_compact (by fun_prop)) q (c:ℝ)
  rintro _ ⟨x, _, rfl⟩
  rw [proj_pt]
  ring

noncomputable def cloud (c : Flags) : Set Plane := dust + stroke (curve c)

lemma cloud_compact (c : Flags) : IsCompact (cloud c) := by
  exact dust_compact.add (stroke_compact (curve_lipschitz c).continuous)

lemma cloud_null {c : Flags} (hc : FinitelyOn c) : volume (cloud c) = 0 := by
  have h : volume (⋃ q : ℚ, ⋃ r : ℚ, dust + segmentAt q r) = 0 :=
    measure_iUnion_null fun q => measure_iUnion_null (segment_null q)
  refine measure_mono_null ?_ h
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hp
  obtain ⟨t, ht, rfl⟩ := hy
  obtain ⟨q, r, he⟩ := curve_rat hc t
  refine mem_iUnion₂.mpr ⟨q, r, Set.mem_add.mpr ⟨x, hx, _, ?_, rfl⟩⟩
  exact ⟨t, ht, by simp only [he]⟩

end

/-! ### An upper semicontinuity argument -/

section
open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal Classical

abbrev Param := Flags × (Fin 2 → Stream) × Set.Icc (0:ℝ) 1

lemma continuous_slope (i : Index) : Continuous (fun c : Flags => slope c i) := by
  exact (continuous_of_discreteTopology (f := fun z : Bool => if z then weight i else (0:ℝ))).comp
    (continuous_apply i)

lemma continuous_curve : Continuous (fun t : Param => curve t.1 t.2.2) := by
  refine continuous_tsum (f := fun i (p : Param) => knot p.1 p.2.2 i) ?_ summable_weight ?_
  · intro i
    unfold knot
    apply ((continuous_slope i).comp continuous_fst).mul
    fun_prop
  · intro i p
    apply (knot_bound _ _ i).trans
    have hx : |(p.2.2:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg p.2.2.property.1]
      exact p.2.2.property.2
    exact mul_le_of_le_one_right (weight_pos _).le hx

noncomputable def fill (p : Param) : Plane := embed p.2.1 + pt p.2.2 (curve p.1 p.2.2)

lemma continuous_embed : Continuous embed := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  exact continuous_pi fun i => continuous_code.comp (continuous_apply i)

lemma continuous_fill : Continuous fill := by
  exact (continuous_embed.comp (continuous_fst.comp continuous_snd)).add
    (pt_cont (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) continuous_curve)

lemma fill_in (p : Param) : fill p ∈ cloud p.1 := by
  refine Set.mem_add.mpr ⟨embed p.2.1, ⟨_, rfl⟩, _, ?_, rfl⟩
  exact ⟨(p.2.2:ℝ), p.2.2.property, rfl⟩

lemma subset_open {U : Set Plane} (hu : IsOpen U) : IsOpen {c : Flags | cloud c ⊆ U} := by
  have hc : IsClosed (Prod.fst '' (fill ⁻¹' Uᶜ)) :=
    ((hu.isClosed_compl.preimage continuous_fill).isCompact.image continuous_fst).isClosed
  have he : {c : Flags | cloud c ⊆ U} = (Prod.fst '' (fill ⁻¹' Uᶜ))ᶜ := by
    ext c
    constructor
    · rintro h ⟨p, hp, rfl⟩
      exact hp (h (fill_in p))
    · intro h z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hz
      obtain ⟨d, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := hy
      by_contra hn
      exact h ⟨(c, d, ⟨t, ht⟩), hn, rfl⟩
  exact he.symm ▸ hc.isOpen_compl

lemma small_open (r : ℝ≥0∞) : IsOpen {c : Flags | volume (cloud c) < r} := by
  rw [isOpen_iff_mem_nhds]
  intro c hc
  obtain ⟨U, hU, ho, hm⟩ := (cloud_compact c).exists_isOpen_lt_of_lt (μ := volume) r hc
  apply mem_of_superset ((subset_open ho).mem_nhds (show c ∈ _ from hU))
  intro b hb
  exact lt_of_le_of_lt (measure_mono hb) hm

end

/-! ### The Baire argument -/

section
open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal Classical

def patch (x : Bool) (c : Flags) (s : Finset Index) : Flags :=
  fun i => if i ∈ s then c i else x

lemma patch_tendsto (x : Bool) (c : Flags) : Tendsto (patch x c) atTop (𝓝 c) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop ({i} : Finset Index)] with s hs
  simp [patch, Finset.singleton_subset_iff.mp hs]

lemma small_dense {r : ℝ≥0∞} (hr : 0 < r) : Dense {c : Flags | volume (cloud c) < r} := by
  intro c
  apply mem_closure_of_tendsto (patch_tendsto false c)
  exact Eventually.of_forall fun s => (cloud_null (c := patch false c s)
    ⟨s, fun _ hi => by simp [patch, hi]⟩).trans_lt hr

def hasKnot (q : ℚ) : Set Flags := {c | ∃ n : ℕ, c (q,n) = true}

lemma knot_dense (q : ℚ) : Dense (hasKnot q) := by
  intro c
  apply mem_closure_of_tendsto (patch_tendsto true c)
  apply Eventually.of_forall
  intro s
  obtain ⟨n, hn⟩ := (s.image Prod.snd).exists_notMem
  exact ⟨n, by simp [patch, show (q,n) ∉ s from fun ht => hn (Finset.mem_image_of_mem Prod.snd ht)]⟩

lemma knot_open (q : ℚ) : IsOpen (hasKnot q) := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨n, hn⟩
  have h : IsOpen {b : Flags | b (q,n) = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (A := fun _ : Index => Bool) (q,n))
  exact mem_of_superset (h.mem_nhds hn) fun x hx => ⟨n, hx⟩

def demand (i : Index) : Set Flags :=
  hasKnot i.1 ∩ {c : Flags | volume (cloud c) < (i.2 : ℝ≥0∞)⁻¹}

lemma demand_dense (i : Index) : Dense (demand i) := by
  have h : 0 < (i.2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  exact (knot_dense _).inter_of_isOpen_left (small_dense h) (knot_open _)

lemma demand_open (i : Index) : IsOpen (demand i) := by
  exact (knot_open _).inter (small_open _)

theorem curve_exists : ∃ c : Flags, Active c ∧ volume (cloud c) = 0 := by
  obtain ⟨c, hc⟩ := (dense_iInter_of_isOpen demand_open demand_dense).nonempty
  refine ⟨c, fun q => (Set.mem_iInter.mp hc (q,0)).1, ?_⟩
  by_contra hn
  obtain ⟨n, hlt⟩ := ENNReal.exists_inv_nat_lt hn
  exact (not_lt_of_ge hlt.le) (Set.mem_iInter.mp hc (0,n)).2

end

/-! ### The threshold -/

section
open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal Classical

noncomputable def threshold (S : Set Plane) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∀ E : Set Plane, IsCompact E → t < dimH E → 0 < volume (E + S)}

theorem counterexample : ∃ f : ℝ → ℝ, StrictConvexOn ℝ (Icc (0:ℝ) 1) f ∧
    LipschitzWith boundK f ∧ volume (dust + stroke f) = 0 ∧ 1 < threshold (stroke f) := by
  obtain ⟨c, hc, hv⟩ := curve_exists
  refine ⟨curve c, curve_strict hc, curve_lipschitz c, hv, lt_of_lt_of_le dust_dim ?_⟩
  apply le_sInf
  intro t ht
  by_contra! h
  exact (ne_of_gt (ht dust dust_compact h)) hv

theorem reject : ¬ (∀ (a b : ℝ) (f : ℝ → ℝ), a < b → StrictConvexOn ℝ (Icc a b) f →
    (∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b)) → threshold ((fun x => pt x (f x)) '' Icc a b) = 1) := by
  intro h
  obtain ⟨f, hc, hl, _, ht⟩ := counterexample
  exact ht.ne' (h 0 1 f zero_lt_one hc ⟨boundK, hl.lipschitzOnWith⟩)

end

end SparseConvex

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2608_28770_c2.main) :=
  SparseConvex.reject
