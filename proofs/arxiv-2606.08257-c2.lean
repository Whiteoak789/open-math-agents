import OMAStatements.S_arxiv_2606_08257_c2
import Mathlib

namespace KentC2606

open OMA.S_arxiv_2606_08257_c2 Set Filter Topology

/-- A function with positive slope at the left end and negative slope at the right end has an interior maximum. -/
lemma interior_max {w w' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (w' x) x) (ha : 0 < w' a) (hb : w' b < 0) :
    ∃ c ∈ Ioo a b, IsLocalMax w c := by
  obtain ⟨c, cmem, hc⟩ : ∃ c ∈ Icc a b, IsMaxOn w (Icc a b) c :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have cmem' : c ∈ Ioo a b := by
    rcases cmem.1.eq_or_lt with (rfl | hac)
    · have : b - a ∈ posTangentConeAt (Icc a b) a :=
        sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc hab.le ▸ Subset.rfl)
      have h := hc.localize.hasFDerivWithinAt_nonpos (hw a cmem).hasDerivWithinAt.hasFDerivWithinAt this
      simp at h
      nlinarith
    rcases cmem.2.eq_or_lt' with (rfl | hcb)
    · have : a - b ∈ posTangentConeAt (Icc a b) b :=
        sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc hab.le])
      have h := hc.localize.hasFDerivWithinAt_nonpos (hw b cmem).hasDerivWithinAt.hasFDerivWithinAt this
      simp at h
      nlinarith
    exact ⟨hac, hcb⟩
  exact ⟨c, cmem', hc.isLocalMax (Icc_mem_nhds cmem'.1 cmem'.2)⟩

/-- The comparison function: `h' ^ 3 = 3 a x + m`. -/
noncomputable def cmp (a m x : ℝ) : ℝ := |3 * a * x + m| ^ (4 / 3 : ℝ) / (4 * a)
noncomputable def cmp' (a m x : ℝ) : ℝ := |3 * a * x + m| ^ (-2 / 3 : ℝ) * (3 * a * x + m)

lemma cmp_deriv {a : ℝ} (ha : a ≠ 0) (m x : ℝ) : HasDerivAt (cmp a m) (cmp' a m x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * a * x + m) (3 * a) x := by
    simpa using ((hasDerivAt_id x).const_mul (3 * a)).add_const m
  have h2 := ((hasDerivAt_abs_rpow (3 * a * x + m) (p := 4 / 3) (by norm_num)).comp x h1).div_const (4 * a)
  refine h2.congr_deriv ?_
  unfold cmp'
  rw [show (4 / 3 - 2 : ℝ) = -2 / 3 by norm_num]
  field_simp

lemma cmp_cube (a m x : ℝ) : cmp' a m x ^ 3 = 3 * a * x + m := by
  unfold cmp'
  set z := 3 * a * x + m
  by_cases hz : z = 0
  · simp [hz]
  · have h1 : (|z| ^ (-2 / 3 : ℝ)) ^ 3 = (z ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg z)]
      rw [show (-2 / 3 * ((3 : ℕ) : ℝ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg z),
        Real.rpow_natCast, sq_abs]
    rw [mul_pow, h1]
    field_simp

lemma cmp_value {a : ℝ} (ha : a ≠ 0) {m x : ℝ} (hx : 3 * a * x + m ≠ 0) :
    ContDiffAt ℝ 2 (cmp a m) x ∧ deriv (cmp a m) x ^ 2 * deriv (deriv (cmp a m)) x = a := by
  have hz : ContDiffAt ℝ 2 (fun x : ℝ => 3 * a * x + m) x := by fun_prop
  have habs : ContDiffAt ℝ 2 (fun x : ℝ => |3 * a * x + m|) x := ContDiffAt.comp (g := fun z : ℝ => |z|) x (contDiffAt_abs hx) hz
  refine ⟨(habs.rpow_const_of_ne (abs_ne_zero.2 hx)).div_const _, ?_⟩
  have hd : deriv (cmp a m) = cmp' a m := funext fun x => (cmp_deriv ha m x).deriv
  rw [hd]
  have hdiff : DifferentiableAt ℝ (cmp' a m) x := by
    unfold cmp'
    exact ((habs.differentiableAt (by norm_num)).rpow_const (Or.inl (abs_ne_zero.2 hx))).mul
      (hz.differentiableAt (by norm_num))
  have h1 : HasDerivAt (fun x => cmp' a m x ^ 3) (3 * cmp' a m x ^ 2 * deriv (cmp' a m) x) x := by
    simpa using hdiff.hasDerivAt.fun_pow 3
  have h2 : HasDerivAt (fun x => cmp' a m x ^ 3) (3 * a) x := by
    have : (fun x => cmp' a m x ^ 3) = fun x => 3 * a * x + m := funext fun x => cmp_cube a m x
    rw [this]
    simpa using ((hasDerivAt_id x).const_mul (3 * a)).add_const m
  have := h1.unique h2
  linarith

/-- If `f' ^ 3 - 3 β x` is not monotone then `f` is touched from above by a function with `φ'² φ'' < β`. -/
lemma touch {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected) {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I)
    {β p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (h : deriv f q ^ 3 - deriv f p ^ 3 < 3 * β * (q - p)) :
    ∃ x ∈ I, ∃ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ x ∧ IsLocalMax (fun t => f t - φ t) x ∧
      deriv φ x ^ 2 * deriv (deriv φ) x < β := by
  obtain ⟨a, ha, haβ, haD⟩ : ∃ a : ℝ, a ≠ 0 ∧ a < β ∧ deriv f q ^ 3 - deriv f p ^ 3 < 3 * a * (q - p) := by
    have hpq' : 0 < 3 * (q - p) := by linarith
    have h1 : (deriv f q ^ 3 - deriv f p ^ 3) / (3 * (q - p)) < β := by
      rw [div_lt_iff₀ hpq']; linarith
    obtain ⟨a₂, h2, h3⟩ := exists_between h1
    obtain ⟨a₁, h4, h5⟩ := exists_between h2
    rw [div_lt_iff₀ hpq'] at h2 h4
    by_cases h0 : a₁ = 0
    · exact ⟨a₂, by rw [h0] at h5; exact h5.ne', h3, by linarith⟩
    · exact ⟨a₁, h0, h5.trans h3, by linarith⟩
  set M₀ := deriv f q ^ 3 - 3 * a * q with hM₀
  set M₁ := deriv f p ^ 3 - 3 * a * p with hM₁
  have hM : M₀ < M₁ := by rw [hM₀, hM₁]; linarith
  have hsub : Icc p q ⊆ I := hI'.out hp hq
  have hfd : ∀ x ∈ I, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hf x hx).differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have hcube : ∀ s t : ℝ, s ^ 3 < t ^ 3 → s < t := fun s t h =>
    (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.1 h
  have hmax : ∀ m ∈ Ioo M₀ M₁, ∃ x ∈ Ioo p q, IsLocalMax (fun t => f t - cmp a m t) x := by
    intro m hm
    refine interior_max hpq (w' := fun x => deriv f x - cmp' a m x)
      (fun x hx => (hfd x (hsub hx)).sub (cmp_deriv ha m x)) ?_ ?_
    · refine sub_pos.2 (hcube _ _ ?_)
      rw [cmp_cube]; have := hm.2; rw [hM₁] at this; linarith
    · refine sub_neg.2 (hcube _ _ ?_)
      rw [cmp_cube]; have := hm.1; rw [hM₀] at this; linarith
  by_cases hgood : ∃ m ∈ Ioo M₀ M₁, ∃ x ∈ Ioo p q, IsLocalMax (fun t => f t - cmp a m t) x ∧ 3 * a * x + m ≠ 0
  · obtain ⟨m, -, x, hx, hloc, hne⟩ := hgood
    obtain ⟨h1, h2⟩ := cmp_value ha hne
    exact ⟨x, hsub (Ioo_subset_Icc_self hx), cmp a m, h1, hloc, by rw [h2]; exact haβ⟩
  push Not at hgood
  -- now every contact point is the critical point of the comparison function
  have hzero : ∀ m ∈ Ioo M₀ M₁, ∀ x ∈ Ioo p q, IsLocalMax (fun t => f t - cmp a m t) x → deriv f x = 0 := by
    intro m hm x hx hloc
    have h0 := hgood m hm x hx hloc
    have h1 := hloc.hasDerivAt_eq_zero ((hfd x (hsub (Ioo_subset_Icc_self hx))).sub (cmp_deriv ha m x))
    have h2 : cmp' a m x = 0 := by unfold cmp'; rw [h0]; simp
    rw [h2, sub_zero] at h1; exact h1
  set s : Set ℝ := (fun x => -3 * a * x) ⁻¹' Ioo M₀ M₁ with hs
  have hsopen : IsOpen s := isOpen_Ioo.preimage (by fun_prop)
  have hsconv : Convex ℝ s := (convex_Ioo M₀ M₁).linear_preimage (LinearMap.mulLeft ℝ (-3 * a))
  have hsx : ∀ x ∈ s, x ∈ Ioo p q ∧ deriv f x = 0 ∧ IsLocalMax (fun t => f t - cmp a (-3 * a * x) t) x := by
    intro x hx
    obtain ⟨y, hy, hloc⟩ := hmax _ hx
    have h0 := hgood _ hx y hy hloc
    have hxy : y = x := by
      have : 3 * a * (y - x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : a = 0) ha
      · linarith
    subst hxy
    exact ⟨hy, hzero _ hx y hy hloc, hloc⟩
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hM
  have hx₀ : -m / (3 * a) ∈ s := by
    rw [hs, mem_preimage]; convert hm using 1; field_simp
  set x₀ := -m / (3 * a)
  obtain ⟨hxI, -, hloc⟩ := hsx x₀ hx₀
  have hconst : ∀ x ∈ s, f x = f x₀ := fun x hx =>
    hsopen.is_const_of_deriv_eq_zero hsconv.isPreconnected
      (fun y hy => (hfd y (hsub (Ioo_subset_Icc_self (hsx y hy).1))).differentiableAt.differentiableWithinAt)
      (fun y hy => (hsx y hy).2.1) hx hx₀
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · exfalso
    have h1 : ∀ᶠ x in 𝓝[≠] x₀, f x - cmp a (-3 * a * x₀) x ≤ f x₀ - cmp a (-3 * a * x₀) x₀ ∧ x ∈ s :=
      (hloc.and (hsopen.mem_nhds hx₀)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
    rw [hconst x h3] at h2
    have h5 : cmp a (-3 * a * x₀) x₀ = 0 := by
      unfold cmp; rw [show 3 * a * x₀ + -3 * a * x₀ = 0 by ring]; norm_num
    have h6 : cmp a (-3 * a * x₀) x < 0 := by
      unfold cmp
      refine div_neg_of_pos_of_neg (Real.rpow_pos_of_pos (abs_pos.2 ?_) _) (by linarith)
      have : x - x₀ ≠ 0 := sub_ne_zero.2 h4
      have h7 : 3 * a * x + -3 * a * x₀ = 3 * a * (x - x₀) := by ring
      rw [h7]
      exact mul_ne_zero (mul_ne_zero three_ne_zero ha) this
    linarith
  · refine ⟨x₀, hsub (Ioo_subset_Icc_self hxI), fun _ => f x₀, contDiffAt_const, ?_, ?_⟩
    · filter_upwards [hsopen.mem_nhds hx₀] with x hx
      rw [hconst x hx]
    · simp; linarith

/-- The separated form of the subsolution property. -/
def Sub (f g : ℝ → ℝ) (I J : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ∀ φ ψ : ℝ → ℝ, ContDiffAt ℝ 2 φ x → ContDiffAt ℝ 2 ψ y →
    IsLocalMax (fun t => f t - φ t) x → IsLocalMax (fun t => g t - ψ t) y →
    0 ≤ deriv φ x ^ 2 * deriv (deriv φ) x + deriv ψ y ^ 2 * deriv (deriv ψ) y

lemma quot {I J : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected) (hJ : IsOpen J) (hJ' : J.OrdConnected)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g J) (H : Sub f g I J)
    {p q r s : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) (hr : r ∈ J) (hs : s ∈ J) (hrs : r < s) :
    0 ≤ (deriv f q ^ 3 - deriv f p ^ 3) / (q - p) + (deriv g s ^ 3 - deriv g r ^ 3) / (s - r) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, h1, h2⟩ := exists_between (show (deriv g s ^ 3 - deriv g r ^ 3) / (s - r) <
    -((deriv f q ^ 3 - deriv f p ^ 3) / (q - p)) by linarith)
  rw [div_lt_iff₀ (by linarith)] at h1
  have h3 : (deriv f q ^ 3 - deriv f p ^ 3) / (q - p) < -t := by linarith
  rw [div_lt_iff₀ (by linarith)] at h3
  obtain ⟨x, hx, φ, hφ, hφm, hφv⟩ := touch hI hI' hf (β := -t / 3) hp hq hpq (by linarith)
  obtain ⟨y, hy, ψ, hψ, hψm, hψv⟩ := touch hJ hJ' hg (β := t / 3) hr hs hrs (by linarith)
  have := H x hx y hy φ ψ hφ hψ hφm hψm
  linarith

lemma infLaplace_sep (φ ψ : ℝ → ℝ) (x y : ℝ) : infLaplace (fun s t => φ s + ψ t) x y =
    deriv φ x ^ 2 * deriv (deriv φ) x + deriv ψ y ^ 2 * deriv (deriv ψ) y := by
  have h1 : dx (fun s t => φ s + ψ t) = fun s _ => deriv φ s := by
    funext s t; simp [dx]
  have h2 : dy (fun s t => φ s + ψ t) = fun _ t => deriv ψ t := by
    funext s t; simp [dy]
  unfold infLaplace
  rw [h1, h2]
  simp [dx, dy]

lemma cont_sep {φ ψ : ℝ → ℝ} {x y : ℝ} (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ y) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => φ p.1 + ψ p.2) (x, y) :=
  (ContDiffAt.comp (x, y) (g := φ) (f := Prod.fst) hφ contDiffAt_fst).add
    (ContDiffAt.comp (x, y) (g := ψ) (f := Prod.snd) hψ contDiffAt_snd)

lemma cube_abs (s t : ℝ) : |s - t| ^ 3 ≤ 4 * |s ^ 3 - t ^ 3| := by
  have h1 : s ^ 3 - t ^ 3 = (s - t) * (s ^ 2 + s * t + t ^ 2) := by ring
  have h2 : 0 ≤ s ^ 2 + s * t + t ^ 2 := by nlinarith [sq_nonneg (s + t), sq_nonneg s, sq_nonneg t]
  rw [h1, abs_mul, abs_of_nonneg h2]
  have h3 : |s - t| ^ 3 = |s - t| * (s - t) ^ 2 := by rw [pow_succ', sq_abs]
  rw [h3]
  nlinarith [abs_nonneg (s - t), mul_nonneg (abs_nonneg (s - t)) (sq_nonneg (s + t))]

lemma holder_of_cube {c s t x y N : ℝ} (h : s ^ 3 - t ^ 3 = 3 * c * (x - y)) (hN : |x - y| ≤ N) :
    |s - t| ≤ (12 * |c|) ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) := by
  have hN0 : 0 ≤ N := (abs_nonneg _).trans hN
  rw [← Real.mul_rpow (by positivity) hN0]
  have h1 : |s - t| ^ 3 ≤ 12 * |c| * N := by
    refine (cube_abs s t).trans ?_
    rw [h, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [mul_le_mul_of_nonneg_left hN (abs_nonneg c)]
  have h2 : |s - t| = (|s - t| ^ 3) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  rw [h2]
  exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)

lemma two_points {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) : ∃ p ∈ I, ∃ q ∈ I, p < q := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hI p hp
  exact ⟨p, hp, p + ε / 2, h (by simp [abs_of_pos hε, hε]), by linarith⟩

lemma affine {I : Set ℝ} (hne : I.Nonempty) {F : ℝ → ℝ} {c : ℝ}
    (h : ∀ p ∈ I, ∀ q ∈ I, p < q → (F q - F p) / (q - p) = c) : ∃ d, ∀ x ∈ I, F x = c * x + d := by
  obtain ⟨p, hp⟩ := hne
  refine ⟨F p - c * p, fun x hx => ?_⟩
  rcases lt_trichotomy x p with hlt | rfl | hlt
  · have := h x hx p hp hlt
    rw [div_eq_iff (by linarith)] at this; linarith
  · ring
  · have := h p hp x hx hlt
    rw [div_eq_iff (by linarith)] at this; linarith

end KentC2606

open OMA.S_arxiv_2606_08257_c2 KentC2606 Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_08257_c2.main := by
  intro I J hI hI' hIn hJ hJ' hJn f g hf hg u hu
  have hdx : ∀ x y, dx u x y = deriv f x := by intro x y; simp [dx, u]
  have hdy : ∀ x y, dy u x y = deriv g y := by intro x y; simp [dy, u]
  have H1 : Sub f g I J := by
    intro x hx y hy φ ψ hφ hψ hφm hψm
    rw [← infLaplace_sep]
    refine (hu.2 x y ⟨hx, hy⟩ (fun s t => φ s + ψ t) (cont_sep hφ hψ)).1 ?_
    have h1 := (continuous_fst.tendsto (x, y)).eventually hφm
    have h2 := (continuous_snd.tendsto (x, y)).eventually hψm
    filter_upwards [h1, h2] with p h3 h4
    simp only [u] at *
    linarith
  have H2 : Sub (fun t => -f t) (fun t => -g t) I J := by
    intro x hx y hy φ ψ hφ hψ hφm hψm
    have h0 := (hu.2 x y ⟨hx, hy⟩ (fun s t => (fun s => -φ s) s + (fun t => -ψ t) t) (cont_sep hφ.neg hψ.neg)).2 ?_
    · rw [infLaplace_sep] at h0
      simp only [deriv.fun_neg', deriv.fun_neg] at h0
      linarith
    · have h1 := (continuous_fst.tendsto (x, y)).eventually hφm
      have h2 := (continuous_snd.tendsto (x, y)).eventually hψm
      filter_upwards [h1, h2] with p h3 h4
      simp only [u] at *
      linarith
  have key : ∀ p ∈ I, ∀ q ∈ I, p < q → ∀ r ∈ J, ∀ s ∈ J, r < s →
      (deriv f q ^ 3 - deriv f p ^ 3) / (q - p) = -((deriv g s ^ 3 - deriv g r ^ 3) / (s - r)) := by
    intro p hp q hq hpq r hr s hs hrs
    have h1 := quot hI hI' hJ hJ' hf hg H1 hp hq hpq hr hs hrs
    have h2 := quot hI hI' hJ hJ' hf.fun_neg hg.fun_neg H2 hp hq hpq hr hs hrs
    simp only [deriv.fun_neg] at h2
    have e1 : ((-deriv f q) ^ 3 - (-deriv f p) ^ 3) / (q - p) = -((deriv f q ^ 3 - deriv f p ^ 3) / (q - p)) := by ring
    have e2 : ((-deriv g s) ^ 3 - (-deriv g r) ^ 3) / (s - r) = -((deriv g s ^ 3 - deriv g r ^ 3) / (s - r)) := by ring
    rw [e1, e2] at h2
    linarith
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := two_points hI hIn
  obtain ⟨r₀, hr₀, s₀, hs₀, hrs₀⟩ := two_points hJ hJn
  set c := (deriv f q₀ ^ 3 - deriv f p₀ ^ 3) / (q₀ - p₀) with hc
  obtain ⟨d, hd⟩ := affine (F := fun x => deriv f x ^ 3) (c := c) hIn fun p hp q hq hpq => by
    rw [hc, key p₀ hp₀ q₀ hq₀ hpq₀ r₀ hr₀ s₀ hs₀ hrs₀]; exact key p hp q hq hpq r₀ hr₀ s₀ hs₀ hrs₀
  obtain ⟨e, he⟩ := affine (F := fun x => deriv g x ^ 3) (c := -c) hJn fun p hp q hq hpq => by
    rw [hc, key p₀ hp₀ q₀ hq₀ hpq₀ p hp q hq hpq, neg_neg]
  refine ⟨⟨c / 3, d, e, fun p hp => ?_⟩, ⟨(12 * |c / 3|) ^ (1 / 3 : ℝ), fun p hp q hq => ⟨?_, ?_⟩⟩⟩
  · rw [hdx, hdy, hd _ hp.1, he _ hp.2]
    constructor <;> ring
  · rw [hdx, hdx]
    refine holder_of_cube (x := p.1) (y := q.1) ?_ (norm_fst_le (p - q))
    rw [hd _ hp.1, hd _ hq.1]; ring
  · rw [hdy, hdy]
    rw [← abs_neg (c / 3)]
    refine holder_of_cube (x := p.2) (y := q.2) ?_ (norm_snd_le (p - q))
    rw [he _ hp.2, he _ hq.2]; ring
