import OMAStatements.S_arxiv_1909_08360_c2
import Mathlib

namespace BoussinesqStrip

open Set Filter Topology OMA.S_arxiv_1909_08360_c2

noncomputable def U1 (A : ℝ → ℝ) (t x _y : ℝ) : ℝ := 2 * A t * Real.sin x
noncomputable def U2 (A : ℝ → ℝ) (t x y : ℝ) : ℝ := -2 * A t * y * Real.cos x
noncomputable def Th (A : ℝ → ℝ) (t x y : ℝ) : ℝ := -2 * A t ^ 2 * y * (1 + Real.cos x)
noncomputable def Pr (A : ℝ → ℝ) (t x y : ℝ) : ℝ := A t ^ 2 * (2 * Real.cos x - 2 * Real.sin x ^ 2 - 3 * y ^ 2)

lemma dx1 (A : ℝ → ℝ) (t x y : ℝ) : deriv (fun s => U1 A t s y) x = 2 * A t * Real.cos x :=
  ((Real.hasDerivAt_sin x).const_mul (2 * A t)).deriv

lemma isSol {A : ℝ → ℝ} {ν : ℝ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (hs : ContDiffOn ℝ (⊤ : ℕ∞) A I)
    (hd : ∀ t ∈ I, HasDerivAt A (A t ^ 2 - ν * A t) t) :
    IsSolution ν (2 * ν) I (U1 A) (U2 A) (Pr A) (Th A) := by
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ => A z.1) (I ×ˢ univ) :=
    hs.comp contDiff_fst.contDiffOn fun z hz => hz.1
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ => z.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ => z.2.2) := contDiff_snd.comp contDiff_snd
  have hsin := (Real.contDiff_sin.comp hx).contDiffOn (s := I ×ˢ univ)
  have hcos := (Real.contDiff_cos.comp hx).contDiffOn (s := I ×ˢ univ)
  have hy' := hy.contDiffOn (s := I ×ˢ univ)
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [mem_insert_iff, mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact (contDiffOn_const.mul hA).mul hsin
    · exact ((contDiffOn_const.mul hA).mul hy').mul hcos
    · exact (hA.pow 2).mul (((contDiffOn_const.mul hcos).sub (contDiffOn_const.mul (hsin.pow 2))).sub
        (contDiffOn_const.mul (hy'.pow 2)))
    · exact ((contDiffOn_const.mul (hA.pow 2)).mul hy').mul (contDiffOn_const.add hcos)
  intro t ht x y
  have h := hd t ht
  have u := hI t ht
  have t1 : derivWithin (fun s => U1 A s x y) I t = 2 * (A t ^ 2 - ν * A t) * Real.sin x :=
    (((h.const_mul 2).mul_const (Real.sin x)).hasDerivWithinAt).derivWithin u
  have t2 : derivWithin (fun s => U2 A s x y) I t = -2 * (A t ^ 2 - ν * A t) * y * Real.cos x :=
    ((((h.const_mul (-2)).mul_const y).mul_const (Real.cos x)).hasDerivWithinAt).derivWithin u
  have t3 : derivWithin (fun s => Th A s x y) I t =
      -2 * (2 * A t * (A t ^ 2 - ν * A t)) * y * (1 + Real.cos x) := by
    have := ((((h.fun_pow 2).const_mul (-2)).mul_const y).mul_const (1 + Real.cos x))
    refine ((this.congr_deriv ?_).hasDerivWithinAt).derivWithin u
    norm_num
  have x1 := dx1 A t x y
  have x2 : deriv (fun s => U2 A t s y) x = -2 * A t * y * (-Real.sin x) :=
    ((Real.hasDerivAt_cos x).const_mul (-2 * A t * y)).deriv
  have x3 : deriv (fun s => Th A t s y) x = -2 * A t ^ 2 * y * (-Real.sin x) :=
    (((Real.hasDerivAt_cos x).const_add 1).const_mul (-2 * A t ^ 2 * y)).deriv
  have x4 : deriv (fun s => Pr A t s y) x = A t ^ 2 * (-2 * Real.sin x - 4 * Real.sin x * Real.cos x) := by
    have := ((((Real.hasDerivAt_cos x).const_mul 2).sub (((Real.hasDerivAt_sin x).fun_pow 2).const_mul 2)).sub_const
      (3 * y ^ 2)).const_mul (A t ^ 2)
    refine (this.congr_deriv ?_).deriv
    norm_num; left; ring
  have y1 : deriv (fun s => U1 A t x s) y = 0 := by unfold U1; simp
  have y2 : deriv (fun s => U2 A t x s) y = -2 * A t * Real.cos x := by
    have := ((hasDerivAt_id y).const_mul (-2 * A t)).mul_const (Real.cos x)
    exact (this.congr_deriv (by ring)).deriv
  have y3 : deriv (fun s => Th A t x s) y = -2 * A t ^ 2 * (1 + Real.cos x) := by
    have := ((hasDerivAt_id y).const_mul (-2 * A t ^ 2)).mul_const (1 + Real.cos x)
    exact (this.congr_deriv (by ring)).deriv
  have y4 : deriv (fun s => Pr A t x s) y = -6 * A t ^ 2 * y := by
    have := ((((hasDerivAt_id y).fun_pow 2).const_mul 3).const_sub (2 * Real.cos x - 2 * Real.sin x ^ 2)).const_mul (A t ^ 2)
    refine (this.congr_deriv ?_).deriv
    norm_num; ring
  have sc := Real.sin_sq_add_cos_sq x
  rw [t1, t2, t3, x1, x2, x3, x4, y1, y2, y3, y4]
  simp only [U1, U2, Th]
  refine ⟨by ring, ?_, ?_, by ring⟩
  · linear_combination (4 * A t ^ 2 * y) * sc
  · linear_combination (4 * A t ^ 3 * y) * sc

lemma strip (A : ℝ → ℝ) (I : Set ℝ) : Strip I (U1 A) (U2 A) (Pr A) (Th A) := by
  intro t _ x y
  simp [U1, U2, Pr, Th]

lemma data {A : ℝ → ℝ} {a : ℝ} (h : A 0 = a) : HasData a (U1 A) (U2 A) (Th A) := by
  intro x y
  simp [U1, U2, Th, h]

lemma blow {N S : ℝ} {D : ℝ → ℝ} (hN : 0 < N) (hc : Continuous D) (h0 : D S = 0) (hp : ∀ t < S, 0 < D t) :
    Tendsto (fun t => deriv (fun s => U1 (fun t => N / D t) t s 0) 0) (𝓝[<] S) atTop := by
  have h1 : Tendsto D (𝓝[<] S) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hc.tendsto S
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using hp t ht
  have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (show 0 < 2 * N by positivity)
  refine h2.congr fun t => ?_
  rw [dx1]
  simp [div_eq_mul_inv, mul_assoc]

/-- the logistic solution -/
lemma logistic {ν a : ℝ} {I : Set ℝ} (hD : ∀ t ∈ I, a + (ν - a) * Real.exp (ν * t) ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t => ν * a / (a + (ν - a) * Real.exp (ν * t))) I ∧
    ∀ t ∈ I, HasDerivAt (fun t => ν * a / (a + (ν - a) * Real.exp (ν * t)))
      ((ν * a / (a + (ν - a) * Real.exp (ν * t))) ^ 2 - ν * (ν * a / (a + (ν - a) * Real.exp (ν * t)))) t := by
  refine ⟨contDiffOn_const.div (ContDiff.contDiffOn (by fun_prop)) hD, fun t ht => ?_⟩
  have hE : HasDerivAt (fun t => Real.exp (ν * t)) (Real.exp (ν * t) * (ν * 1)) t := ((hasDerivAt_id t).const_mul ν).exp
  have := (hasDerivAt_const t (ν * a)).fun_div ((hE.const_mul (ν - a)).const_add a) (hD t ht)
  refine this.congr_deriv ?_
  have h := hD t ht
  field_simp
  ring

end BoussinesqStrip

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08360_c2.main := by
  refine ⟨fun a ha => ?_, fun ν a hν ha => ?_, fun ν a ha hν => ?_⟩
  · have hD : ∀ t < 1 / a, 0 < 1 - a * t := fun t ht => by
      rw [lt_div_iff₀ ha] at ht; linarith
    have h := BoussinesqStrip.isSol (A := fun t => a / (1 - a * t)) (ν := 0) (uniqueDiffOn_Ico 0 (1 / a))
      (contDiffOn_const.div (ContDiff.contDiffOn (by fun_prop)) fun t ht => (hD t ht.2).ne') (fun t ht => by
        have hd := (hD t ht.2).ne'
        have := (hasDerivAt_const t a).fun_div (((hasDerivAt_id t).const_mul a).const_sub 1) hd
        refine this.congr_deriv ?_
        simp only [id]
        field_simp
        ring)
    rw [mul_zero] at h
    exact ⟨_, _, _, _, h, BoussinesqStrip.data (by simp), BoussinesqStrip.strip _ _, BoussinesqStrip.blow ha (by fun_prop) (by field_simp; ring) hD⟩
  · have h1 : 0 < a - ν := by linarith
    have h2 : 1 < a / (a - ν) := by rw [lt_div_iff₀ h1]; linarith
    have hD : ∀ t < Real.log (a / (a - ν)) / ν, 0 < a + (ν - a) * Real.exp (ν * t) := fun t ht => by
      rw [lt_div_iff₀ hν, Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ h1, mul_comm t] at ht
      linarith
    have hS : a + (ν - a) * Real.exp (ν * (Real.log (a / (a - ν)) / ν)) = 0 := by
      rw [mul_div_cancel₀ _ hν.ne', Real.exp_log (by positivity)]
      field_simp; ring
    obtain ⟨l1, l2⟩ := BoussinesqStrip.logistic (ν := ν) (a := a) (I := Set.Ico 0 (Real.log (a / (a - ν)) / ν)) fun t ht => (hD t ht.2).ne'
    exact ⟨div_pos (Real.log_pos h2) hν, _, _, _, _, BoussinesqStrip.isSol (uniqueDiffOn_Ico _ _) l1 l2, BoussinesqStrip.data (by
      simp only [mul_zero, Real.exp_zero, mul_one]; rw [add_sub_cancel, mul_div_cancel_left₀ _ (by linarith)]), BoussinesqStrip.strip _ _, BoussinesqStrip.blow (by nlinarith) (by fun_prop) hS hD⟩
  · have hν0 : 0 < ν := by linarith
    have hD : ∀ t ∈ Set.Ici (0:ℝ), ν ≤ a + (ν - a) * Real.exp (ν * t) := fun t ht => by
      have : 1 ≤ Real.exp (ν * t) := Real.one_le_exp (mul_nonneg hν0.le ht)
      nlinarith
    obtain ⟨l1, l2⟩ := BoussinesqStrip.logistic (ν := ν) (a := a) (I := Set.Ici 0) fun t ht => (hν0.trans_le (hD t ht)).ne'
    refine ⟨_, _, _, _, BoussinesqStrip.isSol (uniqueDiffOn_Ici _) l1 l2, BoussinesqStrip.data (by
      simp only [mul_zero, Real.exp_zero, mul_one]; rw [add_sub_cancel, mul_div_cancel_left₀ _ (by linarith)]), BoussinesqStrip.strip _ _, ?_⟩
    intro t ht x y
    have hd := hD t ht
    have hp := hν0.trans_le hd
    have b1 : ν * a / (a + (ν - a) * Real.exp (ν * t)) ≤ a := by rw [div_le_iff₀ hp]; nlinarith
    have b0 : 0 ≤ ν * a / (a + (ν - a) * Real.exp (ν * t)) := by positivity
    simp only [BoussinesqStrip.U1, BoussinesqStrip.U2, BoussinesqStrip.Th]
    set A := ν * a / (a + (ν - a) * Real.exp (ν * t))
    have s1 := Real.abs_sin_le_one x
    have s2 := Real.abs_cos_le_one x
    have s3 : |1 + Real.cos x| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_two]
      calc 2 * A * |Real.sin x| ≤ 2 * a * 1 := by gcongr
        _ = _ := by ring
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg b0, abs_neg, abs_two]
      calc 2 * A * |y| * |Real.cos x| ≤ 2 * a * |y| * 1 := by gcongr
        _ = _ := by ring
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg b0 2), abs_neg, abs_two]
      calc 2 * A ^ 2 * |y| * |1 + Real.cos x| ≤ 2 * a ^ 2 * |y| * 2 := by gcongr
        _ = _ := by ring
