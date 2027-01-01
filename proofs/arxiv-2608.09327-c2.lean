import OMAStatements.S_arxiv_2608_09327_c2
import Mathlib

namespace KA2608
open OMA.S_arxiv_2608_09327_c2 Set

noncomputable def W (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ := (a + b) / 2 - (f b - f a) / (2 * α)

section
variable {m M α : ℝ} {f : ℝ → ℝ}

lemma lip (hf : ∀ x ∈ Icc m M, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ α) {a b : ℝ}
    (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) : |f b - f a| ≤ α * |b - a| := by
  have := (convex_Icc m M).norm_image_sub_le_of_norm_deriv_le (f := f) (C := α)
    (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2) ha hb
  simpa using this

lemma W_between (hα : 0 < α) (hf : ∀ x ∈ Icc m M, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ α)
    {a b : ℝ} (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) (hab : a ≤ b) :
    (a ≤ W α f a b ∧ W α f a b ≤ b) ∧ (a ≤ W α f b a ∧ W α f b a ≤ b) := by
  have h := lip hf ha hb
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a), abs_le] at h
  have e : (f b - f a) / (2 * α) ≤ (b - a) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [h.2]
  have e' : -((b - a) / 2) ≤ (f b - f a) / (2 * α) := by
    rw [← neg_div, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [h.1]
  have e2 : (f a - f b) / (2 * α) = -((f b - f a) / (2 * α)) := by ring
  unfold W
  rw [e2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

lemma W_mem (hα : 0 < α) (hf : ∀ x ∈ Icc m M, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ α)
    {a b : ℝ} (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) : W α f a b ∈ Icc m M := by
  rcases le_total a b with h | h
  · have := (W_between hα hf ha hb h).1
    exact ⟨ha.1.trans this.1, this.2.trans hb.2⟩
  · have := (W_between hα hf hb ha h).2
    exact ⟨hb.1.trans this.1, this.2.trans ha.2⟩

/-- The two-point Lax-Friedrichs entropy inequality. -/
lemma two_point (hα : 0 < α) (hf : ∀ x ∈ Icc m M, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ α)
    {η q : ℝ → ℝ} (hE : EntropyPair m M f η q) {a b : ℝ} (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) :
    η (W α f a b) ≤ W α (fun x => q x) a b + ((η a + η b) / 2 - (a + b) / 2) := by
  have hmono : MonotoneOn (deriv η) (Icc m M) := hE.1.monotoneOn_deriv (fun x hx => (hE.2 x hx).1)
  set G : ℝ → ℝ := fun x => (η a + η x) / 2 - (q x - q a) / (2 * α) - η (W α f a x) with hG
  have hWd : ∀ x ∈ Icc m M, HasDerivAt (fun x => W α f a x) (1 / 2 - deriv f x / (2 * α)) x := by
    intro x hx
    unfold W
    exact (((hasDerivAt_id x).const_add a).div_const 2).sub
      (((hf x hx).1.hasDerivAt.sub_const (f a)).div_const (2 * α))
  have hd : ∀ x ∈ Icc m M, HasDerivAt G
      ((1 / 2 - deriv f x / (2 * α)) * (deriv η x - deriv η (W α f a x))) x := by
    intro x hx
    have h1 := (((hE.2 x hx).1.hasDerivAt.const_add (η a)).div_const 2).sub
      (((hE.2 x hx).2.sub_const (q a)).div_const (2 * α))
    have h2 := ((hE.2 _ (W_mem hα hf ha hx)).1.hasDerivAt).comp x (hWd x hx)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hc : ∀ x ∈ Icc m M, 0 ≤ 1 / 2 - deriv f x / (2 * α) := by
    intro x hx
    have := (abs_le.mp (hf x hx).2).2
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hGa : G a = 0 := by simp [hG, W]
  have hGb : 0 ≤ G b := by
    rcases le_total a b with h | h
    · have hsub : Icc a M ⊆ Icc m M := Icc_subset_Icc_left ha.1
      have : MonotoneOn G (Icc a M) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hd x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hd x (hsub hx')).deriv]
          exact mul_nonneg (hc x (hsub hx')) (sub_nonneg.mpr (hmono (W_mem hα hf ha (hsub hx'))
            (hsub hx') (W_between hα hf ha (hsub hx') hx'.1).1.2))
      rw [← hGa]
      exact this ⟨le_rfl, ha.2⟩ ⟨h, hb.2⟩ h
    · have hsub : Icc m a ⊆ Icc m M := Icc_subset_Icc_right ha.2
      have : AntitoneOn G (Icc m a) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hd x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hd x (hsub hx')).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (hc x (hsub hx')) (sub_nonpos.mpr (hmono
            (hsub hx') (W_mem hα hf ha (hsub hx')) (W_between hα hf (hsub hx') ha hx'.2).2.1))
      rw [← hGa]
      exact this ⟨hb.1, h⟩ ⟨ha.1, le_rfl⟩ h
  simp only [hG] at hGb
  unfold W at hGb ⊢
  linarith
end

section
variable {N n : ℕ} {m M α lam : ℝ} {f : ℝ → ℝ} {w : Fin (n + 2) → ℝ}
  {U : ZMod N → Fin (n + 2) → ℝ}

/-- weights of the convex decomposition -/
noncomputable def cw (w : Fin (n + 2) → ℝ) (s : ℝ) : Fin (n + 2) ⊕ Bool → ℝ :=
  Sum.elim (fun ν => w ν - (if ν = 0 then s else 0) - (if ν = Fin.last _ then s else 0)) (fun _ => s)

noncomputable def cp (α : ℝ) (f : ℝ → ℝ) (U : ZMod N → Fin (n + 2) → ℝ) (j : ZMod N) :
    Fin (n + 2) ⊕ Bool → ℝ :=
  Sum.elim (U j) (fun b => if b then W α f (U (j - 1) (Fin.last _)) (U j (Fin.last _))
    else W α f (U j 0) (U (j + 1) 0))

lemma cw_nonneg {s : ℝ} (hs : 0 ≤ s) (hw : ∀ ν, 0 < w ν) (h0 : s ≤ w 0) (h1 : s ≤ w (Fin.last _)) :
    ∀ x, 0 ≤ cw w s x := by
  rintro (ν | b)
  · simp only [cw, Sum.elim_inl]
    by_cases a : ν = 0
    · subst a
      have : (0 : Fin (n + 2)) ≠ Fin.last _ := by simp [Fin.ext_iff]
      simp [this, h0]
    · by_cases c : ν = Fin.last _
      · subst c; simp [a, h1]
      · simp [a, c, (hw ν).le]
  · exact hs

lemma cw_sum {s : ℝ} (h : ℝ → ℝ) (x : Fin (n + 2) ⊕ Bool → ℝ) :
    ∑ i, cw w s i * h (x i) = ∑ ν, w ν * h (x (.inl ν)) - s * h (x (.inl 0))
      - s * h (x (.inl (Fin.last _))) + s * h (x (.inr true)) + s * h (x (.inr false)) := by
  rw [Fintype.sum_sum_type]
  simp only [cw, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma step_eq (hα : 0 < α) (j : ZMod N) :
    step α lam w f id U j = ∑ i, cw w (lam * α) i * cp α f U j i := by
  have := cw_sum (w := w) (s := lam * α) id (cp α f U j)
  simp only [id] at this
  rw [this]
  simp only [step, lfFlux, cp, Sum.elim_inl, Sum.elim_inr, id, W, if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

lemma cw_one {s : ℝ} (hw1 : ∑ ν, w ν = 1) : ∑ i, cw w s i = 1 := by
  have := cw_sum (w := w) (s := s) (fun _ => 1) (fun _ => 0)
  simp only [mul_one, hw1] at this
  rw [this]; ring

lemma weak (hα : 0 < α) (hl : 0 < lam)
    (hf : ∀ x ∈ Icc m M, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ α)
    (hw : ∀ ν, 0 < w ν) (hw1 : ∑ ν, w ν = 1) (h0 : lam * α ≤ w 0) (h1 : lam * α ≤ w (Fin.last _))
    (hU : ∀ j ν, U j ν ∈ Icc m M) (j : ZMod N) :
    step α lam w f id U j ∈ Icc m M ∧ ∀ η q : ℝ → ℝ, EntropyPair m M f η q →
      η (step α lam w f id U j) ≤ step α lam w q η U j := by
  have hs : 0 < lam * α := by positivity
  have hcp : ∀ i, cp α f U j i ∈ Icc m M := by
    rintro (ν | b)
    · exact hU j ν
    · simp only [cp, Sum.elim_inr]
      split
      · exact W_mem hα hf (hU _ _) (hU _ _)
      · exact W_mem hα hf (hU _ _) (hU _ _)
  rw [step_eq hα]
  constructor
  · exact (convex_Icc m M).sum_mem (fun i _ => cw_nonneg hs.le hw h0 h1 i) (cw_one hw1)
      (fun i _ => hcp i)
  · intro η q hE
    have := hE.1.map_sum_le (t := Finset.univ) (w := cw w (lam * α)) (p := cp α f U j)
      (fun i _ => cw_nonneg hs.le hw h0 h1 i) (cw_one hw1) (fun i _ => hcp i)
    simp only [smul_eq_mul] at this
    refine this.trans ?_
    rw [cw_sum (w := w) (s := lam * α) η (cp α f U j)]
    have t1 := two_point hα hf hE (hU (j - 1) (Fin.last _)) (hU j (Fin.last _))
    have t2 := two_point hα hf hE (hU j 0) (hU (j + 1) 0)
    have t3 := mul_le_mul_of_nonneg_left (add_le_add t1 t2) hs.le
    simp only [step, lfFlux, cp, Sum.elim_inl, Sum.elim_inr, if_true]
    simp only [Bool.false_eq_true, if_false]
    unfold W at t3 ⊢
    have e : lam * α * ((U (j - 1) (Fin.last _) + U j (Fin.last _)) / 2 -
        (q (U j (Fin.last _)) - q (U (j - 1) (Fin.last _))) / (2 * α) +
        ((η (U (j - 1) (Fin.last _)) + η (U j (Fin.last _))) / 2 -
          (U (j - 1) (Fin.last _) + U j (Fin.last _)) / 2) +
        ((U j 0 + U (j + 1) 0) / 2 - (q (U (j + 1) 0) - q (U j 0)) / (2 * α) +
          ((η (U j 0) + η (U (j + 1) 0)) / 2 - (U j 0 + U (j + 1) 0) / 2))) =
        lam * α * η (U j 0) + lam * α * η (U j (Fin.last _)) -
        lam * ((q (U j (Fin.last _)) + q (U (j + 1) 0)) / 2 -
          α * (η (U (j + 1) 0) - η (U j (Fin.last _))) / 2 -
          ((q (U (j - 1) (Fin.last _)) + q (U j 0)) / 2 -
          α * (η (U j 0) - η (U (j - 1) (Fin.last _))) / 2)) := by
      field_simp; ring
    rw [e] at t3
    linarith

lemma step_sum [NeZero N] (g u : ℝ → ℝ) :
    ∑ j, step α lam w g u U j = ∑ j, ∑ ν, w ν * u (U j ν) := by
  unfold step
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have : ∑ j : ZMod N, lfFlux α g u (U (j - 1) (Fin.last _)) (U j 0) =
      ∑ j : ZMod N, lfFlux α g u (U j (Fin.last _)) (U (j + 1) 0) := by
    have := Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      (fun j => lfFlux α g u (U (j - 1) (Fin.last _)) (U j 0))
    simpa using this.symm
  rw [this]; ring

lemma scaled_sum (hw1 : ∑ ν, w ν = 1) {c : ℝ} {v : Fin (n + 2) → ℝ} (hv : ∑ ν, w ν * v ν = c)
    (θ : ℝ) : ∑ ν, w ν * scaled c v θ ν = c := by
  have : ∀ ν, w ν * scaled c v θ ν = c * (1 - θ) * w ν + θ * (w ν * v ν) := by
    intro ν; unfold scaled; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hv]; ring

lemma limiter {k : ℕ} (hw : ∀ ν, 0 < w ν) (hw1 : ∑ ν, w ν = 1) {η : Fin k → ℝ → ℝ} {B : Fin k → ℝ}
    (hη : ∀ i, ConvexOn ℝ (Icc m M) (η i)) (hηc : ∀ i, ∀ x ∈ Icc m M, ContinuousAt (η i) x)
    {c : ℝ} (hc : c ∈ Icc m M) (hB : ∀ i, η i c ≤ B i) (v : Fin (n + 2) → ℝ) :
    ∃ t ∈ Icc (0 : ℝ) 1, goodTheta m M w η B c v = Icc 0 t ∧
      (c ∈ Ioo m M → (∀ i, η i c < B i) → 0 < t) := by
  set S := goodTheta m M w η B c v with hS
  have hz : ∀ ν, scaled c v 0 ν = c := by intro ν; simp [scaled]
  have hcs : ∀ ν, Continuous (fun θ => scaled c v θ ν) := by
    intro ν; unfold scaled; fun_prop
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun ν => by rw [hz]; exact hc, fun i => ?_⟩
    simp only [hz, ← Finset.sum_mul, hw1, one_mul]; exact hB i
  have hdown : ∀ θ ∈ S, ∀ φ, 0 ≤ φ → φ ≤ θ → φ ∈ S := by
    intro θ hθ φ hφ hφθ
    rcases eq_or_lt_of_le hφ with h | h
    · rw [← h]; exact h0
    have hθ0 : 0 < θ := lt_of_lt_of_le h hφθ
    set r := φ / θ with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := (div_le_one hθ0).mpr hφθ
    have e : ∀ ν, scaled c v φ ν = (1 - r) • c + r • scaled c v θ ν := by
      intro ν; simp only [scaled, smul_eq_mul, hr]; field_simp; ring
    refine ⟨⟨hφ, hφθ.trans hθ.1.2⟩, fun ν => ?_, fun i => ?_⟩
    · rw [e]
      exact convex_Icc m M hc (hθ.2.1 ν) (by linarith) hr0 (by ring)
    · have h1 : ∀ ν, w ν * η i (scaled c v φ ν) ≤
          (1 - r) * η i c * w ν + r * (w ν * η i (scaled c v θ ν)) := by
        intro ν
        have := (hη i).2 hc (hθ.2.1 ν) (by linarith : 0 ≤ 1 - r) hr0 (by ring)
        rw [← e] at this
        simp only [smul_eq_mul] at this
        have := mul_le_mul_of_nonneg_left this (hw ν).le
        linarith
      refine (Finset.sum_le_sum (fun ν _ => h1 ν)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1]
      have a1 := mul_le_mul_of_nonneg_left (hB i) (by linarith : 0 ≤ 1 - r)
      have a2 := mul_le_mul_of_nonneg_left (hθ.2.2 i) hr0
      linarith
  have hclosed : IsClosed S := by
    set S1 : Set ℝ := Icc 0 1 ∩ ⋂ ν, (fun θ => scaled c v θ ν) ⁻¹' Icc m M with hS1
    have hS1c : IsClosed S1 :=
      isClosed_Icc.inter (isClosed_iInter fun ν => isClosed_Icc.preimage (hcs ν))
    have : S = S1 ∩ ⋂ i, (S1 ∩ (fun θ => ∑ ν, w ν * η i (scaled c v θ ν)) ⁻¹' Iic (B i)) := by
      ext θ
      simp only [hS, goodTheta, hS1, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨a, b, d⟩; exact ⟨⟨a, b⟩, fun i => ⟨⟨a, b⟩, d i⟩⟩
      · rintro ⟨⟨a, b⟩, d⟩; exact ⟨a, b, fun i => (d i).2⟩
    rw [this]
    refine hS1c.inter (isClosed_iInter fun i => ?_)
    apply ContinuousOn.preimage_isClosed_of_isClosed _ hS1c isClosed_Iic
    apply continuousOn_finsetSum
    intro ν _
    apply continuousOn_const.mul
    intro θ hθ
    have : scaled c v θ ν ∈ Icc m M := (mem_iInter.mp hθ.2) ν
    exact (ContinuousAt.comp (f := fun θ => scaled c v θ ν) (hηc i _ this)
      (hcs ν).continuousAt).continuousWithinAt
  have hbdd : BddAbove S := ⟨1, fun θ hθ => hθ.1.2⟩
  have hsup : sSup S ∈ S := hclosed.csSup_mem ⟨0, h0⟩ hbdd
  refine ⟨sSup S, hsup.1, ?_, ?_⟩
  · ext θ
    exact ⟨fun h => ⟨h.1.1, le_csSup hbdd h⟩, fun h => hdown _ hsup θ h.1 h.2⟩
  · intro hci hst
    have ev1 : ∀ᶠ θ in nhds (0 : ℝ), ∀ ν, scaled c v θ ν ∈ Ioo m M := by
      rw [Filter.eventually_all]
      intro ν
      have := (hcs ν).continuousAt (x := 0)
      apply this.eventually_mem
      rw [hz]; exact isOpen_Ioo.mem_nhds hci
    have ev2 : ∀ᶠ θ in nhds (0 : ℝ), ∀ i, ∑ ν, w ν * η i (scaled c v θ ν) < B i := by
      rw [Filter.eventually_all]
      intro i
      have hca : ContinuousAt (fun θ => ∑ ν, w ν * η i (scaled c v θ ν)) 0 := by
        apply tendsto_finsetSum
        intro ν _
        apply Filter.Tendsto.const_mul
        have : ContinuousAt (η i) (scaled c v 0 ν) := by rw [hz]; exact hηc i c hc
        exact ContinuousAt.comp (f := fun θ => scaled c v θ ν) this (hcs ν).continuousAt
      apply hca.eventually_lt_const
      simp only [hz, ← Finset.sum_mul, hw1, one_mul]; exact hst i
    have ev3 : ∀ᶠ θ in nhds (0 : ℝ), θ < 1 := Iio_mem_nhds one_pos
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (ev1.and (ev2.and ev3))
    have hm := @hb (ε / 2) (by simp [abs_of_pos hε]; linarith)
    have : ε / 2 ∈ S := ⟨⟨by linarith, hm.2.2.le⟩, fun ν => Ioo_subset_Icc_self (hm.1 ν),
      fun i => (hm.2.1 i).le⟩
    exact lt_of_lt_of_le (by linarith) (le_csSup hbdd this)
end

end KA2608

open KA2608 OMA.S_arxiv_2608_09327_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327_c2.main := by
  intro N n k _ m M α lam f η q w U V hα hl hf hE hw hw1 h0 h1 hU hV
  have hweak := fun j => weak hα hl hf hw hw1 h0 h1 hU j
  have hlim := fun j => limiter (k := k) hw hw1 (fun i => (hE i).1)
    (fun i x hx => ((hE i).2 x hx).1.continuousAt) (hweak j).1
    (fun i => (hweak j).2 _ _ (hE i)) (V j)
  choose θs ht hg hp using hlim
  refine ⟨fun j => ⟨(hweak j).1, fun i => (hweak j).2 _ _ (hE i)⟩,
    fun j θ => scaled_sum hw1 (hV j) θ, step_sum f id, θs, fun j => ⟨ht j, hg j, hp j⟩, fun i => ?_⟩
  rw [← step_sum (U := U) (α := α) (lam := lam) (q i) (η i)]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have : θs j ∈ Set.Icc 0 (θs j) := ⟨(ht j).1, le_rfl⟩
  rw [← hg j] at this
  exact this.2.2 i
