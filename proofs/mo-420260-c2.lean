import OMAStatements.S_mo_420260_c2
import Mathlib

/-! New: the stable case uses Sion's minimax theorem from Mathlib (`Sion.exists_isSaddlePointOn`) on a small box. Lemma `T` gives, for one variable, strict concavity
and an interior strict maximum; the other variable is the same lemma for `-f`. The point `p ε` is a saddle point almost nearest to `(a, b)`. For the
counterexample, `f = sin ^ 2` at `π / 2` and `0`, perturbed by `ε * sin ((sin y - cos x) / ε)`: a critical point forces `cos x = -1 / 2`. -/

open OMA.S_mo_420260_c2 Filter Topology Set Real

theorem U {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {e v} {x : ℝ} (d : HasFDerivAt F L (e x)) (c : HasDerivAt e v x) (h : IsStrictMaxPoint (fun s ↦ F (e s)) x) : L v = 0 ∧ ¬IsLocalMin F (e x) := by
  have ⟨U, u, h⟩ := h
  refine ⟨IsLocalMax.hasDerivAt_eq_zero (mem_of_superset u fun s i ↦ by grind [h s i]) (d.comp_hasDerivAt x c), fun m ↦ ?_⟩
  have ⟨t, l, i, j⟩ := (dense_compl_singleton x).inter_nhds_nonempty (inter_mem (c.continuousAt m) u)
  exact i.not_gt (h t j l)

theorem V {F : ℝ × ℝ → ℝ} {x y} (d : Differentiable ℝ F) (h : IsStrictMaxPoint (fun s ↦ F (s, y)) x) (k : IsStrictMaxPoint (fun t ↦ -F (x, t)) y) : IsSaddlePoint F (x, y) := by
  have a := U (d _).hasFDerivAt ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)) h
  have b := U (d _).hasFDerivAt.neg ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)) k
  exact ⟨((by ext <;> simp_all : fderiv ℝ F (x, y) = 0) ▸ (d _).hasFDerivAt : HasFDerivAt F 0 _), fun m ↦ b.2 m.neg, a.2⟩

theorem W : ¬∀ f a b h, Setting f a b h → HasConvergingPoints IsCriticalPoint f a b h := fun H ↦ by
  have m : IsStrictMaxPoint (sin · ^ 2) (π / 2) := (eventually_nhdsWithin_iff.1 (((hasDerivAt_cos (π / 2)).eventually_ne (c := 0) (by simp)).mono fun x h ↦ by
    simp [sin_sq, sq_pos_of_ne_zero h])).exists_mem
  have n : IsStrictMinPoint (sin · ^ 2) 0 := (eventually_nhdsWithin_iff.1 (((hasDerivAt_sin 0).eventually_ne (c := 0) (by simp)).mono fun x h ↦ by simpa [sq_pos_iff])).exists_mem
  have ⟨ε₀, e, p, i, j⟩ := H (sin · ^ 2) (π / 2) 0 (fun ε p ↦ ε * sin ((sin p.2 - cos p.1) / ε)) ⟨by fun_prop, m, n, V (by unfold g; fun_prop) (by simpa [IsStrictMaxPoint, g] using m) (by simpa [IsStrictMaxPoint, IsStrictMinPoint, g] using n), fun ε _ ↦ by fun_prop, Metric.tendstoUniformly_iff.2 fun δ d ↦ by
    filter_upwards [Ioo_mem_nhdsGT d] with ε h p
    simp [abs_mul, abs_of_pos h.1]
    nlinarith [abs_sin_le_one ((sin p.2 - cos p.1) / ε), h.1, h.2]⟩
  have ⟨ε, k, l⟩ := ((j.eventually ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ sin q.1 * cos q.2 * (2 * cos q.1 + 1)).continuousAt.eventually_ne (y := 0) (by simp))).and (Ioo_mem_nhdsGT e)).exists
  have i : HasFDerivAt _ _ (_, _) := i ε l.1 l.2
  set x := (p ε).1
  set y := (p ε).2
  have a := (i.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
  have b := (i.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv
  simp (disch := fun_prop) [Function.comp_def, perturbed, g, deriv_fun_add, l.1.ne'] at a b k
  rw [(by grind : sin y = cos x)] at a
  simp at a
  grind

theorem T {f a k} (hf : ContDiff ℝ 2 f) (m : IsStrictMaxPoint f a) (n : deriv^[2] f a < 0) (c : ∀ ε > 0, ContDiff ℝ 2 (k ε)) (u : TendstoUniformly k (fun _ ↦ 0) (𝓝[>] 0)) (v : TendstoUniformly (fun ε p ↦ d2x (k ε) p) (fun _ ↦ 0) (𝓝[>] 0)) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ y, let F x := perturbed f k ε (x, y); let I := Icc (a - r) (a + r); QuasiconcaveOn ℝ I F ∧ ∀ x ∈ I, IsMaxOn F I x → IsStrictMaxPoint F x := by
  have ⟨U, m, M⟩ := m
  obtain ⟨ρ, p, q⟩ := (nhds_basis_Icc_pos a).mem_iff.1 (inter_mem m ((hf.iterate_deriv' 0 2).continuous.continuousAt.eventually_lt_const (show deriv^[2] f a < deriv^[2] f a / 2 by linarith)))
  filter_upwards [Ioo_mem_nhdsGT p] with r ⟨o, w⟩
  have i := M _ (q (by grind : a - r ∈ _)).1 (by simp [o.ne'])
  have j := M _ (q (by grind : a + r ∈ _)).1 (by simp [o.ne'])
  simp only [Metric.tendstoUniformly_iff, dist_zero_left, norm_eq_abs, abs_lt] at u v
  filter_upwards [u _ (half_pos (sub_pos.2 i)), u _ (half_pos (sub_pos.2 j)), v _ (half_pos (neg_pos.2 n)), self_mem_nhdsWithin] with ε d e l z y
  intro F I
  have S : StrictConcaveOn ℝ I F := by
    have := c ε z
    refine strictConcaveOn_of_deriv2_neg (convex_Icc ..) (by unfold F perturbed g; fun_prop : ContDiff ℝ 2 F).continuous.continuousOn fun x h ↦ ?_
    rw [interior_Icc] at h
    have i : deriv^[2] f x < _ := (q (by grind : x ∈ _)).2
    have := (l (x, y)).2
    simp only [d2x, ← iteratedDeriv_eq_iterate, F, perturbed, g] at *
    rw [iteratedDeriv_fun_add, iteratedDeriv_fun_add]
    · simp [iteratedDeriv_const]
      linarith
    all_goals fun_prop
  refine ⟨S.concaveOn.quasiconcaveOn, fun x h M ↦ ⟨_, ?_, fun s t v ↦ (M t).lt_of_ne fun b ↦ v (S.eq_of_isMaxOn (fun _ t ↦ b ▸ M t) M t h)⟩⟩
  have := M (by grind : a ∈ _)
  simp [F, perturbed, g] at this
  refine Icc_mem_nhds (h.1.lt_of_ne ?_) (h.2.lt_of_ne ?_) <;> rintro rfl <;> linarith [d (a, y), d (a - r, y), e (a, y), e (a + r, y)]

theorem OMA.solution : type_of% @OMA.S_mo_420260_c2.main := by
  refine ⟨fun H ↦ W fun f a b h s ↦ let ⟨e, o, p, i, j⟩ := H f a b h s; ⟨e, o, p, fun ε k l ↦ (i ε k l).1, j⟩, W, fun f a b h hf m m' n n' c t t₁ t₂ ↦ ?_⟩
  let Q ε := {p | IsSaddlePoint (perturbed f h ε) p}
  have S R (o : 0 < R) : ∀ᶠ ε in 𝓝[>] 0, ∃ p ∈ Q ε, dist (a, b) p ≤ R := by
    have B := T (f := -f) (k := fun ε p ↦ -h ε p.swap) hf.neg (by simpa [IsStrictMaxPoint]) (by simpa) (fun ε e ↦ ((c ε e).comp (contDiff_snd.prodMk contDiff_fst)).neg) (by simpa [Pi.neg_def] using (t.comp Prod.swap).neg) (by simpa [Pi.neg_def, d2x, d2y] using (t₂.comp Prod.swap).neg)
    have ⟨r, i, j, k, l⟩ := ((T hf m n c t t₁).and (B.and (Ioo_mem_nhdsGT o))).exists
    filter_upwards [i, j, self_mem_nhdsWithin] with ε i j e
    have E x y : perturbed (-f) (fun ε p ↦ -h ε p.swap) ε (y, x) = -perturbed f h ε (x, y) := by
      simp [perturbed, g]
      ring
    simp only [E] at j
    have D : ContDiff ℝ 2 (perturbed f h ε) := .add (by unfold g; fun_prop) (c ε e)
    have := D.continuous
    have ⟨y, hy, x, hx, H⟩ := Sion.exists_isSaddlePointOn (X := Icc (b - r) (b + r)) (Y := Icc (a - r) (a + r)) (f := fun y x ↦ perturbed f h ε (x, y)) ⟨b, by grind⟩ (convex_Icc ..) isCompact_Icc (fun y _ ↦ ContinuousOn.lowerSemicontinuousOn (by fun_prop)) (fun x _ C ↦ by simpa using (j x).1 (-C)) (convex_Icc ..) ⟨a, by grind⟩ isCompact_Icc (fun y _ ↦ ContinuousOn.upperSemicontinuousOn (by fun_prop)) fun y _ ↦ (i y).1
    refine ⟨(x, y), V (D.differentiable (by simp)) ((i y).2 x hx fun s t ↦ H y hy s t) ((j x).2 y hy fun s t ↦ neg_le_neg (H s t x hx)), ?_⟩
    simp [Prod.dist_eq, Real.dist_eq, abs_le] at *
    grind
  have H ε (o : 0 < ε) (n : (Q ε).Nonempty) := (Metric.infDist_lt_iff (x := (a, b)) n).1 (lt_add_of_pos_right _ o)
  choose! p i j using H
  have ⟨ε₀, e, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (S 1 one_pos)
  refine ⟨ε₀, e, p, fun ε a b ↦ i ε a ((H ⟨a, b⟩).imp fun _ ↦ And.left), Metric.tendsto_nhds.2 fun R k ↦ ?_⟩
  filter_upwards [S _ (half_pos k), Ioo_mem_nhdsGT (half_pos k)] with ε ⟨q, l, m⟩ o
  have := j ε o.1 ⟨q, l⟩
  have := Metric.infDist_le_dist_of_mem (x := (a, b)) l
  rw [dist_comm]
  linarith [o.2]
