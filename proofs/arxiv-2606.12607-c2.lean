import OMAStatements.S_arxiv_2606_12607_c2
import Mathlib

namespace AllOrders

open OMA.S_arxiv_2606_12607_c2 Filter Topology
open scoped unitInterval

section nem
variable {K : Type} [TopologicalSpace K] [CompactSpace K] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- pointwise application -/
noncomputable def app (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    C(K, F →L[ℝ] G) →L[ℝ] C(K, F) →L[ℝ] C(K, G) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(K, F →L[ℝ] G)) (h : C(K, F)) =>
      (⟨fun x => A x (h x), A.continuous.clm_apply h.continuous⟩ : C(K, G)))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)) 1
    (fun A h => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (A.norm_coe_le_norm x) (h.norm_coe_le_norm x) (by positivity) (by positivity)))

def Bdd {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : F → G) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ ∀ m : ℕ, ∃ C, ∀ u, ‖iteratedFDeriv ℝ m g u‖ ≤ C

lemma Bdd.fderiv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} (h : Bdd g) :
    Bdd (fderiv ℝ g) := by
  refine ⟨h.1.fderiv_right (by simp), fun m => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (m + 1)
  exact ⟨C, fun u => by rw [norm_iteratedFDeriv_fderiv]; exact hC u⟩

/-- superposition operator -/
def nem {G : Type} [NormedAddCommGroup G] (g : C(F, G)) (θ : C(K, F)) : C(K, G) := g.comp θ

lemma nem_hasFDeriv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : C(F, G)) (g' : C(F, F →L[ℝ] G))
    (hg : Bdd g) (hg' : ∀ u, g' u = _root_.fderiv ℝ g u) (θ : C(K, F)) :
    HasFDerivAt (nem g) (app G (nem g' θ)) θ := by
  obtain ⟨C, hC⟩ := hg.fderiv.2 1
  have hd : Differentiable ℝ (_root_.fderiv ℝ g) := hg.fderiv.1.differentiable (by simp)
  have hd0 : Differentiable ℝ g := hg.1.differentiable (by simp)
  have hC' : ∀ u, ‖_root_.fderiv ℝ (_root_.fderiv ℝ g) u‖ ≤ C := fun u => by
    rw [← norm_iteratedFDeriv_one]; exact hC u
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC' 0)
  have key : ∀ a b, ‖g b - g a - _root_.fderiv ℝ g a (b - a)‖ ≤ C * ‖b - a‖ * ‖b - a‖ := by
    intro a b
    refine (convex_closedBall a ‖b - a‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f' := _root_.fderiv ℝ g)
      (fun x _ => (hd0 x).hasFDerivAt.hasFDerivWithinAt) (fun x hx => ?_)
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
    have h1 := (convex_univ).norm_image_sub_le_of_norm_fderiv_le (f := _root_.fderiv ℝ g) (𝕜 := ℝ)
      (fun x _ => hd x) (fun x _ => hC' x) (Set.mem_univ a) (Set.mem_univ x)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    simpa [dist_eq_norm] using hx
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : C(K, F) => nem g (θ + h) - nem g θ - app G (nem g' θ) h) =O[𝓝 0]
      fun h => ‖h‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun h => ?_)
    rw [norm_pow, norm_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    have h1 := key (θ x) (θ x + h x)
    rw [add_sub_cancel_left] at h1
    have h2 : (nem g (θ + h) - nem g θ - app G (nem g' θ) h) x =
        g (θ x + h x) - g (θ x) - _root_.fderiv ℝ g (θ x) (h x) := by
      rw [← hg']; rfl
    rw [h2]
    refine h1.trans ?_
    have := h.norm_coe_le_norm x
    rw [mul_assoc, pow_two]
    gcongr
  refine hO.trans_isLittleO ?_
  simpa using (Asymptotics.isLittleO_norm_pow_id (E' := C(K, F)) (n := 2) (by norm_num))

lemma nem_contDiff (n : ℕ) : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (g : C(F, G)),
    Bdd g → ContDiff ℝ n (nem (K := K) g) := by
  induction n with
  | zero =>
    intro G _ _ g _
    exact contDiff_zero.2 (ContinuousMap.continuous_postcomp g)
  | succ n ih =>
    intro G _ _ g hg
    let g' : C(F, F →L[ℝ] G) := ⟨_root_.fderiv ℝ g, hg.fderiv.1.continuous⟩
    have hD := fun θ : C(K, F) => nem_hasFDeriv g g' hg (fun _ => rfl) θ
    have e : _root_.fderiv ℝ (nem (K := K) g) = fun θ => app G (nem g' θ) := funext fun θ => (hD θ).fderiv
    push_cast
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun θ => (hD θ).differentiableAt, by simp, ?_⟩
    rw [e]
    exact (app G).contDiff.comp (ih _ g' hg.fderiv)

lemma nem_smooth {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : C(F, G)) (hg : Bdd g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (nem (K := K) g) :=
  contDiff_infty.2 fun n => nem_contDiff n G g hg

end nem

abbrev T := OnePoint ℕ
abbrev E := C(I × T, ℝ)
abbrev W := C(I × I × T, ℝ)

/-- all averages at once -/
noncomputable def av (t : T) (g : C(I, ℝ)) : ℝ :=
  match t with
  | none => integ g
  | some N => mean N fun i => g (node N i)

lemma integrable_I (g : C(I, ℝ)) : MeasureTheory.Integrable (fun y => g y) :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma av_add (t : T) (f g : C(I, ℝ)) : av t (f + g) = av t f + av t g := by
  rcases t with _ | N
  · exact MeasureTheory.integral_add (integrable_I f) (integrable_I g)
  · simp [av, mean, Finset.sum_add_distrib, add_div]

lemma av_smul (t : T) (c : ℝ) (g : C(I, ℝ)) : av t (c • g) = c * av t g := by
  rcases t with _ | N
  · exact MeasureTheory.integral_const_mul c _
  · simp [av, mean, ← Finset.mul_sum, mul_div_assoc]

lemma av_bound (t : T) (g : C(I, ℝ)) : |av t g| ≤ ‖g‖ := by
  rcases t with _ | N
  · have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := (MeasureTheory.volume : MeasureTheory.Measure I))
      (f := fun y => g y) (Eventually.of_forall fun y => g.norm_coe_le_norm y)
    simpa [av, integ] using this
  · simp only [av, mean]
    rw [abs_div, abs_of_pos (show (0 : ℝ) < N + 1 by positivity), div_le_iff₀ (by positivity)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => g.norm_coe_le_norm (node N i)).trans ?_
    simp [mul_comm]

lemma riemann (g : C(I, ℝ)) : Tendsto (fun N : ℕ => mean N fun i => g (node N i)) atTop (𝓝 (integ g)) := by
  let G : ℝ → ℝ := fun x => g (Set.projIcc 0 1 zero_le_one x)
  have hG : Continuous G := g.continuous.comp continuous_projIcc
  have hint : integ g = ∫ x in (0 : ℝ)..1, G x := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_subtype_comap measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [G, Set.projIcc_val]
  have hu := CompactSpace.uniformContinuous_of_continuous g.continuous
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨d, hd, hgd⟩ := Metric.uniformContinuous_iff.1 hu (e / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hd
  refine ⟨N₀, fun N hN => ?_⟩
  have hM : (0 : ℝ) < N + 1 := by positivity
  let a : ℕ → ℝ := fun i => (i : ℝ) / (N + 1)
  have hsum : ∫ x in (0 : ℝ)..1, G x = ∑ i ∈ Finset.range (N + 1), ∫ x in a i..a (i + 1), G x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => hG.intervalIntegrable _ _]
    congr 1 <;> simp [a]; rw [div_self hM.ne']
  have hlen : ∀ i, a (i + 1) - a i = 1 / (N + 1) := fun i => by simp only [a]; push_cast; ring
  have hm : mean N (fun i => g (node N i)) = ∑ i ∈ Finset.range (N + 1), ∫ _ in a i..a (i + 1), G (a i) := by
    rw [mean, ← Fin.sum_univ_eq_sum_range (fun i => ∫ _ in a i..a (i + 1), G (a i)), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, div_eq_mul_one_div, mul_comm]
    congr 2
    have hmem : a i ∈ Set.Icc (0 : ℝ) 1 := (node N i).2
    rw [Set.projIcc_of_mem _ hmem]; rfl
  rw [hint, hsum, hm, dist_eq_norm, ← Finset.sum_sub_distrib]
  have hb : ∀ i ∈ Finset.range (N + 1), ‖(∫ _ in a i..a (i + 1), G (a i)) - ∫ x in a i..a (i + 1), G x‖ ≤
      e / 2 * (1 / (N + 1)) := by
    intro i _
    rw [← intervalIntegral.integral_sub (by simp) (hG.intervalIntegrable _ _), ← hlen i]
    have hle : a i ≤ a (i + 1) := by have := hlen i; have : 0 < 1 / ((N : ℝ) + 1) := by positivity
                                     linarith [hlen i]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i + 1))
      (f := fun x => G (a i) - G x) (C := e / 2) (fun x hx => ?_)
    · rwa [abs_of_nonneg (by linarith)] at this
    · rw [Set.uIoc_of_le hle] at hx
      rw [← dist_eq_norm]
      refine (hgd (lt_of_le_of_lt ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _) ?_)).le
      have h1 : 1 / ((N : ℝ) + 1) ≤ 1 / (N₀ + 1) := by
        apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.succ_le_succ hN
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hx.1])]
      have := hlen i
      simp only [NNReal.coe_one, one_mul]; linarith [hx.2]
  refine (norm_sum_le_of_le _ hb).trans_lt ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp
  linarith

lemma av_continuous : Continuous fun p : T × C(I, ℝ) => av p.1 p.2 := by
  refine continuous_prod_of_continuous_lipschitzWith' _ 1 (fun t => ?_) (fun g => ?_)
  · refine LipschitzWith.of_dist_le_mul fun f g => ?_
    have h : av t f - av t g = av t (f - g) := by
      have := av_add t (f - g) g
      rw [sub_add_cancel] at this; linarith
    rw [Real.dist_eq, h, dist_eq_norm, NNReal.coe_one, one_mul]
    exact av_bound t _
  · rw [OnePoint.continuous_iff_from_nat]
    exact riemann g

/-- slices in the second label -/
def slice (f : W) : C(I × T, C(I, ℝ)) :=
  (f.comp ⟨fun p : (I × T) × I => (p.1.1, p.2, p.1.2), by fun_prop⟩).curry

noncomputable def J : W →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun p => av p.2 (slice f p),
        av_continuous.comp (continuous_snd.prodMk (slice f).continuous)⟩
      map_add' := fun f g => by ext p; exact av_add p.2 (slice f p) (slice g p)
      map_smul' := fun c f => by ext p; exact av_smul p.2 c (slice f p) } 1
    (fun f => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun p => (av_bound _ _).trans ?_
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => f.norm_coe_le_norm _)

/-- a label set with its average, seen as the fibre over `t` -/
structure Fib (X : Type) (avg : (X → ℝ) → ℝ) (r : X → I) (t : T) : Prop where
  eq : ∀ g : C(I, ℝ), avg (fun y => g (r y)) = av t g

lemma Fib.J {X : Type} {avg : (X → ℝ) → ℝ} {r : X → I} {t : T} (h : Fib X avg r t) (f : W) (x : X) :
    avg (fun y => f (r x, r y, t)) = J f (r x, t) := h.eq (slice f (r x, t))

section main
variable (Γ : C(ℝ, ℝ)) (H : C(ℝ × ℝ, ℝ)) (ω : C(I, ℝ))

noncomputable def pairL : E →L[ℝ] C(I × I × T, ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun θ => ⟨fun p => (θ (p.1, p.2.2), θ (p.2.1, p.2.2)), by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun θ => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun p =>
        max_le (θ.norm_coe_le_norm _) (θ.norm_coe_le_norm _))

noncomputable def diffL : E →L[ℝ] W :=
  (ContinuousLinearMap.compLeftContinuous ℝ (I × I × T)
    (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)).comp pairL

noncomputable def HH (θ : E) : W := nem H (pairL θ)
noncomputable def GG (θ : E) : W := nem Γ (diffL θ)

noncomputable def vv (j : ℕ) (a : E → W) (θ : E) : E :=
  (if j = 0 then ω.comp ContinuousMap.fst else 0) + J (a θ * GG Γ θ)

variable {Γ H}

lemma vv_smooth (hΓ : Bdd Γ) (j : ℕ) {a : E → W} (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vv Γ ω j a) := by
  refine contDiff_const.add (J.contDiff.comp (ha.mul ?_))
  exact (nem_smooth Γ hΓ).comp diffL.contDiff

lemma vv_eq {X : Type} {avg : (X → ℝ) → ℝ} {r : X → I} {t : T} (h : Fib X avg r t) (j : ℕ) (a : E → W)
    (θ : E) (c : X → X → ℝ) (hc : ∀ x y, c x y = a θ (r x, r y, t)) (x : X) :
    (if j = 0 then ω (r x) else 0) + avg (fun y => c x y * Γ (θ (r y, t) - θ (r x, t))) =
      vv Γ ω j a θ (r x, t) := by
  have h1 := h.J (a θ * GG Γ θ) x
  have h2 : (fun y => c x y * Γ (θ (r y, t) - θ (r x, t))) = fun y => (a θ * GG Γ θ) (r x, r y, t) := by
    funext y; rw [hc]; rfl
  rw [h2, h1, vv]
  split_ifs <;> rfl

lemma exists_coef (hΓ : Bdd Γ) (hH : Bdd H) (k : ℕ) : ∃ a : E → W, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧
    ∀ (X : Type) (avg : (X → ℝ) → ℝ) (r : X → I) (t : T), Fib X avg r t → ∀ (θ : E) (x y : X),
      coef avg Γ H (fun x => ω (r x)) k (fun x => θ (r x, t)) x y = a θ (r x, r y, t) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · refine ⟨HH H, (nem_smooth H hH).comp pairL.contDiff, fun X avg r t h θ x y => ?_⟩
    rw [coef]; rfl
  have ih' : ∀ j : ℕ, ∃ a : E → W, j < k + 1 → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧
    ∀ (X : Type) (avg : (X → ℝ) → ℝ) (r : X → I) (t : T), Fib X avg r t → ∀ (θ : E) (x y : X),
      coef avg Γ H (fun x => ω (r x)) j (fun x => θ (r x, t)) x y = a θ (r x, r y, t) := by
    intro j
    by_cases hj : j < k + 1
    · obtain ⟨a, ha⟩ := ih j hj; exact ⟨a, fun _ => ha⟩
    · exact ⟨fun _ => 0, fun h => absurd h hj⟩
  choose a ha using ih'
  refine ⟨fun θ => -∑ j : Fin (k + 1), fderiv ℝ (a (k - j)) θ (vv Γ ω j (a j) θ), ?_, ?_⟩
  · refine (ContDiff.sum fun j _ => ?_).neg
    have h1 := (ha (k - j) (by omega)).1
    exact (h1.fderiv_right (by simp)).clm_apply (vv_smooth ω hΓ j (ha j j.2).1)
  · intro X avg r t h θ x y
    rw [coef]
    simp only [ContinuousMap.neg_apply, ContinuousMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv := vv_eq (Γ := Γ) ω h j (a j) θ _ (fun x y => (ha j j.2).2 X avg r t h θ x y)
    have e : ∀ s : ℝ, coef avg Γ H (fun x => ω (r x)) (k - j) (fun z => θ (r z, t) + s *
        ((if (j : ℕ) = 0 then ω (r z) else 0) + avg fun y' =>
          coef avg Γ H (fun x => ω (r x)) j (fun x => θ (r x, t)) z y' * Γ (θ (r y', t) - θ (r z, t)))) x y =
        a (k - j) (θ + s • vv Γ ω j (a j) θ) (r x, r y, t) := by
      intro s
      rw [← (ha (k - j) (by omega)).2 X avg r t h]
      congr 1
      funext z
      rw [hv z]; rfl
    simp only [e]
    have hd : HasFDerivAt (a (k - j)) (fderiv ℝ (a (k - j)) θ) (θ + (0 : ℝ) • vv Γ ω j (a j) θ) := by
      rw [zero_smul, add_zero]
      exact ((ha (k - j) (by omega)).1.differentiable (by simp) θ).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => θ + s • vv Γ ω j (a j) θ) (vv Γ ω j (a j) θ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vv Γ ω j (a j) θ)).const_add θ
    have h3 := (ContinuousMap.evalCLM ℝ ((r x, r y, t) : I × I × T)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.comp_hasDerivAt (0 : ℝ) hl)
    exact h3.deriv

lemma fib_integ : Fib I integ id OnePoint.infty := ⟨fun _ => rfl⟩
lemma fib_mean (N : ℕ) : Fib (Fin (N + 1)) (mean N) (node N) (N : T) := ⟨fun _ => rfl⟩

lemma unif {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(T × Y, ℝ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ y, |f ((N : T), y) - f (OnePoint.infty, y)| < δ := by
  have h : Tendsto (fun N : ℕ => f.curry (N : T)) atTop (𝓝 (f.curry OnePoint.infty)) :=
    (OnePoint.continuous_iff_from_nat f.curry).1 f.curry.continuous
  obtain ⟨N₀, h0⟩ := Metric.tendsto_atTop.1 h δ hδ
  refine ⟨N₀, fun N hN y => lt_of_le_of_lt ?_ (h0 N hN)⟩
  rw [dist_eq_norm]
  exact (f.curry (N : T) - f.curry OnePoint.infty).norm_coe_le_norm y

end main

end AllOrders

open AllOrders OMA.S_arxiv_2606_12607_c2 in
open scoped unitInterval in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12607_c2.main := by
  intro Γ H hΓ hH bΓ bH ω θ k δ hδ
  let Γc : C(ℝ, ℝ) := ⟨Γ, hΓ.continuous⟩
  let Hc : C(ℝ × ℝ, ℝ) := ⟨H, hH.continuous⟩
  have h1 : Bdd Γc := ⟨hΓ, bΓ⟩
  have h2 : Bdd Hc := ⟨hH, bH⟩
  obtain ⟨a, -, ha⟩ := exists_coef ω h1 h2 k
  let θ' : E := θ.comp ContinuousMap.fst
  obtain ⟨N₁, hN₁⟩ := unif ((a θ').comp ⟨fun p : T × I × I => (p.2.1, p.2.2, p.1), by fun_prop⟩) δ hδ
  obtain ⟨N₂, hN₂⟩ := unif ((vv Γc ω k a θ').comp ⟨fun p : T × I => (p.2, p.1), by fun_prop⟩) δ hδ
  refine ⟨max N₁ N₂, fun N hN => ⟨fun i j => ?_, fun i => ?_⟩⟩
  · have e1 := ha _ _ _ _ (fib_mean N) θ' i j
    have e2 := ha _ _ _ _ fib_integ θ' (node N i) (node N j)
    have := hN₁ N (le_trans (le_max_left _ _) hN) (node N i, node N j)
    exact (congrArg₂ (fun u v => |u - v| < δ) e1 e2).mpr this
  · have e1 := vv_eq (Γ := Γc) ω (fib_mean N) k a θ' _ (fun x y => ha _ _ _ _ (fib_mean N) θ' x y) i
    have e2 := vv_eq (Γ := Γc) ω fib_integ k a θ' _ (fun x y => ha _ _ _ _ fib_integ θ' x y) (node N i)
    have := hN₂ N (le_trans (le_max_right _ _) hN) (node N i)
    exact (congrArg₂ (fun u v => |u - v| < δ) e1 e2).mpr this
