import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2.R2 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2
-- Credit: @vince-gonzalez

/-!
# The decay of all field words from one four-point function

The step asks for a common rate of decay for every smeared field word. The split R1 of this step asks for
a continuation of the resolvent of every word. This split asks nothing about words in general. It asks for a
growth bound and for one mass that pairs of one stress component miss.

H1 (open): the continuations of the hierarchy have tempered growth, and there is a stress tensor with the
Ward identity and one mass M, with a ball around the energy-momentum (0, M), which no product of two smeared
copies of the component (time, 0), each turned or boosted in any way, reaches from the vacuum.

H2: translations fix the labels, and if pairs of copies of a field miss such a ball, the two-point function of
this field with its adjoint has small steps. This is the statement of
wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R3.H2, which is proved on main.

H3: small steps of the two-point function of the component (time, 0) give a mass gap on the whole Hilbert
space. This is the statement of wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H2, which is proved
on main.

Below a mass gap 1 / (k + 1) the measure of each word is zero, so the moments of all words decay at the rate
1 / (k + 1). The difficulty stays in H1. Nothing here proves a mass gap.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory Filter

/-- Tempered growth, and pairs of one component of a stress tensor miss a ball around one mass at rest. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
    ∃ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4) (traceMean : ℂ),
      ((∀ a b, stress a b = stress b a) ∧
       (∀ f : YangMills.TestFunction,
         T.theory.fields.field (T.toLabel 4 unit) f = (∫ x : Spacetime, f x) • LinearMap.id) ∧
       (∑ a : Axis, stress a a) = T.centeredTrace + traceMean • unit ∧
       ∀ (phase : Option T.Character) (n : ℕ) (fields : Fin (n + 1) → T.Tag)
         (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
         ∀ (χ : Spacetime → ℝ), TranslationWindow x χ → ∀ b : Axis,
           (∀ a : Axis, Integrable (fun y : Spacetime =>
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y)) ∧
           -(∑ a : Axis, ∫ y : Spacetime,
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y) =
           fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))) ∧
      ∃ M : ℝ, 0 < M ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (a b : T.theory.poincare.Symmetry) (f h : YangMills.TestFunction),
        HasCompactSupport (f : Spacetime → ℂ) → HasCompactSupport (h : Spacetime → ℂ) →
        T.theory.energyMomentum.projection (Metric.ball (EuclideanSpace.single timeAxis M) ε)
          (T.theory.fields.field (T.theory.poincare.onLabels a (T.toLabel 4 (stress timeAxis 0))) f
            (T.theory.fields.field (T.theory.poincare.onLabels b (T.toLabel 4 (stress timeAxis 0))) h T.theory.fields.vacuum)).1 = 0

/-- Translations fix the labels, and a mass missed by pairs of a field gives it small steps. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed → T.OperatorProductExpansion →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    (∀ (y : Spacetime) (l : T.labels.carrier),
      T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) l = l) ∧
    ∀ S c : T.Tag, T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel S.1 S.2) →
      (∃ M : ℝ, 0 < M ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (a b : T.theory.poincare.Symmetry) (f h : YangMills.TestFunction),
        HasCompactSupport (f : Spacetime → ℂ) → HasCompactSupport (h : Spacetime → ℂ) →
        T.theory.energyMomentum.projection (Metric.ball (EuclideanSpace.single timeAxis M) ε)
          (T.theory.fields.field (T.theory.poincare.onLabels a (T.toLabel S.1 S.2)) f
            (T.theory.fields.field (T.theory.poincare.onLabels b (T.toLabel S.1 S.2)) h T.theory.fields.vacuum)).1 = 0) →
      let f := fun t : ℝ => T.correlation (some T.selected) ![c, S]
        (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
      ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in Filter.atTop, ‖f n - f (n + 1)‖ ≤ Real.exp (-(κ * n))

/-- Small steps of one component of a stress tensor give the mass gap. -/
def H3 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4),
      (∀ f : YangMills.TestFunction,
        T.theory.fields.field (T.toLabel 4 unit) f = (∫ x : Spacetime, f x) • LinearMap.id) →
      (∀ (n : ℕ) (fields : Fin (n + 1) → T.Tag) (x : Points (n + 1)),
         x ∈ WilsonFamily.separated (n + 1) →
         ∀ (χ : Spacetime → ℝ), TranslationWindow x χ → ∀ b : Axis,
           (∀ a : Axis, Integrable (fun y : Spacetime => ((Maxwell.partialD a χ y : ℝ) : ℂ) *
             stressCorrelation T (some T.selected) stress fields x a b y)) ∧
           -(∑ a : Axis, ∫ y : Spacetime, ((Maxwell.partialD a χ y : ℝ) : ℂ) *
             stressCorrelation T (some T.selected) stress fields x a b y) =
           fderiv ℝ (T.correlation (some T.selected) fields) x
             (PiLp.single 2 0 (EuclideanSpace.single b 1))) →
      (∀ (y : Spacetime) (a b : Axis),
        T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) (T.toLabel 4 (stress a b)) =
          T.toLabel 4 (stress a b)) →
      (∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress timeAxis 0)) ∧
        let f := fun t : ℝ => T.correlation (some T.selected) ![c, ⟨4, stress timeAxis 0⟩]
          (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
        ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in Filter.atTop, ‖f n - f (n + 1)‖ ≤ Real.exp (-(κ * n))) →
      ∃ k : ℕ, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0

/-- An empty band of energies above zero gives every state the same rate of decay. -/
lemma moments {H : HilbertSpace} (E : EnergyMomentumMeasure H) (b : ℝ)
    (h : E.projection {p | 0 < time p ∧ time p < b} = 0) (x : H.carrier) (n : ℕ) :
    (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p) ^ n ∂(E.diagonal x)) ≤
      (E.diagonal x).real {p : Spacetime | 0 < time p} * Real.exp (-b) ^ n := by
  haveI := E.finite x
  have ct : Continuous (time : Spacetime → ℝ) := by unfold time; fun_prop
  have m1 : MeasurableSet {p : Spacetime | 0 < time p} := (isOpen_lt continuous_const ct).measurableSet
  have m2 : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < b} :=
    ((isOpen_lt continuous_const ct).inter (isOpen_lt ct continuous_const)).measurableSet
  have z : (E.diagonal x) {p : Spacetime | 0 < time p ∧ time p < b} = 0 := by
    have d := E.diagonalIdentity m2 x
    rw [h, ContinuousLinearMap.zero_apply, inner_zero_right] at d
    exact (measureReal_eq_zero_iff).1 (by exact_mod_cast d)
  have a : ∀ᵐ p ∂((E.diagonal x).restrict {p : Spacetime | 0 < time p}),
      Real.exp (-time p) ^ n ≤ Real.exp (-b) ^ n := by
    rw [ae_restrict_iff' m1]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with p hp h0
    have : b ≤ time p := by
      by_contra q
      exact hp ⟨h0, not_le.1 q⟩
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) n
  refine (integral_mono_of_nonneg (Eventually.of_forall fun p => by positivity) (integrable_const _) a).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

theorem main : H1 → H2 → H3 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3.H2 := by
  intro h1 h2 h3 g C o T hn hs hr ho hp hc hw
  obtain ⟨hG, s, e, m, hS, hd⟩ := h1 g C o T hn hs hr ho hp hc hw
  obtain ⟨hl, hstep⟩ := h2 g C T hp.reconstruction hp.ope hG
  obtain ⟨c, hc'⟩ := hp.reconstruction.covers (T.theory.adjointLabel (T.toLabel 4 (s timeAxis 0)))
  obtain ⟨k, hk⟩ := h3 g C T hp.reconstruction hG s e hS.2.1
    (fun n f x hx χ hχ b => hS.2.2.2 (some T.selected) n f x hx χ hχ b) (fun y a b => hl y _)
    ⟨c, hc', hstep ⟨4, s timeAxis 0⟩ c hc' hd⟩
  exact ⟨1 / ((k : ℝ) + 1), by positivity, fun w =>
    ⟨_, Eventually.of_forall fun n => moments T.theory.energyMomentum _ hk _ n⟩⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R2
